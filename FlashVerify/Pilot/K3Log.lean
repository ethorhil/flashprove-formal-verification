import FlashVerify.Pilot.K3Tie
import FlashVerify.Pilot.Ser
import FlashVerify.Log.Split

/-!
# Step 4.5 pilot: the key-K3 in-link state behind a cut (`LogStateFor`, part level)

Inside a key K3 the composition cuts between sumcheck rounds (lead's decision: cuts inside a link
only there). Upstream's hearing (`MaskedSum.whole`, `K3.sumV`) reads a sumcheck's rounds at once; our
sequence runs them one by one (`K3.maskedSeq`). So, at the part level (the frame keeps the rest):

* during a sumcheck's rounds only the running claim moves and a challenge is added;
* between sumchecks the `Fork` changes **only by slot writes and the slot counter**
  (`K3Tie.whole_eq`), and a row (claim form) is added.

**The part state** `KState`: the slot counter, the running claim, and one append-only **event log**
(`Ev`: a slot write, a challenge, a row). `Rep base s F`: the ledger `F` is `base` with the counter
`s.next` and the log's writes applied (`K3Tie.applyW`). The log's stream is the events' `Ser` codes
(`Pilot.Ser`, self-delimiting, so appending an event appends its code: `kStream_append`); the core
is `(next, claim)` where every number fits a cell.

* `kLogState : Ledger.LogStateFor KState ((ℕ × E) ⊕ KState) 1` through `Log.splitOf`;
  `Compose.StateRelR.ofLogs` of it is the cut relation. **`KCut`: 24 cells per cut**
  (`kCut_size`).
* `kRound`: a round appends one challenge (5 log cells). `tie_step`: the tie's first sumcheck on a
  represented ledger returns a represented ledger, its log appended by the seven writes and the row
  (`7·8 + 23 = 79` log cells: a write is 8 (`enc_write`), the row 23 by count: two tags, the
  empty entry list, four slots at 4, the constant).

**What a whole-state cut still needs**: `base` (the ledger at the link's start: arrays, weights,
owed claims) and the rest of `First.S` behind a digest, i.e. the 4.7 serializer (`Pilot.Ser`'s
route) for every record of `First.S`.
-/

namespace FlashVerify.Pilot.K3Log

open OnBytes (E zeroE)
open OnBytes.Model (Aff Fork Ent)
open FlashVerify.Pilot.K3Tie
open FlashVerify.Log (canonE cellsE cast_inj splitOf eOfExt)
open FlashVerify.Narrow (Word)
open FlashVerify.Draw (P P_eq)

/-! ## Events and their codes -/

/-- An event of the in-link log. -/
inductive Ev where
  /-- a slot write: the slot, what was shown, the factor -/
  | write (j : ℕ) (y m : E)
  /-- a round's challenge -/
  | chal (r : E)
  /-- a row: a claim form that must be 0 -/
  | row (a : Aff)

instance : Ser E := Ser.ofEquiv (fun e => (e.c0, e.c1, e.c2)) (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun _ => rfl)

instance : Ser Ent := Ser.ofEquiv (fun x => (x.tree, x.row, x.idx, x.coef))
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) (fun _ => rfl)

instance : Ser Aff := Ser.ofEquiv (fun a => (a.ents, a.slots, a.const)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)
  (fun _ => rfl)

/-- The tags: `write` ↦ `inl`, `chal` ↦ `inr inl`, `row` ↦ `inr inr`. -/
def evSum : Ev → (ℕ × E × E) ⊕ (E ⊕ Aff)
  | .write j y m => .inl (j, y, m)
  | .chal r => .inr (.inl r)
  | .row a => .inr (.inr a)

def evOfSum : (ℕ × E × E) ⊕ (E ⊕ Aff) → Ev
  | .inl (j, y, m) => .write j y m
  | .inr (.inl r) => .chal r
  | .inr (.inr a) => .row a

instance : Ser Ev := Ser.ofEquiv evSum evOfSum (fun e => by cases e <;> rfl)

theorem enc_ne_nil (e : Ev) : Ser.enc e ≠ [] := by
  cases e <;> exact List.cons_ne_nil _ _

/-- **The events' codes, run together, are one to one** (each code is self-delimiting and not
empty). -/
theorem flat_inj : ∀ (l l' : List Ev), l.flatMap Ser.enc = l'.flatMap Ser.enc → l = l'
  | [], [], _ => rfl
  | [], e :: _, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (enc_ne_nil e)
  | e :: _, [], h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (enc_ne_nil e)
  | e :: l, e' :: l', h => by
    simp only [List.flatMap_cons] at h
    have h1 := Ser.dec_enc e (l.flatMap Ser.enc)
    have h2 := Ser.dec_enc e' (l'.flatMap Ser.enc)
    rw [h] at h1
    rw [h1] at h2
    obtain ⟨rfl, hr⟩ := Prod.mk.inj (Option.some.inj h2)
    rw [flat_inj l l' hr]

theorem map_cast_inj : ∀ (l l' : List ℕ), (∀ n ∈ l, n < P) → (∀ n ∈ l', n < P) →
    l.map (fun n => (n : F P)) = l'.map (fun n => (n : F P)) → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | a :: l, b :: l', h1, h2, h => by
    obtain ⟨e1, e2⟩ := List.cons.inj h
    rw [cast_inj (h1 a (by simp)) (h2 b (by simp)) e1,
      map_cast_inj l l' (fun n hn => h1 n (by simp [hn])) (fun n hn => h2 n (by simp [hn])) e2]

/-! ## The part state and its split -/

/-- **The key-K3 part state at an in-link cut.** -/
structure KState where
  /-- the ledger's slot counter -/
  next : ℕ
  /-- the running claim of the sumcheck under way -/
  claim : E
  /-- the events since the link's start -/
  ev : List Ev

/-- The log's stream: the events' codes, one cell each. -/
def kStream (s : KState) : List (F P) := (s.ev.flatMap Ser.enc).map fun n => (n : F P)

theorem kStream_append (s : KState) (es : List Ev) :
    kStream { s with ev := s.ev ++ es } = kStream s ++ (es.flatMap Ser.enc).map fun n => (n : F P) := by
  simp [kStream, List.flatMap_append]

open Classical in
/-- The compact core, where every number fits a cell. -/
noncomputable def kCompact (s : KState) : Option (ℕ × E) :=
  if s.next < P ∧ canonE s.claim ∧ ∀ n ∈ s.ev.flatMap Ser.enc, n < P then some (s.next, s.claim)
  else none

theorem kCompact_inj (s s' : KState) (c : ℕ × E) (h : kCompact s = some c)
    (h' : kCompact s' = some c) (hs : kStream s = kStream s') : s = s' := by
  obtain ⟨n, cl, ev⟩ := s
  obtain ⟨n', cl', ev'⟩ := s'
  unfold kCompact at h h'
  split_ifs at h h' with c1 c2
  have e := (Option.some.inj h).trans (Option.some.inj h').symm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [flat_inj ev ev' (map_cast_inj _ _ c1.2.2 c2.2.2 hs)]

/-- **The split**: core `(next, claim)`, one log (the events). -/
noncomputable def kSplit : Contract.LogSplit KState ((ℕ × E) ⊕ KState) 1 := splitOf kCompact kStream kCompact_inj

/-- The cells a cut inside a key K3 carries: the slot counter, the claim, and the event log's digest
(four words), closed-block count, open tail and tail length. -/
structure KCut (F : Type) where
  next : F
  claim : E3.Ext F
  dig : Vector (Word F) 4
  cnt : F
  tail : Vector F 10
  tlen : F
deriving ProvableStruct

/-- **24 cells per cut inside a key K3**, whatever the log holds. -/
theorem kCut_size : ProvableType.size KCut = 24 := rfl

/-- **The key-K3 part's `LogStateFor`.** -/
noncomputable def kLogState : Contract.Ledger.LogStateFor KState ((ℕ × E) ⊕ KState) 1 where
  Cells := KCut
  abs x := .inl (x.next.val, eOfExt x.claim)
  view x := ⟨fun _ => Transcript.Call.wordsBA (x.dig.toList.map Word.toU), fun _ => x.cnt.val,
    fun _ => x.tail.toList.take x.tlen.val⟩
  split := kSplit

/-! ## The part against the ledger -/

/-- The writes in the log, in order. -/
def writesOf : List Ev → List W
  | [] => []
  | .write j y m :: l => (j, y, m) :: writesOf l
  | _ :: l => writesOf l

theorem writesOf_append (a b : List Ev) : writesOf (a ++ b) = writesOf a ++ writesOf b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [writesOf, ih]

def evOfW (w : W) : Ev := .write w.1 w.2.1 w.2.2

theorem writesOf_map (ws : List W) : writesOf (ws.map evOfW) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [writesOf, evOfW, ih]

/-- **The part represents a ledger**: `base` (the ledger at the link's start, kept by the frame) with
the slot counter and the log's writes. -/
def Rep (base : Fork) (s : KState) (F : Fork) : Prop :=
  F = applyW { base with next := s.next } (writesOf s.ev)

theorem applyW_setNext (n : ℕ) : ∀ (ws : List W) (X : Fork),
    { applyW X ws with next := n } = applyW { X with next := n } ws
  | [], _ => rfl
  | w :: ws, X => applyW_setNext n ws (setW X w)

/-- **A round** of the sumcheck under way: the claim moves on, the challenge is logged; the ledger is
untouched. -/
def kRound (s : KState) (claim' r : E) : KState := { s with claim := claim', ev := s.ev ++ [.chal r] }

theorem kRound_rep {base : Fork} {s : KState} {F : Fork} (h : Rep base s F) (claim' r : E) :
    Rep base (kRound s claim' r) F := by
  unfold Rep kRound at *
  rw [writesOf_append]
  simpa [writesOf] using h

open VerifiableInference.Desc.Part.MaskedSum (FreeIn Read readAll rowForm)
open VerifiableInference.Desc.K3 (noVar sumV)

/-- The part after the tie's first sumcheck: counter moved by 7, the writes and the row logged. -/
def kTie (s : KState) (ws : List W) (f : Aff) : KState :=
  { s with next := s.next + 7, ev := s.ev ++ ws.map evOfW ++ [.row f] }

/-- **The tie's first sumcheck on the part**: on a represented ledger it returns a represented
ledger, the counter moved by 7, the log appended by the seven writes and the row. -/
theorem tie_step (a : E) (base : Fork) (s : KState) (F : Fork) (hrep : Rep base s F)
    (rs : List Fmt.RoundView) (mu eps : E) (sent : List E) (β v0 v1 v2 : E)
    (hal : VerifiableInference.Desc.First.ProdV.elementsAlone (rs.take 3) = true)
    (hR : readAll (noVar 3 3) (rs.take 3) = some (tieRead mu eps sent β v0 v1 v2))
    (hβ : OnBytes.isZeroE β = false)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns) (hfree : FreeIn F F.next (F.next + 7)) :
    ∃ h f G, sumV (Aff.ofConst zeroE) (noVar 3 3) (tieEnd a) F rs = some ((h, f), G, rs.drop 3) ∧
      f = rowForm h (tieEnd a [β] [v0, v1, v2]) {} ∧
      Rep base (kTie s (wholeW (noVar 3 3) F (tieRead mu eps sent β v0 v1 v2)) f) G := by
  refine ⟨_, _, _, tie_eq a F rs mu eps sent β v0 v1 v2 hal hR hβ hv hm hfree, rfl, ?_⟩
  have hn : F.next = s.next := by rw [hrep]; exact applyW_next _ _
  unfold Rep kTie
  rw [writesOf_append, writesOf_append, writesOf_map]
  simp only [writesOf, List.append_nil]
  rw [applyW_append]
  congr 1
  rw [hn, hrep, applyW_setNext]

/-- The log cells of the events. -/
theorem enc_write (j : ℕ) (y m : E) : (Ser.enc (Ev.write j y m)).length = 8 := rfl
theorem enc_chal (r : E) : (Ser.enc (Ev.chal r)).length = 5 := rfl

end FlashVerify.Pilot.K3Log
