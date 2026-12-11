import FlashVerify.Pilot.K3Log

/-!
# Step 4.5 pilot: the K3 part state with its chain, and the tie's three rounds as steps

`K3Log.KState` (slot counter, running claim, event log) carries no transcript, so a step on it
cannot be bound to the rounds. `K3S` adds what the tie's rounds read and leave between cuts: the
chain value `rho` and counter `r` (as K7's `q7` holds `rho`), the sumcheck's `eps` and last
challenge, and the tie's public factor `fac`. The event log is K3Log's (`Ev`, `Pilot.Ser` codes).

* `k3LogState : Ledger.LogStateFor K3S _ 1` through `Log.splitOf`; **`K3Cut`: 42 cells per cut**.
* `q3 lab kd wk Kb`: the tie's three rounds as a `SeqSpec`. Each step is upstream's
  `Fmt.Chain.queryW` on the state's chain with the round's message, `Fmt.drawRound` on the
  verifier's blocks (the element drawn), then the sumcheck's arithmetic: epsilon (claim
  `μ + ε·0`, log ε), Y (claim `valueAt (complete (point 0 4) sent claim) β`, log β), values (the
  seven writes `K3Tie.wholeW` and the row `rowForm`, counter + 7). `q3_values_writes`: the last
  step's writes and row are `K3Tie.tie_eq`'s, so the ledger half lifts to upstream's `sumV`.
-/

namespace FlashVerify.Pilot.K3S

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork Ent)
open FlashVerify.Pilot.K3Tie
open FlashVerify.Pilot.K3Log
open FlashVerify.Log (canonE cellsE cast_inj splitOf eOfExt)
open FlashVerify.Narrow (Word)
open FlashVerify.Draw (P P_eq)
open VerifiableInference.Desc.Part.MaskedSum (Var complete valueAt rowForm Heard)

/-- **The K3 part state at a cut inside the place.** -/
structure K3S where
  next : ℕ
  claim : E
  eps : E
  last : E
  rho : ByteArray
  r : ℕ
  fac : E
  ev : List Ev

/-- The core: everything but the log. -/
abbrev Core := ℕ × E × E × E × Array UInt8 × ℕ × E

def coreOf (s : K3S) : Core := (s.next, s.claim, s.eps, s.last, s.rho.data, s.r, s.fac)

def k3Stream (s : K3S) : List (F P) := (s.ev.flatMap Ser.enc).map fun n => (n : F P)

open Classical in
noncomputable def k3Compact (s : K3S) : Option Core :=
  if s.next < P ∧ s.r < P ∧ canonE s.claim ∧ canonE s.eps ∧ canonE s.last ∧ canonE s.fac ∧
      s.rho.size = 32 ∧ ∀ n ∈ s.ev.flatMap Ser.enc, n < P then some (coreOf s) else none

theorem rho_inj {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; simp only at h; rw [h]

theorem k3Compact_inj (s s' : K3S) (c : Core) (h : k3Compact s = some c)
    (h' : k3Compact s' = some c) (hs : k3Stream s = k3Stream s') : s = s' := by
  unfold k3Compact at h h'
  split_ifs at h h' with c1 c2
  have e := (Option.some.inj h).trans (Option.some.inj h').symm
  obtain ⟨n, cl, ep, la, rh, r, fa, ev⟩ := s
  obtain ⟨n', cl', ep', la', rh', r', fa', ev'⟩ := s'
  simp only [coreOf, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, e5, rfl, rfl⟩ := e
  rw [rho_inj e5, flat_inj ev ev' (map_cast_inj _ _ c1.2.2.2.2.2.2.2 c2.2.2.2.2.2.2.2 hs)]

/-- **The split**: the core, one log (the events). -/
noncomputable def k3Split : Contract.LogSplit K3S (Core ⊕ K3S) 1 := splitOf k3Compact k3Stream k3Compact_inj

/-- The cells a cut inside the place carries: the core (counter, claim, ε, last challenge, chain
value, chain counter, factor), then the log's digest, closed-block count, open tail and its length. -/
structure K3Cut (F : Type) where
  next : F
  claim : E3.Ext F
  eps : E3.Ext F
  last : E3.Ext F
  rho : Vector (Word F) 4
  r : F
  fac : E3.Ext F
  dig : Vector (Word F) 4
  cnt : F
  tail : Vector F 10
  tlen : F
deriving ProvableStruct

/-- **42 cells per cut inside the place.** -/
theorem k3Cut_size : ProvableType.size K3Cut = 42 := rfl

/-- **The K3 part's `LogStateFor`.** -/
noncomputable def k3LogState : Contract.Ledger.LogStateFor K3S (Core ⊕ K3S) 1 where
  Cells := K3Cut
  abs x := .inl (x.next.val, eOfExt x.claim, eOfExt x.eps, eOfExt x.last,
    (Transcript.Call.wordsBA (x.rho.toList.map Word.toU)).data, x.r.val, eOfExt x.fac)
  view x := ⟨fun _ => Transcript.Call.wordsBA (x.dig.toList.map Word.toU), fun _ => x.cnt.val,
    fun _ => x.tail.toList.take x.tlen.val⟩
  split := k3Split

/-! ## The tie's three rounds -/

/-- The round entries of the tie's sumcheck (`MaskedSum.entries (noVar 3 3)`). -/
def e0 : Fmt.Entry := VerifiableInference.Desc.Part.MaskedSum.entry "PSC epsilon" 1 1 0
def eY : Fmt.Entry := VerifiableInference.Desc.Part.MaskedSum.entry "PSC Y" 3 1 1
def eV : Fmt.Entry := VerifiableInference.Desc.Part.MaskedSum.entry "PSC values" 3 0 0

/-- A message's scalars: its words in threes. -/
def elems3 : List UInt64 → List E
  | a :: b :: c :: l => OnBytes.E.ofTriple (a, b, c) :: elems3 l
  | _ => []

/-- The tie's seven writes at counter `n`, end values `v`, challenge `β`. -/
def tieWs (n : ℕ) (v : List E) (β : E) : List W :=
  runW (n + 4) v β ++ runW n (List.replicate 4 zeroE) (subE zeroE oneE)

/-- The tie's record for its row (as `hear` makes it, `K3Tie.heardOf` at the tie). -/
def tieHeard (s : K3S) : Heard :=
  ⟨Aff.ofConst zeroE, zeroE, s.eps, s.claim, s.next, [.point zeroE 4], [s.last], s.next + 4⟩

/-- One step after the round's query: the sumcheck's arithmetic at position `k`. Fields:
next, claim, eps, last, rho, r, fac, ev. -/
def tieStep (k : ℕ) (s : K3S) (c : Fmt.Chain) (msg : List UInt64) (d : Fmt.Drawn) : Option K3S :=
  match k, d.elems with
  | 0, [x] =>
    if msg.length = 3 then
      some ⟨s.next, addE ((elems3 msg).getD 0 zeroE) (mulE (OnBytes.E.ofTriple x) zeroE),
        OnBytes.E.ofTriple x, s.last, c.rho, c.round, s.fac, s.ev ++ [.chal (OnBytes.E.ofTriple x)]⟩
    else none
  | 1, [x] =>
    if msg.length = 9 then
      some ⟨s.next, valueAt (complete (.point zeroE 4) (elems3 msg) s.claim) (OnBytes.E.ofTriple x),
        s.eps, OnBytes.E.ofTriple x, c.rho, c.round, s.fac, s.ev ++ [.chal (OnBytes.E.ofTriple x)]⟩
    else none
  | 2, [] =>
    if msg.length = 9 then
      some ⟨s.next + 7, s.claim, s.eps, s.last, c.rho, c.round, s.fac,
        s.ev ++ (tieWs s.next (elems3 msg) s.last).map evOfW ++
          [.row (rowForm (tieHeard s) (tieEnd s.fac [s.last] (elems3 msg)) {})]⟩
    else none
  | _, _ => none

/-- **The tie's three rounds as a sequence**: each step queries the chain (`Fmt.Chain.queryW` at
`formatHash`) with the round's message words and nonce, reads the draws (`Fmt.drawRound`), then
does the sumcheck's arithmetic. `kd`, `wk`, `Kb`: each position's kind, work bits and blocks. -/
def q3 (lab : ℕ) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ) : Contract.SeqSpec where
  σ := K3S
  ω := fun _ => List UInt64 × ℕ
  step := fun k s w =>
    match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.r⟩ (Transcript.Call.wordsBA w.1)
        (kd k) (wk k) w.2 (Kb k) with
    | none => none
    | some (c, blocks) =>
      tieStep k s c w.1 (Fmt.drawRound .two ([e0, eY, eV].getD k e0) (kd k) (Fmt.rowOf blocks))
  len := 3
  inh := fun _ => ⟨([], 0)⟩

/-- **The last step's writes and row are the tie's** (`K3Tie.tieW_eq`, `tie_row`'s form). -/
theorem tieWs_eq (F : Fork) (mu eps : E) (sent : List E) (β v0 v1 v2 : E) :
    tieWs F.next [v0, v1, v2] β = wholeW (VerifiableInference.Desc.K3.noVar 3 3) F (tieRead mu eps sent β v0 v1 v2) := by
  rw [tieW_eq]; rfl

end FlashVerify.Pilot.K3S
