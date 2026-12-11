import FlashVerify.Log.Absorb
import FlashVerify.Round.Psc
import FlashVerify.Compose.StateBytes
import FlashVerify.Contract.Ledger

/-!
# Step 4.3: compact carried state with a side log (docs/contract.md section 14.2)

The machinery a lane uses to turn an upstream state into `LogSplit` (core + logs, one to
one), so that `Compose.StateRelR.ofLogs` / `Ledger.LogStateFor` give the composition its relation:

* `chunks10`: a cell stream in closed blocks of 10 and an open tail (`chunks10_flatten`,
  `chunks10_len`, `chunks10_tail_lt`); `blockBytes` (a block's canonical bytes, Absorb's format);
  `streamOf_inj`: closed blocks and tail give the stream back.
* `cellsE`: an upstream element as three cells; `cellsE_flat_inj`: one to one on canonical
  elements (every word below `P`).
* **`splitOf`**: from a partial *compact core* (`compact : S → Option C`, defined on the states the
  layout cuts at) and a cell *stream* (the frozen data), a `LogSplit S (C ⊕ S) 1`. The core is the
  compact core where it exists and the whole state otherwise, so the split is one to one on **all**
  states; the cells can only ever stand for compact states (their `abs` is `inl`). This is how
  non-canonical words and states the layout never cuts at are handled without a subtype.
* **The round sequence with its challenges logged**: `pscSeqL` (claim and the challenges so far,
  appended), `pscSeqL_step_of_spec` (the round gadget's row premise), `roundSplit`, and
  `roundLogState : Ledger.LogStateFor`: a cut inside a sumcheck carries **23 cells**
  (`roundCut_size`: claim 3, digest 8, count 1, tail 10, tail length 1) instead of `3 + 3·len`.
* `logDigestC_eq`: Absorb's `logDigestC` is 4.1's `logDigest` of the blocks' bytes.
-/

namespace FlashVerify.Log

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open OnBytes (E)

/-! ## 1. Blocks of ten -/

/-- A list in closed blocks of ten and the open tail (fewer than ten). -/
def chunks10 {α : Type} (l : List α) : List (List α) × List α :=
  if 10 ≤ l.length then
    ((l.take 10) :: (chunks10 (l.drop 10)).1, (chunks10 (l.drop 10)).2)
  else ([], l)
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

theorem chunks10_spec {α : Type} : ∀ (n : ℕ) (l : List α), l.length ≤ n →
    (chunks10 l).1.flatten ++ (chunks10 l).2 = l ∧ (∀ b ∈ (chunks10 l).1, b.length = 10) ∧
      (chunks10 l).2.length < 10
  | 0, l, h => by
    rw [chunks10, if_neg (by omega)]
    simp only [List.flatten_nil, List.nil_append, List.not_mem_nil, false_imp_iff, implies_true,
      true_and]
    omega
  | n + 1, l, h => by
    rw [chunks10]
    split
    · rename_i h10
      obtain ⟨e, b, t⟩ := chunks10_spec n (l.drop 10) (by simp only [List.length_drop]; omega)
      refine ⟨?_, ?_, t⟩
      · simp only [List.flatten_cons, List.append_assoc, e, List.take_append_drop]
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp only [List.length_take]; omega
        · exact b x hx
    · simp only [List.flatten_nil, List.nil_append, List.not_mem_nil, false_imp_iff, implies_true,
        true_and]
      omega

theorem chunks10_flatten {α : Type} (l : List α) : (chunks10 l).1.flatten ++ (chunks10 l).2 = l :=
  (chunks10_spec l.length l le_rfl).1

theorem chunks10_len {α : Type} (l : List α) : ∀ b ∈ (chunks10 l).1, b.length = 10 :=
  (chunks10_spec l.length l le_rfl).2.1

theorem chunks10_tail_lt {α : Type} (l : List α) : (chunks10 l).2.length < 10 :=
  (chunks10_spec l.length l le_rfl).2.2

/-- A block's canonical bytes (the absorb gadget's input format). -/
def blockBytes (b : List (F P)) : ByteArray := cellBytes (b.map ZMod.val)

theorem cellBytes_eq (cs : List ℕ) : cellBytes cs = Fmt.cat (cs.map Fmt.u64n) := rfl

theorem blockBytes_inj {b b' : List (F P)} (hl : b.length = b'.length)
    (h : blockBytes b = blockBytes b') : b = b' := by
  unfold blockBytes at h
  rw [cellBytes_eq, cellBytes_eq] at h
  have hv := Compose.cat_u64n_inj _ _ (by simpa using hl)
    (fun v hv => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
      exact lt_trans (ZMod.val_lt c) Compose.P_lt)
    (fun v hv => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
      exact lt_trans (ZMod.val_lt c) Compose.P_lt) h
  exact List.map_injective_iff.2 (ZMod.val_injective P) hv

theorem map_blockBytes_inj : ∀ (l l' : List (List (F P))), (∀ b ∈ l, b.length = 10) →
    (∀ b ∈ l', b.length = 10) → l.map blockBytes = l'.map blockBytes → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b :: l, b' :: l', h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [blockBytes_inj ((h1 b (by simp)).trans (h2 b' (by simp)).symm) h.1,
      map_blockBytes_inj l l' (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h.2]

/-- **The stream from its closed blocks and its tail.** -/
theorem streamOf_inj {c c' : List (F P)}
    (hc : (chunks10 c).1.map blockBytes = (chunks10 c').1.map blockBytes)
    (ht : (chunks10 c).2 = (chunks10 c').2) : c = c' := by
  rw [← chunks10_flatten c, ← chunks10_flatten c', ht,
    map_blockBytes_inj _ _ (chunks10_len c) (chunks10_len c') hc]

/-! ## 2. Upstream elements as cells -/

/-- An element's words below `P`. -/
def canonE (e : E) : Prop := e.c0.toNat < P ∧ e.c1.toNat < P ∧ e.c2.toNat < P

instance (e : E) : Decidable (canonE e) := by unfold canonE; infer_instance

/-- An element as three cells. -/
def cellsE (e : E) : List (F P) := [(e.c0.toNat : F P), (e.c1.toNat : F P), (e.c2.toNat : F P)]

theorem cast_inj {a b : ℕ} (ha : a < P) (hb : b < P) (h : (a : F P) = (b : F P)) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem cellsE_inj {e e' : E} (he : canonE e) (he' : canonE e') (h : cellsE e = cellsE e') :
    e = e' := by
  simp only [cellsE, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2⟩ := h
  apply OnBytes.E.ext3
  · exact UInt64.toNat_inj.mp (cast_inj he.1 he'.1 h0)
  · exact UInt64.toNat_inj.mp (cast_inj he.2.1 he'.2.1 h1)
  · exact UInt64.toNat_inj.mp (cast_inj he.2.2 he'.2.2 h2)

/-- **Canonical elements, three cells each, one to one.** -/
theorem cellsE_flat_inj : ∀ (l l' : List E), (∀ e ∈ l, canonE e) → (∀ e ∈ l', canonE e) →
    l.flatMap cellsE = l'.flatMap cellsE → l = l'
  | [], [], _, _, _ => rfl
  | [], e :: _, _, _, h => by simp [cellsE] at h
  | e :: _, [], _, _, h => by simp [cellsE] at h
  | e :: l, e' :: l', h1, h2, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨ha, hb⟩ := List.append_inj h (by simp [cellsE])
    rw [cellsE_inj (h1 e (by simp)) (h2 e' (by simp)) ha,
      cellsE_flat_inj l l' (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) hb]

/-! ## 3. The split: compact core or the whole state -/

/-- **A one-to-one split from a compact core and a frozen stream.** `hinj`: two states with one
compact core and one stream are equal. -/
def splitOf {S C : Type} (compact : S → Option C) (stream : S → List (F P))
    (hinj : ∀ s s' c, compact s = some c → compact s' = some c → stream s = stream s' → s = s') :
    LogSplit S (C ⊕ S) 1 where
  core s := match compact s with
    | some c => .inl c
    | none => .inr s
  closed s _ := (chunks10 (stream s)).1.map blockBytes
  tail s _ := (chunks10 (stream s)).2
  inj s s' hc hcl ht := by
    have hs : stream s = stream s' :=
      streamOf_inj (congrFun hcl 0) (congrFun ht 0)
    revert hc
    cases h : compact s <;> cases h' : compact s' <;> intro hc
    · exact Sum.inr.inj hc
    · cases hc
    · cases hc
    · exact hinj s s' _ h (by rw [h', Sum.inl.inj hc]) hs

/-! ## 4. The round sequence with its challenges logged -/

/-- The rounds of one sumcheck, the challenges appended (upstream's `Psc.r` is pushed the same
way, `pscRound`). -/
def pscSeqL (wts : ℕ → OnBytes.Psc.Weight) (len : ℕ) : SeqSpec where
  σ := E × List E
  ω := fun _ => List E × E
  step := fun k x w =>
    if k < len ∧ w.1.length + 1 = (wts k).d then
      some (OnBytes.Psc.polyAt ((wts k).complete w.1 x.1) w.2, x.2 ++ [w.2])
    else none
  len := len
  inh := fun _ => ⟨([], OnBytes.zeroE)⟩

/-- **The round row's premise** (as `Round.pscSeq_step_of_spec`, with the challenge appended). -/
theorem pscSeqL_step_of_spec {n : ℕ} (wts : ℕ → OnBytes.Psc.Weight) (len k : ℕ) (hk : k < len)
    (hInv : (wts k).fixedInv = OnBytes.oneE) (hd : n + 1 = (wts k).d)
    (i : Round.RoundIn n (n + 1) (F P)) (o : E3.Ext (F P)) (x : E × List E) (sentW : List E)
    (rW : E) (hlen : sentW.length = n) (hspec : Round.roundSpec n (wts k).fixed i o)
    (hc : E3.toE i.claim = Round.tw x.1) (hr : E3.toE i.r = Round.tw rW)
    (hs : i.sent.toList.map E3.toE = sentW.map Round.tw)
    (hm : i.mom.toList.map E3.toE = (wts k).moment.map Round.tw) :
    ∃ y, (pscSeqL wts len).step k x (sentW, rW) = some y ∧ Round.tw y.1 = E3.toE o ∧
      y.2 = x.2 ++ [rW] := by
  refine ⟨(OnBytes.Psc.polyAt ((wts k).complete sentW x.1) rW, x.2 ++ [rW]), ?_, ?_, rfl⟩
  · show (if k < len ∧ sentW.length + 1 = (wts k).d then _ else none) = _
    rw [if_pos ⟨hk, by omega⟩]
    rfl
  · exact (Round.round_spec_tie (wts k) hInv i o sentW x.1 rW hspec hc hr hs hm).symm

/-- The round state's compact core: the claim, where claim and challenges are canonical. -/
def roundCompact (s : E × List E) : Option E :=
  if canonE s.1 ∧ ∀ e ∈ s.2, canonE e then some s.1 else none

/-- The frozen stream: the challenges, three cells each. -/
def roundStream (s : E × List E) : List (F P) := s.2.flatMap cellsE

theorem roundCompact_inj (s s' : E × List E) (c : E) (h : roundCompact s = some c)
    (h' : roundCompact s' = some c) (hs : roundStream s = roundStream s') : s = s' := by
  obtain ⟨c1, c2⟩ := s
  obtain ⟨c1', c2'⟩ := s'
  unfold roundCompact at h h'
  by_cases hc : canonE c1 ∧ ∀ e ∈ c2, canonE e
  · by_cases hc' : canonE c1' ∧ ∀ e ∈ c2', canonE e
    · rw [if_pos hc] at h
      rw [if_pos hc'] at h'
      have e1 : c1 = c1' := (Option.some.inj h).trans (Option.some.inj h').symm
      rw [e1, cellsE_flat_inj c2 c2' hc.2 hc'.2 hs]
    · rw [if_neg hc'] at h'; cases h'
  · rw [if_neg hc] at h; cases h

/-- **The round state's split**: core the claim, one log (the challenges). -/
def roundSplit : LogSplit (E × List E) (E ⊕ (E × List E)) 1 :=
  splitOf roundCompact roundStream roundCompact_inj

/-- The cells a cut inside a sumcheck carries: the claim, and the challenge log's digest (four
words), closed-block count, open tail and tail length. -/
structure RoundCut (F : Type) where
  claim : E3.Ext F
  dig : Vector (Word F) 4
  cnt : F
  tail : Vector F 10
  tlen : F
deriving ProvableStruct

/-- **23 cells per cut inside a sumcheck** (instead of `3 + 3·len`). -/
theorem roundCut_size : ProvableType.size RoundCut = 23 := rfl

/-- The claim cells as an upstream element (canonical words). -/
def eOfExt (x : E3.Ext (F P)) : E := OnBytes.E.ofTriple (OnBytes.Slice.ofE (E3.toE x))

/-- **The round state's `LogStateFor`**: `Compose.StateRelR.ofLogs` of it is the relation the
composition takes for a cut inside a sumcheck. -/
def roundLogState : Ledger.LogStateFor (E × List E) (E ⊕ (E × List E)) 1 where
  Cells := RoundCut
  abs x := .inl (eOfExt x.claim)
  view x := ⟨fun _ => Transcript.Call.wordsBA (x.dig.toList.map Word.toU), fun _ => x.cnt.val,
    fun _ => x.tail.toList.take x.tlen.val⟩
  split := roundSplit

/-! ## 5. The two log digests agree -/

/-- Absorb's `logDigestC` is 4.1's `logDigest` of the blocks' bytes. -/
theorem logDigestC_eq (bs : List (List ℕ)) : logDigestC bs = logDigest (bs.map cellBytes) := by
  unfold logDigestC logDigest
  rw [List.foldl_map]
  rfl

end FlashVerify.Log
