import FlashVerify.Lane.Batch.K10ChunkSound

/-!
# K10-C: the door order on chunk D's side (`DoorOrder`, `doorOrder_of_closeOrdB`)

Lead decision (step4-status, "K8 and the C/D cut"): `DoorExit.order` (Lookup `K8CutD`) is not a
chunk-C exit premise; chunk D checks `closeOrdB` and derives the order. This file holds the order
lemmas on Batch's side (so Lookup's `K8CutD` can import them instead of stating them):

* `DoorOrder s` (the run rows at the frame's group are in order, upstream `OrderRow`), word for word
  Lookup's definition, and **`doorOrder_of_closeOrdB`** (same statement as Lookup's).
* The handle algebra: `bitsS_true`, `bitsS_ones`, **`rowHandleV_const`** (order and gate give the
  reader's constant) and its converse **`order_of_const`** (the constant gives gate and order, or a
  collision, given `KOk K`); together **`const_iff`**.
* Chunk D derives the order at its entry from its own checks: **`closeOrd_at_entry`** (the item
  circuits, `K10Wire.ord_of_items`), **`doorOrder_at_entry`**, **`gate_at_entry`**.
* **`order_of_relRV`**: at phase 0, `K10RowVals.relRV` with the handle cells equal to `rowConst K`
  already *means* `Gate K s ∧ DoorOrder s` (no collision). So the entry relation's handle conjunct
  is where the order sits: a producer that writes the constant handle owes `Gate ∧ DoorOrder`
  (`const_iff`), whoever proves it.

**What this settles and what it does not.** `K10ChunkSound.soundnessD` has no order premise: D's
order (and `closeOrdB`) come from the handle tie in `relRV` plus `StepDuty.read`. But that tie is
the producer's (chunk C's) exit duty `absHandle hd = rowHandleV K s`, and for the constant handle it
is equivalent to `Gate K s ∧ DoorOrder s` (`const_iff`). Chunk D cannot check the order without that
tie: the run rows' pair bits reach D only through the handle. So `DoorExit.order` cannot be dropped
from C's constant route by moving lemmas alone. Sound ways to supply it (lead's call):
* (b) carry the order as an invariant in the chain's cut relations from the tensor makers that test
  it (upstream's makers check `InOrder` at creation; the retired `StoreOrder`-in-`Rel` design,
  Prox `K12ShapeStores.StoreOrder`, `storeOrder_runRows` gives `DoorOrder`), so `DoorExit.order`
  becomes an earlier chunk's guarantee;
* or C hashes the real pair bits (Lookup `handle_of_hash`), which needs C to read the run rows.
Upstream's `closeInOrdB_at_closing` lives under `P5J.AtMgA` and is banned as a discharge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10DoorOrder

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX)
open Air.Flat
open FlashVerify.Lane.Batch.K10RowCheck (itemsOf rowV tenV formItems)
open FlashVerify.Lane.Batch.K10RowVals (bitsI bitsS Gate KOk nb rowHandleV rowConst RowK)
open FlashVerify.Lane.Batch.K10RowRead (itemsS)

/-! ## 1. The order and the entry check -/

/-- **The run rows at the frame's group are in order** (upstream `OrderRow`). Same as Lookup's
`K8CutD.DoorOrder`. -/
def DoorOrder (s : S) : Prop :=
  ∀ G, s.st.groups[(K9.recOf s).frame.group]? = some G →
    ∀ row ∈ (OnBytes.Slice.runRows s.st G).toList, OnBytes.Slice.ProxRun.OrderRow row

/-- `DoorOrder` is the order part of chunk D's entry check `closeOrdB` (upstream `rowOrder_of`). -/
theorem doorOrder_of_closeOrdB {s : S} (h : ProofFile.Honest.K10.YesFree.closeOrdB s = true) :
    DoorOrder s := by
  intro G hG row hrow
  unfold ProofFile.Honest.K10.YesFree.closeOrdB at h
  simp only [hG] at h
  exact ProofFile.Honest.K10.YesFree.rowOrder_of (List.all_eq_true.1 h row hrow)

/-! ## 2. The handle: every pair bit is 1 at an in-order door -/

/-- A tensor in order has all its pair bits 1. -/
theorem bits_tenV {v : OnBytes.Tensor} (h : v.InOrder) : ∀ b ∈ bitsI (.ten (tenV v)), b = true := by
  intro b hb
  change b ∈ v.denseVars.map (fun d => v.pairs[d]? == some (OnBytes.oneE, OnBytes.oneE)) at hb
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
  rw [h.2 d hd]
  exact beq_self_eq_true _

theorem bits_place {o p : ℕ} {vars : Option ℕ} {i : ℕ} : bitsI (.place o p vars i) = [] := rfl

theorem bits_run {w : K10RowCheck.RunV} : bitsI (.run w) = [] := rfl

/-- **A row in order**: every bit of every item is 1. -/
theorem row_bits {row : OnBytes.Row} (h : OnBytes.Slice.ProxRun.OrderRow row) :
    ∀ it ∈ itemsOf (rowV row), ∀ b ∈ bitsI it, b = true := by
  intro it hit b hb
  unfold itemsOf at hit
  rcases List.mem_append.1 hit with h1 | h4
  · rcases List.mem_append.1 h1 with h2 | h3
    · rcases List.mem_append.1 h2 with h21 | h22
      · obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.1 h21
        have ht' : t ∈ row.terms.toList.map
            (fun t => (⟨t.oracle, K10RowIn.partN t.part, tenV t.v⟩ : K10RowCheck.TermV)) := ht
        obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht'
        rcases List.mem_cons.1 hit' with rfl | hit''
        · rw [bits_place] at hb
          exact absurd hb List.not_mem_nil
        · rw [List.mem_singleton.1 hit''] at hb
          exact bits_tenV (h.1 t0 ht0) b hb
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h22
        rw [bits_place] at hb
        exact absurd hb List.not_mem_nil
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 h3
      rw [bits_run] at hb
      exact absurd hb List.not_mem_nil
  · obtain ⟨f, hf, hit'⟩ := List.mem_flatMap.1 h4
    have hf' : f ∈ row.forms.toList.map
        (fun f => (⟨f.oracle, f.c.tensors.map tenV, f.c.entries.map (·.1)⟩ : K10RowCheck.FormV)) :=
      hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf'
    unfold formItems at hit'
    rcases List.mem_cons.1 hit' with rfl | hit''
    · rw [bits_place] at hb
      exact absurd hb List.not_mem_nil
    rcases List.mem_append.1 hit'' with h5 | h6
    · obtain ⟨t, ht, hit3⟩ := List.mem_flatMap.1 h5
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      rcases List.mem_cons.1 hit3 with rfl | hit4
      · rw [bits_place] at hb
        exact absurd hb List.not_mem_nil
      · rw [List.mem_singleton.1 hit4] at hb
        exact bits_tenV (h.2 f0 hf0 v hv) b hb
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h6
      rw [bits_place] at hb
      exact absurd hb List.not_mem_nil

/-- **At an in-order door every pair bit is 1.** -/
theorem bitsS_true {s : S} (ho : DoorOrder s) : ∀ b ∈ bitsS s, b = true := by
  intro b hb
  unfold bitsS itemsS at hb
  cases hG : s.st.groups[(K9.recOf s).frame.group]? with
  | none =>
    simp only [hG] at hb
    simp at hb
  | some G =>
    simp only [hG] at hb
    obtain ⟨it, hit, hbi⟩ := List.mem_flatMap.1 hb
    obtain ⟨row, hrow, hit'⟩ := List.mem_flatMap.1 hit
    exact row_bits (ho G hG row hrow) it hit' b hbi

/-- Under the gate, the bits are `nb K` ones. -/
theorem bitsS_ones {K : RowK} {s : S} (hg : Gate K s) (ho : DoorOrder s) :
    bitsS s = List.replicate (nb K) true :=
  List.eq_replicate_iff.2 ⟨(K10RowVals.nb_eq hg).symm, bitsS_true ho⟩

/-- **The handle is the reader's constant** at an in-order door whose skeleton is `K`. -/
theorem rowHandleV_const {K : RowK} {s : S} (hg : Gate K s) (ho : DoorOrder s) :
    rowHandleV K s = rowConst K := by
  unfold rowHandleV K10RowVals.rowBytesV rowConst
  rw [if_pos hg]
  unfold K10RowVals.valCells
  have h1 : ((K10RowRead.b2n true : ℕ) : F P) = 1 := by simp [K10RowRead.b2n]
  rw [bitsS_ones hg ho, List.map_replicate, h1]

/-- **The converse**: a handle equal to the reader's constant means the skeleton is `K` and the
door is in order (given the plan-decidable `KOk K`), or there is a collision. -/
theorem order_of_const {K : RowK} {s : S} (hK : KOk K) (h : rowConst K = rowHandleV K s) :
    (Gate K s ∧ DoorOrder s) ∨ HashCollision := by
  rcases K10RowVals.gate_of_const h with ⟨hg, hb⟩ | hc
  · exact Or.inl ⟨hg, fun G hG => K10RowVals.order_rows hK hg hb hG⟩
  · exact Or.inr hc

/-- **The constant handle is exactly gate plus order** (no collision, `KOk K`). -/
theorem const_iff {K : RowK} {s : S} (hK : KOk K) (hc : ¬ HashCollision) :
    rowHandleV K s = rowConst K ↔ Gate K s ∧ DoorOrder s :=
  ⟨fun h => (order_of_const hK h.symm).resolve_right hc, fun h => rowHandleV_const h.1 h.2⟩

/-! ## 3. At chunk D's entry relation -/

section Rel
variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → Serial.FirstCore) (n : ℕ)
  (Q : First.Close.Par) (ft : ℕ) (K : RowK)

/-- **The entry relation with the constant handle means gate plus order**: at phase 0, `relRV`'s
tie and handle cells equal to `rowConst K` give `Gate K s ∧ DoorOrder s` (no collision). -/
theorem order_of_relRV {x : (K10RowVals.relRV CC absCore n Q ft K).Cells (F P)} {s : S}
    (hr : (K10RowVals.relRV CC absCore n Q ft K).Rel x s) (h0 : x.2 = 0) (hK : KOk K)
    (hc : ¬ HashCollision)
    (hh : K10RowCut.absHandle (K10RowCut.handleCells CC n x) = rowConst K) :
    Gate K s ∧ DoorOrder s :=
  (order_of_const hK (hh.symm.trans (K10RowVals.handle_tieV CC absCore n Q ft K hr h0))).resolve_right hc

end Rel

/-! ## 4. Chunk D derives the order from its own checks -/

section D
variable (Q : First.Close.Par) (ft : ℕ) (CC : TypeMap) [ProvableType CC] (VC : TypeMap)
  [ProvableType VC] (absCore : CC (F P) → Serial.FirstCore)
  (rv : VC (F P) → List Fmt.RoundView × List OpenedColumn) (m : ℕ) (K : RowK)
  {HS : TypeMap} [ProvableType HS] {e l n : ℕ}

open K10ChunkSound (relE StepDuty Layout CH aH CO aO)

/-- **Chunk D checks `closeOrdB` in its circuit**: at a step row meeting `StepDuty`, every state
the entry cells represent passes `closeOrdB` (the item circuits over the read run rows,
`K10Wire.ord_of_items`), given `KOk K` and no collision. -/
theorem closeOrd_at_entry (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (hD : StepDuty Q ft CC VC absCore rv m K L step) (hK : KOk K) (hc : ¬ HashCollision)
    {a : KX (relE Q ft CC VC absCore rv m K).Cells HS (F P)}
    {o : (relE Q ft CC VC absCore rv m K).Cells (F P)} {d : ProverData (F P)}
    (hs : step.Spec a o d) {s : S} (hr : (relE Q ft CC VC absCore rv m K).Rel a.x s) :
    ProofFile.Honest.K10.YesFree.closeOrdB s = true := by
  have h0 := (hD.phase a o d hs).1
  have hin := K10OutCut.toIn CC VC absCore rv (m + 1) Q ft K hr h0
  have ht := K10CoreView.shape_tie (CH CC VC) (aH CC VC absCore) (m + 1) Q ft hin.1 h0
  exact K10Wire.ord_of_items ht (hD.items a o d hs)
    (K10ChunkSound.runRowsRead Q ft CC VC absCore rv m K L step hD hK hc a o d hs s hr)

/-- **Chunk D derives the door order** (`doorOrder_of_closeOrdB` of its own check). -/
theorem doorOrder_at_entry (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (hD : StepDuty Q ft CC VC absCore rv m K L step) (hK : KOk K) (hc : ¬ HashCollision)
    {a : KX (relE Q ft CC VC absCore rv m K).Cells HS (F P)}
    {o : (relE Q ft CC VC absCore rv m K).Cells (F P)} {d : ProverData (F P)}
    (hs : step.Spec a o d) {s : S} (hr : (relE Q ft CC VC absCore rv m K).Rel a.x s) :
    DoorOrder s :=
  doorOrder_of_closeOrdB (closeOrd_at_entry Q ft CC VC absCore rv m K L step hD hK hc hs hr)

/-- **Chunk D derives the gate** `Gate K s` from the same read (`StepDuty.read`'s constant
comparison and the entry tie). -/
theorem gate_at_entry (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (hD : StepDuty Q ft CC VC absCore rv m K L step) (hK : KOk K) (hc : ¬ HashCollision)
    {a : KX (relE Q ft CC VC absCore rv m K).Cells HS (F P)}
    {o : (relE Q ft CC VC absCore rv m K).Cells (F P)} {d : ProverData (F P)}
    (hs : step.Spec a o d) {s : S} (hr : (relE Q ft CC VC absCore rv m K).Rel a.x s) :
    Gate K s := by
  have h0 := (hD.phase a o d hs).1
  have hin := K10OutCut.toIn CC VC absCore rv (m + 1) Q ft K hr h0
  exact (order_of_relRV (CO CC VC) (aO CC VC absCore) (m + 1) Q ft K hin h0 hK hc
    (hD.read a o d hs).1).1

end D

end FlashVerify.Lane.Batch.K10DoorOrder
