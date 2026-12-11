import FlashVerify.Lane.Batch.K9Bounds
import FlashVerify.Lane.Batch.K9Sums
import FlashVerify.Lane.Batch.K9Batch

/-!
# Checked K9 addition guards

Each row checks the upstream Bool's scalar operands. `NextTie`, `EntryTie` and `RunTie` name
the deterministic reads from the full fork. These ties must be supplied by the enclosing core
layout / authenticated shape and mark reads; they are not consequences of these small rows.
Range restrictions are completeness restrictions, not assumptions of soundness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9GuardRows

open FlashVerify.Contract (P)
open K9Bounds (sub_val bump)
open VerifiableInference.Desc
open OnBytes.Model

structure NextCells (F : Type) where
  shut : F
  drawn : F
  number : F
  plan : F
  marks : F
  marked : F
deriving ProvableStruct

def NextSpec (x : NextCells (F P)) : Prop :=
  x.shut = 0 ∧ x.drawn = 1 ∧ K9Bounds.Spec true ⟨x.number, x.plan⟩ ∧
    x.marks = x.plan ∧ x.marked = 0

def nextMain (x : Var NextCells (F P)) : Circuit (F P) Unit := do
  x.shut === 0
  x.drawn === 1
  K9Bounds.circuit true ⟨x.number, x.plan⟩
  x.marks === x.plan
  x.marked === 0

instance nextElaborated : ElaboratedCircuit (F P) NextCells unit nextMain := by
  elaborate_circuit

theorem next_soundness : GeneralFormalCircuit.Soundness (Input := NextCells) (Output := unit)
    (F P) nextMain (fun _ _ => True) (fun x _ _ => NextSpec x) := by
  circuit_proof_start [nextMain, NextSpec, K9Bounds.circuit]
  exact h_holds

theorem next_completeness : GeneralFormalCircuit.Completeness (Input := NextCells) (Output := unit)
    (F P) nextMain (fun x _ _ => NextSpec x ∧ x.plan.val < 2 ^ 32)
    (fun x _ _ => NextSpec x) := by
  circuit_proof_start [nextMain, NextSpec, K9Bounds.circuit]
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩ := h_assumptions
  exact ⟨⟨h1, h2, ⟨h3, hb⟩, h4, h5⟩, h1, h2, h3, h4, h5⟩

def nextC : GeneralFormalCircuit (F P) NextCells unit where
  main := nextMain
  elaborated := nextElaborated
  Spec x _ _ := NextSpec x
  ProverAssumptions x _ _ := NextSpec x ∧ x.plan.val < 2 ^ 32
  ProverSpec x _ _ := NextSpec x
  soundness := next_soundness
  completeness := next_completeness

def NextTie (x : NextCells (F P)) (f : Fork) : Prop :=
  x.shut = K9Batch.bitOf f.doorShutF ∧ x.drawn = K9Batch.bitOf f.thetaDrawnF ∧
    x.number.val = f.nClaim ∧ x.plan.val = f.planClaimsF ∧ x.marks.val = f.kapMapF.size ∧
    x.marked = K9Batch.bitOf (f.kapMapF.getD f.nClaim true)

theorem next_of_spec {x : NextCells (F P)} {f : Fork} (ht : NextTie x f) (hs : NextSpec x) :
    K9Sums.NextOk f := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  refine ⟨(K9Batch.bit_zero_iff _).1 (t1.symm.trans s1),
    (K9Batch.bit_one_iff _).1 (t2.symm.trans s2), ?_, ?_,
    (K9Batch.bit_zero_iff _).1 (t6.symm.trans s5)⟩
  · have := s3.2
    simp only [bump, ↓reduceIte] at this
    omega
  · have := congrArg ZMod.val s4
    omega

/-- Exact agreement with the upstream guard on tied 32-bit counters. -/
theorem next_iff {x : NextCells (F P)} {f : Fork} (ht : NextTie x f)
    (hn : x.number.val < 2 ^ 32) : NextSpec x ↔ K9Sums.NextOk f := by
  refine ⟨next_of_spec ht, ?_⟩
  rintro ⟨hd, htheta, hnum, hsize, hmark⟩
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  refine ⟨by rw [t1, hd]; rfl, by rw [t2, htheta]; rfl,
    ⟨hn, by simp only [bump, ↓reduceIte]; omega⟩,
    ZMod.val_injective P (by omega), by rw [t6, hmark]; rfl⟩
structure EntryCells (F : Type) where
  present : F
  idx : F
  l0 : F
  width : F
deriving ProvableStruct

def EntrySpec (x : EntryCells (F P)) : Prop :=
  x.present = 1 ∧ K9Bounds.Spec false ⟨x.l0, x.idx⟩ ∧
    K9Bounds.Spec true ⟨x.idx - x.l0, x.width⟩

def entryMain (x : Var EntryCells (F P)) : Circuit (F P) Unit := do
  x.present === 1
  K9Bounds.circuit false ⟨x.l0, x.idx⟩
  K9Bounds.circuit true ⟨x.idx - x.l0, x.width⟩

instance entryElaborated : ElaboratedCircuit (F P) EntryCells unit entryMain := by
  elaborate_circuit

theorem entry_soundness : GeneralFormalCircuit.Soundness (Input := EntryCells) (Output := unit)
    (F P) entryMain (fun _ _ => True) (fun x _ _ => EntrySpec x) := by
  circuit_proof_start [entryMain, EntrySpec, K9Bounds.circuit]
  exact h_holds

theorem entry_completeness : GeneralFormalCircuit.Completeness (Input := EntryCells) (Output := unit)
    (F P) entryMain (fun x _ _ => EntrySpec x ∧ x.idx.val < 2 ^ 32 ∧ x.width.val < 2 ^ 32)
    (fun x _ _ => EntrySpec x) := by
  circuit_proof_start [entryMain, EntrySpec, K9Bounds.circuit]
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h_assumptions
  exact ⟨⟨h1, ⟨h2, h4⟩, ⟨h3, h5⟩⟩, h1, h2, h3⟩

def entryC : GeneralFormalCircuit (F P) EntryCells unit where
  main := entryMain
  elaborated := entryElaborated
  Spec x _ _ := EntrySpec x
  ProverAssumptions x _ _ := EntrySpec x ∧ x.idx.val < 2 ^ 32 ∧ x.width.val < 2 ^ 32
  ProverSpec x _ _ := EntrySpec x
  soundness := entry_soundness
  completeness := entry_completeness

/-- A missing tree or row is represented by presence 0, hence rejected by the row. -/
def EntryTie (x : EntryCells (F P)) (trees : Array HTree) (a : Ent) : Prop :=
  x.idx.val = a.idx ∧ match K9Sums.rowOf trees a.tree a.row with
    | none => x.present = 0
    | some r => x.present = 1 ∧ x.l0.val = r.L0 ∧ x.width.val = r.L.size

theorem entry_of_spec {x : EntryCells (F P)} {trees : Array HTree} {a : Ent}
    (ht : EntryTie x trees a) (hs : EntrySpec x) : K9.entryThere trees a = true := by
  obtain ⟨hi, hr⟩ := ht
  obtain ⟨hp, hle, hlt⟩ := hs
  have hle' : x.l0.val ≤ x.idx.val := by simpa [K9Bounds.Spec, bump] using hle.2
  have hlt' : x.idx.val - x.l0.val < x.width.val := by
    have h := hlt.2
    rw [sub_val hle'] at h
    simpa [bump] using h
  cases ht : trees[a.tree]? with
  | none =>
    simp only [K9Sums.rowOf, ht, Option.bind_none] at hr
    exact False.elim (zero_ne_one (hr.symm.trans hp))
  | some X =>
    cases hR : X.rows[a.row]? with
    | none =>
      simp only [K9Sums.rowOf, ht, Option.bind_some, hR] at hr
      exact False.elim (zero_ne_one (hr.symm.trans hp))
    | some R =>
      simp only [K9Sums.rowOf, ht, Option.bind_some, hR] at hr
      simp only [VerifiableInference.Desc.K9.entryThere, ht, hR, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨by omega, by omega⟩

theorem entry_iff {x : EntryCells (F P)} {trees : Array HTree} {a : Ent}
    (ht : EntryTie x trees a)
    (hb : x.l0.val < 2 ^ 32 ∧ (x.idx - x.l0).val < 2 ^ 32) :
    EntrySpec x ↔ K9.entryThere trees a = true := by
  refine ⟨entry_of_spec ht, ?_⟩
  intro he
  obtain ⟨hi, hr⟩ := ht
  cases ht : trees[a.tree]? with
  | none => simp [VerifiableInference.Desc.K9.entryThere, ht] at he
  | some X =>
    cases hR : X.rows[a.row]? with
    | none => simp [VerifiableInference.Desc.K9.entryThere, ht, hR] at he
    | some R =>
      simp only [VerifiableInference.Desc.K9.entryThere, ht, hR, Bool.and_eq_true,
        decide_eq_true_eq] at he
      simp only [K9Sums.rowOf, ht, Option.bind_some, hR] at hr
      have hle : x.l0.val ≤ x.idx.val := by omega
      refine ⟨hr.1, ⟨hb.1, by simpa [bump] using hle⟩, hb.2, ?_⟩
      rw [sub_val hle]
      simp only [bump, ↓reduceIte]
      omega

structure RunCells (F : Type) where
  present : F
  w0 : F
  wSize : F
  n : F
  first : F
  l0 : F
  width : F
deriving ProvableStruct

def RunSpec (x : RunCells (F P)) : Prop :=
  x.present = 1 ∧ K9Bounds.Spec false ⟨x.w0, x.wSize⟩ ∧
    K9Bounds.Spec false ⟨x.n, x.wSize - x.w0⟩ ∧
    K9Bounds.Spec false ⟨x.l0, x.first⟩ ∧
    K9Bounds.Spec false ⟨x.first - x.l0, x.width⟩ ∧
    K9Bounds.Spec false ⟨x.n, x.width - (x.first - x.l0)⟩

def runMain (x : Var RunCells (F P)) : Circuit (F P) Unit := do
  x.present === 1
  K9Bounds.circuit false ⟨x.w0, x.wSize⟩
  K9Bounds.circuit false ⟨x.n, x.wSize - x.w0⟩
  K9Bounds.circuit false ⟨x.l0, x.first⟩
  K9Bounds.circuit false ⟨x.first - x.l0, x.width⟩
  K9Bounds.circuit false ⟨x.n, x.width - (x.first - x.l0)⟩

instance runElaborated : ElaboratedCircuit (F P) RunCells unit runMain := by
  elaborate_circuit

theorem run_soundness : GeneralFormalCircuit.Soundness (Input := RunCells) (Output := unit)
    (F P) runMain (fun _ _ => True) (fun x _ _ => RunSpec x) := by
  circuit_proof_start [runMain, RunSpec, K9Bounds.circuit]
  exact h_holds

def RunSmall (x : RunCells (F P)) : Prop :=
  x.wSize.val < 2 ^ 32 ∧ (x.wSize - x.w0).val < 2 ^ 32 ∧ x.first.val < 2 ^ 32 ∧
    x.width.val < 2 ^ 32 ∧ (x.width - (x.first - x.l0)).val < 2 ^ 32

theorem run_completeness : GeneralFormalCircuit.Completeness (Input := RunCells) (Output := unit)
    (F P) runMain (fun x _ _ => RunSpec x ∧ RunSmall x) (fun x _ _ => RunSpec x) := by
  circuit_proof_start [runMain, RunSpec, RunSmall, K9Bounds.circuit]
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, s1, s2, s3, s4, s5⟩ := h_assumptions
  exact ⟨⟨h0, ⟨h1, s1⟩, ⟨h2, s2⟩, ⟨h3, s3⟩, ⟨h4, s4⟩, ⟨h5, s5⟩⟩,
    h0, h1, h2, h3, h4, h5⟩

def runC : GeneralFormalCircuit (F P) RunCells unit where
  main := runMain
  elaborated := runElaborated
  Spec x _ _ := RunSpec x
  ProverAssumptions x _ _ := RunSpec x ∧ RunSmall x
  ProverSpec x _ _ := RunSpec x
  soundness := run_soundness
  completeness := run_completeness

def RunTie (x : RunCells (F P)) (trees : Array HTree) (a : Run2) : Prop :=
  x.w0.val = a.w0 ∧ x.wSize.val = a.w.size ∧ x.n.val = a.n ∧ x.first.val = a.first ∧
    match K9Sums.rowOf trees a.tree a.row with
    | none => x.present = 0
    | some r => x.present = 1 ∧ x.l0.val = r.L0 ∧ x.width.val = r.L.size

theorem run_of_spec {x : RunCells (F P)} {trees : Array HTree} {a : Run2}
    (ht : RunTie x trees a) (hs : RunSpec x) : K9.runFitsRow trees a = true := by
  obtain ⟨hw0, hws, hn, hf, hr⟩ := ht
  obtain ⟨hp, s1, s2, s3, s4, s5⟩ := hs
  have c1 : x.w0.val ≤ x.wSize.val := by simpa [bump] using s1.2
  have c2 : x.n.val ≤ x.wSize.val - x.w0.val := by
    have := s2.2
    simpa [bump, sub_val c1] using this
  have c3 : x.l0.val ≤ x.first.val := by simpa [bump] using s3.2
  have c4 : x.first.val - x.l0.val ≤ x.width.val := by
    have := s4.2
    simpa [bump, sub_val c3] using this
  have c5 : x.n.val ≤ x.width.val - (x.first.val - x.l0.val) := by
    have := s5.2
    have c4' : (x.first - x.l0).val ≤ x.width.val := by simpa [sub_val c3] using c4
    simpa [bump, sub_val c4', sub_val c3] using this
  cases ht : trees[a.tree]? with
  | none =>
    simp only [K9Sums.rowOf, ht, Option.bind_none] at hr
    exact False.elim (zero_ne_one (hr.symm.trans hp))
  | some X =>
    cases hR : X.rows[a.row]? with
    | none =>
      simp only [K9Sums.rowOf, ht, Option.bind_some, hR] at hr
      exact False.elim (zero_ne_one (hr.symm.trans hp))
    | some R =>
      simp only [K9Sums.rowOf, ht, Option.bind_some, hR] at hr
      simp only [VerifiableInference.Desc.K9.runFitsRow, ht, hR, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩

theorem run_iff {x : RunCells (F P)} {trees : Array HTree} {a : Run2}
    (ht : RunTie x trees a)
    (hb : x.w0.val < 2 ^ 32 ∧ x.n.val < 2 ^ 32 ∧ x.l0.val < 2 ^ 32 ∧
      (x.first - x.l0).val < 2 ^ 32) :
    RunSpec x ↔ K9.runFitsRow trees a = true := by
  refine ⟨run_of_spec ht, ?_⟩
  intro he
  obtain ⟨hw0, hws, hn, hf, hr⟩ := ht
  cases ht : trees[a.tree]? with
  | none => simp [VerifiableInference.Desc.K9.runFitsRow, ht] at he
  | some X =>
    cases hR : X.rows[a.row]? with
    | none => simp [VerifiableInference.Desc.K9.runFitsRow, ht, hR] at he
    | some R =>
      simp only [VerifiableInference.Desc.K9.runFitsRow, ht, hR, Bool.and_eq_true,
        decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := he
      simp only [K9Sums.rowOf, ht, Option.bind_some, hR] at hr
      have e1 : x.w0.val ≤ x.wSize.val := by omega
      have e3 : x.l0.val ≤ x.first.val := by omega
      have e4 : (x.first - x.l0).val ≤ x.width.val := by rw [sub_val e3]; omega
      refine ⟨hr.1, ⟨hb.1, by simpa [bump] using e1⟩,
        ⟨hb.2.1, ?_⟩, ⟨hb.2.2.1, by simpa [bump] using e3⟩,
        ⟨hb.2.2.2, by simpa [bump] using e4⟩, hb.2.1, ?_⟩
      · simp only [bump, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, sub_val e1]
        omega
      · simp only [bump, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, sub_val e4, sub_val e3]
        omega

/-- The slot guard uses the same strict comparison, with no success bit. -/
theorem slot_of_spec {x : K9Bounds.Input (F P)} {slot ns : ℕ}
    (ht : x.a.val = slot ∧ x.b.val = ns) (hs : K9Bounds.Spec true x) :
    decide (slot < ns) = true := by
  have h := hs.2
  simp only [bump, ↓reduceIte] at h
  simp only [decide_eq_true_eq]
  omega

/-- Every guard in `ClaimFits` now follows from the small check rows. The inputs must be tied
to the exact claim, at the fork before addition; in particular row addresses and mark reads
cannot be supplied independently of the carried state. -/
theorem claimFits_of_rows {f : Fork} {cl : Claim} {nx : NextCells (F P)}
    (hn : NextTie nx f) (sn : NextSpec nx)
    (he : ∀ a ∈ cl.form.ents.toList, ∃ x : EntryCells (F P),
      EntryTie x f.trees a ∧ EntrySpec x)
    (hs : ∀ a ∈ cl.form.slots.toList, ∃ x : K9Bounds.Input (F P),
      (x.a.val = a.1 ∧ x.b.val = f.ns) ∧ K9Bounds.Spec true x)
    (hr : ∀ a ∈ cl.runs.toList, ∃ x : RunCells (F P), RunTie x f.trees a ∧ RunSpec x) :
    K9Sums.ClaimFits f cl := by
  refine ⟨next_of_spec hn sn, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, ht, hc⟩ := he a ha
    exact entry_of_spec ht hc
  · intro a ha
    obtain ⟨x, ht, hc⟩ := hs a ha
    exact of_decide_eq_true (slot_of_spec ht hc)
  · intro a ha
    obtain ⟨x, ht, hc⟩ := hr a ha
    exact run_of_spec ht hc

theorem next_length (x : Var NextCells (F P)) : nextC.localLength x = 65 := by
  simp [nextC, nextMain, K9Bounds.circuit, K9Bounds.main, circuit_norm,
    Gadgets.ToBits.rangeCheck, Gadgets.toBits]

theorem entry_length (x : Var EntryCells (F P)) : entryC.localLength x = 130 := by
  simp [entryC, entryMain, K9Bounds.circuit, K9Bounds.main, circuit_norm,
    Gadgets.ToBits.rangeCheck, Gadgets.toBits]

theorem run_length (x : Var RunCells (F P)) : runC.localLength x = 325 := by
  simp [runC, runMain, K9Bounds.circuit, K9Bounds.main, circuit_norm,
    Gadgets.ToBits.rangeCheck, Gadgets.toBits]

end FlashVerify.Lane.Batch.K9GuardRows
