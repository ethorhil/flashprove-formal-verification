import FlashVerify.Lane.Batch.K13Effects
import FlashVerify.Lane.Batch.K13Seq
import FlashVerify.Lane.Batch.K10ShapeRow

/-!
# Scalar statement readers for K13

The cells below contain code lengths and ledger fields, not the result of a
Ground test. The circuits check those fields and derive the per-clause
`TestsRep`. `readerState` authenticates a projection against a whole-state log;
it is a reader relation, not the final compact K13 cut. In particular, its
whole-state log must not be copied across a statement update.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Statement

open FlashVerify.Contract FlashVerify.Serial FlashVerify.Pilot
open FlashVerify.Lane.Batch.K13Effects
open FlashVerify.Lane.Batch.K13Front (flag flag_one)
open FlashVerify.Lane.Batch.K10ShapeRow (Le LeSpec)
open VerifiableInference.Desc

/-- A scalar view is authenticated alongside the complete source state.
The rest is deliberately `id`, so uniqueness does not assume the projection
determines the statement. -/
def readerParting {S V : Type} (view : S → V) : Parting S V S where
  get := view
  other := id
  inj _ _ _ h := h

def readerState {S V : Type} [Ser S] (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → V) (view : S → V) :=
  wholeLogState Core absCore (readerParting view)

theorem reader_binding {S V : Type} [Ser S] (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → V) (view : S → V)
    {x : (readerState Core absCore view).Cells (F P)} {s : S}
    (h : (readerState Core absCore view).rel.Rel x s) : absCore x.1 = view s :=
  wholeRel_core Core absCore (readerParting view) h

/-! ## Code reader: every clause of `newGroupL` -/

structure Core (F : Type) where
  mainThere : F
  maskThere : F
  mainLog : F
  maskLog : F
deriving ProvableStruct

abbrev CodeView := Option Nat × Option Nat

def absCore (x : Core (F P)) : CodeView :=
  (if x.mainThere = 1 then some x.mainLog.val else none,
   if x.maskThere = 1 then some x.maskLog.val else none)

def codeView (st : OnBytes.Statement) (code maskCode : Nat) : CodeView :=
  ((st.codes.base[code]?).map (·.logN), (st.codes.mask[maskCode]?).map (·.logN))

def codeCells (v : CodeView) : Core (F P) :=
  ⟨flag v.1.isSome, flag v.2.isSome, v.1.getD 0, v.2.getD 0⟩

def CodeSpec (x : Core (F P)) : Prop :=
  x.mainThere = 1 ∧ x.maskThere = 1 ∧ x.maskLog.val ≤ x.mainLog.val

def codeMain (x : Var Core (F P)) : Circuit (F P) Unit := do
  assertZero (x.mainThere - 1)
  assertZero (x.maskThere - 1)
  Le ⟨x.maskLog, x.mainLog⟩

instance codeElaborated : ElaboratedCircuit (F P) Core unit codeMain := by
  elaborate_circuit

theorem code_soundness : GeneralFormalCircuit.Soundness (Input := Core) (Output := unit) (F P) codeMain
    (fun _ _ => True) (fun x _ _ => CodeSpec x) := by
  circuit_proof_start [codeMain, Le]
  exact ⟨sub_eq_zero.mp h_holds.1, sub_eq_zero.mp h_holds.2.1, h_holds.2.2.2⟩

theorem code_completeness : GeneralFormalCircuit.Completeness (Input := Core) (Output := unit) (F P) codeMain
    (fun x _ _ => CodeSpec x ∧ x.mainLog.val < 2 ^ 32)
    (fun x _ _ => CodeSpec x) := by
  circuit_proof_start [codeMain, Le]
  obtain ⟨⟨hm, hz, hle⟩, hb⟩ := h_assumptions
  change input_maskLog.val ≤ input_mainLog.val at hle
  exact ⟨⟨sub_eq_zero.mpr hm, sub_eq_zero.mpr hz,
    ⟨by change input_maskLog.val < 2 ^ 32; omega, hle⟩, hb⟩,
    hm, hz, hle⟩

def codeCircuit : GeneralFormalCircuit (F P) Core unit where
  main := codeMain
  elaborated := codeElaborated
  Spec x _ _ := CodeSpec x
  ProverAssumptions x _ _ := CodeSpec x ∧ x.mainLog.val < 2 ^ 32
  ProverSpec x _ _ := CodeSpec x
  soundness := code_soundness
  completeness := code_completeness

theorem core_size : ProvableType.size Core = 4 := rfl

theorem code_length (x : Var Core (F P)) (i : Nat) : (codeMain x).localLength i = 65 := by
  simp [codeMain, circuit_norm, Le]

theorem code_tests {x : Core (F P)} {st : OnBytes.Statement} {code maskCode : Nat}
    (hb : absCore x = codeView st code maskCode) (hc : CodeSpec x) :
    TestsRep (Vector.replicate 3 (1 : F P)) (Ground.newGroupL st code maskCode) := by
  obtain ⟨hm, hz, hle⟩ := hc
  have hb' : (some x.mainLog.val, some x.maskLog.val) = codeView st code maskCode := by
    simpa only [absCore, hm, hz, ↓reduceIte] using hb
  cases hmain : st.codes.base[code]? with
  | none => simp [codeView, hmain] at hb'
  | some c =>
    cases hmask : st.codes.mask[maskCode]? with
    | none => simp [codeView, hmain, hmask] at hb'
    | some z =>
      have he : x.mainLog.val = c.logN ∧ x.maskLog.val = z.logN := by
        simpa only [codeView, hmain, hmask, Option.map_some, Prod.mk.injEq,
          Option.some.injEq] using hb'
      have hle' : z.logN ≤ c.logN := by omega
      simp [TestsRep, Ground.newGroupL, Ground.groupL, Ground.has, hmain, hmask, hle', flag]

theorem newGroup_read {S : Type} [Ser S] (st : S → OnBytes.Statement)
    (code maskCode : Nat) {x : (readerState Core absCore
      (fun s => codeView (st s) code maskCode)).Cells (F P)} {s : S}
    (hr : (readerState Core absCore (fun s => codeView (st s) code maskCode)).rel.Rel x s)
    (hc : CodeSpec x.1) : Ground.ok (Ground.newGroupL (st s) code maskCode) = true :=
  tests_ok (fun _ => by simp) (code_tests
    (reader_binding Core absCore (fun s => codeView (st s) code maskCode) hr) hc)

theorem newGroup_step {L : Type} {x : Core (F P)} {d : Desc.Plain.DState L}
    {code maskCode : Nat} (hb : absCore x = codeView d.st code maskCode) (hc : CodeSpec x) :
    Ground.newGroupP d code maskCode = some
      (d.st.groups.size, { d with st := Ground.withGroup d.st code maskCode }) :=
  newGroup_of_tests d code maskCode (Vector.replicate 3 1) (fun _ => by simp)
    (code_tests hb hc)

/-! ## Ledger reader: every clause of `takeMaskL` -/

structure MaskCore (F : Type) where
  oracleThere : F
  ledgerThere : F
  closed : F
  left : F
  next : F
  rows : F
  logRows : F
deriving ProvableStruct

abbrev MaskView := Option (Option (Bool × Nat × Nat × Nat × Nat))

def absMask (x : MaskCore (F P)) : MaskView :=
  if x.oracleThere = 1 then some
    (if x.ledgerThere = 1 then some
      (decide (x.closed = 1), x.left.val, x.next.val, x.rows.val, x.logRows.val) else none)
  else none

def maskView (st : OnBytes.Statement) (o : Nat) : MaskView :=
  (st.oracles[o]?).map fun q => q.ledger.map fun l =>
    (l.closed, l.left, l.next, l.rows, l.logRows)

def MaskSpec (x : MaskCore (F P)) : Prop :=
  x.oracleThere = 1 ∧ x.ledgerThere = 1 ∧ x.closed = 0 ∧ 0 < x.left.val

def maskMain (x : Var MaskCore (F P)) : Circuit (F P) Unit := do
  assertZero (x.oracleThere - 1)
  assertZero (x.ledgerThere - 1)
  assertZero x.closed
  FlashVerify.Lane.Enc.Rows.Lt ⟨0, x.left⟩

instance maskElaborated : ElaboratedCircuit (F P) MaskCore unit maskMain := by
  elaborate_circuit

theorem mask_soundness : GeneralFormalCircuit.Soundness (Input := MaskCore) (Output := unit) (F P) maskMain
    (fun _ _ => True) (fun x _ _ => MaskSpec x) := by
  circuit_proof_start [maskMain, FlashVerify.Lane.Enc.Rows.Lt]
  exact ⟨sub_eq_zero.mp h_holds.1, sub_eq_zero.mp h_holds.2.1,
    h_holds.2.2.1, by simpa using h_holds.2.2.2.2⟩

theorem mask_completeness : GeneralFormalCircuit.Completeness (Input := MaskCore) (Output := unit) (F P) maskMain
    (fun x _ _ => MaskSpec x ∧ x.left.val ≤ 2 ^ 32)
    (fun x _ _ => MaskSpec x) := by
  circuit_proof_start [maskMain, FlashVerify.Lane.Enc.Rows.Lt]
  obtain ⟨⟨ho, hl, hc, hp⟩, hb⟩ := h_assumptions
  refine ⟨⟨sub_eq_zero.mpr ho, sub_eq_zero.mpr hl, hc, ?_, hb⟩, ho, hl, hc, hp⟩
  exact ⟨by norm_num, by simpa using hp⟩

def maskCircuit : GeneralFormalCircuit (F P) MaskCore unit where
  main := maskMain
  elaborated := maskElaborated
  Spec x _ _ := MaskSpec x
  ProverAssumptions x _ _ := MaskSpec x ∧ x.left.val ≤ 2 ^ 32
  ProverSpec x _ _ := MaskSpec x
  soundness := mask_soundness
  completeness := mask_completeness

theorem maskCore_size : ProvableType.size MaskCore = 7 := rfl

theorem mask_tests {x : MaskCore (F P)} {st : OnBytes.Statement} {o : Nat}
    (hb : absMask x = maskView st o) (hc : MaskSpec x) :
    TestsRep (Vector.replicate 4 (1 : F P)) (Ground.takeMaskL st o) := by
  obtain ⟨ho, hl, hclosed, hleft⟩ := hc
  have hb' : some (some (false, x.left.val, x.next.val, x.rows.val, x.logRows.val)) =
      maskView st o := by
    simpa [absMask, ho, hl, hclosed] using hb
  cases hq : st.oracles[o]? with
  | none => simp [maskView, hq] at hb'
  | some q =>
    cases hh : q.ledger with
    | none => simp [maskView, hq, hh] at hb'
    | some l =>
      have he : false = l.closed ∧ x.left.val = l.left ∧ x.next.val = l.next ∧
          x.rows.val = l.rows ∧ x.logRows.val = l.logRows := by
        simpa [maskView, hq, hh] using hb'
      have hp : 0 < l.left := by omega
      simp [TestsRep, Ground.takeMaskL, Ground.has, hq, hh, ← he.1, hp, flag]

theorem takeMask_read {S : Type} [Ser S] (st : S → OnBytes.Statement) (o : Nat)
    {x : (readerState MaskCore absMask (fun s => maskView (st s) o)).Cells (F P)} {s : S}
    (hr : (readerState MaskCore absMask (fun s => maskView (st s) o)).rel.Rel x s)
    (hc : MaskSpec x.1) : Ground.ok (Ground.takeMaskL (st s) o) = true :=
  tests_ok (fun _ => by simp) (mask_tests
    (reader_binding MaskCore absMask (fun s => maskView (st s) o) hr) hc)

def ledgerOf (x : MaskCore (F P)) : OnBytes.Ledger :=
  ⟨x.next.val, x.left.val, x.rows.val, x.logRows.val, decide (x.closed = 1)⟩

/-- All numerical ledger fields come from the same authenticated oracle. -/
theorem mask_ledger {x : MaskCore (F P)} {st : OnBytes.Statement} {o : Nat}
    (hb : absMask x = maskView st o) (hc : MaskSpec x) :
    ∃ q, st.oracles[o]? = some q ∧ q.ledger = some (ledgerOf x) := by
  obtain ⟨ho, hl, hclosed, hleft⟩ := hc
  have hb' : some (some (false, x.left.val, x.next.val, x.rows.val, x.logRows.val)) =
      maskView st o := by
    simpa [absMask, ho, hl, hclosed] using hb
  cases hq : st.oracles[o]? with
  | none => simp [maskView, hq] at hb'
  | some q =>
    cases hh : q.ledger with
    | none => simp [maskView, hq, hh] at hb'
    | some l =>
      have he : false = l.closed ∧ x.left.val = l.left ∧ x.next.val = l.next ∧
          x.rows.val = l.rows ∧ x.logRows.val = l.logRows := by
        simpa [maskView, hq, hh] using hb'
      refine ⟨q, rfl, ?_⟩
      rw [hh]
      congr 1
      cases l
      simp_all [ledgerOf]

theorem takeMask_step {L : Type} {x : MaskCore (F P)} {d : Desc.Plain.DState L} {o : Nat}
    (hb : absMask x = maskView d.st o) (hc : MaskSpec x) :
    Ground.takeMaskP d o = some (maskIndex (ledgerOf x), maskAfter d o (ledgerOf x)) := by
  obtain ⟨q, hq, hl⟩ := mask_ledger hb hc
  exact takeMask_of_tests d o q (ledgerOf x) hq hl (Vector.replicate 4 1)
    (fun _ => by simp) (mask_tests hb hc)

/-! ## Outer `addRowsP` clauses -/

structure RowsCore (F : Type) where
  groupThere : F
  inRun : F
deriving ProvableStruct

def absRows (x : RowsCore (F P)) : Option Bool :=
  if x.groupThere = 1 then some (decide (x.inRun = 1)) else none

def rowsView (st : OnBytes.Statement) (g : Nat) : Option Bool :=
  (st.groups[g]?).map (·.inRun)

def RowsSpec (x : RowsCore (F P)) : Prop := x.groupThere = 1 ∧ x.inRun = 0

def rowsMain (x : Var RowsCore (F P)) : Circuit (F P) Unit := do
  assertZero (x.groupThere - 1)
  assertZero x.inRun

instance rowsElaborated : ElaboratedCircuit (F P) RowsCore unit rowsMain := by
  elaborate_circuit

theorem rows_soundness : GeneralFormalCircuit.Soundness (Input := RowsCore) (Output := unit) (F P) rowsMain
    (fun _ _ => True) (fun x _ _ => RowsSpec x) := by
  circuit_proof_start [rowsMain]
  exact ⟨sub_eq_zero.mp h_holds.1, h_holds.2⟩

theorem rows_completeness : GeneralFormalCircuit.Completeness (Input := RowsCore) (Output := unit) (F P) rowsMain
    (fun x _ _ => RowsSpec x) (fun x _ _ => RowsSpec x) := by
  circuit_proof_start [rowsMain]
  exact ⟨⟨sub_eq_zero.mpr h_assumptions.1, h_assumptions.2⟩, h_assumptions⟩

def rowsCircuit : GeneralFormalCircuit (F P) RowsCore unit where
  main := rowsMain
  elaborated := rowsElaborated
  Spec x _ _ := RowsSpec x
  ProverAssumptions x _ _ := RowsSpec x
  ProverSpec x _ _ := RowsSpec x
  soundness := rows_soundness
  completeness := rows_completeness

theorem rowsCore_size : ProvableType.size RowsCore = 2 := rfl

theorem rows_length (x : Var RowsCore (F P)) (i : Nat) : (rowsMain x).localLength i = 0 := by
  simp [rowsMain, circuit_norm]

theorem rows_tests {x : RowsCore (F P)} {st : OnBytes.Statement} {g : Nat}
    (hb : absRows x = rowsView st g) (hc : RowsSpec x) :
    TestsRep (Vector.replicate 2 (1 : F P)) (Ground.rowsL st g) := by
  have hb' : some false = rowsView st g := by simpa [absRows, hc.1, hc.2] using hb
  cases hG : st.groups[g]? with
  | none => simp [rowsView, hG] at hb'
  | some G =>
    have he : G.inRun = false := by simpa [rowsView, hG] using hb'.symm
    simp [TestsRep, Ground.rowsL, Ground.has, hG, he, flag]

theorem rows_read {S : Type} [Ser S] (st : S → OnBytes.Statement) (g : Nat)
    {x : (readerState RowsCore absRows (fun s => rowsView (st s) g)).Cells (F P)} {s : S}
    (hr : (readerState RowsCore absRows (fun s => rowsView (st s) g)).rel.Rel x s)
    (hc : RowsSpec x.1) : Ground.ok (Ground.rowsL (st s) g) = true :=
  tests_ok (fun _ => by simp) (rows_tests
    (reader_binding RowsCore absRows (fun s => rowsView (st s) g) hr) hc)

/-! ## Join reader, for K13's unkept joins -/

structure JoinCore (n : Nat) (F : Type) where
  groupThere : F
  oracleThere : F
  sampled : F
  inRun : F
  groupCode : F
  groupMaskCode : F
  mainRows : F
  maskRows : F
  oracleCode : F
  oracleMaskCode : F
  oracleId : F
  members : Vector F n
deriving ProvableStruct

abbrev JoinView := (Option (Bool × Nat × Nat × List Nat)) ×
  (Option (Bool × Nat × Nat × Nat × Nat)) × Nat

def absJoin {n : Nat} (x : JoinCore n (F P)) : JoinView :=
  (if x.groupThere = 1 then some (decide (x.inRun = 1), x.groupCode.val, x.groupMaskCode.val,
      x.members.toList.map ZMod.val) else none,
   if x.oracleThere = 1 then some (decide (x.sampled = 1), x.mainRows.val, x.maskRows.val,
      x.oracleCode.val, x.oracleMaskCode.val) else none,
   x.oracleId.val)

def joinView (st : OnBytes.Statement) (g o : Nat) : JoinView :=
  ((st.groups[g]?).map fun G => (G.inRun, G.code, G.maskCode, G.members.toList),
   (st.oracles[o]?).map fun q =>
     (q.sampled, q.shape.mainRows, q.shape.maskRows, q.shape.code, q.shape.maskCode), o)

def JoinSpec {n : Nat} (x : JoinCore n (F P)) : Prop :=
  x.groupThere = 1 ∧ x.oracleThere = 1 ∧ x.sampled = 1 ∧ x.inRun = 0 ∧
  (x.mainRows = 0 ∨ x.oracleCode = x.groupCode) ∧
  (x.maskRows = 0 ∨ x.oracleMaskCode = x.groupMaskCode) ∧
  ∀ j : Fin n, x.members[j] ≠ x.oracleId

def avoid (a b : Expression (F P)) : Circuit (F P) Unit := do
  let inv : Expression (F P) ← witness
    (Witgen.FExpr.inv (Witgen.FExpr.expr (a - b)) : field (Witgen.FExpr (F P)))
  assertZero ((a - b) * inv - 1)

def joinMain (n : Nat) (x : Var (JoinCore n) (F P)) : Circuit (F P) Unit := do
  assertZero (x.groupThere - 1)
  assertZero (x.oracleThere - 1)
  assertZero (x.sampled - 1)
  assertZero x.inRun
  assertZero (x.mainRows * (x.oracleCode - x.groupCode))
  assertZero (x.maskRows * (x.oracleMaskCode - x.groupMaskCode))
  Circuit.forEach x.members fun m => avoid m x.oracleId

instance joinElaborated (n : Nat) :
    ElaboratedCircuit (F P) (JoinCore n) unit (joinMain n) := by
  elaborate_circuit

theorem avoid_ne {a b inv : F P} (h : (a - b) * inv - 1 = 0) : a ≠ b := by
  intro e
  simp [e] at h

theorem join_soundness (n : Nat) : GeneralFormalCircuit.Soundness (Input := JoinCore n) (Output := unit) (F P) (joinMain n)
    (fun _ _ => True) (fun x _ _ => JoinSpec x) := by
  circuit_proof_start [joinMain, avoid]
  obtain ⟨hg, ho, hs, hr, hm, hz, hmem⟩ := h_holds
  refine ⟨sub_eq_zero.mp hg, sub_eq_zero.mp ho, sub_eq_zero.mp hs, hr,
    (mul_eq_zero.1 hm).imp id sub_eq_zero.mp,
    (mul_eq_zero.1 hz).imp id sub_eq_zero.mp, ?_⟩
  intro j
  have h := avoid_ne (hmem j)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, eid, emem⟩ := h_input
  simpa only [← emem, Vector.getElem_map, Fin.getElem_fin] using h

theorem join_completeness (n : Nat) : GeneralFormalCircuit.Completeness (Input := JoinCore n) (Output := unit) (F P) (joinMain n)
    (fun x _ _ => JoinSpec x) (fun x _ _ => JoinSpec x) := by
  circuit_proof_start [joinMain, avoid]
  obtain ⟨hg, ho, hs, hr, hm, hz, hmem⟩ := h_assumptions
  refine ⟨⟨sub_eq_zero.mpr hg, sub_eq_zero.mpr ho, sub_eq_zero.mpr hs, hr,
    mul_eq_zero.mpr (hm.imp id sub_eq_zero.mpr),
    mul_eq_zero.mpr (hz.imp id sub_eq_zero.mpr), ?_⟩, hg, ho, hs, hr, hm, hz, hmem⟩
  intro j
  rw [h_env j]
  have h := hmem j
  obtain ⟨_, _, _, _, _, _, _, _, _, _, eid, emem⟩ := h_input
  rw [← emem] at h
  simp only [Vector.getElem_map, Fin.getElem_fin] at h
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr h), sub_self]

def joinCircuit (n : Nat) : GeneralFormalCircuit (F P) (JoinCore n) unit where
  main := joinMain n
  elaborated := joinElaborated n
  Spec x _ _ := JoinSpec x
  ProverAssumptions x _ _ := JoinSpec x
  ProverSpec x _ _ := JoinSpec x
  soundness := join_soundness n
  completeness := join_completeness n

theorem joinCore_size (n : Nat) : ProvableType.size (JoinCore n) = 11 + n := by
  simp only [size, ProvableStruct.combinedSize, ProvableStruct.combinedSize']
  omega

theorem join_length (n : Nat) (x : Var (JoinCore n) (F P)) (i : Nat) :
    (joinMain n x).localLength i = n := by
  simp [joinMain, avoid, circuit_norm]

theorem join_tests {n : Nat} {x : JoinCore n (F P)} {st : OnBytes.Statement} {g o : Nat}
    (hb : absJoin x = joinView st g o) (hc : JoinSpec x) :
    TestsRep (Vector.replicate 8 (1 : F P)) (Ground.joinL st g o false) := by
  obtain ⟨hg, ho, hs, hr, hm, hz, hmem⟩ := hc
  have hb' : (some (false, x.groupCode.val, x.groupMaskCode.val, x.members.toList.map ZMod.val),
      some (true, x.mainRows.val, x.maskRows.val, x.oracleCode.val, x.oracleMaskCode.val),
      x.oracleId.val) = joinView st g o := by
    simpa [absJoin, hg, ho, hs, hr] using hb
  cases hG : st.groups[g]? with
  | none => simp [joinView, hG] at hb'
  | some G =>
    cases hq : st.oracles[o]? with
    | none => simp [joinView, hG, hq] at hb'
    | some q =>
      simp only [joinView, hG, hq, Option.map_some, Prod.mk.injEq, Option.some.injEq] at hb'
      obtain ⟨⟨hrun, hcode, hmaskcode, hmembers⟩,
        ⟨hsampled, hmain, hmask, hocode, homask⟩, hid⟩ := hb'
      have hm' : q.shape.mainRows = 0 ∨ q.shape.code = G.code := by
        rcases hm with hm | hm
        · left; rw [← hmain, hm]; rfl
        · right; rw [← hocode, ← hcode, hm]
      have hz' : q.shape.maskRows = 0 ∨ q.shape.maskCode = G.maskCode := by
        rcases hz with hz | hz
        · left; rw [← hmask, hz]; rfl
        · right; rw [← homask, ← hmaskcode, hz]
      have hn : o ∉ G.members := by
        intro hm
        have hm' : o ∈ G.members.toList := Array.mem_toList_iff.2 hm
        rw [← hmembers] at hm'
        obtain ⟨a, ha, he⟩ := List.mem_map.1 hm'
        obtain ⟨j, hj, he'⟩ := Vector.mem_iff_getElem.1 (Vector.mem_toList_iff.1 ha)
        have : x.members[j] = x.oracleId := by
          apply ZMod.val_injective P
          rw [he', he, hid]
        exact hmem ⟨j, hj⟩ this
      simp [TestsRep, Ground.joinL, Ground.has, hG, hq, ← hrun, ← hsampled,
        hm', hz', hn, flag]

theorem join_read {S : Type} [Ser S] (st : S → OnBytes.Statement) (g o : Nat)
    {n : Nat} {x : (readerState (JoinCore n) absJoin (fun s => joinView (st s) g o)).Cells (F P)}
    {s : S} (hr : (readerState (JoinCore n) absJoin
      (fun s => joinView (st s) g o)).rel.Rel x s) (hc : JoinSpec x.1) :
    Ground.ok (Ground.joinL (st s) g o false) = true :=
  tests_ok (fun _ => by simp) (join_tests
    (reader_binding (JoinCore n) absJoin (fun s => joinView (st s) g o) hr) hc)

theorem join_step {L : Type} {n : Nat} {x : JoinCore n (F P)} {d : Desc.Plain.DState L}
    {g o : Nat} (hb : absJoin x = joinView d.st g o) (hc : JoinSpec x) :
    ∃ G, d.st.groups[g]? = some G ∧ Ground.joinP d g o false = some
      { d with st := OnBytes.Slice.withMessageInGroup d.st g o false G } := by
  have ht := tests_ok (fun _ => by simp) (join_tests hb hc)
  cases hG : d.st.groups[g]? with
  | none => simp [Ground.ok, Ground.joinL, Ground.has, hG] at ht
  | some G => exact ⟨G, rfl, join_of_tests d g o false G hG
      (Vector.replicate 8 1) (fun _ => by simp) (join_tests hb hc)⟩

end FlashVerify.Lane.Batch.K13Statement
