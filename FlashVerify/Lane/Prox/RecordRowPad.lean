import FlashVerify.Lane.Prox.RecordRow
import FlashVerify.Lane.Prox.RecordCoefficient
import FlashVerify.Lane.Prox.RecordPadScan

/-!
# The exact eight obligations and the proved pad assertion for Ground.rowL

`rowL_iff` exposes the assembly target, including the coefficient values in
the final clause. This is not the completed rowLCircuit: no soundness or
completeness theorem for that circuit is claimed by this file yet.
-/

namespace FlashVerify.Lane.Prox.Record

open VerifiableInference.Desc FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- All eight clauses, with the pad check expressed as the exact four-fold
field computation. The shape clauses retain their upstream definitions. -/
def rowLSpec (S : OnBytes.Statement) (g : Nat) (row : OnBytes.Row) : Prop :=
  ∃ G : OnBytes.Group, S.groups[g]? = some G ∧
    G.inRun = false ∧
    (row.kind != .sample) = true ∧
    (row.terms.all fun t => Own.tensorInOrder t.v &&
      Own.placeFits S G t.oracle t.part t.v.vars 0) = true ∧
    (row.units.all fun u =>
      Own.placeFits S G u.oracle u.part (S.tableBits u.oracle u.part) u.index) = true ∧
    (row.runs.all fun w => Own.coeffsInside w.coeffs &&
      decide (0 < w.coeffs.size) && decide (1 ≤ w.step) &&
      Own.placeFits S G w.oracle w.part (S.tableBits w.oracle w.part)
        (w.first + w.step * (w.coeffs.size - 1))) = true ∧
    (row.forms.all fun f =>
      Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0 &&
        Own.formFits f.c (S.tableBits f.oracle .main)) = true ∧
    (∀ i (hi : i < G.members.size),
      ∀ q ∈ ((S.oracles[G.members[i]]?).map (·.pad)).getD [],
        rowValue row G.members[i] q.1 q.2 = 0)

theorem rowL_iff (S : OnBytes.Statement) (g : Nat) (row : OnBytes.Row) :
    Ground.ok (Ground.rowL S g row) = true ↔ rowLSpec S g row := by
  cases hg : S.groups[g]? with
  | none => simp [Ground.ok, Ground.rowL, Ground.has, rowLSpec, hg]
  | some G =>
    simp [Ground.ok, Ground.rowL, Ground.has, rowLSpec, hg,
      Array.all_eq_true, List.all_eq_true, row_coefficient_zero_iff]

abbrev PadCheckInput (pads : Nat) (w : RowSize) := PadOracleInput pads (RowCells w)

def rowPadQuery (w : RowSize) {F : Type} (o : F) (p : PadCells F) (r : RowCells w F) :
    QueryRowInput w F := padQuery o p r

theorem rowPadQuery_eval (w : RowSize) (env : Environment (F P)) (o : Expression (F P))
    (p : PadCells (Expression (F P))) (r : RowCells w (Expression (F P))) :
    eval env (rowPadQuery w o p r) = rowPadQuery w (env o) (eval env p) (eval env r) := by
  exact padQuery_eval env o p r

def rowPadEntry (w : RowSize) (hw : RowCapacity w) :=
  computedZero (rowCoefficient w hw)

@[implicit_reducible] def rowPadEntryConstant (w : RowSize) (hw : RowCapacity w) :
    Circuit.ConstantLength (fun x : Var (ProvablePair field (QueryRowInput w)) (F P) =>
      rowPadEntry w hw x) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro x n
  simp only [rowPadEntry, computedZero, computedZeroMain, rowCoefficient, circuit_norm]

def padCheckMain (pads : Nat) (w : RowSize) (hp : pads ≤ P) (hw : RowCapacity w)
    (i : Var (PadCheckInput pads w) (F P)) : Circuit (F P) Unit :=
  padOracleMain (rowPadQuery w) (rowCoefficient w hw) (rowPadEntryConstant w hw) pads hp i

instance padCheckElaborated (pads : Nat) (w : RowSize) (hp : pads ≤ P) (hw : RowCapacity w) :
    ElaboratedCircuit (F P) (PadCheckInput pads w) unit (padCheckMain pads w hp hw) := by
  exact padOracleElaborated (rowPadQuery w) (rowCoefficient w hw)
    (rowPadEntryConstant w hw) pads hp

def padCheckSpec {pads : Nat} {w : RowSize} (i : PadCheckInput pads w (F P)) : Prop :=
  i.enabled = 1 → ∀ k : Fin pads, k.val < i.oracleData.padCount.val →
    rowValue (rowAbs i.row) i.oracle.val (part i.oracleData.pad[k].part)
      i.oracleData.pad[k].index.val = 0

theorem padCheckSpec_iff {pads : Nat} {w : RowSize} (i : PadCheckInput pads w (F P)) :
    padCheckSpec i ↔ (i.enabled = 1 → ∀ q ∈ (rowOracleAbs i.oracleData).pad,
      rowValue (rowAbs i.row) i.oracle.val q.1 q.2 = 0) := by
  unfold padCheckSpec rowOracleAbs
  simp only [List.mem_map]
  constructor
  · intro h he q hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
    have hkmin : k < min i.oracleData.padCount.val pads := by simpa using hk
    have hk' : k < pads := by omega
    have hc : k < i.oracleData.padCount.val := by
      have : k < min i.oracleData.padCount.val pads := by simpa using hk
      omega
    rw [List.getElem_take, Vector.getElem_toList] at hpk
    subst p
    exact h he ⟨k, hk'⟩ hc
  · intro h he k hk
    apply h he (part i.oracleData.pad[k].part, i.oracleData.pad[k].index.val)
    refine ⟨i.oracleData.pad[k], ?_, rfl⟩
    have hkk : k.val < (i.oracleData.pad.toList.take i.oracleData.padCount.val).length := by
      simp only [List.length_take, Vector.length_toList]
      omega
    apply List.mem_of_getElem
      (l := i.oracleData.pad.toList.take i.oracleData.padCount.val) (i := k.val) (h := hkk)
    simp only [List.getElem_take, Vector.getElem_toList, Fin.getElem_fin]

def padCheckSmall {pads : Nat} {w : RowSize} (i : PadCheckInput pads w (F P)) : Prop :=
  ∀ k : Fin pads, rowCoefficientSmall
    (⟨i.oracle, i.oracleData.pad[k].part, i.oracleData.pad[k].index, i.row⟩ : QueryRowInput w (F P))

theorem pad_eval (env : Environment (F P)) (p : PadCells (Expression (F P))) :
    ProvableStruct.eval env p = ⟨env p.part, env p.index⟩ := by
  cases p
  simp only [ProvableStruct.eval, PadCells.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go
  dsimp only
  simp [ProvableStruct.eval.go, circuit_norm, explicit_provable_type]

theorem padCheck_soundness (pads : Nat) (w : RowSize) (hp : pads ≤ P) (hw : RowCapacity w) :
    GeneralFormalCircuit.Soundness (Input := PadCheckInput pads w) (Output := unit)
      (F P) (padCheckMain pads w hp hw)
      (fun _ _ => True) (fun i _ _ => padCheckSpec i) := by
  intro offset env vars input hi _ hh
  have hs := padOracle_soundness (rowPadQuery w) (rowCoefficient w hw)
    (rowPadEntryConstant w hw) (rowPadQuery_eval w) pads hp offset env vars input hi
    (fun _ => trivial) hh
  refine ⟨?_, hs.2⟩
  intro hen k hk
  have hz := hs.1 hen k hk
  change (0 : Cb.Gl.E) =
    rowValue (rowAbs input.row) input.oracle.val (part input.oracleData.pad[k].part)
      input.oracleData.pad[k].index.val at hz
  exact hz.symm

theorem rowPadHonest {pads : Nat} {w : RowSize} (hw : RowCapacity w)
    (i : PadCheckInput pads w (F P)) (d : ProverData (F P)) (hint : ProverHint (F P))
    (hsmall : padCheckSmall i) (hb : IsBool i.enabled) (hs : padCheckSpec i) :
    padScanHonest (rowPadQuery w) (rowCoefficient w hw) (padOracleView i) d hint := by
  intro k
  refine ⟨hsmall k, trivial, ?_, ?_⟩
  · by_cases hk : k.val < i.oracleData.padCount.val
    · simpa only [padOracleView, if_pos hk, mul_one] using hb
    · simp only [padOracleView, if_neg hk, mul_zero]
      exact Or.inl rfl
  · intro v hv he
    by_cases hk : k.val < i.oracleData.padCount.val
    · simp only [padOracleView, if_pos hk, mul_one] at he
      exact hv.trans (hs he k hk)
    · simp only [padOracleView, if_neg hk, mul_zero] at he
      exact False.elim (zero_ne_one he)

theorem padCheck_completeness (pads : Nat) (w : RowSize) (hp : pads ≤ P) (hw : RowCapacity w) :
    GeneralFormalCircuit.Completeness (Input := PadCheckInput pads w) (Output := unit)
      (F P) (padCheckMain pads w hp hw)
      (fun i _ _ => padCheckSmall i ∧ IsBool i.enabled ∧ padCheckSpec i)
      (fun _ _ _ => True) := by
  intro offset env vars henv input hi ha
  exact padOracle_completeness (rowPadQuery w) (rowCoefficient w hw)
    (rowPadEntryConstant w hw) (rowPadQuery_eval w) pads hp offset env vars henv input hi
    (rowPadHonest hw input env.data env.hint ha.1 ha.2.1 ha.2.2)

def padCheck (pads : Nat) (w : RowSize) (hp : pads ≤ P) (hw : RowCapacity w) :
    GeneralFormalCircuit (F P) (PadCheckInput pads w) unit :=
  { padOracle (rowPadQuery w) (rowCoefficient w hw) (rowPadEntryConstant w hw)
      (rowPadQuery_eval w) pads hp with
    Assumptions := fun _ _ => True
    Spec := fun i _ _ => padCheckSpec i
    ProverAssumptions := fun i _ _ => padCheckSmall i ∧ IsBool i.enabled ∧ padCheckSpec i
    soundness := padCheck_soundness pads w hp hw
    completeness := padCheck_completeness pads w hp hw }

end FlashVerify.Lane.Prox.Record
