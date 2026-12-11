import FlashVerify.Lane.Batch.K13Core
import FlashVerify.Lane.Batch.MaskCarryG29

/-!
# All eight inner row clauses, with a checked pad-coefficient path

Seven shape-clause cells use the existing per-clause checks. The eighth
clause is derived from zero tests on the decoded row's field coefficients.
`pad_checked` uses upstream `allZero_coef`, which proves that field zero is
equivalent to the actual three-word guard on `Row.coefficient`.

The alternative carried-switch-row path uses the agreed
`MaskCarryG29.carried_padClause` and upstream `padClause_is`. It has only the
explicit shape/frame/row equations of that theorem, no honest-run premise.
The generic row/statement decoder must still bind the seven shape cells and
coefficient cells to the authenticated inputs. `proof_read` ties a checked
decoded statement to the same concrete K13 cut, allowing a collision.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13RowClauses

open FlashVerify.Contract (HashCollision stateHashI)
open FlashVerify.E3
open K13Effects
open VerifiableInference.Desc
open VerifiableInference.Desc.K2.Honest (padClause padClause_is allZero_coef PadsStored)
open OnBytes (Statement Group Row Part SingleRows SwitchTarget SwitchFrame noId)

abbrev Pads (n : Nat) := fun F : Type => Vector (Ext F) n

def padsMain (n : Nat) (x : Var (Pads n) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach x fun v => do
    assertZero v.c0
    assertZero v.c1
    assertZero v.c2

instance padsElaborated (n : Nat) :
    ElaboratedCircuit (F P) (Pads n) unit (padsMain n) := by elaborate_circuit

def PadsSpec {n : Nat} (x : Pads n (F P)) : Prop :=
  ∀ j : Fin n, x[j].c0 = 0 ∧ x[j].c1 = 0 ∧ x[j].c2 = 0

theorem pads_soundness (n : Nat) :
    GeneralFormalCircuit.Soundness (Input := Pads n) (Output := unit) (F P) (padsMain n)
      (fun _ _ => True) (fun x _ _ => PadsSpec x) := by
  circuit_proof_start [padsMain]
  intro j
  have h := h_holds j
  rw [← h_input]
  simpa [eval_vector, circuit_norm, explicit_provable_type, Fin.getElem_fin] using h

theorem pads_completeness (n : Nat) :
    GeneralFormalCircuit.Completeness (Input := Pads n) (Output := unit) (F P) (padsMain n)
      (fun x _ _ => PadsSpec x) (fun x _ _ => PadsSpec x) := by
  circuit_proof_start [padsMain]
  refine ⟨?_, h_assumptions⟩
  intro j
  have h := h_assumptions j
  rw [← h_input] at h
  simpa [eval_vector, circuit_norm, explicit_provable_type, Fin.getElem_fin] using h

def padsCircuit (n : Nat) : GeneralFormalCircuit (F P) (Pads n) unit where
  main := padsMain n
  elaborated := padsElaborated n
  Spec x _ _ := PadsSpec x
  ProverAssumptions x _ _ := PadsSpec x
  ProverSpec x _ _ := PadsSpec x
  soundness := pads_soundness n
  completeness := pads_completeness n

theorem pads_zero {n : Nat} {x : Pads n (F P)} (h : PadsSpec x) (j : Fin n) :
    toE x[j] = 0 := by
  obtain ⟨h0, h1, h2⟩ := h j
  simp only [Fin.getElem_fin] at h0 h1 h2
  apply Code.Cubic.ext <;> simp [toE, h0, h1, h2]

theorem pads_size (n : Nat) : ProvableType.size (Pads n) = 3 * n := by
  change n * 3 = 3 * n
  omega

theorem pads_length (n : Nat) (x : Var (Pads n) (F P)) (i : Nat) :
    (padsMain n x).localLength i = 0 := by simp [padsMain, circuit_norm]

/-- One coefficient cell tuple per actual pad, including all group members. -/
def PadRep {n : Nat} (x : Pads n (F P)) (places : Vector (Nat × Part × Nat) n)
    (S : Statement) (G : Group) (row : Row) : Prop :=
  places.toList = G.members.toList.flatMap (fun o =>
    (((S.oracles[o]?).map (·.pad)).getD []).map fun q => (o, q.1, q.2)) ∧
  ∀ j : Fin n, toE x[j] = OnBytes.Slice.coefAt row places[j].1 places[j].2.1 places[j].2.2

theorem pad_checked {n : Nat} {x : Pads n (F P)}
    {places : Vector (Nat × Part × Nat) n} {S : Statement} {g : Nat} {G : Group} {row : Row}
    (hG : S.groups[g]? = some G) (hr : PadRep x places S G row) (hc : PadsSpec x) :
    padClause S g row = true := by
  unfold padClause Ground.has
  rw [hG]
  simp only [Option.map_some, Option.getD_some]
  rw [Array.all_eq_true_iff_forall_mem]
  intro o ho
  rw [List.all_eq_true]
  intro q hq
  rw [allZero_coef]
  have hp : (o, q.1, q.2) ∈ places.toList := by
    rw [hr.1]
    exact List.mem_flatMap.2 ⟨o, Array.mem_toList_iff.2 ho, List.mem_map.2 ⟨q, hq, rfl⟩⟩
  obtain ⟨j, hj, he⟩ := Vector.mem_iff_getElem.1 (Vector.mem_toList_iff.1 hp)
  have hz := pads_zero hc ⟨j, hj⟩
  rw [hr.2 ⟨j, hj⟩] at hz
  simpa only [Fin.getElem_fin, he] using hz

/-- The seven shape clauses and the actual eighth clause give all of rowL. -/
theorem rowL_of_seven_pad {S : Statement} {g : Nat} {row : Row} {cs : Tests 7 (F P)}
    (hc : TestsSpec cs) (hr : TestsRep cs ((Ground.rowL S g row).take 7))
    (hp : padClause S g row = true) : Ground.ok (Ground.rowL S g row) = true := by
  have h7 := tests_ok hc hr
  have h8 := congrArg (fun bs : List Bool => bs.all id) (padClause_is S g row)
  change Ground.ok ((Ground.rowL S g row).drop 7) = _ at h8
  simp only [List.all_cons, List.all_nil, id_eq, Bool.and_true, hp] at h8
  rw [← List.take_append_drop 7 (Ground.rowL S g row)]
  simp only [Ground.ok, List.all_append, Bool.and_eq_true]
  exact ⟨h7, h8⟩

theorem rowL_checked {n : Nat} {x : Pads n (F P)}
    {places : Vector (Nat × Part × Nat) n} {S : Statement} {g : Nat} {G : Group} {row : Row}
    {cs : Tests 7 (F P)} (hG : S.groups[g]? = some G)
    (h7 : TestsSpec cs) (hr7 : TestsRep cs ((Ground.rowL S g row).take 7))
    (hr8 : PadRep x places S G row) (h8 : PadsSpec x) :
    Ground.ok (Ground.rowL S g row) = true :=
  rowL_of_seven_pad h7 hr7 (pad_checked hG hr8 h8)

/-- The agreed structural alternative; arbitrary mask coefficients are allowed. -/
theorem rowL_carried {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {anew : Array Nat} {W : SwitchFrame} {row : Row}
    (H : MaskCarryG29.ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W)
    (hrow : Own.swCarried W old = some row) (stored : PadsStored S T g anew)
    (grp : Nat) (G : Group) (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId)
    {cs : Tests 7 (F P)} (hc : TestsSpec cs)
    (hr : TestsRep cs ((Ground.rowL S grp row).take 7)) :
    Ground.ok (Ground.rowL S grp row) = true :=
  rowL_of_seven_pad hc hr
    (MaskCarryG29.carried_padClause H hW hrow stored grp G hG members)

/-- A checked row on the decoded statement is a row on the represented
statement. The typed read may instead expose the cut/blob collision. -/
theorem proof_read {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (K13Core.proof lay shape).Cells (F P)} {s : First.S}
    (hs : (K13Core.proof lay shape).Rel x s) {p : K13Seq.ProofPart}
    (hp : K13Core.handle x.1.1 = (K13Core.blob K13Seq.ProofPart).handle stateHashI p)
    {g : Nat} {row : Row} (hc : Ground.ok (Ground.rowL p.1 g row) = true) :
    Ground.ok (Ground.rowL s.st g row) = true ∨ HashCollision := by
  rcases K13Core.proof_part hs hp with he | hcol
  · subst p
    exact Or.inl hc
  · exact Or.inr hcol

end FlashVerify.Lane.Batch.K13RowClauses
