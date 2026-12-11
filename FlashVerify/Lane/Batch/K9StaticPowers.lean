import FlashVerify.Field.E3

/-! A fixed power table. Row i reads row i-1 by a fixed wire and multiplies by theta;
there are no freely supplied intermediate powers. The extra last power keeps the generic
map nonempty even when only theta^0 is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9StaticPowers

open FlashVerify.E3 (P Ext toE)

def one {K : Type} [Zero K] [One K] : Ext K := ⟨1,0,0⟩

def previous (start i : Nat) : Var Ext (F P) :=
  if i = 0 then one else varFromOffset Ext (start + (i-1)*3)

local instance offsetExplicit : ExplicitCircuit (getOffset (F := F P)) where
  output n := n
  localLength _ := 0
  operations _ := []
  channelsWithGuarantees _ := []

def main (d : Nat) (theta : Var Ext (F P)) :
    Circuit (F P) (Var (ProvableVector Ext (d+2)) (F P)) := do
  let start ← getOffset
  let powers ← Circuit.mapFinRange (d+1) fun j => E3.Mul ⟨previous start j,theta⟩
  return Vector.mapFinRange (d+2) fun j =>
    if h : j.val = 0 then one else powers[j.val-1]'(by omega)

instance elaborated (d : Nat) :
    ElaboratedCircuit (F P) Ext (ProvableVector Ext (d+2)) (main d) := by
  elaborate_circuit

def Spec {d : Nat} (theta : Ext (F P)) (o : Vector (Ext (F P)) (d+2)) : Prop :=
  ∀ j : Fin (d+2), toE o[j] = toE theta ^ j.val

theorem soundness (d : Nat) : GeneralFormalCircuit.Soundness (F P) (main d)
    (fun _ _ => True) (fun x o _ => Spec x o) := by
  circuit_proof_start [main, E3.Mul, getOffset]
  let theta : Ext (F P) := ⟨input_c0,input_c1,input_c2⟩
  let powerAt (k : Nat) : Ext (F P) :=
    eval env (varFromOffset (F := F P) Ext (i₀+k*3))
  have hone : toE (one : Ext (F P)) = 1 := by
    apply Code.Cubic.ext <;> rfl
  have hstep (k : Nat) (hk : k < d+1) :
      toE (powerAt k) = (if k = 0 then 1 else toE (powerAt (k-1))) * toE theta := by
    have h := h_holds ⟨k,hk⟩
    by_cases he : k = 0
    · subst k
      have hp : ProvableStruct.eval env (previous i₀ 0) = (one : Ext (F P)) := by
        simp [previous, one, circuit_norm, explicit_provable_type]
      simp only [Fin.val_mk, Nat.zero_mul, Nat.add_zero] at h
      rw [hp] at h
      dsimp only [E3.mulSpec] at h
      rw [hone, one_mul] at h
      simpa only [if_pos rfl, one_mul, powerAt, theta, circuit_norm, explicit_provable_type,
        toE, Nat.zero_mul, Nat.add_zero, Nat.add_assoc] using h
    · simpa only [previous, powerAt, theta, if_neg he, E3.mulSpec, circuit_norm,
        explicit_provable_type] using h
  have hind : ∀ k : Nat, k < d+1 → toE (powerAt k) = toE theta ^ (k+1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa only [pow_one, if_pos rfl, one_mul] using hstep 0 hk
    | succ k ih =>
      intro hk
      rw [hstep (k+1) hk, if_neg (by omega), Nat.add_sub_cancel, ih (by omega)]
      exact (pow_succ _ (k+1)).symm
  intro j
  rcases j with ⟨j,hj⟩
  cases j with
  | zero =>
    simpa [one, toE, eval_vector, Vector.getElem_mapFinRange, circuit_norm,
      explicit_provable_type] using hone
  | succ k =>
    have hk : k < d+1 := by omega
    simpa only [eval_vector, Vector.getElem_map, Vector.getElem_mapFinRange,
      Nat.succ_ne_zero, ↓reduceDIte,
      Nat.add_sub_cancel, powerAt, theta, circuit_norm, explicit_provable_type] using hind k hk

theorem completeness (d : Nat) : GeneralFormalCircuit.Completeness (F P) (main d)
    (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, E3.Mul, getOffset]

def circuit (d : Nat) : GeneralFormalCircuit (F P) Ext (ProvableVector Ext (d+2)) where
  main := main d
  elaborated := elaborated d
  Spec x o _ := Spec x o
  ProverAssumptions _ _ _ := True
  ProverSpec _ _ _ := True
  soundness := soundness d
  completeness := completeness d

theorem localLength (d : Nat) (x : Var Ext (F P)) :
    (circuit d).localLength x = 3*(d+1) := by
  simp [circuit, main, E3.Mul, E3.mulMain, getOffset, circuit_norm, Nat.mul_comm]

end FlashVerify.Lane.Batch.K9StaticPowers
