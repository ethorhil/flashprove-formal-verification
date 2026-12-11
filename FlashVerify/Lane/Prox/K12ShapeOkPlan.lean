import FlashVerify.Lane.Prox.K12ShapeOkMakers
import FlashVerify.Lane.Prox.K12Instances

/-! Public width envelopes at the nine stored lists. The terminal batch has
one row bit even though its stage's fold count is zero: BASE fixes that bit.
These are numerical certificates, not incoming-producer/run attachments. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc

inductive StoredInstance where
  | proofFirst | proofFolded | proofOmega | proofOwn
  | keyRanges | keyFolded | keyOmega | keyOwn | link
  deriving DecidableEq

def storedStages : StoredInstance → List Fmt.M1.Stage
  | .proofFirst => K12Instances.proof_1_2
  | .proofFolded => K12Instances.proof_2_9
  | .proofOmega => K12Instances.proof_2_10
  | .proofOwn => K12Instances.proof_3_2
  | .keyRanges => K12Instances.key_1_5
  | .keyFolded => K12Instances.key_2_9
  | .keyOmega => K12Instances.key_2_10
  | .keyOwn => K12Instances.key_3_2
  | .link => K12Instances.link_7

def stageWidth (s : Fmt.M1.Stage) : Nat := max 1 s.k + ceilLog2 s.C.l

/-- The c envelope at an incoming closing/batch boundary. -/
def storedWidthPlan (inst : StoredInstance) : ShapePlan :=
  fun i => ((storedStages inst)[i]?).map stageWidth |>.getD 0

/-- The carried c envelope after a nonterminal fold. -/
def storedClosedPlan (inst : StoredInstance) : ShapePlan :=
  fun i => ((storedStages inst)[i]?).map (fun s => ceilLog2 s.C.l) |>.getD 0

theorem all_stored_width_bounds (inst : StoredInstance) :
    ((storedStages inst).all fun s =>
      decide (stageWidth s ≤ 63) && decide (s.k ≤ stageWidth s) &&
        decide (1 ≤ s.C.l)) = true := by
  cases inst <;> decide +kernel

theorem stored_width_bounds (inst : StoredInstance) (s : Fmt.M1.Stage)
    (hs : s ∈ storedStages inst) :
    stageWidth s ≤ 63 ∧ s.k ≤ stageWidth s ∧ 1 ≤ s.C.l := by
  have h := List.all_eq_true.mp (all_stored_width_bounds inst) s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem stored_maker_shapeOk {inst : StoredInstance} {i : Nat} {s : Fmt.M1.Stage}
    (hs : (storedStages inst)[i]? = some s) {f : Form}
    (h : Produced (stageWidth s) f) : ShapeOk (storedWidthPlan inst) i (shape f) := by
  apply produced_shapeOk h
  simp only [storedWidthPlan, hs, Option.map_some, Option.getD_some]

/-- A positive fold count removes all its row bits. The terminal case is
handled by stored_base_certificate's additional one-coordinate fix. -/
theorem stored_fold_certificate {inst : StoredInstance} {i : Nat} {s : Fmt.M1.Stage}
    (hs : (storedStages inst)[i]? = some s) (hk : 1 ≤ s.k) {f : Form}
    (h : Safe (stageWidth s) f) (gamma : List E) (eps : E)
    (hg : gamma.length = s.k) :
    ShapeOk (storedClosedPlan inst) i (shape (f.fixLow gamma eps)) ∧
      Own.formFits (f.fixLow gamma eps) (ceilLog2 s.C.l) = true := by
  have hlen : gamma.length ≤ stageWidth s := by
    rw [hg]; exact Nat.le_add_right_of_le (Nat.le_max_right 1 s.k)
  have he : stageWidth s - gamma.length = ceilLog2 s.C.l := by
    unfold stageWidth
    rw [Nat.max_eq_right hk, hg, Nat.add_sub_cancel_left]
  have ho := safe_fixLow h gamma eps hlen
  rw [he] at ho
  refine ⟨?_, safe_fit ho⟩
  change FormOk (((storedStages inst)[i]?).map (fun s => ceilLog2 s.C.l) |>.getD 0) _
  rw [hs]
  exact ho.1

theorem stored_base_certificate {inst : StoredInstance} {i : Nat} {s : Fmt.M1.Stage}
    (hs : (storedStages inst)[i]? = some s) (hk : s.k = 0) {f : Form}
    (h : Safe (stageWidth s) f) :
    ShapeOk (storedClosedPlan inst) i (shape (f.fixLow [zeroE])) ∧
      Own.formFits (f.fixLow [zeroE]) (ceilLog2 s.C.l) = true := by
  have he : stageWidth s = 1 + ceilLog2 s.C.l := by rw [stageWidth, hk]; rfl
  rw [he] at h
  have ho := safe_fixLow h [zeroE] oneE (by simp)
  have he' : 1 + ceilLog2 s.C.l - [zeroE].length = ceilLog2 s.C.l := by simp
  rw [he'] at ho
  refine ⟨?_, safe_fit ho⟩
  change FormOk (((storedStages inst)[i]?).map (fun s => ceilLog2 s.C.l) |>.getD 0) _
  rw [hs]
  exact ho.1

end FlashVerify.Lane.Prox.K12Shape
