import FlashVerify.Lane.Prox.K12StageClaim
import FlashVerify.Lane.Prox.K12ShapeOkMakers

/-!
# K12-T2 item 4: the shape guards along one K12 stage's moves

`Guards (stageSteps ..) c` (FOLD's `FixOk`, the three `insertChoice` var bounds, the scale) from
K12-6S's shape invariant `K12Shape.Safe n c` on the claim form at the stage start, plus plan
numbers (`γ` length, the switch's `cut.bits`/`rowBits`/`tableBits`, the group's main row bits `a`).
`guards_base` is BASE's fold guard. Kind (c)/InvF: `Safe` itself is K12-6S's producer invariant;
the numeric premises are plan facts.
-/

namespace FlashVerify.Lane.Prox.K12StageGuards

open OnBytes
open FlashVerify.Lane.Prox.K12StageClaim
open FlashVerify.Lane.Prox.K12Shape (Safe safe_fit safe_fixLow safe_insertChoice)

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem safe_vars {n : Nat} {f : Form} (h : Safe n f) : ∀ v ∈ f.tensors, v.vars = n :=
  fun v hv => (((VerifiableInference.Desc.Own.formFits_iff f n).1 (safe_fit h)).1 v hv).1

theorem fixOk_of_safe {n : Nat} {f : Form} (h : Safe n f) (g : List E) (hg : g.length ≤ n) :
    FlashVerify.Lane.Batch.K10Delta.FixOk g f :=
  fun v hv => ⟨by rw [safe_vars h v hv]; exact hg, h.2 v hv⟩

/-- **Guards of one K12 stage** (FOLD, switch lift, batch carry) from `Safe n c`. -/
theorem guards_stage {n : Nat} {c : Form} (h : Safe n c) (gam : List E) (eps : E)
    (hg : gam.length ≤ n) (cut : RowCut) (trb tb : Nat) (hc : cut.bits ≤ n - gam.length)
    (hd : n - gam.length + (trb - cut.bits) ≤ tb) (h63 : tb ≤ 63) (a k first : Nat)
    (ha : a ≤ tb) :
    Guards (stageSteps gam eps (n - gam.length) cut trb tb a k first) c := by
  have S1 := safe_fixLow h gam eps hg
  have S2 := safe_insertChoice S1 cut.bits (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits) hc
    (by omega)
  have S3 := safe_insertChoice S2 (n - gam.length + (trb - cut.bits))
    (tb - (n - gam.length + (trb - cut.bits))) 0 le_rfl (by omega)
  refine ⟨fixOk_of_safe h gam hg, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, trivial,
    trivial⟩
  · have := safe_vars S1 v hv; omega
  · have := safe_vars S2 v hv; omega
  · have := safe_vars S3 v hv; omega

/-- BASE's fold guard. -/
theorem guards_base {n : Nat} {c : Form} (h : Safe n c) (hn : 1 ≤ n) : Guards [baseStep] c :=
  ⟨fixOk_of_safe h [zeroE] hn, trivial⟩

end FlashVerify.Lane.Prox.K12StageGuards
