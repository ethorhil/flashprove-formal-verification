import FlashVerify.Lane.Prox.K12Adapters
import FlashVerify.Lane.Prox.K12ShapeOkChecks

/-!
Contract-17/18 deferred BASE adapter (K12-C).

* Shape: K12-6S's order-aware `K12BaseValue.ShapeOkLemma` (a plan-derived validity
  envelope on the post-fix shape plus the coefficient-order invariant). No exact
  `shape = shapeRecipe` equation and no universal `ShapeLemma.formFits` identity is used
  (contract 18 correction; `K12Shape.shape_does_not_determine_formFits`).
* Value: BASE's dense claim is the BASE-by-value circuit's sum of the settle partials,
  through `K12BaseValue.SettleSpec`. That spec is the settle-chunk kind's interface (owned
  by the Encoding lane's settle kind / K12-ST: partials bound to the Delta handles and the
  decomposition law). K12-C does not re-prove or assume a computed claim.
* Record guards: `K12Base.Guards`, whose fields PX-R4's record circuits establish
  (`K12Adapters.base_step_of_circuit` shows the wiring from RecordBaseClaim/Pair/Tree/Plan).

Stage chunks do not call this circuit: BASE consumes the saved two-round witness after
settling has produced its partials.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ChunkBase

open FlashVerify.E3
open FlashVerify.Contract hiding P
open VerifiableInference.Desc VerifiableInference.Desc.K12

/-- The value circuit, the settle interface and the order-aware shape envelope give the
deployed guarded BASE decision. Dense `c` is the circuit's sum, never a stage input. -/
theorem guarded_base_of_spec (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (dL dB : Fmt.DeclaredRound) (t : T12) {n width : Nat} (starts : Vector Nat n)
    (i : K12BaseValue.Inputs cur.C cur.Z cur.t n width (F P))
    (hs : K12BaseValue.Spec starts i)
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64)) (xs : Vector Nat cur.t)
    (v : K12Base.ViewBindings (basePar p cur) i.base rL rB g xs)
    (G : K12Base.Guards p j cur dL dB t rL rB g)
    (code : OnBytes.Code) (hc : t.st.codes.base[G.stage.code]? = some code)
    (hk : G.stage.k = 0) (he : G.r.kept.isEmpty = true)
    (binding : K12BaseValue.ClaimBindings i.base G.r)
    (link : Fin n → Fin cur.C.l → Cb.Gl.E) (inside : Fin cur.C.l → Cb.Gl.E)
    (settle : K12BaseValue.SettleSpec starts i G.r (OnBytes.ceilLog2 code.ell) link inside)
    (plan : K12Shape.ShapePlan) (idx : Nat)
    (shape : K12BaseValue.ShapeOkLemma plan idx G.r.c (OnBytes.ceilLog2 code.ell)) :
    (guardedProximityTestParts.base p j cur [dL, dB]).planOk = true ∧
    (guardedProximityTestParts.base p j cur [dL, dB]).decide t [rL, rB] [g] =
      .ok (K12Base.finish t G.star G.tree) := by
  have hclaim := K12BaseValue.claimAt_of_spec starts i hs G.r t.st.codes G.stage
    code hc hk he binding link inside settle
  have hform : ((t.st.codes.base[G.stage.code]?).any fun k =>
      Own.formFits (G.r.c.fixLow [OnBytes.zeroE]) (OnBytes.ceilLog2 k.ell)) = true := by
    rw [hc]
    exact K12BaseValue.formFits_of_shapeOk shape
  exact ⟨G.plan, K12Base.guarded_base_of_decide p j cur dL dB t rL rB g
    G.r G.layout G.stage (K12Base.claim i.base) G.member G.star G.tree
    G.pass G.stageAt hclaim hform
    (K12Base.baseDecide_of_spec (basePar p cur) i.base hs.2 rL rB g xs v)
    G.columns G.lastMember G.mask G.pair G.lastTree G.range⟩

/-- The actual BASE part, with its old views reused after settling. Callers wire the
value inputs and the saved reader/tree output cells in their shape circuit. -/
theorem base_step_of_spec (ft : Nat) (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (l : Laid) (dL dB : Fmt.DeclaredRound) (hl : l.map (·.1) = [dL, dB])
    (t : T12) (w : FlashVerify.Compose.BWit) (rL rB : Fmt.RoundView)
    (g : List (Nat × List UInt64))
    (hv : w.1.map noDigest = [rL, rB])
    (hg : K12Adapters.RC.groupedCols ft [dL, dB] w.1 w.2 = [g])
    (ready : K12Adapters.RC.StepReady ft [dL, dB] w)
    {n width : Nat} (starts : Vector Nat n)
    (i : K12BaseValue.Inputs cur.C cur.Z cur.t n width (F P))
    (hs : K12BaseValue.Spec starts i) (xs : Vector Nat cur.t)
    (v : K12Base.ViewBindings (basePar p cur) i.base rL rB g xs)
    (G : K12Base.Guards p j cur dL dB t rL rB g)
    (code : OnBytes.Code) (hc : t.st.codes.base[G.stage.code]? = some code)
    (hk : G.stage.k = 0) (he : G.r.kept.isEmpty = true)
    (binding : K12BaseValue.ClaimBindings i.base G.r)
    (link : Fin n → Fin cur.C.l → Cb.Gl.E) (inside : Fin cur.C.l → Cb.Gl.E)
    (settle : K12BaseValue.SettleSpec starts i G.r (OnBytes.ceilLog2 code.ell) link inside)
    (plan : K12Shape.ShapePlan) (idx : Nat)
    (shape : K12BaseValue.ShapeOkLemma plan idx G.r.c (OnBytes.ceilLog2 code.ell)) :
    blockStep ft ((guardedProximityTestParts.base p j cur (l.map (·.1))).at
      "the base case" p.place l : Block T12 Unit) t w =
        some (K12Base.finish t G.star G.tree) := by
  have hd := (guarded_base_of_spec p j cur dL dB t starts i hs rL rB g xs v G
    code hc hk he binding link inside settle plan idx shape).2
  apply K12Adapters.RC.stepOfReady ft
  · simpa only [Part.at, hl] using ready
  · simpa only [Part.at, hl, hv, hg] using hd

/-- Constraints of the deployed BASE-by-value circuit give the actual part step. -/
theorem base_step_of_circuit (ft : Nat) (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (l : Laid) (dL dB : Fmt.DeclaredRound) (hl : l.map (·.1) = [dL, dB])
    (t : T12) (w : FlashVerify.Compose.BWit) (rL rB : Fmt.RoundView)
    (g : List (Nat × List UInt64))
    (hv : w.1.map noDigest = [rL, rB])
    (hg : K12Adapters.RC.groupedCols ft [dL, dB] w.1 w.2 = [g])
    (ready : K12Adapters.RC.StepReady ft [dL, dB] w)
    {n width : Nat} (starts : Vector Nat n)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12BaseValue.Inputs cur.C cur.Z cur.t n width) (F P))
    (i : K12BaseValue.Inputs cur.C cur.Z cur.t n width (F P))
    (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env
      ((K12BaseValue.main cur.C cur.Z cur.t n width starts iv).operations offset))
    (xs : Vector Nat cur.t)
    (v : K12Base.ViewBindings (basePar p cur) i.base rL rB g xs)
    (G : K12Base.Guards p j cur dL dB t rL rB g)
    (code : OnBytes.Code) (hc : t.st.codes.base[G.stage.code]? = some code)
    (hk : G.stage.k = 0) (he : G.r.kept.isEmpty = true)
    (binding : K12BaseValue.ClaimBindings i.base G.r)
    (link : Fin n → Fin cur.C.l → Cb.Gl.E) (inside : Fin cur.C.l → Cb.Gl.E)
    (settle : K12BaseValue.SettleSpec starts i G.r (OnBytes.ceilLog2 code.ell) link inside)
    (plan : K12Shape.ShapePlan) (idx : Nat)
    (shape : K12BaseValue.ShapeOkLemma plan idx G.r.c (OnBytes.ceilLog2 code.ell)) :
    blockStep ft ((guardedProximityTestParts.base p j cur (l.map (·.1))).at
      "the base case" p.place l : Block T12 Unit) t w =
        some (K12Base.finish t G.star G.tree) := by
  have hs := (K12BaseValue.soundness cur.C cur.Z cur.t n width starts
    offset env iv i hi trivial hh).1
  exact base_step_of_spec ft p j cur l dL dB hl t w rL rB g hv hg ready starts i hs
    xs v G code hc hk he binding link inside settle plan idx shape

end FlashVerify.Lane.Prox.K12ChunkBase
