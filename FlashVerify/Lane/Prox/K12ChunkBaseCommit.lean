import FlashVerify.Lane.Prox.K12ChunkBase
import FlashVerify.Lane.Prox.K12ChunkBaseRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-! K12-C, contract 17's deferred BASE refined to the whole-part sequence.

The stage chunks run BASE's two rounds through the saved reader (`K12ChunkBaseRead`), the
settle chunks (the Encoding lane's kind) produce the partials, and only then the BASE commit
row runs BASE by value. `base_readPart` shows that this delayed commit is exactly the
executable whole-part sequence's BASE position (`K12ChunkSeq.readPart` of the guarded base
part) from the unchanged part state, with the saved views: so the deferred schedule refines
the PartSteps sequence at its last part. Inputs: the saved reader's circuit spec, the BASE-by-
value circuit spec, the settle interface `SettleSpec` (settle kind / K12-ST), K12-6S's
`ShapeOkLemma`, and PX-R4's record `Guards`. No exact shape equation, no K12Rel internals. -/
namespace FlashVerify.Lane.Prox.K12ChunkBaseCommit

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel
open VerifiableInference.Desc VerifiableInference.Desc.K12

theorem base_readPart (lab ft : Nat) (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (l : Laid) (dL dB : Fmt.DeclaredRound) (hl : l.map (·.1) = [dL, dB])
    (kL kB : Fmt.Kind) (hkL : KindOf dL kL) (hkB : KindOf dB kB) (hlab : lab < P)
    (hwL : itemWords dL.items = msgWords dL) (hwB : itemWords dB.items = msgWords dB)
    (a : K12ChunkBaseRead.Input dL dB (F P)) (o : K12ChunkBaseRead.Saved dL dB (F P))
    (h : K12ChunkBaseRead.Spec lab dL dB kL kB a o)
    (s : K12ChunkSeq.State) (hs : o.entry.Holds s.chain)
    (cols : List OpenedColumn) (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64))
    (hv : (K12ChunkBaseRead.views lab o).map noDigest = [rL, rB])
    (hg : K12Adapters.RC.groupedCols ft [dL, dB] (K12ChunkBaseRead.views lab o) cols = [g])
    (ready : K12Adapters.RC.StepReady ft [dL, dB] (K12ChunkBaseRead.views lab o, cols))
    {n width : Nat} (starts : Vector Nat n)
    (i : K12BaseValue.Inputs cur.C cur.Z cur.t n width (F P))
    (hsp : K12BaseValue.Spec starts i) (xs : Vector Nat cur.t)
    (v : K12Base.ViewBindings (basePar p cur) i.base rL rB g xs)
    (G : K12Base.Guards p j cur dL dB s.test rL rB g)
    (code : OnBytes.Code) (hc : s.test.st.codes.base[G.stage.code]? = some code)
    (hk : G.stage.k = 0) (he : G.r.kept.isEmpty = true)
    (binding : K12BaseValue.ClaimBindings i.base G.r)
    (link : Fin n → Fin cur.C.l → Cb.Gl.E) (inside : Fin cur.C.l → Cb.Gl.E)
    (settle : K12BaseValue.SettleSpec starts i G.r (OnBytes.ceilLog2 code.ell) link inside)
    (plan : K12Shape.ShapePlan) (idx : Nat)
    (shape : K12BaseValue.ShapeOkLemma plan idx G.r.c (OnBytes.ceilLog2 code.ell)) :
    ∃ c', K12ChunkSeq.readPart lab ft
        ((guardedProximityTestParts.base p j cur (l.map (·.1))).at "the base case" p.place l)
        s (K12ChunkBaseRead.inputOf o cols) =
      some (⟨K12Base.finish s.test G.star G.tree, c'⟩, (K12ChunkBaseRead.views lab o, cols)) ∧
      o.after.Holds c' ∧
      c'.roots = s.chain.roots ++
        (K12ChunkBaseRead.inputOf o cols).rounds.flatMap (fun r => rootsOf r.1) ∧
      c'.work = s.chain.work := by
  have step := K12ChunkBase.base_step_of_spec ft p j cur l dL dB hl s.test
    (K12ChunkBaseRead.views lab o, cols) rL rB g hv hg ready starts i hsp xs v G code hc hk he
    binding link inside settle plan idx shape
  have hb : ((guardedProximityTestParts.base p j cur (l.map (·.1))).at "the base case" p.place l :
      Block T12 Unit).rounds = [dL, dB] := by
    simpa only [Part.at] using hl
  exact K12ChunkBaseRead.commit_read lab ft dL dB kL kB hkL hkB hlab hwL hwB a o h _ hb s hs _
    cols step

end FlashVerify.Lane.Prox.K12ChunkBaseCommit
