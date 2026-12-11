import FlashVerify.Transcript.TieRide

/-!
# Arm ties: h1 of `verifyBSX_of_parts` from the chain replay

`verifyBSX`'s first step, `chainBX` over the lesser records `lessWhole`, is upstream's
`recomputeChainOfProof` at the file's wire record `wqWhole` (`chainBX_whole`). So A5b's
`whole_line_whole` (which gives `recomputeChainOfProof … = some (glue a b e)`) gives h1.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FlashVerify.Arm
open OnBytes.Maker
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined

/-- **h1 from the replay**: `recomputeChainOfProof` at `wqWhole` with value `v` gives `chainBX`'s
value `v` at the proof's salt, roots and plain parts (first phase, start 0). -/
theorem chainBX_of_recompute {I X : Type} {L : BatchProtocolWithLeafBody I X} (C : CK) (K : ℕ)
    (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD) {TF TJ T3 Xi : Type} (tF : TF)
    (tJ : TJ) (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
    (t : Tag) (embP : PlainPart (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann →
      PlainPart (shapeOf L t) (TypedOracleCompiler.Compile.Batch.annOf L t))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (g : Fam (typedOracleFamily 256 (K + 1) L))
    (v : Rho (chainsOf C D tF tJ t3).sh × RootsOfChain 256 (chainsOf C D tF tJ t3).sh × Phase 256)
    (h : (recomputeChainOfProof t (wholeDesc C D tF tJ t3 silent run).batch
      (wqWhole C K chal D tF tJ t3 silent run) embP xin cms x π).det g = some v) :
    (chainBX t cms (xin x) π.salt π.rtreq (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
      (lessWhole C K chal D tF tJ t3) embP 0 .first π.roots π.plains).det g = some v := by
  rw [FlashVerify.Transcript.TieRide.chainBX_whole C K chal D tF tJ t3 silent run]
  exact h

end FlashVerify.Arm
