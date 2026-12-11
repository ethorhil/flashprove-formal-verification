import FlashVerify.Transcript.TieRide

/-!
# Arm ties, piece A1: the proof/key arms' verifier as its six checks

`verifyBSX` (OnBytes/TypedOracleCompiler/Compile/Batch/LessWire.lean), which `verifyWholeX` is, and
so the proof arm `armBE` and the key arm `armTE`, decides by six checks in order, at fixed oracle
functions `g`:
1. the chain replay `chainBX` returns `some (ρ, rts, ph)`;
2. `strictBBX` (salt length, roots count, strict openings, slot range, empty path/rsalt);
3. `forestsOfX` returns the forests `Fs`, at most `nOpen` openings, each well formed and not deeper
   than `maxDepth`;
4. `runForests Fs (readsF Fs)` (Merkle);
5. `reqPart depthReq π ph` (the request tree);
6. `Q.loc.accept x ext (mkTrX …)` (the description's decision on the views).

`verifyBSX_of_parts`: the six give `true`. No premise; by unfolding (`OComp.det_bind`).
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop Rom
open _root_.Compile
open _root_.Iop hiding BatchProtocol

variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- **A1. `verifyBSX` from its six checks.** -/
theorem verifyBSX_of_parts (sMT sFS : ℕ) (t : Tag) {Y : Type} {E : ExtSpec}
    (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E) (nOpen maxDepth : ℕ)
    (embS : (p : OPos Q.loc.shape) → OSym Q.loc.shape p → Body L)
    (embP : PlainPart Q.loc.shape Q.ann → PlainPart (shapeOf L t) (annOf L t)) (xin : Y → Option X)
    (embE : E.Sym → Body L) (depthReq : ℕ) (cms : List (Dig lam)) (x : Y)
    (π : OneProtocolProof lam Q) (own : Leaves) (listed : List E.Pos)
    (mkRd : Y → Rho Q.loc.shape → Plains Q.loc.shape → Leaves)
    (mkRdE : Y → Rho Q.loc.shape → List E.Pos) (g : Fam (typedOracleFamily lam K L))
    (ρ : Rho Q.loc.shape) (rts : RootsOfChain lam Q.loc.shape) (ph : Phase lam)
    (Fs : List (Forest lam L))
    (h1 : (chainBX t cms (xin x) π.salt π.rtreq Q.loc.shape Q.ann sl embP 0 .first π.roots
      π.plains).det g = some (ρ, rts, ph))
    (h2 : strictBBX sMT sFS Q sl wl depthReq π own listed
      (mkRd x ρ (effPlains Q.loc.shape Q.ann rts π.plains)) (mkRdE x ρ) rts ph = true)
    (h3 : forestsOfX Q sl wl embS embE cms π (mkRd x ρ (effPlains Q.loc.shape Q.ann rts π.plains))
      (mkRdE x ρ) rts = some Fs)
    (h3n : (flatF Fs).length ≤ nOpen)
    (h3w : (flatF Fs).all (fun c => c.wellFormed && decide (c.depth ≤ maxDepth)) = true)
    (h4 : (runForests (K := K) Fs (readsF Fs)).det g = true)
    (h5 : (reqPart (K := K) (L := L) depthReq π ph).det g = true)
    (h6 : Q.loc.accept x (wl.build fun p => (π.ext p).map Opening.sym)
      (mkTrX Q.loc.shape Q.ann sl rts π.plains ρ π.opens) = true) :
    (verifyBSX sMT sFS t Q sl wl nOpen maxDepth embS embP xin embE depthReq cms x π own listed
      mkRd mkRdE).det g = true := by
  unfold verifyBSX
  rw [OComp.det_bind, h1]
  simp only [h2, if_true]
  unfold afterBOX
  rw [h3]
  simp only [h3n, h3w, and_self, if_true]
  unfold afterFX
  rw [OComp.det_bind, h4, OComp.det_bind, h5]
  simp only [h6, Bool.and_self]
  rfl

end FlashVerify.Arm
