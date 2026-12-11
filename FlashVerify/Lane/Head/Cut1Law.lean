import FlashVerify.Contract.ArmCut
import FlashVerify.Serial.ClaimFrame
import FlashVerify.Lane.Head.K11Plan
import FlashVerify.Lane.Head.K6Stored

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chain 1's cut law carried across K11's and K6's steps (ruling 300, the `cut₁` match; head-6, 16 Nov 2026)

`cut₁`'s law cells are `claimRelD` (`Contract/ArmCut.lean:211`): the record in `firstRelHS (InvF ShapeOk RowsValid)`
beside a hist handle pinning a witness `w` whose declared coins encode to the run context's `decl` and whose hist
ties every stored form (`FormTie`) and the claim (`ClaimTie`). This file proves that K11's decision and K6's decision
(at the stored seat) carry that law: the new record is behind new core cells beside the SAME rest cells and the SAME
hist cells, with the SAME witness and hist.

* the record part: `FirstCoreH.rel1_frame` (rest kept: `K11Chunk.rest_of_decide`, `K6Stored.rest_of_k6Decided`;
  `InvF` kept: `K11Plan.invKept_invF`, `K6Stored.invKept6_invF`);
* `FormTie`: `InvFKeep.formTie_same` (the steps keep every form and slot: `sameForms_decide`, `sameForms_k6Decided`);
* `ClaimTie`: `ValueLaw.claimTie_frame` (L1, `Serial/ClaimFrame.lean`, Composition (4), ruling 312; landed with its
  first citer, Batch's `K9ShutDuty.shutDuty_frame`, at main `ac3a47fa`) under **`ClaimFrame I pl s s'`, a NAMED
  HYPOTHESIS**: the step leaves the claim fields alone. It discharges from the chain-1 instance's `ClaimView`
  (`frame_of_view`) once the instance and its `view` exist (owner Batch, ruling 312). If
  K11's merge or K6's claims write into that `view`, this is the wrong law for them and L3 (`ClaimStep`) is owed.

**First caller (ruling 216): none yet, owed by Head** — the step duty of K11's and K6's kinds once they are
restated on `cut₁`'s cells (head-handoff-7 §2 item 2(a)). Until then `claimRelD_k11`/`claimRelD_k6` are PROVED, NOT
WIRED; this file is a citer of `Serial/ClaimFrame.lean` (the second, after Batch's
`K9ShutDuty.shutDuty_frame`), not yet anyone's callee.

**Not done here:** Head's chunk cut cells are not yet `cut₁`'s layout (front cells, `CarryCutH` for RC-1's
`CarryCut R`, the run-context handle); and the non-vacuity witness (289). These two theorems are what that
restatement's step duty will cite.
-/

namespace FlashVerify.Lane.Head.Cut1Law

open FlashVerify.Contract
open FlashVerify.Contract.ArmCut (claimRelD)
open FlashVerify.Pilot
open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit (CoreHCut)
open FlashVerify.Lane.Head.FirstCoreH (coreHdl rel1_frame rel1_inv)
open FlashVerify.Lane.Head.InvFKeep (ShapeStable RowsStable formTie_same)
open VerifiableInference.Desc.First (S)
open Johnson.Desc.First.ForkMerge (HeadMergeP headMergeDecide)

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray} {encD : I.DeclC → ByteArray}

/-- **K11's decision carries chain 1's cut law**: new core cells holding the new erased core's handle, beside the
same rest and hist cells, with the same witness. -/
theorem claimRelD_k11 (hS : ShapeStable ShapeOk) (hR : RowsStable RowsValid) {mp : HeadMergeP}
    {rs : List Fmt.RoundView} {s s' : S} {R : Arm.RunCtx}
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    (hx : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R)
    (hd : headMergeDecide mp s (rs.map VerifiableInference.Desc.noDigest) = .ok s')
    (hcf : ClaimFrame I pl s s') (c' : CoreHCut (F P)) (hc : digestOf c'.coreH = coreHdl H s') :
    claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD ((c', x.1.2), x.2) s' R := by
  obtain ⟨hcore, w, hdecl, ⟨h, hft, hct⟩, habs⟩ := hx
  exact ⟨rel1_frame hcore (K11Chunk.rest_of_decide mp hd) c' hc
      (K11Plan.invKept_invF hS hR s s' rs (rel1_inv hcore) hd),
    w, hdecl, ⟨h, formTie_same (K11Plan.sameForms_decide hd) hft, claimTie_frame I pl hct hcf⟩, habs⟩

/-- **K6's decision carries chain 1's cut law** at the stored seat. -/
theorem claimRelD_k6 (sh : OnBytes.Model.Head.Shape) (iU3 : ℕ) (hS : ShapeStable ShapeOk)
    (hR : RowsStable RowsValid) {p : VerifiableInference.Desc.Kinds.Head.Par} {rs : List Fmt.RoundView}
    {s s' : S} {R : Arm.RunCtx}
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    (hx : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R)
    (hd : K6Chunk.K6Decided (VerifiableInference.Desc.Kinds.Head.seatAt sh iU3) p s rs s')
    (hcf : ClaimFrame I pl s s') (c' : CoreHCut (F P)) (hc : digestOf c'.coreH = coreHdl H s') :
    claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD ((c', x.1.2), x.2) s' R := by
  obtain ⟨hcore, w, hdecl, ⟨h, hft, hct⟩, habs⟩ := hx
  exact ⟨rel1_frame hcore (K6Stored.rest_of_k6Decided sh iU3 hd) c' hc
      (K6Stored.invKept6_invF sh iU3 hS hR s rs s' hd (rel1_inv hcore)),
    w, hdecl, ⟨h, formTie_same (K6Stored.sameForms_k6Decided sh iU3 hd) hft, claimTie_frame I pl hct hcf⟩, habs⟩

end FlashVerify.Lane.Head.Cut1Law
