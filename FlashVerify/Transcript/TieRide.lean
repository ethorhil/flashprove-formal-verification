import OnBytes.Maker.DrawsOfLine
import OnBytes.Maker.LessWhole
import Johnson.PV.KitArmsF
import FlashVerify.Transcript.Tie

/-!
# The transcript tie at the arguments the executable actually passes

Trace (upstream paths relative to upstream/FlashProve/lean): `executableVerifier`
→ `PV.Ride.verdictThe` → `rideOf` → `stepsFullAllAt` (Johnson/Goal/Tie/RunPureFull.lean:415)
→ `LPFD.Full.stepsFAt` (Johnson/Top/Fire/Code/Vals/FastFull.lean:270; family
`F := W4M.famPrepQ (prepF …) bk O …` = `famFQ … (prepF …)`, `famBound_eq` :242) → `fastStepsT`
(Johnson/PV/KitWholeF.lean:43) → `armBET` / `armTET` (Johnson/PV/KitArmsF.lean:74, 53; = `armBE`,
`armTE`, VerifyVFastStepsD.lean:66, 46) → `verifyWholeX` (OnBytes/Maker/LessWhole.lean:159) →
`verifyBSX` → `chainBX`. The proof file's chain runs at tag `onl`, over the WHOLE file's three
chains `chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ∅`, its lesser records
`lessWhole (ckP .two) K (chalP .two K) …`, embedding `id`, under F: not at a single chain
`up (SOf C (rds S))` / `famOf (PDS …)` as `TieExec.exec_draws` states, and not at `.link`/`famXPd`.

* `chainBX_whole`: that `chainBX` is `recomputeChain` at the file's wire record `wqWhole`.
* `verifyWholeX_det`: `verifyWholeX` under fixed g is a continuation at `recomputeChainOfProof`'s value.
* `chainBX_read`: under upstream `ReadL` (OnBytes/TypedOracleCompiler/Joined/K/RunsLineRead.lean, the
  hypotheses of `held_of_readL`), the chain's value is `glue a b e`, draws as the strict reader drew,
  work passes, `DrawsHeldA`.
* `armB_chain`, `armT_chain`: the two arms are a continuation at their `chainBX` value, with the exact
  arguments.
* `armB_read`: the proof arm under `ReadL` at its family; `armB_draws`: the same at `Fmt.oracle` with
  our `chainW` over each chain: the draws are `drawRound` of our verifier blocks.
* `strict_draws`: the strict reader `Fmt.readChainX` at `Fmt.HO Fmt.oracle` with our `chainW` over its
  rounds: its draws are `drawRound` of our blocks (via `readX_trace`, `tie_rows`, `tie_draws`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace OnBytes.Maker
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined

section
variable {I X : Type} {L : BatchProtocolWithLeafBody I X} (C : CK) (K : ℕ)
    (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD) {TF TJ T3 Xi : Type} (tF : TF)
    (tJ : TJ) (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

theorem _root_.FlashVerify.Transcript.TieRide.chainBX_whole (t : Tag) (cms : List (Dig 256))
    (x : Option X) (salt : Bits) (rtreq : Dig 256)
    (embP : PlainPart (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann →
      PlainPart (shapeOf L t) (TypedOracleCompiler.Compile.Batch.annOf L t))
    (i : ℕ) (ph : Phase 256) (rts : List (Dig 256)) (pls : Plains (chainsOf C D tF tJ t3).sh) :
    chainBX t cms x salt rtreq (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
        (lessWhole C K chal D tF tJ t3) embP i ph rts pls =
      recomputeChain t cms x salt rtreq (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
        (wqWhole C K chal D tF tJ t3 silent run).sh embP i ph rts pls := by
  rw [lessWhole_eq, chainBX_eq]
  rfl

/-- `verifyWholeX` under fixed oracle functions is a continuation applied to the value of its chain,
`recomputeChainOfProof` at the file's wire record `wqWhole`. -/
theorem _root_.FlashVerify.Transcript.TieRide.verifyWholeX_det (sMT sFS : ℕ) (t : Tag)
    (embS : (p : OPos (chainsOf C D tF tJ t3).sh) → OSym (chainsOf C D tF tJ t3).sh p → Body L)
    (embP : PlainPart (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann →
      PlainPart (shapeOf L t) (TypedOracleCompiler.Compile.Batch.annOf L t))
    (xin : Xi → Option X) (embE : SgX → Body L) (depthReq : ℕ) (cms : List (Dig 256)) (x : Xi)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch) (own : Leaves)
    (listed : List (oneExternalString (2 ^ D.a) SgX).Pos) :
    ∃ k : Option (Rho (chainsOf C D tF tJ t3).sh × RootsOfChain 256 (chainsOf C D tF tJ t3).sh ×
        Phase 256) → TypedOracleComputation 256 (K + 1) L Bool,
      ∀ g : Fam (typedOracleFamily 256 (K + 1) L),
      (verifyWholeX C K chal D tF tJ t3 silent run sMT sFS t embS embP xin embE depthReq cms x π
          own listed).det g =
        (k ((recomputeChainOfProof t (wholeDesc C D tF tJ t3 silent run).batch
          (wqWhole C K chal D tF tJ t3 silent run) embP xin cms x π).det g)).det g := by
  refine ⟨?k, fun g => ?_⟩
  swap
  unfold verifyWholeX verifyBSX
  rw [OComp.det_bind, FlashVerify.Transcript.TieRide.chainBX_whole C K chal D tF tJ t3 silent run]
  unfold recomputeChainOfProof
  generalize OComp.det g (recomputeChain t cms (xin x) π.salt π.rtreq (chainsOf C D tF tJ t3).sh
    (chainsOf C D tF tJ t3).ann (wqWhole C K chal D tF tJ t3 silent run).sh embP 0 Phase.first
    π.roots π.plains) = r
  rfl

-- #print axioms FlashVerify.Transcript.TieRide.verifyWholeX_det

/-- **The executable's chain replay over a whole file, from `ReadL`.** Under the hypotheses of
upstream `held_of_readL` (OnBytes/Maker/DrawsOfLine.lean), the chain replay `chainBX` that
`verifyWholeX` runs first (over the lesser records `lessWhole`) has the value `glue a b e` of the
three chains under g; its last phase holds the first chain's seal as read; the three stretches draw
what the strict reader drew (the shared one but for its seal's digest); all work tests pass; and
`DrawsHeldA` holds. -/
theorem _root_.FlashVerify.Transcript.TieRide.chainBX_read {t : Tag}
    (embP : PlainPart (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann →
      PlainPart (shapeOf L t) (TypedOracleCompiler.Compile.Batch.annOf L t))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (g : Fam (typedOracleFamily 256 (K + 1) L))
    (O : ByteArray → ByteArray) (rest : List (Dig 256)) (S₁ S₂ S₃ : Fmt.SpecX)
    (r : Proof.TailRead) (rs₁ : List Fmt.Round) (rS : Fmt.Round) (hO : ∀ s, (O s).size = 32)
    (hkit₁ : TypedOracleCompiler.Run.PQ.KitFits S₁.base.plan.field C K chal)
    (hkit₂ : TypedOracleCompiler.Run.PQ.KitFits S₂.base.plan.field C K chal)
    (hkit₃ : TypedOracleCompiler.Run.PQ.KitFits S₃.base.plan.field C K chal)
    (A : ReadL (L := L) (t := t) (C := C) (K := K) (rF := plainRS TF tF) (rJ := plainRS TJ tJ)
      (r3 := plainRS T3 t3) (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs D.ds₁) (ds₂ := toRDs D.ds₂)
      (ds₃ := toRDs D.ds₃) (D := wholeDesc C D tF tJ t3 silent run)
      (wqWhole C K chal D tF tJ t3 silent run) embP xin cms x π g O chal
      (wireSilent (K + 1) TF tF _) (wireSilent (K + 1) TJ tJ _) (wireSilent (K + 1) T3 t3 _)
      [] [] rest S₁ S₂ S₃ r.first.out r.shared.out r.second.out rs₁ rS) :
    ∃ (a : Out 256 (chainsOf C D tF tJ t3).c₁) (b : Out 256 (chainsOf C D tF tJ t3).c₂)
      (e : Out 256 (chainsOf C D tF tJ t3).c₃) (v' : Bits),
      (chainBX t cms (xin x) π.salt π.rtreq (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
          (lessWhole C K chal D tF tJ t3) embP 0 .first π.roots π.plains).det g =
        some (glue a b e) ∧
      (glue a b e).2.2 = .aft v' (bytesToDig (TypedOracleCompiler.Run.PQ.sealRead r.first.out)) ∧
      TypedOracleCompiler.Run.PQ.drawnSL C (toRDs D.ds₁) a.1.2 =
        (r.first.out.rounds.toList.take rs₁.length).map (·.drawn) ∧
      TypedOracleCompiler.Run.PQ.SameButSeal (TypedOracleCompiler.Run.PQ.drawnSL C (toRDs D.ds₂) b.1.2)
        (r.shared.out.rounds.toList.map (·.drawn)) ∧
      TypedOracleCompiler.Run.PQ.drawnSL C (toRDs D.ds₃) e.1.2 =
        r.second.out.rounds.toList.map (·.drawn) ∧
      TypedOracleCompiler.Run.PQ.passSL C (toRDs D.ds₁) a.1.2 = true ∧
      TypedOracleCompiler.Run.PQ.passSL C (toRDs D.ds₂) b.1.2 = true ∧
      TypedOracleCompiler.Run.PQ.passSL C (toRDs D.ds₃) e.1.2 = true ∧
      DrawsHeldA C D tF tJ t3 r (glue a b e).1 := by
  obtain ⟨a, b, e, v', -, -, -, EW, hph, -, -, -, d1, d2, d3, p1, p2, p3⟩ :=
    whole_line_read hO hkit₁ hkit₂ hkit₃ A
  obtain ⟨a', b', e', -, -, -, EW', -, H⟩ := held_of_readL C K chal D tF tJ t3 silent run embP xin
    cms x π g O rest S₁ S₂ S₃ r rs₁ rS hO hkit₁ hkit₂ hkit₃ A
  have hg : glue a b e = glue a' b' e' := Option.some.inj (EW.symm.trans EW')
  refine ⟨a, b, e, v', ?_, hph, d1, d2, d3, p1, p2, p3, by rw [hg]; exact H⟩
  rw [FlashVerify.Transcript.TieRide.chainBX_whole C K chal D tF tJ t3 silent run]
  exact EW

-- #print axioms FlashVerify.Transcript.TieRide.chainBX_read

end
end OnBytes.Maker

/-! ## At the arguments of the executable's two big arms (Johnson/PV/KitArmsF.lean) -/

namespace VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (bodyS SOf)
open Johnson.RunOne (ckPT ckPT_eq)

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull)
  (sT sB : Params.LinBindingShape) (early : X → X)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → PQ.View → Bool) (K salt : ℕ)

local notation "LKe" => linkProtocolOfRoundData (ckP _root_.Fmt.Fld.two) ds frS.P.T.a xs dec
local notation "ALe" => _root_.Run.Twin.allLo (SOf (ckP _root_.Fmt.Fld.two) ds)
local notation "LV" => LvOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "AT" => aTOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "CV" => carrierV LV (List Bool) AT ALe

/-- **The proof file's arm is a continuation applied to its chain replay**, and the chain replay is
`chainBX` at tag `onl`, commitments `e.cm :: e.cm :: codeA e.rcd.2`, instance
`some (some x, r₀, r₀)`, the proof string's salt, request root, roots and plain parts, over the
whole proof file's shape `chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ∅` and
its lesser records `lessWhole (ckP .two) K (chalP .two K) …`, embedding `id`, run under the family
F that the arm is given (at a run: `famFQ … (prepF …)`, FastFull.lean `armBAt`). -/
theorem _root_.FlashVerify.Transcript.TieRide.armB_chain (r₀ : (LV).Rec) (p : Params)
    (F : Fam (typedOracleFamily 256 (K + 1) CV)) (x : X) (e : EntryIn)
    (fB : FileIn) (πB : OneProtocolProof 256 (LV).bat) :
    ∃ k : Option (Rho (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
          ByteArray.empty).sh ×
        RootsOfChain 256 (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
          ByteArray.empty).sh × Phase 256) → TypedOracleComputation 256 (K + 1) CV Bool,
      armBET DK DP runK runP rK rP sB early ds xs dec K salt r₀ p F x e fB πB =
        (k ((chainBX Tag.onl (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2)
          ((fun a : X × RecFull => some (some a.1, r₀, r₀)) (x, e.rcd)) πB.salt πB.rtreq
          (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).sh
          (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).ann
          (lessWhole (ckP .two) K (chalP .two K) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
            ByteArray.empty) id 0 .first πB.roots πB.plains).det F)).det F := by
  refine ⟨?k, ?_⟩
  swap
  rw [armBET_eq]
  unfold armBE verifyWholeX verifyBSX
  rw [Rom.OComp.det_bind]
  generalize Rom.OComp.det F (chainBX Tag.onl (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2)
          ((fun a : X × RecFull => some (some a.1, r₀, r₀)) (x, e.rcd)) πB.salt πB.rtreq
          (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).sh
          (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).ann
          (lessWhole (ckP .two) K (chalP .two K) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
            ByteArray.empty) id 0 .first πB.roots πB.plains) = r
  rfl

-- #print axioms FlashVerify.Transcript.TieRide.armB_chain

/-- **The proof file's arm at its chain's value, from `ReadL`.** At the arguments of `armBET`, under
`ReadL` at the family F the arm runs under (and O's answers of 32 bytes, and the three chains' plans
over the field `two`, where upstream `kit_pull` gives the kit's fit): the arm's verdict is its
continuation at `some (glue a b e)`, the three chains' value; the stretches draw what the strict
reader drew; all work tests pass; `DrawsHeldA` holds. -/
theorem _root_.FlashVerify.Transcript.TieRide.armB_read (r₀ : (LV).Rec) (p : Params)
    (F : Fam (typedOracleFamily 256 (K + 1) CV)) (x : X) (e : EntryIn)
    (fB : FileIn) (πB : OneProtocolProof 256 (LV).bat)
    (O : ByteArray → ByteArray) (rest : List (Dig 256)) (S₁ S₂ S₃ : _root_.Fmt.SpecX)
    (r : Proof.TailRead) (rs₁ : List _root_.Fmt.Round) (rS : _root_.Fmt.Round)
    (hO : ∀ s, (O s).size = 32) (hf₁ : S₁.base.plan.field = .two)
    (hf₂ : S₂.base.plan.field = .two) (hf₃ : S₃.base.plan.field = .two)
    (A : TypedOracleCompiler.Joined.K.ReadL (L := CV) (t := Tag.onl) (C := ckP .two) (K := K)
      (rF := plainRS _ (front₀ rP)) (rJ := plainRS _ (join₀ rP)) (r3 := plainRS _ ByteArray.empty)
      (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (DP.at frS.P.T.a).ds₁)
      (ds₂ := toRDs (DP.at frS.P.T.a).ds₂) (ds₃ := toRDs (DP.at frS.P.T.a).ds₃)
      (D := wholeDesc (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silP runP)
      (wqWhole (ckP .two) K (chalP .two K) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty
        silP runP) id (fun a : X × RecFull => some (some a.1, r₀, r₀))
      (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB F O (chalP .two K)
      (wireSilent (K + 1) _ (front₀ rP) _) (wireSilent (K + 1) _ (join₀ rP) _)
      (wireSilent (K + 1) _ ByteArray.empty _)
      [] [] rest S₁ S₂ S₃ r.first.out r.shared.out r.second.out rs₁ rS) :
    ∃ (k : Option (Rho (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
          ByteArray.empty).sh ×
        RootsOfChain 256 (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
          ByteArray.empty).sh × Phase 256) → TypedOracleComputation 256 (K + 1) CV Bool)
      (a : TypedOracleCompiler.Joined.Out 256
        (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).c₁)
      (b : TypedOracleCompiler.Joined.Out 256
        (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).c₂)
      (e' : TypedOracleCompiler.Joined.Out 256
        (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).c₃),
      armBET DK DP runK runP rK rP sB early ds xs dec K salt r₀ p F x e fB πB =
        (k (some (TypedOracleCompiler.Joined.glue a b e'))).det F ∧
      TypedOracleCompiler.Run.PQ.drawnSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₁) a.1.2 =
        (r.first.out.rounds.toList.take rs₁.length).map (·.drawn) ∧
      TypedOracleCompiler.Run.PQ.SameButSeal
        (TypedOracleCompiler.Run.PQ.drawnSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₂) b.1.2)
        (r.shared.out.rounds.toList.map (·.drawn)) ∧
      TypedOracleCompiler.Run.PQ.drawnSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₃) e'.1.2 =
        r.second.out.rounds.toList.map (·.drawn) ∧
      TypedOracleCompiler.Run.PQ.passSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₁) a.1.2 = true ∧
      TypedOracleCompiler.Run.PQ.passSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₂) b.1.2 = true ∧
      TypedOracleCompiler.Run.PQ.passSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₃) e'.1.2 = true ∧
      DrawsHeldA (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty r
        (TypedOracleCompiler.Joined.glue a b e').1 := by
  have hk : ∀ S : _root_.Fmt.SpecX, S.base.plan.field = .two →
      TypedOracleCompiler.Run.PQ.KitFits S.base.plan.field (ckP .two) K (chalP .two K) := by
    intro S hS
    rw [hS]
    exact _root_.Run.PQ.kit_pull .two K
  obtain ⟨k, hkB⟩ := FlashVerify.Transcript.TieRide.armB_chain DK DP runK runP rK rP sB early ds xs
    dec K salt r₀ p F x e fB πB
  obtain ⟨a, b, e', v', hc, -, d1, d2, d3, p1, p2, p3, H⟩ :=
    FlashVerify.Transcript.TieRide.chainBX_read (L := CV) (t := Tag.onl) (ckP .two) K (chalP .two K)
      (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silP runP id
      (fun a : X × RecFull => some (some a.1, r₀, r₀))
      (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB F O rest S₁ S₂ S₃ r
      rs₁ rS hO (hk S₁ hf₁) (hk S₂ hf₂) (hk S₃ hf₃) A
  refine ⟨k, a, b, e', ?_, d1, d2, d3, p1, p2, p3, H⟩
  rw [hkB]
  exact congrArg (fun z => (k z).det F) hc

-- #print axioms FlashVerify.Transcript.TieRide.armB_read

/-- **The key file's arm is a continuation applied to its chain replay**: `chainBX` at tag `test`,
commitments `cm :: codeA rcd.2`, no instance, over the whole key file's shape
`chainsOf (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ∅` and its lesser records. -/
theorem _root_.FlashVerify.Transcript.TieRide.armT_chain (p : Params)
    (F : Fam (typedOracleFamily 256 (K + 1) CV)) (cm : Dig 256) (rcd : RecFull)
    (fT : FileIn) (πT : OneProtocolProof 256 (batTV LV AT)) :
    ∃ k : Option (Rho (chainsOf (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK)
          ByteArray.empty).sh ×
        RootsOfChain 256 (chainsOf (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK)
          ByteArray.empty).sh × Phase 256) → TypedOracleComputation 256 (K + 1) CV Bool,
      armTET DK DP runK runP rK rP sT sB early ds xs dec K salt p F cm rcd fT πT =
        (k ((chainBX Tag.test (cm :: codeA (v := frS.P.v) (s := 1) rcd.2) none πT.salt πT.rtreq
          (chainsOf (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty).sh
          (chainsOf (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty).ann
          (lessWhole (ckP .two) K (chalP .two K) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK)
            ByteArray.empty) id 0 .first πT.roots πT.plains).det F)).det F := by
  refine ⟨?k, ?_⟩
  swap
  rw [armTET_eq]
  unfold armTE verifyWholeX verifyBSX
  rw [Rom.OComp.det_bind]
  generalize Rom.OComp.det F (chainBX Tag.test (cm :: codeA (v := frS.P.v) (s := 1) rcd.2) none
          πT.salt πT.rtreq
          (chainsOf (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty).sh
          (chainsOf (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty).ann
          (lessWhole (ckP .two) K (chalP .two K) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK)
            ByteArray.empty) id 0 .first πT.roots πT.plains) = r
  rfl

-- #print axioms FlashVerify.Transcript.TieRide.armT_chain

end VerifiableInference.OnPublicFiles.SlotsBehindCutD

/-! ## The strict reader's draws are `drawRound` of our chain's verifier blocks -/

namespace FlashVerify.Transcript.TieRide
open FlashVerify.Transcript.Tie FlashVerify.Transcript.Rounds

/-- The lenient rows, the work tests, the circuit inputs and the domain facts read a round's output
through its message and nonce alone. -/
theorem same_rounds (h : _root_.Run.HId) : ∀ (rs : List Fmt.Round) (ros ros' : List Fmt.RoundOut)
    (c : Fmt.Chain),
    List.Forall₂ (fun a b : Fmt.RoundOut => a.msg = b.msg ∧ a.nonce = b.nonce) ros ros' →
    roundsOf rs ros = roundsOf rs ros' ∧ rowsL h rs ros c = rowsL h rs ros' c ∧
      _root_.Run.PQ.passL h rs ros c = _root_.Run.PQ.passL h rs ros' c ∧
      (DomL rs ros c ↔ DomL rs ros' c)
  | [], _, _, _, hf => by cases hf <;> exact ⟨rfl, rfl, rfl, Iff.rfl⟩
  | _ :: _, [], [], _, .nil => ⟨rfl, rfl, rfl, Iff.rfl⟩
  | r :: rs, a :: ros, b :: ros', c, .cons ⟨hm, hn⟩ hf => by
      have hx : ∀ h' : _root_.Run.HId, _root_.Run.PQ.nextOf h' c r a = _root_.Run.PQ.nextOf h' c r b := by
        intro h'
        simp only [_root_.Run.PQ.nextOf, _root_.Run.PQ.rowBs, hm, hn]
      have hb : _root_.Run.PQ.rowBs h c r a = _root_.Run.PQ.rowBs h c r b := by
        simp only [_root_.Run.PQ.rowBs, hm, hn]
      obtain ⟨e1, -, -, e4⟩ := same_rounds h rs ros ros' (_root_.Run.PQ.nextOf Fmt.formatHash c r a) hf
      obtain ⟨-, e2, e3, -⟩ := same_rounds h rs ros ros' (_root_.Run.PQ.nextOf h c r a) hf
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [roundsOf, hm, hn, e1]
      · simp only [rowsL, hb, ← hx h, e2]
      · simp only [_root_.Run.PQ.passL, hb, ← hx h, e3]
      · simp only [DomL, hm, ← hx Fmt.formatHash, e4]

theorem map_drawn : ∀ (ros ros' : List Fmt.RoundOut),
    List.Forall₂ TypedOracleCompiler.Run.PQ.Same5 ros ros' → ros.map (·.drawn) = ros'.map (·.drawn)
  | [], [], .nil => rfl
  | _ :: ros, _ :: ros', .cons h hf => by
      simp only [List.map_cons, h.2.2.2.1, map_drawn ros ros' hf]

/-- **The strict reader's draws from our chain.** If the strict chain reader `Fmt.readChainX` at the
realised oracle reads a chain o, and our chain `chainW` over o's rounds (from o's first value)
returns `some (cf, vbs)` on the hash's domain, then o's rounds drew `drawRound` of the rows of our
verifier blocks `vbs`, and every round's work test passes. -/
theorem strict_draws (S : Fmt.SpecX) (seen : Fmt.Seen) (b : ByteArray) (i : ℕ) (o : Fmt.ChainOut)
    (j : ℕ) (e : Fmt.readChainX (m := Id) (Fmt.HO Fmt.oracle) S seen b i = some (o, j))
    (hD : DomL S.base.rounds o.rounds.toList ⟨S.base.label, o.rho0, 0⟩)
    (cf : Fmt.Chain) (vbs : List (Array ByteArray))
    (hc : chainW ⟨S.base.label, o.rho0, 0⟩ (roundsOf S.base.rounds o.rounds.toList) =
      some (cf, vbs)) :
    o.rounds.toList.map (·.drawn) = List.zipWith
        (fun r vb => Fmt.drawRound S.base.plan.field r.entry r.kind (Fmt.rowOf vb)) S.base.rounds vbs ∧
      _root_.Run.PQ.passL (Fmt.HO Fmt.oracle) S.base.rounds o.rounds.toList
        ⟨S.base.label, o.rho0, 0⟩ = true := by
  obtain ⟨-, -, rc, ho, ht, -, -⟩ := OnBytes.Tie.readX_trace (Fmt.HO Fmt.oracle) S seen b i o j e
  have hs := TypedOracleCompiler.Run.PQ.same5_strip_joined rc
  rw [← ho] at hs
  have hmn : List.Forall₂ (fun a b : Fmt.RoundOut => a.msg = b.msg ∧ a.nonce = b.nonce)
      (rc.map fun p => _root_.Run.PQ.stripR p.1) o.rounds.toList :=
    List.Forall₂.imp (fun _ _ h => ⟨h.1, h.2.2.1⟩) hs
  obtain ⟨e1, e2, e3, e4⟩ := same_rounds (Fmt.HO Fmt.oracle) S.base.rounds _ _
    ⟨S.base.label, o.rho0, 0⟩ hmn
  have hlen : S.base.rounds.length = (rc.map fun p => _root_.Run.PQ.stripR p.1).length := by
    rw [hs.length_eq, OnBytes.Maker.rounds_length _ S seen b i o j e]
  obtain ⟨hr, hp⟩ := tie_rows _ _ _ _ _ hlen (e4.2 hD) (by rw [e1]; exact hc)
  refine ⟨?_, by rw [← e3]; exact hp⟩
  rw [← map_drawn _ _ hs, tie_draws _ _ _ _ _ ht, hr]

-- #print axioms FlashVerify.Transcript.TieRide.strict_draws

end FlashVerify.Transcript.TieRide

namespace VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (bodyS SOf)
open Johnson.RunOne (ckPT ckPT_eq)

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull)
  (sT sB : Params.LinBindingShape) (early : X → X)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → PQ.View → Bool) (K salt : ℕ)

local notation "LKe" => linkProtocolOfRoundData (ckP _root_.Fmt.Fld.two) ds frS.P.T.a xs dec
local notation "ALe" => _root_.Run.Twin.allLo (SOf (ckP _root_.Fmt.Fld.two) ds)
local notation "LV" => LvOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "AT" => aTOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "CV" => carrierV LV (List Bool) AT ALe

/-- **The proof file's arm draws from our chains' verifier blocks.** `armB_read` at the realised
oracle `Fmt.oracle`, with, for each of the file's three chains as the strict reader read it, our
chain `chainW` over its rounds returning `some (cfᵢ, vbsᵢ)` on the hash's domain: the arm's verdict
is its continuation at the three chains' value, and the stretches drew `drawRound` of the rows of
our verifier blocks (the first chain without its seal, the shared one but for its seal's digest). -/
theorem _root_.FlashVerify.Transcript.TieRide.armB_draws (r₀ : (LV).Rec) (p : Params)
    (F : Fam (typedOracleFamily 256 (K + 1) CV)) (x : X) (e : EntryIn)
    (fB : FileIn) (πB : OneProtocolProof 256 (LV).bat)
    (rest : List (Dig 256)) (S₁ S₂ S₃ : _root_.Fmt.SpecX)
    (r : Proof.TailRead) (rs₁ : List _root_.Fmt.Round) (rS : _root_.Fmt.Round)
    (hf₁ : S₁.base.plan.field = .two)
    (hf₂ : S₂.base.plan.field = .two) (hf₃ : S₃.base.plan.field = .two)
    (A : TypedOracleCompiler.Joined.K.ReadL (L := CV) (t := Tag.onl) (C := ckP .two) (K := K)
      (rF := plainRS _ (front₀ rP)) (rJ := plainRS _ (join₀ rP)) (r3 := plainRS _ ByteArray.empty)
      (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (DP.at frS.P.T.a).ds₁)
      (ds₂ := toRDs (DP.at frS.P.T.a).ds₂) (ds₃ := toRDs (DP.at frS.P.T.a).ds₃)
      (D := wholeDesc (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silP runP)
      (wqWhole (ckP .two) K (chalP .two K) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty
        silP runP) id (fun a : X × RecFull => some (some a.1, r₀, r₀))
      (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB F _root_.Fmt.oracle
      (chalP .two K)
      (wireSilent (K + 1) _ (front₀ rP) _) (wireSilent (K + 1) _ (join₀ rP) _)
      (wireSilent (K + 1) _ ByteArray.empty _)
      [] [] rest S₁ S₂ S₃ r.first.out r.shared.out r.second.out rs₁ rS)
    (cf₁ cf₂ cf₃ : _root_.Fmt.Chain) (vbs₁ vbs₂ vbs₃ : List (Array ByteArray))
    (hD₁ : FlashVerify.Transcript.Tie.DomL S₁.base.rounds r.first.out.rounds.toList
      ⟨S₁.base.label, r.first.out.rho0, 0⟩)
    (hc₁ : FlashVerify.Transcript.Rounds.chainW ⟨S₁.base.label, r.first.out.rho0, 0⟩
      (FlashVerify.Transcript.Tie.roundsOf S₁.base.rounds r.first.out.rounds.toList) = some (cf₁, vbs₁))
    (hD₂ : FlashVerify.Transcript.Tie.DomL S₂.base.rounds r.shared.out.rounds.toList
      ⟨S₂.base.label, r.shared.out.rho0, 0⟩)
    (hc₂ : FlashVerify.Transcript.Rounds.chainW ⟨S₂.base.label, r.shared.out.rho0, 0⟩
      (FlashVerify.Transcript.Tie.roundsOf S₂.base.rounds r.shared.out.rounds.toList) = some (cf₂, vbs₂))
    (hD₃ : FlashVerify.Transcript.Tie.DomL S₃.base.rounds r.second.out.rounds.toList
      ⟨S₃.base.label, r.second.out.rho0, 0⟩)
    (hc₃ : FlashVerify.Transcript.Rounds.chainW ⟨S₃.base.label, r.second.out.rho0, 0⟩
      (FlashVerify.Transcript.Tie.roundsOf S₃.base.rounds r.second.out.rounds.toList) = some (cf₃, vbs₃)) :
    ∃ (k : Option (Rho (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
          ByteArray.empty).sh ×
        RootsOfChain 256 (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
          ByteArray.empty).sh × Phase 256) → TypedOracleComputation 256 (K + 1) CV Bool)
      (a : TypedOracleCompiler.Joined.Out 256
        (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).c₁)
      (b : TypedOracleCompiler.Joined.Out 256
        (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).c₂)
      (e' : TypedOracleCompiler.Joined.Out 256
        (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty).c₃),
      armBET DK DP runK runP rK rP sB early ds xs dec K salt r₀ p F x e fB πB =
        (k (some (TypedOracleCompiler.Joined.glue a b e'))).det F ∧
      TypedOracleCompiler.Run.PQ.drawnSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₁) a.1.2 =
        (List.zipWith (fun r vb => _root_.Fmt.drawRound S₁.base.plan.field r.entry r.kind
          (_root_.Fmt.rowOf vb)) S₁.base.rounds vbs₁).take rs₁.length ∧
      TypedOracleCompiler.Run.PQ.SameButSeal
        (TypedOracleCompiler.Run.PQ.drawnSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₂) b.1.2)
        (List.zipWith (fun r vb => _root_.Fmt.drawRound S₂.base.plan.field r.entry r.kind
          (_root_.Fmt.rowOf vb)) S₂.base.rounds vbs₂) ∧
      TypedOracleCompiler.Run.PQ.drawnSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₃) e'.1.2 =
        List.zipWith (fun r vb => _root_.Fmt.drawRound S₃.base.plan.field r.entry r.kind
          (_root_.Fmt.rowOf vb)) S₃.base.rounds vbs₃ ∧
      TypedOracleCompiler.Run.PQ.passSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₁) a.1.2 = true ∧
      TypedOracleCompiler.Run.PQ.passSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₂) b.1.2 = true ∧
      TypedOracleCompiler.Run.PQ.passSL (ckP .two) (toRDs (DP.at frS.P.T.a).ds₃) e'.1.2 = true ∧
      DrawsHeldA (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty r
        (TypedOracleCompiler.Joined.glue a b e').1 := by
  obtain ⟨k, a, b, e', hv, d1, d2, d3, p1, p2, p3, H⟩ :=
    FlashVerify.Transcript.TieRide.armB_read DK DP runK runP rK rP sB early ds xs dec K salt r₀ p F x
      e fB πB _root_.Fmt.oracle rest S₁ S₂ S₃ r rs₁ rS _root_.Fmt.size_oracle hf₁ hf₂ hf₃ A
  obtain ⟨sn₁, b₁, i₁, j₁, e₁⟩ := A.read₁
  obtain ⟨sn₂, b₂, i₂, j₂, e₂⟩ := A.read₂
  obtain ⟨sn₃, b₃, i₃, j₃, e₃⟩ := A.read₃
  have g₁ := (FlashVerify.Transcript.TieRide.strict_draws S₁ sn₁ b₁ i₁ _ j₁ e₁ hD₁ cf₁ vbs₁ hc₁).1
  have g₂ := (FlashVerify.Transcript.TieRide.strict_draws S₂ sn₂ b₂ i₂ _ j₂ e₂ hD₂ cf₂ vbs₂ hc₂).1
  have g₃ := (FlashVerify.Transcript.TieRide.strict_draws S₃ sn₃ b₃ i₃ _ j₃ e₃ hD₃ cf₃ vbs₃ hc₃).1
  refine ⟨k, a, b, e', hv, ?_, ?_, ?_, p1, p2, p3, H⟩
  · rw [d1, ← g₁, List.map_take]
  · rw [← g₂]; exact d2
  · rw [d3, g₃]

-- #print axioms FlashVerify.Transcript.TieRide.armB_draws

end VerifiableInference.OnPublicFiles.SlotsBehindCutD
