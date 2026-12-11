import FlashVerify.Front.PublicFiles

/-!
# Step 4.4: the non-arm results of `fastSteps`, as the functions the circuit must check

`stepsOf ℓ Z O …` (`Boundary.lean`) is `rideOf`'s one call of `stepsFullAllAt`; its twelve Bools
are computed by `fastStepsT` (Johnson/PV/KitWholeF.lean:43) in a fixed gate order. This file reads
off, **for any files `Z`, oracle `O` and lets `ℓ`** (the pitfall: never at the stored literals), what
each non-arm Bool is:

* `buildOk = (Flat.buildReq (prompt, output) aux).isSome` (`front_of`). At the stored shape
  (`promptLen`, `outputLen`) the builder takes exactly the token lists below the vocabulary
  (`buildOk_iff`): **the circuit's check is `token < V` on every prompt, output and further token**
  (Q3: no other range check; this one is the verifier's own instance test).
* `encOk = (encF c cm rcd).isSome` once `buildOk`.
* `idOk = decide (hashOf O code = commitment)` once a code exists; and the code's hash is one call
  of `O` at a fixed string (`idHash_eq`): `bytesToDig (O (Fmt.oStr 0 179 0 0 zero32 (idBytesS k)))`
  where `k = idKeyF c cm rcd` spells `c`, `cm` and the record. **That is "the key's code hashes to
  the commitment" as one BLAKE2b chain** (`FormatChain.formatHash_chain` shape, number 179).
* `laidT`, `laidL`, `laidB` = the three typed proofs are laid (`piTE`, `piLE`, `piBE` are `some`)
  once `idOk`; `num = numCopy copy πB.plains`, `seed0`/`seedJ` = the seed tests, once all three are
  laid (`laid_of`, `num_of`).
-/

/-! ## The gates of `fastStepsT`, at abstract arguments (small terms) -/

namespace VerifiableInference.OnPublicFiles.SlotsBehindCutD.Gates
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (bodyS SOf)
open VerifiableInference.OnPublicFiles.SlotsBehindCutD

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull)
  (sT sB : Params.LinBindingShape) (early : X → X)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → PQ.View → Bool) (K salt : ℕ)

set_option quotPrecheck false in
local notation "LKe" => linkProtocolOfRoundData (ckP _root_.Fmt.Fld.two) ds frS.P.T.a xs dec
set_option quotPrecheck false in
local notation "ALe" => _root_.Run.Twin.allLo (SOf (ckP _root_.Fmt.Fld.two) ds)
set_option quotPrecheck false in
local notation "LV" => LvOf DK DP runK runP rK rP sB.logLeaves early LKe
set_option quotPrecheck false in
local notation "AT" => aTOf DK DP runK runP rK rP sB.logLeaves early LKe
set_option quotPrecheck false in
local notation "CV" => carrierV LV (List Bool) AT ALe

/-- **The first three gates**: `buildOk` is the builder's answer; past it `encOk` is the code's
existence; past both `idOk` is the hash test. -/
theorem _root_.FlashVerify.Front.Gates.fastStepsT_front (t : Tag) (cfg : List (Dig 256)) (shape : Bits)
    (pl0 pl1 : PlainPart (shapeOf CV t) (annOf CV t))
    (num : ℕ → Plains (LV).bat.loc.shape → Bool) (seed : (Fin (K + 1) → Dig 256) → (LV).Seed)
    (r₀ : (LV).Rec) (p : Params) (F : Fam (typedOracleFamily 256 (K + 1) CV))
    (enc : KeyRootV 256 LV → Option ZKCP.Str)
    (build : List Token × List Token → List Token → Option X)
    (hash : Hash) (commitment : Commitment) (prompt output aux : List Token) (cm : Dig 256)
    (rcd : RecFull) (copy : ℕ) (fT : FileIn) (e : EntryIn) (fB : FileIn) {s : FastSteps}
    (h : fastStepsT DK DP runK runP rK rP sT sB early ds xs dec K salt t cfg shape pl0 pl1 num seed
      r₀ p F enc build hash commitment prompt output aux cm rcd copy fT e fB = s) :
    s.buildOk = (build (prompt, output) aux).isSome ∧
    (s.buildOk = true → s.encOk = (enc ⟨cm, rcd⟩).isSome) ∧
    (∀ code, enc ⟨cm, rcd⟩ = some code → s.buildOk = true →
      s.idOk = decide (hash code = commitment)) := by
  subst h
  unfold fastStepsT
  cases hb : build (prompt, output) aux with
  | none =>
    exact ⟨rfl, fun h => absurd h Bool.false_ne_true, fun _ _ h => absurd h Bool.false_ne_true⟩
  | some x =>
    cases he : enc ⟨cm, rcd⟩ with
    | none => exact ⟨rfl, fun _ => rfl, fun _ h _ => by cases h⟩
    | some code =>
      refine ⟨?_, fun _ => ?_, fun code' hc _ => ?_⟩
      · by_cases hh : hash code = commitment
        · simp only [if_pos hh]; split <;> rfl
        · simp only [if_neg hh] <;> rfl
      · by_cases hh : hash code = commitment
        · simp only [if_pos hh]; split <;> rfl
        · simp only [if_neg hh] <;> rfl
      · cases hc
        by_cases hh : hash code = commitment
        · simp only [if_pos hh, decide_eq_true hh]; split <;> rfl
        · simp only [if_neg hh, decide_eq_false hh] <;> rfl

/-- **The later gates**: past the hash test, the three `laid` Bools are the three typed proofs'
existence; where all three are laid, `num` is the copy test on the proof file's plain parts and
`seed0`, `seedJ` are the two seed tests at the family `F`. -/
theorem _root_.FlashVerify.Front.Gates.fastStepsT_laid (t : Tag) (cfg : List (Dig 256)) (shape : Bits)
    (pl0 pl1 : PlainPart (shapeOf CV t) (annOf CV t))
    (num : ℕ → Plains (LV).bat.loc.shape → Bool) (seed : (Fin (K + 1) → Dig 256) → (LV).Seed)
    (r₀ : (LV).Rec) (p : Params) (F : Fam (typedOracleFamily 256 (K + 1) CV))
    (enc : KeyRootV 256 LV → Option ZKCP.Str)
    (build : List Token × List Token → List Token → Option X)
    (hash : Hash) (commitment : Commitment) (prompt output aux : List Token) (cm : Dig 256)
    (rcd : RecFull) (copy : ℕ) (fT : FileIn) (e : EntryIn) (fB : FileIn) {s : FastSteps}
    (h : fastStepsT DK DP runK runP rK rP sT sB early ds xs dec K salt t cfg shape pl0 pl1 num seed
      r₀ p F enc build hash commitment prompt output aux cm rcd copy fT e fB = s)
    (hid : s.idOk = true) :
    s.laidT = (piTE DK DP runK runP rK rP sT sB early ds xs dec fT).isSome ∧
    s.laidL = (piLE DK DP runK runP rK rP sB early ds xs dec e).isSome ∧
    s.laidB = (piBE DK DP runK runP rK rP sB early ds xs dec fB).isSome ∧
    ∀ πT πL πB, piTE DK DP runK runP rK rP sT sB early ds xs dec fT = some πT →
      piLE DK DP runK runP rK rP sB early ds xs dec e = some πL →
      piBE DK DP runK runP rK rP sB early ds xs dec fB = some πB →
      s.num = num copy πB.plains ∧
      s.seed0 = (seedE DK DP runK runP rK rP sB early ds xs dec K t cfg shape pl0 pl1 seed cm
        rcd.1).det F ∧
      s.seedJ = (seedE DK DP runK runP rK rP sB early ds xs dec K t cfg shape pl0 pl1 seed e.cm
        e.rcd.1).det F := by
  subst h
  unfold fastStepsT at hid ⊢
  cases hb : build (prompt, output) aux with
  | none => simp only [hb] at hid; cases hid
  | some x =>
    simp only [hb] at hid ⊢
    cases he : enc ⟨cm, rcd⟩ with
    | none => simp only [he] at hid; cases hid
    | some code =>
      simp only [he] at hid ⊢
      by_cases hh : hash code = commitment
      · simp only [if_pos hh] at hid ⊢
        cases ha : piTE DK DP runK runP rK rP sT sB early ds xs dec fT <;>
        cases hl : piLE DK DP runK runP rK rP sB early ds xs dec e <;>
        cases hp : piBE DK DP runK runP rK rP sB early ds xs dec fB <;>
        simp
      · simp only [if_neg hh] at hid; cases hid

end VerifiableInference.OnPublicFiles.SlotsBehindCutD.Gates

set_option maxRecDepth 40000

namespace FlashVerify.Front

open FlashVerify.Contract
open VerifierAndGoals (PublicFiles storedPublicFiles asDescriptionFiles)
open VerifiableInference (Commitment Token)
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (FastSteps FileIn EntryIn)
open OnBytes.Flat (RecFull)

section Generic

variable (ℓ : PV.Ride.Lets) (Z : PublicFiles) (O : ByteArray → ByteArray)

/-- The key's identity record that `encF` codes (Johnson/Top/Fire/Code/Vals/EncId.lean:53). -/
def idKeyF (c cm : Iop.Dig 256) (rcd : RecFull) : OnBytes.Tie.IdKeyS :=
  ⟨(PV.EncId.shapeF, _root_.Run.digToBytes c,
      ⟨_root_.Run.digToBytes cm, OnBytes.K.IdTable.spellAns OnBytes.Slice.frS.P.v 1 rcd.2⟩),
    OnBytes.K.IdTable.spellSeed 29 1 rcd.1, []⟩

theorem encF_eq (c cm : Iop.Dig 256) (rcd : RecFull) :
    PV.EncId.encF c cm rcd = OnBytes.Tie.idCodeS (idKeyF c cm rcd) := rfl

/-- **The code's hash is one oracle call at a fixed-length string** (number 179). -/
theorem idHash_eq (c cm : Iop.Dig 256) (rcd : RecFull) (code : ZKCP.Str)
    (h : PV.EncId.encF c cm rcd = some code) :
    VerifiableInference.OnPublicFiles.hashOf O code =
      _root_.Run.bytesToDig (O (_root_.Fmt.oStr 0 179 0 0 _root_.Fmt.zero32
        (OnBytes.Tie.idBytesS (idKeyF c cm rcd)))) := by
  rw [encF_eq] at h
  unfold OnBytes.Tie.idCodeS at h
  split at h
  · cases h
    exact PV.Head.hashOf_oStr O 179 0 0 _ _
  · cases h

/-- **The same at `stepsFAt`**, every argument abstract. -/
theorem stepsFAt_front {G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP}
    {O : ByteArray → ByteArray} {commitment : Commitment} {prompt output aux : List Token}
    {cm rcd copy fT e fB} {s : FastSteps}
    (h : LPFD.Full.stepsFAt G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O commitment
      prompt output aux cm rcd copy fT e fB = s) :
    s.buildOk = (VerifiableInference.OnPublicFiles.Flat.buildReq (prompt, output) aux).isSome ∧
    (s.buildOk = true → s.encOk = (PV.EncId.encF (_root_.Run.bytesToDig c) cm rcd).isSome) ∧
    (∀ code, PV.EncId.encF (_root_.Run.bytesToDig c) cm rcd = some code → s.buildOk = true →
      s.idOk = decide (VerifiableInference.OnPublicFiles.hashOf O code = commitment)) := by
  unfold LPFD.Full.stepsFAt at h
  dsimp only at h
  exact FlashVerify.Front.Gates.fastStepsT_front
    (enc := fun k => PV.EncId.encF (_root_.Run.bytesToDig c) k.cm k.rcd)
    (build := VerifiableInference.OnPublicFiles.Flat.buildReq)
    (hash := VerifiableInference.OnPublicFiles.hashOf O) (commitment := commitment)
    (prompt := prompt) (output := output) (aux := aux) (cm := cm) (rcd := rcd) (h := h) ..

/-- **The front gates of the twelve results**, read off `stepsOf` (by `Front.Gates.fastStepsT_front`). -/
theorem front_of {commitment : Commitment} {prompt output aux : List Token} {cm : Iop.Dig 256}
    {rcd : RecFull} {copy : ℕ} {fT : FileIn} {e : EntryIn} {fB : FileIn} {s : FastSteps}
    (h : stepsOf ℓ Z O commitment prompt output aux cm rcd copy fT e fB = some s) :
    s.buildOk = (VerifiableInference.OnPublicFiles.Flat.buildReq (prompt, output) aux).isSome ∧
    (s.buildOk = true →
      s.encOk = (PV.EncId.encF (_root_.Run.bytesToDig (cOf Z O)) cm rcd).isSome) ∧
    (∀ code, PV.EncId.encF (_root_.Run.bytesToDig (cOf Z O)) cm rcd = some code →
      s.buildOk = true →
      s.idOk = decide (VerifiableInference.OnPublicFiles.hashOf O code = commitment)) := by
  unfold stepsOf PV.RunPure.Full.stepsFullAllAt at h
  split at h
  · exact stepsFAt_front (Option.some.inj h)
  · cases h

end Generic

/-! ## `buildOk` at the stored shape -/

/-- **The builder at the stored shape takes exactly the token lists below the vocabulary.** -/
theorem buildOk_iff (prompt output aux : List Token) (hp : prompt.length = promptLen)
    (ho : output.length = outputLen) :
    (VerifiableInference.OnPublicFiles.Flat.buildReq (prompt, output) aux).isSome = true ↔
      (∀ t ∈ prompt, t < Inst.Model.ppref.V) ∧ (∀ t ∈ output, t < Inst.Model.ppref.V) ∧
        (∀ t ∈ aux, t < Inst.Model.ppref.V) := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
    have hr := VerifiableInference.OnPublicFiles.Flat.buildReq_some hq
    obtain ⟨p', o', a', h1, h2, h3, -⟩ := VerifiableInference.requestOfTokens_some hr
    exact ⟨VerifiableInference.lt_of_vocabularyTokens h1, VerifiableInference.lt_of_vocabularyTokens h2,
      VerifiableInference.lt_of_vocabularyTokens h3⟩
  · rintro ⟨h1, h2, h3⟩
    let p' : List IntegerModel.Token := prompt.attach.map fun t => ⟨t.1, h1 t.1 t.2⟩
    let o' : List IntegerModel.Token := output.attach.map fun t => ⟨t.1, h2 t.1 t.2⟩
    let a' : List IntegerModel.Token := aux.attach.map fun t => ⟨t.1, h3 t.1 t.2⟩
    have ep : p'.map Fin.val = prompt := by simp [p']
    have eo : o'.map Fin.val = output := by simp [o']
    have ea : a'.map Fin.val = aux := by simp [a']
    obtain ⟨x, hx⟩ := build_at_shape p' o' a' (by simp [p', hp]) (by simp [o', ho])
    rw [ep, eo, ea] at hx
    rw [hx]
    rfl

/-- **`buildOk` at the stored files, from the circuit's token checks.** -/
theorem buildOk_stored {commitment : Commitment} {prompt output aux : List Token}
    {cm : Iop.Dig 256} {rcd : RecFull} {copy : ℕ} {fT : FileIn} {e : EntryIn} {fB : FileIn}
    {s : FastSteps} (h : theSteps commitment prompt output aux cm rcd copy fT e fB = some s)
    (hp : prompt.length = promptLen) (ho : output.length = outputLen) :
    s.buildOk = true ↔
      (∀ t ∈ prompt, t < Inst.Model.ppref.V) ∧ (∀ t ∈ output, t < Inst.Model.ppref.V) ∧
        (∀ t ∈ aux, t < Inst.Model.ppref.V) := by
  rw [(front_of PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle h).1]
  exact buildOk_iff prompt output aux hp ho

/-- **`idOk` at the stored files is one oracle call against the commitment.** -/
theorem idOk_stored {commitment : Commitment} {prompt output aux : List Token}
    {cm : Iop.Dig 256} {rcd : RecFull} {copy : ℕ} {fT : FileIn} {e : EntryIn} {fB : FileIn}
    {s : FastSteps} (h : theSteps commitment prompt output aux cm rcd copy fT e fB = some s)
    (hb : s.buildOk = true) {code : ZKCP.Str}
    (hc : PV.EncId.encF (_root_.Run.bytesToDig cStored) cm rcd = some code) :
    s.idOk = true ↔
      _root_.Run.bytesToDig (_root_.Fmt.oracle (_root_.Fmt.oStr 0 179 0 0 _root_.Fmt.zero32
        (OnBytes.Tie.idBytesS (idKeyF (_root_.Run.bytesToDig cStored) cm rcd)))) = commitment := by
  rw [(front_of PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle h).2.2 code hc hb,
    idHash_eq _root_.Fmt.oracle _ cm rcd code hc, decide_eq_true_iff]

end FlashVerify.Front
