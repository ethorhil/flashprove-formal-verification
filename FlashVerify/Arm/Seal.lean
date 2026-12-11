/-
FlashVerify/Arm/Seal.lean: h5's premise `hseal` (`reqPart_of_climb` / `reqPart_of_file`,
Arm/Req.lean): the joined slot value is the first chain's seal, from h1's phase.

h1 (`chainBX_of_recompute`, Arm/Chain.lean) gives `recomputeChainOfProof … = some z` at the whole
file; h5 reads `z.2.2` (the phase). Upstream cuts the whole chain into its three chains (`whole_iff`,
Joined/WholeAt.lean) and shows that the slot value is g's answer at the joining query that holds
the first chain's end value ρ₁ (`joins_at`, `seal_of_slot`). At a family that speaks by the proof
file (`SpeaksQ … .onl F O _ Qg`, e.g. `SpeaksExec.Exec.famFQ_speaks_onl` at `Fmt.oracle`), that answer
is `O` at the file's slot call `gCallJ F` (call 162, half 1).

  `slot_eq_seal₁`: any g; the slot value is `g (.g t) (qSeal₁ … ρ₁ …)`, ρ₁ the first chain's end.
  `hseal_of_speaks`: `hseal` at a speaking family, given the arm-step duty `SealDuty` below.

Duty left (kind a, the arm step must check): `SealDuty` — at the first chain's end value ρ₁, the
file's closing value is `O (strOf ⟨1, 162, F.lab₁, F.J, bytes ρ₁, Run.roundBytes ∅ 6 0 0 0⟩)` (the
second half of the format's seal hash of ρ₁), and the joining query passes the page's slot test `Qg`
(at famFQ: `QgProof`, i.e. `fitGP` and the call in the hash's domain). Public (kind c): `F.J` is
the first chain's length (`hJ`); `G.Laws` (upstream `chainsOf_laws`, no premise).
-/
import OnBytes.TypedOracleCompiler.Joined.WholeAt
import OnBytes.Maker.Page.ChainsQ

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm.Seal
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom TypedOracleCompiler.Joined
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Compile.Joined (Chains Desc)
open OnBytes.Maker.Page

variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X} {Y : Type} {E : ExtSpec}
  {G : Chains} {D : Desc G Y E}
  {xin : Y → Option X} {x : Y}

/-- **The joined slot value is g's answer at the first chain's seal query**: from the whole chain's
value (h1's form), under any typed oracle functions g. -/
theorem slot_eq_seal₁ {t : Tag} {wq : ProtocolQueryLayout lam K D.batch}
    {embP : PlainPart G.sh G.ann → PlainPart (shapeOf L t) (annOf L t)} {cms : List (Dig lam)}
    {π : OneProtocolProof lam D.batch} (hG : G.Laws) {g : Fam (typedOracleFamily lam K L)}
    {z : Out lam G.sh}
    (hz : (recomputeChainOfProof t D.batch wq embP xin cms x π).det g = some z) :
    ∃ (a : Out lam G.c₁) (ρ₁ : Bits), (run₁ t D wq embP xin cms x π).det g = some a ∧
      a.2.2 = .loc ρ₁ ∧
      ∀ c, z.2.2.slotVal = some c → c = g (OracleName.g t) (qSeal₁ t D embP π ρ₁ (rtJ D wq π a)) := by
  obtain ⟨a, b, e, h₁, h₂, h₃, rfl⟩ := (whole_iff g z).1 hz
  obtain ⟨ρ₁, -, -, -, e1, -, -, -⟩ := joins_at hG h₁ h₂ h₃
  exact ⟨a, ρ₁, h₁, e1, fun c hc => (seal_of_slot hG h₁ h₂ h₃ hc ρ₁ e1).symm⟩

/-- **The arm step's seal duty**: at every end value ρ₁ of the first chain (under g), the joining
query passes the page's slot test, and the file's closing value is `O` at the slot call of ρ₁. -/
def SealDuty {wq : ProtocolQueryLayout 256 (K + 1) D.batch}
    {embP : PlainPart G.sh G.ann → PlainPart (shapeOf L .onl) (annOf L .onl)}
    {cms : List (Dig 256)} {π : OneProtocolProof 256 D.batch}
    (g : Fam (typedOracleFamily 256 (K + 1) L)) (F : FileJ L .onl) (O : ByteArray → ByteArray)
    (Qg : JoiningRoundQuery 256 L .onl → Prop) (closing : ByteArray) : Prop :=
  ∀ (a : Out 256 G.c₁) (ρ₁ : Bits), (run₁ .onl D wq embP xin cms x π).det g = some a →
    a.2.2 = .loc ρ₁ →
    Qg (qSeal₁ .onl D embP π ρ₁ (rtJ D wq π a)) ∧
    closing = O (_root_.Run.strOf ⟨1, 162, F.lab₁, F.J, _root_.Run.bitsToBytes ρ₁,
      _root_.Run.roundBytes ByteArray.empty 6 0 0 0⟩)

/-- **h5's `hseal` at a family that speaks by the proof file**: from h1's whole-chain value, the
page's joining round (`hJ`, public) and the arm step's `SealDuty`. -/
theorem hseal_of_speaks {wq : ProtocolQueryLayout 256 (K + 1) D.batch}
    {embP : PlainPart G.sh G.ann → PlainPart (shapeOf L .onl) (annOf L .onl)}
    {cms : List (Dig 256)} {π : OneProtocolProof 256 D.batch}
    {g : Fam (typedOracleFamily 256 (K + 1) L)} {F : FileJ L .onl} {O : ByteArray → ByteArray}
    {Q : FbIn 256 L .onl → Prop} {Qg : JoiningRoundQuery 256 L .onl → Prop}
    (S : SpeaksQ g .onl F O Q Qg) (hG : G.Laws) {z : Out 256 G.sh}
    (hz : (recomputeChainOfProof .onl D.batch wq embP xin cms x π).det g = some z)
    (hJ : F.J = 0 + G.c₁.length) {closing : ByteArray}
    (hduty : SealDuty (D := D) (xin := xin) (x := x) (wq := wq) (embP := embP) (cms := cms) (π := π)
      g F O Qg closing) :
    ∀ c, z.2.2.slotVal = some c → c = _root_.Run.bytesToDig closing := by
  obtain ⟨a, ρ₁, h₁, e1, hs⟩ := slot_eq_seal₁ hG hz
  obtain ⟨hq, hcl⟩ := hduty a ρ₁ h₁ e1
  intro c hc
  rw [hs c hc, hcl]
  have hr : (qSeal₁ .onl D embP π ρ₁ (rtJ D wq π a)).round = F.J := hJ.symm
  refine S.slot _ _ hq ?_
  unfold gCallJ
  rw [if_pos hr]
  rfl

end FlashVerify.Arm.Seal
