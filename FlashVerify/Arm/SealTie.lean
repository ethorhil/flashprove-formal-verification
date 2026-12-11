import FlashVerify.Arm.Stretch
import FlashVerify.Arm.Seal
import FlashVerify.Arm.ReqSealed
import OnBytes.TypedOracleCompiler.Run.SealDigest
import OnBytes.TypedOracleCompiler.Run.ChainFRead

/-!
# Arm ties: h5's seal duty tied to the first chain as read

`Seal.SealDuty` speaks of the first chain's end value ρ₁ under g (`run₁ … = some a`,
`a.2.2 = .loc ρ₁`). Here ρ₁ is matched to the reader's chain value behind the first stretch
(`endOf (HO O) rs₁ ros₁ c₁`, upstream `det_run₁`), and the duty's closing equation is reduced to
the seal that the first chain's last (bare, sealed) round draws: the last round of
`r.first.out.rounds` (`sealG_digest`, `Run.blockW_HO`).

  `sealG_half`        `sealG O c` is `O` at the second half of the seal call behind `c`.
  `sealDuty_of_tie`   `SealDuty` from a file value `ρF` with `bitsToBytes ρ₁ = ρF` (the tie), the
                      `Qg` clause and the closing equation at `ρF`.
  `rho₁_whole`        THE TIE at a whole file: `bitsToBytes ρ₁ = (endOf (HO O) rs₁ ros₁ c₁).rho`
                      (and `ρ₁` has 256 bits), from `det_run₁`'s premises (those of chain 1 in
                      `whole_line_whole`).
  `closing_of_seal`   the closing equation from the seal round's drawn digest.
  `sealDuty_whole`    `SealDuty` at a whole file: chain 1's `whole_line_whole` premises, the seal
                      round read behind the first stretch, and the premises below.
  `sealDuty_first`    the same with the seal round given as the last round of `r.first.out`.
  `reqPart_of_file_first`  h5 at the file (`reqPart_of_file_speaks` at a whole file's description)
                      with `SealDuty` from `sealDuty_first`; adds the speaking family `S`, `hJ` and
                      `reqPart_of_file`'s binding-tree facts.

Premises left (`sealDuty_first`):
- (a) `hseal`: the closing value is the digest that the first chain's last round drew
  (`r.first.out.rounds.toList.getLast?.bind (·.drawn.digest) = some closing`); the arm step checks
  the closing value against the first chain's seal.
- (a) `hQg`: at each end value of chain 1 the joining query passes `Qg` (unchanged from `SealDuty`).
- (b) `hfirst`: `r.first.out.rounds.toList = ros₁ ++ [roS]` (the witnesses' rounds and the bare seal,
  as `pi_of_file` lays them), and the seal round's trace `hTS` behind the first stretch.
- (c) the seal round's plan facts (`hk`, `hi`, `h1`–`h4`, `hw`: sealed, no items, draws nothing
  else, no work); the page's `F.lab₁ = c₁.label` and `F.J = c₁.round + rs₁.length + 1`.
- chain 1's `whole_line_whole` premises: `hroots₁`, `F₁`, `R₁'`, `z₁`, `s0`, `hl₁`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm.Seal
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom TypedOracleCompiler.Joined
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Compile.Joined (Chains Desc)
open OnBytes.Maker.Page

/-- **The seal behind a chain is `O` at the second half of its call.** -/
theorem sealG_half (O : ByteArray → ByteArray) (hO : ∀ s, (O s).size = 32) (c : Fmt.Chain) :
    TypedOracleCompiler.Run.PQ.sealG O c = O (_root_.Run.strOf ⟨1, 162, c.label, c.round + 1, c.rho,
      _root_.Run.roundBytes ByteArray.empty 6 0 0 0⟩) := by
  unfold TypedOracleCompiler.Run.PQ.sealG
  rw [_root_.Run.blockW_HO O hO]
  unfold _root_.Run.strOf _root_.Run.roundBytes Fmt.tail
  simp only [ByteArray.empty_append]
  rfl

/-- **The closing equation from the seal round**: a sealed round without items, drawing nothing
else and without work, read behind the chain `c`, draws `O` at the second half of `c`'s seal call;
if that is the closing value and the page's label and joining round are `c`'s, the duty's closing
equation holds at `c.rho`. -/
theorem closing_of_seal (O : ByteArray → ByteArray) (hO : ∀ s, (O s).size = 32) (P : Fmt.Plan)
    (rS : Fmt.Round) (roS : Fmt.RoundOut) (c : Fmt.Chain) (roots : Array ByteArray)
    (hk : rS.kind = .sealed) (hi : rS.items = []) (h1 : rS.entry.poss = 0)
    (h2 : rS.entry.trits = 0) (h3 : rS.entry.drawE = 0) (h4 : rS.entry.drawNZ = 0)
    (hw : rS.entry.work = 0)
    (hT : TypedOracleCompiler.Run.PQ.TraceL (Fmt.HO O) P [rS] [roS] c roots)
    {closing : ByteArray} (hseal : roS.drawn.digest = some closing) {lab J : ℕ}
    (hlab : lab = c.label) (hJ : J = c.round + 1) :
    closing = O (_root_.Run.strOf ⟨1, 162, lab, J, c.rho,
      _root_.Run.roundBytes ByteArray.empty 6 0 0 0⟩) := by
  have e := TypedOracleCompiler.Run.PQ.sealG_digest O hO P rS roS c roots hk hi h1 h2 h3 h4 hw hT
  rw [hseal, sealG_half O hO] at e
  rw [hlab, hJ]
  exact Option.some.inj e

variable {I X : Type} {K : ℕ} {L : BatchProtocolWithLeafBody I X} {Y : Type} {E : ExtSpec}
  {G : Chains} {D : Desc G Y E} {xin : Y → Option X} {x : Y}

/-- **`SealDuty` from the tie**: if every end value ρ₁ of chain 1 spells the file's value `ρF`,
the duty is its `Qg` clause and the closing equation at `ρF`. -/
theorem sealDuty_of_tie {wq : ProtocolQueryLayout 256 (K + 1) D.batch}
    {embP : PlainPart G.sh G.ann → PlainPart (shapeOf L .onl) (annOf L .onl)}
    {cms : List (Dig 256)} {π : OneProtocolProof 256 D.batch}
    {g : Fam (typedOracleFamily 256 (K + 1) L)} {F : FileJ L .onl} {O : ByteArray → ByteArray}
    {Qg : JoiningRoundQuery 256 L .onl → Prop} {closing ρF : ByteArray}
    (htie : ∀ (a : Out 256 G.c₁) (ρ₁ : Bits), (run₁ .onl D wq embP xin cms x π).det g = some a →
      a.2.2 = .loc ρ₁ → _root_.Run.bitsToBytes ρ₁ = ρF)
    (hQg : ∀ (a : Out 256 G.c₁) (ρ₁ : Bits), (run₁ .onl D wq embP xin cms x π).det g = some a →
      a.2.2 = .loc ρ₁ → Qg (qSeal₁ .onl D embP π ρ₁ (rtJ D wq π a)))
    (hcl : closing = O (_root_.Run.strOf ⟨1, 162, F.lab₁, F.J, ρF,
      _root_.Run.roundBytes ByteArray.empty 6 0 0 0⟩)) :
    SealDuty (D := D) (xin := xin) (x := x) (wq := wq) (embP := embP) (cms := cms) (π := π)
      g F O Qg closing := by
  intro a ρ₁ h e
  refine ⟨hQg a ρ₁ h e, ?_⟩
  rw [htie a ρ₁ h e]
  exact hcl

end FlashVerify.Arm.Seal

namespace FlashVerify.Arm

section Whole
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open TypedOracleCompiler.Run.PQ
open OnBytes.Maker OnBytes.Maker.Page
open OnBytes.Params (Rounds)

variable {I X : Type} {L : BatchProtocolWithLeafBody I X} {t : Tag} (C : CK) (K : ℕ)
  (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (a : ℕ) (R₁ R₂ R₃ : Rounds)
  {TF TJ T3 Xi : Type} (tF : TF) (tJ : TJ) (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool)
  (run : Xi → View → View → View → Bool)

local notation "Dw" => WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)
local notation "Dd" => wholeDesc C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 silent run
local notation "Wq" => wqWhole C K chal (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 silent run
local notation "Ch" => chainsOf C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3

/-- **The tie: chain 1's end value under g is the reader's chain value behind the first
stretch**, at a whole file, from chain 1's premises of `whole_line_whole` (upstream `det_run₁`). -/
theorem rho₁_whole (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (hO : ∀ s, (O s).size = 32) (P₁ : Fmt.Plan) (hkit₁ : KitFits P₁.field C K chal)
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L t) (annOf L t))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi) (π : OneProtocolProof 256 (Dd).batch)
    (rest₁ : List (Dig 256)) (rs₁ : List Fmt.Round) (ros₁ : List Fmt.RoundOut) (c₁ : Fmt.Chain)
    (ro₁ : Array ByteArray)
    (hroots : π.roots = rootsD ros₁ ++ rest₁)
    (F₁ : StretchFacts O P₁ C K (toRDs (Dw).ds₁) rs₁ ros₁ c₁ ro₁ (pls₁ (Dd) π).2)
    (R₁' : RowEnd (fun _ => L) C K g t O c₁.label (toRDs (Dw).ds₁)
      (fun z => embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + 1) (c₁.round + 1))
    (z₁ : c₁.rho.size = 32)
    (s0 : (g (OracleName.fb t) (⟨0, .f1 cms ((xin x).map L.early) π.salt, [],
                embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr (pls₁ (Dd) π).1))⟩ : FbIn 256 L t) :
      (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₁.rho)
    (hl₁ : xin x = none ∨ ∀ k, k < (toRDs (Dw).ds₁).length → L.late ≠ some (0 + 1 + k)) :
    ∀ (a' : Out 256 (Ch).c₁) (ρ₁ : Bits), (run₁ t (Dd) (Wq) embP xin cms x π).det g = some a' →
      a'.2.2 = .loc ρ₁ →
      bitsToBytes ρ₁ = (endOf (Fmt.HO O) rs₁ ros₁ c₁).rho ∧ ρ₁.length = 256 := by
  obtain ⟨c0, ρ, v', e, -, -, hv, hvl⟩ := det_run₁ g O hO P₁ chal hkit₁ rs₁ ros₁ c₁ ro₁ rest₁
    (wireSilent (K + 1) TF tF _) (hw₁ C K chal (Dw) tF tJ t3 silent run) [] hroots rfl
    (Nat.zero_le _) F₁ R₁' z₁ s0 hl₁
  intro a' ρ₁ h hρ
  rw [e] at h
  cases h
  cases hρ
  exact ⟨hv, hvl⟩

/-- **h5's `SealDuty` at a whole file**: the tie (`rho₁_whole`), the seal round read behind the
first stretch (`closing_of_seal`), the closing value as that round's drawn digest, the page's
label and joining round, and the `Qg` clause. -/
theorem sealDuty_whole {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (hO : ∀ s, (O s).size = 32) (P₁ : Fmt.Plan) (hkit₁ : KitFits P₁.field C K chal)
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L .onl) (annOf L .onl))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi) (π : OneProtocolProof 256 (Dd).batch)
    (rest₁ : List (Dig 256)) (rs₁ : List Fmt.Round) (ros₁ : List Fmt.RoundOut) (c₁ : Fmt.Chain)
    (ro₁ : Array ByteArray)
    (hroots : π.roots = rootsD ros₁ ++ rest₁)
    (F₁ : StretchFacts O P₁ C K (toRDs (Dw).ds₁) rs₁ ros₁ c₁ ro₁ (pls₁ (Dd) π).2)
    (R₁' : RowEnd (fun _ => L) C K g .onl O c₁.label (toRDs (Dw).ds₁)
      (fun z => embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + 1) (c₁.round + 1))
    (z₁ : c₁.rho.size = 32)
    (s0 : (g (OracleName.fb .onl) (⟨0, .f1 cms ((xin x).map L.early) π.salt, [],
                embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr (pls₁ (Dd) π).1))⟩ :
                  FbIn 256 L .onl) :
      (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₁.rho)
    (hl₁ : xin x = none ∨ ∀ k, k < (toRDs (Dw).ds₁).length → L.late ≠ some (0 + 1 + k))
    (PS : Fmt.Plan) (rS : Fmt.Round) (roS : Fmt.RoundOut) (rootsS : Array ByteArray)
    (hk : rS.kind = .sealed) (hi : rS.items = []) (h1 : rS.entry.poss = 0)
    (h2 : rS.entry.trits = 0) (h3 : rS.entry.drawE = 0) (h4 : rS.entry.drawNZ = 0)
    (hw : rS.entry.work = 0)
    (hTS : TraceL (Fmt.HO O) PS [rS] [roS] (endOf (Fmt.HO O) rs₁ ros₁ c₁) rootsS)
    {closing : ByteArray} (hseal : roS.drawn.digest = some closing)
    {F : FileJ L .onl} (hlab : F.lab₁ = c₁.label) (hJ : F.J = c₁.round + rs₁.length + 1)
    {Qg : JoiningRoundQuery 256 L .onl → Prop}
    (hQg : ∀ (a' : Out 256 (Ch).c₁) (ρ₁ : Bits),
      (run₁ .onl (Dd) (Wq) embP xin cms x π).det g = some a' → a'.2.2 = .loc ρ₁ →
      Qg (qSeal₁ .onl (Dd) embP π ρ₁ (rtJ (Dd) (Wq) π a'))) :
    Seal.SealDuty (D := Dd) (xin := xin) (x := x) (wq := Wq) (embP := embP) (cms := cms) (π := π)
      g F O Qg closing := by
  obtain ⟨el, er⟩ := endOf_trace (Fmt.HO O) P₁ rs₁ ros₁ c₁ ro₁ F₁.trace
  refine Seal.sealDuty_of_tie (ρF := (endOf (Fmt.HO O) rs₁ ros₁ c₁).rho)
    (fun a' ρ₁ h e => (rho₁_whole C K chal a R₁ R₂ R₃ tF tJ t3 silent run g O hO P₁ hkit₁ embP xin
      cms x π rest₁ rs₁ ros₁ c₁ ro₁ hroots F₁ R₁' z₁ s0 hl₁ a' ρ₁ h e).1) hQg ?_
  exact Seal.closing_of_seal O hO PS rS roS _ rootsS hk hi h1 h2 h3 h4 hw hTS hseal
    (hlab.trans el.symm) (by rw [hJ, er])

/-- **The same with the seal round as the first chain's last round as read** (`r.first.out`):
the closing value is the digest that that round drew. -/
theorem sealDuty_first {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (hO : ∀ s, (O s).size = 32) (P₁ : Fmt.Plan) (hkit₁ : KitFits P₁.field C K chal)
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L .onl) (annOf L .onl))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi) (π : OneProtocolProof 256 (Dd).batch)
    (rest₁ : List (Dig 256)) (rs₁ : List Fmt.Round) (ros₁ : List Fmt.RoundOut) (c₁ : Fmt.Chain)
    (ro₁ : Array ByteArray)
    (hroots : π.roots = rootsD ros₁ ++ rest₁)
    (F₁ : StretchFacts O P₁ C K (toRDs (Dw).ds₁) rs₁ ros₁ c₁ ro₁ (pls₁ (Dd) π).2)
    (R₁' : RowEnd (fun _ => L) C K g .onl O c₁.label (toRDs (Dw).ds₁)
      (fun z => embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + 1) (c₁.round + 1))
    (z₁ : c₁.rho.size = 32)
    (s0 : (g (OracleName.fb .onl) (⟨0, .f1 cms ((xin x).map L.early) π.salt, [],
                embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr (pls₁ (Dd) π).1))⟩ :
                  FbIn 256 L .onl) :
      (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₁.rho)
    (hl₁ : xin x = none ∨ ∀ k, k < (toRDs (Dw).ds₁).length → L.late ≠ some (0 + 1 + k))
    (r : OnBytes.Proof.TailRead) (PS : Fmt.Plan) (rS : Fmt.Round) (roS : Fmt.RoundOut)
    (rootsS : Array ByteArray) (hfirst : r.first.out.rounds.toList = ros₁ ++ [roS])
    (hk : rS.kind = .sealed) (hi : rS.items = []) (h1 : rS.entry.poss = 0)
    (h2 : rS.entry.trits = 0) (h3 : rS.entry.drawE = 0) (h4 : rS.entry.drawNZ = 0)
    (hw : rS.entry.work = 0)
    (hTS : TraceL (Fmt.HO O) PS [rS] [roS] (endOf (Fmt.HO O) rs₁ ros₁ c₁) rootsS)
    {closing : ByteArray}
    (hseal : (r.first.out.rounds.toList.getLast?).bind (·.drawn.digest) = some closing)
    {F : FileJ L .onl} (hlab : F.lab₁ = c₁.label) (hJ : F.J = c₁.round + rs₁.length + 1)
    {Qg : JoiningRoundQuery 256 L .onl → Prop}
    (hQg : ∀ (a' : Out 256 (Ch).c₁) (ρ₁ : Bits),
      (run₁ .onl (Dd) (Wq) embP xin cms x π).det g = some a' → a'.2.2 = .loc ρ₁ →
      Qg (qSeal₁ .onl (Dd) embP π ρ₁ (rtJ (Dd) (Wq) π a'))) :
    Seal.SealDuty (D := Dd) (xin := xin) (x := x) (wq := Wq) (embP := embP) (cms := cms) (π := π)
      g F O Qg closing := by
  rw [hfirst, List.getLast?_append, List.getLast?_singleton] at hseal
  exact sealDuty_whole C K chal a R₁ R₂ R₃ tF tJ t3 silent run g O hO P₁ hkit₁ embP xin cms x π
    rest₁ rs₁ ros₁ c₁ ro₁ hroots F₁ R₁' z₁ s0 hl₁ PS rS roS rootsS hk hi h1 h2 h3 h4 hw hTS hseal
    hlab hJ hQg

/-- **h5 at the file, seal duty tied to the first chain as read**: `reqPart_of_file_speaks` at a
whole file's description, with `SealDuty` from `sealDuty_first` (the same `r` as `toBPrfW`'s). -/
theorem reqPart_of_file_first {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (hO : ∀ s, (O s).size = 32) (P₁ : Fmt.Plan) (hkit₁ : KitFits P₁.field C K chal)
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L .onl) (annOf L .onl))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ (Dw).a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁' : ByteArray)
    (hrun : r.first.out.run = some run₁')
    (π : OneProtocolProof 256 (Dd).batch)
    (h : toBPrfW C (Dw) tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    {z : Out 256 (Ch).sh}
    (hz : (recomputeChainOfProof .onl (Dd).batch (Wq) embP xin cms x π).det g = some z)
    (rest₁ : List (Dig 256)) (rs₁ : List Fmt.Round) (ros₁ : List Fmt.RoundOut) (c₁ : Fmt.Chain)
    (ro₁ : Array ByteArray)
    (hroots : π.roots = rootsD ros₁ ++ rest₁)
    (F₁ : StretchFacts O P₁ C K (toRDs (Dw).ds₁) rs₁ ros₁ c₁ ro₁ (pls₁ (Dd) π).2)
    (R₁' : RowEnd (fun _ => L) C K g .onl O c₁.label (toRDs (Dw).ds₁)
      (fun z => embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + 1) (c₁.round + 1))
    (z₁ : c₁.rho.size = 32)
    (s0 : (g (OracleName.fb .onl) (⟨0, .f1 cms ((xin x).map L.early) π.salt, [],
                embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr (pls₁ (Dd) π).1))⟩ :
                  FbIn 256 L .onl) :
      (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₁.rho)
    (hl₁ : xin x = none ∨ ∀ k, k < (toRDs (Dw).ds₁).length → L.late ≠ some (0 + 1 + k))
    (PS : Fmt.Plan) (rS : Fmt.Round) (roS : Fmt.RoundOut)
    (rootsS : Array ByteArray) (hfirst : r.first.out.rounds.toList = ros₁ ++ [roS])
    (hk : rS.kind = .sealed) (hi : rS.items = []) (h1 : rS.entry.poss = 0)
    (h2 : rS.entry.trits = 0) (h3 : rS.entry.drawE = 0) (h4 : rS.entry.drawNZ = 0)
    (hw : rS.entry.work = 0)
    (hTS : TraceL (Fmt.HO O) PS [rS] [roS] (endOf (Fmt.HO O) rs₁ ros₁ c₁) rootsS)
    {closing : ByteArray}
    (hseal : (r.first.out.rounds.toList.getLast?).bind (·.drawn.digest) = some closing)
    {F : FileJ L .onl} {Q : FbIn 256 L .onl → Prop} {Qg : JoiningRoundQuery 256 L .onl → Prop}
    (S : SpeaksQ g .onl F O Q Qg)
    (hlab : F.lab₁ = c₁.label) (hJ₁ : F.J = c₁.round + rs₁.length + 1)
    (hJ : F.J = 0 + (Ch).c₁.length)
    (hQg : ∀ (a' : Out 256 (Ch).c₁) (ρ₁ : Bits),
      (run₁ .onl (Dd) (Wq) embP xin cms x π).det g = some a' → a'.2.2 = .loc ρ₁ →
      Qg (qSeal₁ .onl (Dd) embP π ρ₁ (rtJ (Dd) (Wq) π a')))
    {cfg : ByteArray} {d n : ℕ}
    (hN : NodeCoded g cfg)
    (hL : LeafCoded g d cfg n (fun place s => OnBytes.Maker.rsOf (2 ^ d + place) s))
    (hplaces : r.place.places = 2 ^ d) (hcl : closing.size = 32) (hs : salt.size = n)
    (hp : ∀ s ∈ path, s.size = 32) (hlt : r.place.place < 2 ^ d) (hlen : path.length = d)
    (hroot : r.place.root =
      OnBytes.TieK.rootOf cfg (Fmt.bindLeaf d r.place.place cfg closing salt) r.place.place path) :
    (reqPart (K := K + 1) (L := L) d π z.2.2).det g = true :=
  reqPart_of_file_speaks C (Dw) tF tJ t3 silent run g chal embP xin cms x pF pJ p3 tabs ext salt
    path r run₁' hrun π h hz S hJ
    (sealDuty_first C K chal a R₁ R₂ R₃ tF tJ t3 silent run g O hO P₁ hkit₁ embP xin cms x π rest₁
      rs₁ ros₁ c₁ ro₁ hroots F₁ R₁' z₁ s0 hl₁ r PS rS roS rootsS hfirst hk hi h1 h2 h3 h4 hw hTS
      hseal hlab hJ₁ hQg)
    hN hL hplaces hcl hs hp hlt hlen hroot

end Whole

end FlashVerify.Arm
