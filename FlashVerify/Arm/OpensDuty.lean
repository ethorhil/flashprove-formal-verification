import FlashVerify.Arm.ForestOpens
import FlashVerify.Arm.StepDuty

/-!
# Arm ties: h3's premise (b) `OpensB` from the arm step's duty records

`forestsOfX_some` (ForestOwn.lean) gives h3 of `armBAt_of_duties` (DutyTop.lean) from `OpensB` at
`πB.opens` (plus the stored half `OpensE`, not here). This file derives `OpensB` from the records
`armBAt_of_duties` already takes, with **no new premise**:

* the proof `πB` is the one typed from the witnesses (`hπw : toBPrfW … (w.tabs D) … = some πB`,
  DutyTop's input), so its openings are `opensT` over the witnesses' tables `w.tabs D = tabsOf …`
  (`opensB_of_toBPrfW`). No `k.tabs D ↔ tabsOf` link is needed on this route: `πB` is one value,
  and `hπw_of_file` (DutyFull.lean) already ties the file's proof to `toBPrfW`.
* every want of `wantsAll … ρ` holds a column in `w.tabs D` (`WantHolds`): at `ρ = (glue o₁ o₂ o₃).1`
  (`ArmFromChain6.hglue`, (b)), `wantsAll` is the three chains' `wantsOf … (drawnSL …)`
  (`wantsAll_glue`), and those are `ArmStepDuty6.hw₁–hw₃` ((a), the fields h6 already uses).
  So `hz`/`hsame`/widths enter only through `hw₁–hw₃` (their reduction is `wantHolds_of`'s, h6's
  business), not as new premises of h3.

The read list: DutyTop's `RdW (x, e.rcd) ρ (effPlains …)` is `(fun _ ρ _ => rdWhole … ρ) …`, so it is
`rdWhole … ρ` by β (`rdW_eq`); its plains argument is ignored.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm

section OpensDuty
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Iop (Dig)
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open TypedOracleCompiler.Run.PQ (drawnSL)
open OnBytes.Maker
open OnBytes.Params (Rounds)
open FlashVerify.Arm.ForestOwn (OpensB)

/-- At the glued value, the wants of the whole are the three chains' wants of their draws. -/
theorem wantsAll_glue (C : CK) (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (o₁ : Out 256 (chainsOf C D tF tJ t3).c₁) (o₂ : Out 256 (chainsOf C D tF tJ t3).c₂)
    (o₃ : Out 256 (chainsOf C D tF tJ t3).c₃) :
    wantsAll C D tF tJ t3 (glue (G := chainsOf C D tF tJ t3) o₁ o₂ o₃).1 =
      wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) o₁.1.2) ++
        (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) o₂.1.2) ++
          wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) o₃.1.2)) := by
  unfold wantsAll wants₁ wants₂ wants₃
  rw [FlashVerify.Arm.rho₁_glue o₁ o₂ o₃, FlashVerify.Arm.rho₂_glue o₁ o₂ o₃,
    FlashVerify.Arm.rho₃_glue o₁ o₂ o₃]

/-- DutyTop's read list `RdW` ignores its record and plains arguments: it is `rdWhole … ρ`. -/
theorem rdW_eq (C : CK) (D : WholeD) {TF TJ T3 Xi P : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (x : Xi) (ρ : Rho (chainsOf C D tF tJ t3).sh) (pl : P) :
    (fun (_ : Xi) ρ (_ : P) => rdWhole C D tF tJ t3 ρ) x ρ pl = rdWhole C D tF tJ t3 ρ := rfl

/-- **`OpensB` at `toBPrfW`'s proof from the per-chain `WantHolds`** (generic core): the proof is
typed from the tables `tabs`, the read value is the glued one, and every want of each chain's
draws holds a column in `tabs`. -/
theorem opensB_of_hw {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (D : WholeD) {TF TJ T3 Xi : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (o₁ : Out 256 (chainsOf C D tF tJ t3).c₁) (o₂ : Out 256 (chainsOf C D tF tJ t3).c₂)
    (o₃ : Out 256 (chainsOf C D tF tJ t3).c₃) (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (hρ : (glue (G := chainsOf C D tF tJ t3) o₁ o₂ o₃).1 = ρ) (y : (oneExternalString (2 ^ D.a) SgX).Str)
    (cs₁ cs₂ cs₃ : List VerifiableInference.Desc.OpenedColumn)
    (hw₁ : List.Forall₂ (fun wt (c : VerifiableInference.Desc.OpenedColumn) =>
      WantHolds D y tabs wt c.2.2) (wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) o₁.1.2)) cs₁)
    (hw₂ : List.Forall₂ (fun wt (c : VerifiableInference.Desc.OpenedColumn) =>
      WantHolds D y tabs wt c.2.2) (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) o₂.1.2)) cs₂)
    (hw₃ : List.Forall₂ (fun wt (c : VerifiableInference.Desc.OpenedColumn) =>
      WantHolds D y tabs wt c.2.2) (wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) o₃.1.2)) cs₃) :
    OpensB (wholeDesc C D tF tJ t3 silent run).batch.loc.shape (lessWhole C K chal D tF tJ t3)
      π.opens (rdWhole C D tF tJ t3 ρ) := by
  subst hρ
  have hw : ∀ wt ∈ wantsAll C D tF tJ t3 (glue (G := chainsOf C D tF tJ t3) o₁ o₂ o₃).1, ∃ c, WantHolds D y tabs wt c := by
    rw [wantsAll_glue]
    intro wt hwt
    simp only [List.mem_append] at hwt
    rcases hwt with h | h | h
    · obtain ⟨c, hc⟩ := ForestOwn.exists_of_forall₂ hw₁ wt h
      exact ⟨_, hc⟩
    · obtain ⟨c, hc⟩ := ForestOwn.exists_of_forall₂ hw₂ wt h
      exact ⟨_, hc⟩
    · obtain ⟨c, hc⟩ := ForestOwn.exists_of_forall₂ hw₃ wt h
      exact ⟨_, hc⟩
  exact ForestOwn.opensB_of_toBPrfW C chal D tF tJ t3 silent run pF pJ p3 tabs ext salt path r π
    hπ _ (ForestOwn.stretchRows_of C D _ _ _ _ y (ForestOwn.shapeAt_one D C) hw)
    (ForestOwn.stretchRows_of C D _ _ _ _ y (ForestOwn.shapeAt_two D C) hw)
    (ForestOwn.stretchRows_of C D _ _ _ _ y (ForestOwn.shapeAt_three D C) hw)

/-- **h3's (b) premise `OpensB` from the arm step's duty records** (DutyTop's form): at the proof
typed from the witnesses (`hπ`, DutyTop's `hπw`) and the replay value `z` (DutyTop: `(ρ, rts, ph)`),
`OpensB` at `π.opens` for the read list `rdWhole … z.1` (= DutyTop's `RdW … ρ (effPlains …)`,
`rdW_eq`), from `ArmStepDuty6.hw₁–hw₃` (a) and `ArmFromChain6.hglue` (b). No further premise. -/
theorem opensB_of_duty (C : CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (a : ℕ)
    (R₁ R₂ R₃ : Rounds) (tF : FrontMsg (List OnBytes.E)) (tJ : JoinMsg (List OnBytes.E) ByteArray)
    (t3 : ByteArray) {Xi : Type}
    (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
    (Fd : VerifiableInference.Desc.FileDescription Xi)
    (z : Out 256 (chainsOf C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3).sh)
    (o₁ : Out 256 (chainsOf C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3).c₁)
    (o₂ : Out 256 (chainsOf C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3).c₂)
    (o₃ : Out 256 (chainsOf C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3).c₃)
    (π : OneProtocolProof 256
      (wholeDesc C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 silent Fd.run).batch)
    (y : (oneExternalString (2 ^ (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)).a) SgX).Str)
    (x : Xi) (w : ArmWit)
    (hπ : toBPrfW C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 silent Fd.run w.pF
      w.pJ w.p3 (w.tabs (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)))
      (w.ext (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃))
        (wantsAll C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 z.1)) w.salt w.path
      w.tail = some π)
    (ws₁ ws₂ ws₃ : List Compose.BWit) (V₁ : List Fmt.RoundView)
    (e₁ : Fd.S₁) (e₂ : Fd.S₂) (s₃ e₃ : Fd.S₃) (S₁ S₂ S₃ : ChainSlots)
    (hd6 : ArmStepDuty6 C a R₁ R₂ R₃ tF tJ t3 silent Fd o₁ o₂ o₃ π y x w ws₁ ws₂ ws₃ V₁ S₁ S₂ S₃)
    (hb6 : ArmFromChain6 C a R₁ R₂ R₃ tF tJ t3 Fd z o₁ o₂ o₃ x w ws₁ ws₂ ws₃ V₁ e₁ e₂ s₃ e₃
      S₁ S₂ S₃) :
    OpensB (wholeDesc C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 silent
        Fd.run).batch.loc.shape
      (lessWhole C K chal (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3) π.opens
      (rdWhole C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 z.1) :=
  opensB_of_hw C chal _ tF tJ t3 silent Fd.run w.pF w.pJ w.p3 _ _ w.salt w.path w.tail π hπ
    o₁ o₂ o₃ z.1 (congrArg Prod.fst hb6.hglue) y _ _ _ hd6.hw₁ hd6.hw₂ hd6.hw₃

end OpensDuty

end FlashVerify.Arm
