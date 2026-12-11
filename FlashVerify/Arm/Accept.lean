import FlashVerify.Arm.Parts
import OnBytes.Maker.WholeLaws
import OnBytes.Maker.ListedStepsLaws
import OnBytes.Maker.TypingTr
import OnBytes.Maker.AcceptAt
import OnBytes.Maker.TreesLaws
import OnBytes.TypedOracleCompiler.Compile.Batch.LessWireLaws

/-!
# Arm ties, piece A4a: `accept` of the whole proof file at the replay's value

Check 6 of `verifyBSX_of_parts` (FlashVerify/Arm/Parts.lean) at a whole proof file
(`wholeDesc`, OnBytes/Maker/WholeLaws.lean) is the description's decision at the transcript
`mkTrX … (lessWhole …) rts π.plains ρ π.opens`, where `(ρ, rts, _)` is the chain replay's value. The
replay's value is `glue a b e` (`chainBX_read`, FlashVerify/Transcript/TieRide.lean; upstream
`whole_line`). Here that decision is taken apart into its nine conjuncts (upstream
`reductionOfWholeFile.out`, OnBytes/Maker/Whole.lean; `acceptSteps`, "accept 1..9"), each named at
`a b e`, not at an opaque transcript:

* 1-3: `passSL C (toRDs D.dsᵢ)` of the chains' verifier messages `a.1.2`, `b.1.2`, `e.1.2`;
* 4-6: `fullOf D.dsᵢ` of their draws `drawnSL C (toRDs D.dsᵢ) _`;
* 7: `carriesOf` of the three chains' wants (`wantsOf` of those draws);
* 8: `silent x` of the front's, the joining round's and the seam's plain parts of `π.plains`
  (`plF`, `plJ`, `pl3`). Side condition: `SentK` of the glued roots (each round sends the
  component of its kind; upstream `flags_of_three` gives it from the three chain runs);
* 9: `run x v₁ v₂ v₃`, with `vᵢ = viewOf C D y τ₁ τ₂ τ₃ (rvT C D.dsᵢ τᵢ) D.keyᵢ wᵢ` and the three
  stretches `τ₁ = trAt₁ … a π.plains π.opens` etc.: `mkTr` over chain i's rounds at that chain's
  roots (`a.2.1.2`) and verifier messages (`a.1.2`), with chain i's plain parts and openings.

* `trAt₁`, `trAt₂`, `trAt₃`: the three stretches.
* `tr₁_at`, `tr₂_at`, `tr₃_at`: the cuts of the whole transcript at `glue a b e` are those stretches
  (upstream `tr₁_mkTr` … and `RT.fst_app` / `Rho.fst_app` …).
* `accept_whole_iff`: under `SentK`, `accept = true` iff the nine conjuncts.
* `accept_whole_of`: the `→` direction from the nine conjuncts, as separate hypotheses.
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
open TypedOracleCompiler.Run.PQ (passSL drawnSL)

section
variable (C : CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD) {TF TJ T3 Xi : Type}
    (tF : TF) (tJ : TJ) (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool)
    (run : Xi → View → View → View → Bool)

/-- Chain 1's stretch of the transcript that `accept` reads, at the chain's value `a`: `mkTr` over
chain 1's rounds behind the front, at `a`'s roots and verifier messages, with chain 1's plain parts
and openings. -/
def trAt₁ (a : Out 256 (chainsOf C D tF tJ t3).c₁) (pls : Plains (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p))) : Iop.Tr (uLT C D.ds₁) :=
  mkTr (uLT C D.ds₁) (RoundSplits.allLocal (uLT C D.ds₁)) (wiresLo C K chal D.ds₁) a.2.1.2
    ((chainsOf C D tF tJ t3).pl₁ pls) a.1.2 (opS₁ (chainsOf C D tF tJ t3) f)

/-- Chain 2's stretch (behind the joining round), at the chain's value `b`. -/
def trAt₂ (b : Out 256 (chainsOf C D tF tJ t3).c₂) (pls : Plains (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p))) : Iop.Tr (uLT C D.ds₂) :=
  mkTr (uLT C D.ds₂) (RoundSplits.const (RAnn.ofShared .sh) (uLT C D.ds₂)) (wiresSh C K chal D.ds₂)
    b.2.1.2 ((chainsOf C D tF tJ t3).pl₂ pls) b.1.2 (opS₂ (chainsOf C D tF tJ t3) f)

/-- Chain 3's stretch (behind the seam), at the chain's value `e`. -/
def trAt₃ (e : Out 256 (chainsOf C D tF tJ t3).c₃) (pls : Plains (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p))) : Iop.Tr (uLT C D.ds₃) :=
  mkTr (uLT C D.ds₃) (RoundSplits.allLocal (uLT C D.ds₃)) (wiresLo C K chal D.ds₃) e.2.1.2
    ((chainsOf C D tF tJ t3).pl₃ pls) e.1.2 (opS₃ (chainsOf C D tF tJ t3) f)

theorem rho_trAt₁ (a : Out 256 (chainsOf C D tF tJ t3).c₁) (pls : Plains (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p))) :
    (trAt₁ C K chal D tF tJ t3 a pls f).rho = a.1.2 :=
  TypedOracleCompiler.Compile.Batch.mkTr_rho _ _ _ _ _ _ _

theorem rho_trAt₂ (b : Out 256 (chainsOf C D tF tJ t3).c₂) (pls : Plains (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p))) :
    (trAt₂ C K chal D tF tJ t3 b pls f).rho = b.1.2 :=
  TypedOracleCompiler.Compile.Batch.mkTr_rho _ _ _ _ _ _ _

theorem rho_trAt₃ (e : Out 256 (chainsOf C D tF tJ t3).c₃) (pls : Plains (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p))) :
    (trAt₃ C K chal D tF tJ t3 e pls f).rho = e.1.2 :=
  TypedOracleCompiler.Compile.Batch.mkTr_rho _ _ _ _ _ _ _

section Cuts
variable {C D tF tJ t3} (a : Out 256 (chainsOf C D tF tJ t3).c₁)
  (b : Out 256 (chainsOf C D tF tJ t3).c₂) (e : Out 256 (chainsOf C D tF tJ t3).c₃)

theorem rt₁_glue : rtS₁ (chainsOf C D tF tJ t3) (glue a b e).2.1 = a.2.1.2 :=
  RT.fst_app _ _

theorem rt₂_glue : rtS₂ (chainsOf C D tF tJ t3) (glue a b e).2.1 = b.2.1.2 := by
  show RT.fst (RT.snd (s := uLT C D.ds₁) (RT.app a.2.1.2
    (RT.app (s := (chainsOf C D tF tJ t3).c₂) b.2.1 e.2.1))).2 = _
  rw [RT.snd_app]
  exact RT.fst_app _ _

theorem rt₃_glue : rtS₃ (chainsOf C D tF tJ t3) (glue a b e).2.1 = e.2.1.2 := by
  show (RT.snd (s := uLT C D.ds₂) (RT.snd (s := uLT C D.ds₁) (RT.app a.2.1.2
    (RT.app (s := (chainsOf C D tF tJ t3).c₂) b.2.1 e.2.1))).2).2 = _
  rw [RT.snd_app]
  show (RT.snd (s := uLT C D.ds₂) (RT.app b.2.1.2 e.2.1)).2 = _
  rw [RT.snd_app]

theorem rho₁_glue : (chainsOf C D tF tJ t3).rho₁ (glue a b e).1 = a.1.2 :=
  Rho.fst_app _ _

theorem rho₂_glue : (chainsOf C D tF tJ t3).rho₂ (glue a b e).1 = b.1.2 := by
  show Rho.fst (Rho.snd (s := uLT C D.ds₁) (Rho.app a.1.2
    (Rho.app (s := (chainsOf C D tF tJ t3).c₂) b.1 e.1))).2 = _
  rw [Rho.snd_app]
  exact Rho.fst_app _ _

theorem rho₃_glue : (chainsOf C D tF tJ t3).rho₃ (glue a b e).1 = e.1.2 := by
  show (Rho.snd (s := uLT C D.ds₂) (Rho.snd (s := uLT C D.ds₁) (Rho.app a.1.2
    (Rho.app (s := (chainsOf C D tF tJ t3).c₂) b.1 e.1))).2).2 = _
  rw [Rho.snd_app]
  show (Rho.snd (s := uLT C D.ds₂) (Rho.app b.1.2 e.1)).2 = _
  rw [Rho.snd_app]

end Cuts

section Stretches
variable (a : Out 256 (chainsOf C D tF tJ t3).c₁) (b : Out 256 (chainsOf C D tF tJ t3).c₂)
  (e : Out 256 (chainsOf C D tF tJ t3).c₃) (pls : Plains (chainsOf C D tF tJ t3).sh)
  (f : (p : OPos (chainsOf C D tF tJ t3).sh) → Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p)))

theorem tr₁_at :
    (chainsOf C D tF tJ t3).tr₁ (mkTr (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
      (wiresOf C K chal D tF tJ t3).sh (glue a b e).2.1 pls (glue a b e).1 f) =
      trAt₁ C K chal D tF tJ t3 a pls f := by
  rw [tr₁_mkTr, rt₁_glue, rho₁_glue]
  rfl

theorem tr₂_at :
    (chainsOf C D tF tJ t3).tr₂ (mkTr (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
      (wiresOf C K chal D tF tJ t3).sh (glue a b e).2.1 pls (glue a b e).1 f) =
      trAt₂ C K chal D tF tJ t3 b pls f := by
  rw [tr₂_mkTr, rt₂_glue, rho₂_glue]
  rfl

theorem tr₃_at :
    (chainsOf C D tF tJ t3).tr₃ (mkTr (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
      (wiresOf C K chal D tF tJ t3).sh (glue a b e).2.1 pls (glue a b e).1 f) =
      trAt₃ C K chal D tF tJ t3 e pls f := by
  rw [tr₃_mkTr, rt₃_glue, rho₃_glue]
  rfl

end Stretches

/-- **A4a, the decision of a whole file at the replay's value, taken apart.** At the transcript that
`verifyBSX`'s last check builds from the chain value `glue a b e`, and given that each round sends
the component of its kind (`SentK`), the description accepts iff its nine conjuncts hold, each
stated at `a b e` and the proof's plain parts and openings. -/
theorem accept_whole_iff (a : Out 256 (chainsOf C D tF tJ t3).c₁)
    (b : Out 256 (chainsOf C D tF tJ t3).c₂) (e : Out 256 (chainsOf C D tF tJ t3).c₃)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (y : (oneExternalString (2 ^ D.a) SgX).Str) (x : Xi)
    (hK : SentK (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann (glue a b e).2.1) :
    (wholeDesc C D tF tJ t3 silent run).batch.loc.accept x y
        (mkTrX (wholeDesc C D tF tJ t3 silent run).batch.loc.shape
          (wholeDesc C D tF tJ t3 silent run).batch.ann (lessWhole C K chal D tF tJ t3)
          (glue a b e).2.1 π.plains (glue a b e).1 π.opens) = true ↔
      passSL C (toRDs D.ds₁) a.1.2 = true ∧ passSL C (toRDs D.ds₂) b.1.2 = true ∧
      passSL C (toRDs D.ds₃) e.1.2 = true ∧
      fullOf D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2) = true ∧
      fullOf D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2) = true ∧
      fullOf D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2) = true ∧
      carriesOf D y (wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2) ++
        (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2) ++
          wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2))) = true ∧
      silent x ((chainsOf C D tF tJ t3).plF π.plains) ((chainsOf C D tF tJ t3).plJ π.plains)
        ((chainsOf C D tF tJ t3).pl3 π.plains) = true ∧
      run x
        (viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₁ (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)) D.key₁
          (wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2)))
        (viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₂ (trAt₂ C K chal D tF tJ t3 b π.plains π.opens)) D.key₂
          (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2)))
        (viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₃ (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)) D.key₃
          (wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2))) = true := by
  have hτ : mkTrX (wholeDesc C D tF tJ t3 silent run).batch.loc.shape
      (wholeDesc C D tF tJ t3 silent run).batch.ann (lessWhole C K chal D tF tJ t3)
      (glue a b e).2.1 π.plains (glue a b e).1 π.opens =
      mkTr (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann (wiresOf C K chal D tF tJ t3).sh
        (glue a b e).2.1 π.plains (glue a b e).1 π.opens := by
    rw [lessWhole_eq]
    exact mkTrX_eq _ _ _ _ _ _ _
  have E1 := tr₁_at C K chal D tF tJ t3 a b e π.plains π.opens
  have E2 := tr₂_at C K chal D tF tJ t3 a b e π.plains π.opens
  have E3 := tr₃_at C K chal D tF tJ t3 a b e π.plains π.opens
  have EF := msgF_mkTr (wiresOf C K chal D tF tJ t3) (glue a b e).2.1 π.plains (glue a b e).1
    π.opens hK
  have EJ := msgJ_mkTr (wiresOf C K chal D tF tJ t3) (glue a b e).2.1 π.plains (glue a b e).1
    π.opens rfl hK
  have E3m := msg3_mkTr (wiresOf C K chal D tF tJ t3) (glue a b e).2.1 π.plains (glue a b e).1
    π.opens hK
  rw [hτ]
  generalize mkTr (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann
    (wiresOf C K chal D tF tJ t3).sh (glue a b e).2.1 π.plains (glue a b e).1 π.opens = τ
    at E1 E2 E3 EF EJ E3m ⊢
  show ((reductionOfWholeFile C D tF tJ t3 silent run).out x y τ).isSome = true ↔ _
  simp only [E1, E2, E3, EF, EJ, E3m, rhoT_eq, rho_trAt₁, rho_trAt₂, rho_trAt₃]
  rw [isSome_ite_unit]
  simp only [Bool.and_eq_true, and_assoc]

/-- **A4a, the `→` direction with the nine conjuncts as hypotheses.** -/
theorem accept_whole_of (a : Out 256 (chainsOf C D tF tJ t3).c₁)
    (b : Out 256 (chainsOf C D tF tJ t3).c₂) (e : Out 256 (chainsOf C D tF tJ t3).c₃)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (y : (oneExternalString (2 ^ D.a) SgX).Str) (x : Xi)
    (hK : SentK (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann (glue a b e).2.1)
    (h1 : passSL C (toRDs D.ds₁) a.1.2 = true) (h2 : passSL C (toRDs D.ds₂) b.1.2 = true)
    (h3 : passSL C (toRDs D.ds₃) e.1.2 = true)
    (h4 : fullOf D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2) = true)
    (h5 : fullOf D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2) = true)
    (h6 : fullOf D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2) = true)
    (h7 : carriesOf D y (wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2) ++
        (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2) ++
          wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2))) = true)
    (h8 : silent x ((chainsOf C D tF tJ t3).plF π.plains) ((chainsOf C D tF tJ t3).plJ π.plains)
        ((chainsOf C D tF tJ t3).pl3 π.plains) = true)
    (h9 : run x
        (viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₁ (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)) D.key₁
          (wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2)))
        (viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₂ (trAt₂ C K chal D tF tJ t3 b π.plains π.opens)) D.key₂
          (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2)))
        (viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₃ (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)) D.key₃
          (wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2))) = true) :
    (wholeDesc C D tF tJ t3 silent run).batch.loc.accept x y
        (mkTrX (wholeDesc C D tF tJ t3 silent run).batch.loc.shape
          (wholeDesc C D tF tJ t3 silent run).batch.ann (lessWhole C K chal D tF tJ t3)
          (glue a b e).2.1 π.plains (glue a b e).1 π.opens) = true :=
  (accept_whole_iff C K chal D tF tJ t3 silent run a b e π y x hK).2
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end

end FlashVerify.Arm
