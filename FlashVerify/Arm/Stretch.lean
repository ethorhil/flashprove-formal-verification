import FlashVerify.Arm.Trace
import OnBytes.Maker.Page.RunsTools

/-!
# Arm ties, piece A5b: `StretchFacts` per chain and `whole_line` at a whole file

Upstream's `whole_line` (OnBytes/TypedOracleCompiler/Joined/K/RunsLine.lean:355) gives the three
chains' values under `g` (and `recomputeChainOfProof … = some (glue a b e)`) from per-chain
`StretchFacts` and laws on `g`. Upstream itself reaches it only through the strict byte reader
(`ReadL`, `readL_of`, OnBytes/Maker/Page/Runs.lean). Here it is reached reader-free:

* `stretch_of_readRounds`: `StretchFacts` at `O = Fmt.oracle` for one chain, from Head's
  `readRounds` (via A5a `traceL_of_readRounds`), the plan's `FitL` and room, and the plains.
* `fits_whole`, `sealLast_whole`: the three chains' `FitL` and room, and `SealLast` of the shared
  chain, from the public test `OnBytes.Three.Whole.fits R₁ R₂ R₃ 2 = true` and the block bound (as `readL_of` does).
* **`whole_line_whole`**: `whole_line` at a whole file's description
  `wholeDesc C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) …`, its wire record `wqWhole …`, silent
  rounds' wires and no front/seam roots. The wire equations (`hw₁ hw₂ hw₃`), the joining round's
  kind and depths, the front/seam root counts and `SealLast` are discharged here; what is left is
  the three `StretchFacts`, the roots split, the row laws, the 32-byte starts, the start spells and
  `late₁/late₃`.

Premises left (for the ledger): `hroots` (A8: the file's roots are the rounds'), the row laws
`R₁ R₂ R₃` and start spells `s0 sG s4 s3` (laws on `g` = the family `Fq`: `SpeaksExec.famFQ_grows`),
`z₁ z₂ z₃` (32-byte chaining values: the carry's `rho` is a hash output), `late₁/late₃` (public).
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open FlashVerify.Lane.Head.RoundChannel (readRounds)
open FlashVerify.Contract (ChainCarry messageBytesOf)
open VerifiableInference.Desc (itemOf)

/-- **A5b, one chain: `StretchFacts` from Head's round reader**, at `Fmt.oracle`. -/
theorem stretch_of_readRounds (P : Fmt.Plan) (hP : P.field = .two) (C : _root_.Run.PQ.CK)
    (K lab : ℕ) (dsR : List TypedOracleCompiler.Run.PQ.RD) (c c' : ChainCarry)
    (ds : List Fmt.DeclaredRound) (ws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView)
    (rs : List Fmt.Round) (ops : List (List (Fmt.Shape × List ℕ × Fmt.OpenOut)))
    (roots : Array ByteArray)
    (pl : _root_.Iop.Plains (TypedOracleCompiler.Run.PQ.uL C dsR))
    (h : readRounds lab c ds ws = some (vs, c')) (hr : List.Forall₂ RoundFor ds rs)
    (hops : ops.length = ds.length) (hround : c.round + ds.length < 2 ^ 63)
    (hmsg : ∀ w ∈ ws, (messageBytesOf w.1).size + 16 ≤ 2 ^ 32 - 144)
    (hfit : ∀ w ∈ ws, ∀ v ∈ w.1, v.fitsItem P.field (itemOf v) = true)
    (hop : OpensL P rs (outsOf ws vs ops) roots)
    (fit : TypedOracleCompiler.Run.PQ.FitL dsR rs)
    (room : ∀ r ∈ rs, Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K)
    (hpl : TypedOracleCompiler.Run.PQ.plainsSL C dsR (outsOf ws vs ops) = some pl) :
    TypedOracleCompiler.Run.PQ.StretchFacts Fmt.oracle P C K dsR rs (outsOf ws vs ops)
      ⟨lab, c.rho, c.round⟩ roots pl :=
  ⟨fit, room,
    (traceL_of_readRounds P hP lab c c' ds ws vs rs ops roots h hr hops hround hmsg hfit hop).1,
    hpl⟩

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

/-- **The plan's side of the three stretches**, from the public test and the block bound: `FitL`
and room per chain (at the rounds `readL_of` uses). -/
theorem fits_whole (f : Fmt.Fld) (hfit : OnBytes.Three.Whole.fits R₁ R₂ R₃ 2 = true)
    (blocks : ∀ d ∈ (Dw).ds₁ ++ ((Dw).ds₂ ++ (Dw).ds₃), (bsRound f d.entry d.kind).b ≤ K) :
    (FitL (toRDs (Dw).ds₁) (R₁.map (·.1)).dropLast ∧
      ∀ r ∈ (R₁.map (·.1)).dropLast, Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K) ∧
    (FitL (toRDs (Dw).ds₂) (R₂.map (·.1)) ∧
      ∀ r ∈ R₂.map (·.1), Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K) ∧
    (FitL (toRDs (Dw).ds₃) (R₃.map (·.1)) ∧
      ∀ r ∈ R₃.map (·.1), Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K) := by
  obtain ⟨f₁, f₂, f₃⟩ := rootsFit_of_fits R₁ R₂ R₃ hfit
  have F₁ := fit₁_of a R₁ R₂ R₃ f₁
  have F₂ := fit₂_of a R₁ R₂ R₃ f₂
  have F₃ := fit₃_of a R₁ R₂ R₃ f₃
  refine ⟨⟨F₁, room_of_fitL f K _ _ F₁ fun d hd => ?_⟩, ⟨F₂, room_of_fitL f K _ _ F₂ fun d hd => ?_⟩,
    ⟨F₃, room_of_fitL f K _ _ F₃ fun d hd => ?_⟩⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact blocks d' (List.mem_append_left _ hd')
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact blocks d' (List.mem_append_right _ (List.mem_append_left _ hd'))
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact blocks d' (List.mem_append_right _ (List.mem_append_right _ hd'))

/-- The shared chain ends in a sealed round, from the public test. -/
theorem sealLast_whole (hfit : OnBytes.Three.Whole.fits R₁ R₂ R₃ 2 = true) :
    SealLast (toRDs (Dw).ds₂) := by
  obtain ⟨-, f₂, -⟩ := rootsFit_of_fits R₁ R₂ R₃ hfit
  obtain ⟨-, r₂, e₂, s₂⟩ := seals_of_fits R₁ R₂ R₃ hfit
  exact sealLast_of a R₁ R₂ R₃ f₂ r₂.1 (by rw [List.getLast?_map, e₂]; rfl) s₂.fit

/-- **A5b: upstream `whole_line` at a whole file**, reader-free. The wires, the joining round,
the front/seam roots (none) and the shared chain's seal are discharged; the stretches, the roots
split, the laws on `g`, the 32-byte starts and the start spells stay. -/
theorem whole_line_whole (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (hO : ∀ s, (O s).size = 32) (P₁ P₂ P₃ : Fmt.Plan) (hkit₁ : KitFits P₁.field C K chal)
    (hkit₂ : KitFits P₂.field C K chal) (hkit₃ : KitFits P₃.field C K chal)
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L t) (annOf L t))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi) (π : OneProtocolProof 256 (Dd).batch)
    (hfit : OnBytes.Three.Whole.fits R₁ R₂ R₃ 2 = true)
    (rest : List (Dig 256)) (rs₁ rs₂ rs₃ : List Fmt.Round)
    (ros₁ ros₂ ros₃ : List Fmt.RoundOut) (c₁ c₂ c₃ : Fmt.Chain) (ro₁ ro₂ ro₃ : Array ByteArray)
    (hroots : π.roots = rootsD ros₁ ++ (rootsD ros₂ ++ (rootsD ros₃ ++ rest)))
    (F₁ : StretchFacts O P₁ C K (toRDs (Dw).ds₁) rs₁ ros₁ c₁ ro₁ (pls₁ (Dd) π).2)
    (F₂ : StretchFacts O P₂ C K (toRDs (Dw).ds₂) rs₂ ros₂ c₂ ro₂ (pls₂ (Dd) π).2)
    (F₃ : StretchFacts O P₃ C K (toRDs (Dw).ds₃) rs₃ ros₃ c₃ ro₃ (pls₃ (Dd) π).2)
    (R₁' : RowEnd (fun _ => L) C K g t O c₁.label (toRDs (Dw).ds₁)
      (fun z => embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + 1) (c₁.round + 1))
    (R₂' : RowShE (fun _ => L) C K g t O c₂.label (toRDs (Dw).ds₂)
      (fun z => embL₂ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + (Ch).c₁.length + 1) (c₂.round + 1))
    (R₃' : RowEnd (fun _ => L) C K g t O c₃.label (toRDs (Dw).ds₃)
      (fun z => embL₃ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + (Ch).c₁.length + (Ch).c₂.length + 1) (c₃.round + 1))
    (z₁ : c₁.rho.size = 32) (z₂ : c₂.rho.size = 32) (z₃ : c₃.rho.size = 32) (cS : Dig 256)
    (s0 : (g (OracleName.fb t) (⟨0, .f1 cms ((xin x).map L.early) π.salt, [],
                embL₁ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr (pls₁ (Dd) π).1))⟩ : FbIn 256 L t) :
      (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₁.rho)
    (sG : ∀ ρ : Bits, ρ.length = 256 →
      bitsToBytes ρ = (endOf (Fmt.HO O) rs₁ ros₁ c₁).rho →
      (g (OracleName.g t) (⟨0 + (Ch).c₁.length, ρ, [],
                embL₂ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr ((RAnn.ofShared .sh (plainRound TJ tJ)).plain
                  (pls₂ (Dd) π).1).2))⟩ : JoiningRoundQuery 256 L t) : Dig 256) = cS)
    (s4 : (g (OracleName.fb t) (⟨0 + (Ch).c₁.length,
                .f4 cms (List.ofFn π.rtreq), [], embL₂ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inl
                  ((RAnn.ofShared .sh (plainRound TJ tJ)).plain (pls₂ (Dd) π).1).1))⟩ :
              FbIn 256 L t) : (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₂.rho)
    (s3 : (g (OracleName.fb t) (⟨0 + (Ch).c₁.length + (Ch).c₂.length,
                .f3 (List.ofFn (bytesToDig (sealOf (Fmt.HO O) rs₂ ros₂ c₂))) (List.ofFn cS), [],
                embL₃ (rF := plainRS TF tF) (rJ := plainRS TJ tJ) (r3 := plainRS T3 t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr (pls₃ (Dd) π).1))⟩ : FbIn 256 L t) :
      (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₃.rho)
    (hl₁ : xin x = none ∨ ∀ k, k < (toRDs (Dw).ds₁).length → L.late ≠ some (0 + 1 + k))
    (hl₃ : xin x = none ∨ ∀ k, k < (toRDs (Dw).ds₃).length →
      L.late ≠ some (0 + (Ch).c₁.length + (Ch).c₂.length + 1 + k)) :
    ∃ (a' : Out 256 (Ch).c₁) (b : Out 256 (Ch).c₂) (e : Out 256 (Ch).c₃) (v' : Bits),
      (run₁ t (Dd) (Wq) embP xin cms x π).det g = some a' ∧
      (run₂ t (Dd) (Wq) embP xin cms x π a').det g = some b ∧
      (run₃ t (Dd) (Wq) embP xin cms x π a' b).det g = some e ∧
      (recomputeChainOfProof t (Dd).batch (Wq) embP xin cms x π).det g = some (glue a' b e) ∧
      (glue a' b e).2.2 = .aft v' cS ∧
      a'.2.1 = ((none, some []), rtSL C (toRDs (Dw).ds₁) ros₁) ∧
      b.2.1 = ((some [], some []), rtShL C (toRDs (Dw).ds₂) ros₂) ∧
      e.2.1 = ((none, some []), rtSL C (toRDs (Dw).ds₃) ros₃) ∧
      drawnSL C (toRDs (Dw).ds₁) a'.1.2 = ros₁.map (·.drawn) ∧
      SameButSeal (drawnSL C (toRDs (Dw).ds₂) b.1.2) (ros₂.map (·.drawn)) ∧
      drawnSL C (toRDs (Dw).ds₃) e.1.2 = ros₃.map (·.drawn) ∧
      passSL C (toRDs (Dw).ds₁) a'.1.2 = passL (Fmt.HO O) rs₁ ros₁ c₁ ∧
      passSL C (toRDs (Dw).ds₂) b.1.2 = passL (Fmt.HO O) rs₂ ros₂ c₂ ∧
      passSL C (toRDs (Dw).ds₃) e.1.2 = passL (Fmt.HO O) rs₃ ros₃ c₃ := by
  have hS := sealLast_whole a R₁ R₂ R₃ hfit
  exact whole_line g O hO P₁ P₂ P₃ chal hkit₁ hkit₂ hkit₃
    (wireSilent (K + 1) TF tF _) (wireSilent (K + 1) TJ tJ _) (wireSilent (K + 1) T3 t3 _)
    (joinKind TJ tJ) (wireSilent_depthJ (K + 1) TJ tJ _) (wireSilent_depth0 (K + 1) TJ tJ _)
    (hw₁ C K chal (Dw) tF tJ t3 silent run) (hw₂ C K chal (Dw) tF tJ t3 silent run)
    (hw₃ C K chal (Dw) tF tJ t3 silent run) [] [] rest rs₁ rs₂ rs₃ ros₁ ros₂ ros₃ c₁ c₂ c₃
    ro₁ ro₂ ro₃ hroots rfl (Nat.zero_le _) rfl (Nat.zero_le _) F₁ F₂ F₃ hS R₁' R₂' R₃' z₁ z₂ z₃
    cS s0 sG s4 s3 hl₁ hl₃

end Whole

end FlashVerify.Arm
