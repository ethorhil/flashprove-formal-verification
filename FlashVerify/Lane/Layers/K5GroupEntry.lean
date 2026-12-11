import FlashVerify.Lane.Layers.K5GroupMid
import FlashVerify.Contract.ArmCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 group Duty, piece P4: the entry converter e₀ at SPEC level (ruling 260, Option B of ruling 291)

**Layer: the block-duty layer over the run `Q`**, from a CHUNK-SPEC hypothesis. No circuit here.
This file states `E0Spec`, the abstract statement e₀'s circuit will prove about its public cells
(its digest in, its digest out, everything else hidden), and proves that any ensemble sound for
`E0Spec` gives `dutyG`'s `h₀`:

  `ChunkFwd (Bnd D.qB Fs k) ((mfG D A rhoC hc lab r0 wk n0).cut 0) k k`

at `A := AG C e` (chain 1's cut, `ChainCut.At`), `rhoC := rhoG e` (the carry's chain value) and
`hc := fun _ => hc0` (a constant hearing start, plan §5).

## Option B (ruling 291)

e₀ checks NOTHING about the seat: no `SeatOk`, `n0`, `FreeIn`, size or `r0` check (those are e₁'s,
P5). `A := C.At`, so `QBlock.frameQ_of_cutQ` applies unchanged with `hB := hBB`.

## What e₀ proves (`E0Spec`), step by step (plan §3, steps 1–3, 6, 7)

1. opens its input digest `digIn` into a chain digest `di₀` and handle cells `hnd`:
   `W digIn di₀ (digestOf hnd)`;
2. opens `di₀` into chain-1 cut cells `yc`: `digestOf di₀ = stateHash (C.sb.enc yc)`;
3. reads the carry cells `rd yc` (at the template `cutOf`, `rd yc = yc.2.2.1`, `rd_cutOf`);
6. writes K5's start cells `g`, related by `R5G` to the state with chain value read from
   `(rd yc).rho` and hearing `{hc0 with ev := []}` (an empty log), and their digest `xo.inner`;
7. writes the K5 handle `xo.handle` of the frame object `⟨digIn, hnd⟩ : RunFr` (`bfG`) and
   `digOut = stateHash (frameSb.enc xo)`.

## Hypotheses, by provenance

* `hWB : QBlock.WBind D.W` — **Composition's object** (concrete `QFrameData`, ruling 291(1); the
  proposed `wrapF` has a ~15-line `WBind`, plan §1).
* `hBB : ∀ i pub di t, (D.BB .one).ArmCut i pub di t → C.At di (e t)` — **Composition's object**
  (chain 1's `BFrame` is `armB` at some `C`, where this is `Iff.rfl`, ArmCut.lean:264-276); `e` is
  the cast `(St.C.LB .one).σ → ChainSt S` (`qChains_LB_one`, identity at `qChains`).
* `hrd : ∀ yc x, C.Rel yc x → (rd yc).Holds x.1.2` — **Layers' instantiation obligation**: which
  cells of `C`'s layout hold the carry. At the template `cutOf` it is PROVED (`rd_cutOf`), so it
  is discharged as soon as Composition's `C` is a `cutOf`.
* `hph : ∀ s, Fs.Inv k s → PhaseAt y St.C k s` — **Composition's object** (the run's fact family
  contains `phaseFacts`; then it is `inv_phaseFacts`, Q.lean:615).
* `h1 : y.lb < k`, `h2 : k < y.c12` — **Composition / `BlocksDecomp`** (block `k` is inside chain 1,
  so `qCut k` is chain 1's cut, `qCut_proofOne`; plan §0, INFERRED true for every group).
* `E0Spec …` itself — **class (a) checks of the future e₀ circuit** (each conjunct is a hash or a
  copy the circuit performs on cells it holds; none is a property of prover-supplied data that the
  circuit does not check). `hc0` is a static constant (plan §5); `rd` is a static cell selector.

## Non-vacuity

`entry_pt` concludes a mid cut at local `0`: a record behind `digOut` that (i) FRAMES the block's
start state `s` — chain 1's phase, the record's `hnd` equals the run frame's handle `fh (frame s)`,
and the record's `run` digest wraps a chain digest meeting chain 1's cut at `get s` — and (ii)
stands for K5's start `initG` at `get s`, i.e. chain value `rhoC (get s)` and an empty log. If it
were false, e₀ could hand the mid chunk (a) a record whose handle cells are another block's run
frame handle (rejected: `WBind` pins `hnd` to `fh (frame s)` given `Bnd k`'s wrapper at `digIn`),
(b) a record whose K5 start chain value is not the carry's (rejected: `ChainCut.at_open` pins `yc`
to the cut cells behind `di₀`, `WBind` pins `di₀` to the cut's digest, and `hrd` reads the carry's
`rho` off `yc`), or (c) a start with a non-empty log (rejected: `R5G.Rel g ⟨_, {hc0 with ev := []}⟩`).
Each rejection is up to a BLAKE2b collision, which is the `ChunkFwd` exit.
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Contract
open FlashVerify.Contract.Join (DigPred Wrap ChunkFwd FrameCells frameSb)
open FlashVerify.Contract.ChainSeq (MidFrame)
open FlashVerify.Contract.ArmCut (ChainCut ChainSt CarryCutH)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Front.RunSt
open FlashVerify.Front.RunSt.QBlock
open Air.Flat

/-! ## 1. The chunk spec -/

/-- **e₀'s chunk spec** (Option B; the statement its circuit will prove about its public cells).
Witness: the chain digest `di₀` and handle cells `hnd` inside `digIn`, chain 1's cut cells `yc`
behind `di₀`, K5's start cells `g`, and the framed output cells `xo`. Checks: the opening of
`digIn` (`W`), the opening of `di₀` (`C.sb`), the start cells relate to chain value
`(rd yc).rho` and hearing `{hc0 with ev := []}` (`R5G`), and the output record (`sbG`, `bfG`,
`frameSb`). Parameters `W`, `C`, `rd`, `hc0` are static (no per-proof data). -/
def E0Spec {nP nO : ℕ} {S : Type} (W : Wrap) (C : ChainCut S)
    (rd : C.Cells (F P) → CarryCutH (F P)) (hc0 : HS) (c : ChunkPub nP nO (F P)) : Prop :=
  ∃ (di₀ hnd : Digest32 (F P)) (yc : C.Cells (F P)) (g : GCut (F P)) (xo : FrameCells (F P)),
    W c.digIn di₀ (digestOf hnd) ∧
    digestOf di₀ = stateHash (C.sb.enc yc) ∧
    R5G.Rel g ⟨wordsBA ((rd yc).rho.toList.map wordOf), { hc0 with ev := [] }⟩ ∧
    digestOf xo.inner = stateHash (sbG.enc g) ∧
    digestOf xo.handle = bfG.handle stateHashI (⟨c.digIn, hnd⟩ : RunFr (F P)) ∧
    digestOf c.digOut = stateHash (frameSb.enc xo)

/-- **`hrd` at the template** (`ArmCut.cutOf`): the carry cells are `yc.2.2.1`. -/
theorem rd_cutOf {S : Type} {FC LC : TypeMap} [ProvableType FC] [ProvableType LC]
    {FrontOk : FC (F P) → Prop} {Law : LC (F P) → S → Arm.RunCtx → Prop} {E : ArmCut.CtxEnc}
    {Lb : ℕ} {sb : StateBytes (ArmCut.CutCells FC LC) Lb} :
    ∀ yc x, (ArmCut.cutOf FC LC FrontOk Law E sb).Rel yc x → yc.2.2.1.Holds x.1.2 :=
  fun _ _ h => h.2.2.1

/-! ## 2. The instance and the forward fact -/

section Inst

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
variable (D : QFrameData nP nO y BW inhB St) {S : Type} (C : ChainCut S)
  (e : (St.C.LB .one).σ → ChainSt S) (rd : C.Cells (F P) → CarryCutH (F P)) (hc0 : HS)
  (lab r0 wk n0 : ℕ)

/-- **`A` (Option B)**: chain 1's digest meaning is its cut `C.At`, read through the cast `e`. -/
def AG : Digest32 (F P) → (St.C.LB .one).σ → Prop := fun di t => C.At di (e t)

/-- **`rhoC`** (plan §5): the carry's chain value, read through the cast `e`. -/
def rhoG : (St.C.LB .one).σ → ByteArray := fun t => (e t).1.2.rho

/-- **The entry converter's forward fact, pointwise** (block-duty layer, from e₀'s chunk spec):
a chunk whose public cells meet `E0Spec` carries `Bnd k` at its input digest to K5's mid cut at
local `0` behind its output digest, at one whole position `k … k` (`s' = s`), or a BLAKE2b
collision. Non-vacuity and hypotheses: module doc. -/
theorem entry_pt (hWB : WBind D.W)
    (hBB : ∀ i pub di t, (D.BB .one).ArmCut i pub di t → C.At di (e t))
    (hrd : ∀ yc x, C.Rel yc x → (rd yc).Holds x.1.2)
    (Fs : JoinB.Facts (Q y BW inhB St)) {k : ℕ} (h1 : y.lb < k) (h2 : k < y.c12)
    (hph : ∀ s, Fs.Inv k s → PhaseAt y St.C k s)
    (c : ChunkPub nP nO (F P)) (hs : E0Spec D.W C rd hc0 c) :
    ChunkFwd (JoinB.Bnd D.qB Fs k)
      ((mfG D (AG C e) (rhoG e) (fun _ => hc0) lab r0 wk n0).cut 0) k k c := by
  intro s hb
  obtain ⟨hcut, hinv, -⟩ := hb
  obtain ⟨di₀, hnd, yc, g, xo, ho, hyc, hg, hin, hh, hout⟩ := hs
  have hPh : (lensProof (y := y) (inhB := inhB) (St := St) .one).Ph s :=
    ph_of_phaseAt_proof .one (Layout.posAt_proof_one h1 h2) (hph s hinv)
  rw [QFrameData.qB_armCut, D.qCut_proofOne (by omega) (by omega)] at hcut
  have hcQ : cutQ (lensProof (y := y) (inhB := inhB) (St := St) .one) (D.fhB .one) D.W
      ((D.BB .one).ArmCut ((lensProof (y := y) (inhB := inhB) (St := St) .one).lpos k))
      c.pub c.digIn s := hcut
  -- the frame: `frameQ_of_cutQ` at the record `(xo, ⟨digIn, hnd⟩)`
  have hF := frameQ_of_cutQ (X := FrameCells (F P) × RunFr (F P)) hWB (A := AG C e)
    (hQ := fun x => x.2.run) (hx := fun x => digestOf x.2.hnd)
    (fun pub di t h => hBB _ pub di t h) hcQ hPh (x := (xo, ⟨c.digIn, hnd⟩)) rfl ho
  -- the chain value: `WBind` pins `di₀` to the cut's digest, `at_open` pins `yc`, `hrd` reads `rho`
  obtain ⟨di, hW, hA⟩ := hcQ
  rcases hWB c.digIn di di₀ _ _ hW ho with ⟨rfl, -⟩ | hcol
  · rcases ArmCut.ChainCut.at_open (hBB _ _ _ _ hA) hyc with hrel | hcol
    · have hrho := (hrd yc _ hrel).1
      rcases hF with hF | hcol
      · refine Or.inl ⟨s, MidFrame.cut_start _ ((xo, ⟨c.digIn, hnd⟩) :
          FrameCells (F P) × RunFr (F P)) ⟨hout, hh⟩ hF ⟨g, hin, ?_⟩,
          (Q y BW inhB St).segment_refl k s⟩
        show R5G.Rel g ⟨(e ((lensProof (y := y) (inhB := inhB) (St := St) .one).get s)).1.2.rho,
          { hc0 with ev := [] }⟩
        rw [hrho]
        exact hg
      · exact Or.inr hcol
    · exact Or.inr hcol.toBlake2b
  · exact Or.inr hcol

/-- **The entry converter's forward fact at the ensemble** (`dutyG`'s `h₀`): an ensemble sound for
`E0Spec` (at every balance check) is sound for `ChunkFwd (Bnd D.qB Fs k) (mf.cut 0) k k`. -/
theorem entry_fwd (hWB : WBind D.W)
    (hBB : ∀ i pub di t, (D.BB .one).ArmCut i pub di t → C.At di (e t))
    (hrd : ∀ yc x, C.Rel yc x → (rd yc).Holds x.1.2)
    (Fs : JoinB.Facts (Q y BW inhB St)) {k : ℕ} (h1 : y.lb < k) (h2 : k < y.c12)
    (hph : ∀ s, Fs.Inv k s → PhaseAt y St.C k s)
    (e₀ : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e₀.Soundness balance (fun _ _ => True)
      (E0Spec D.W C rd hc0)) :
    ∀ balance : Balance (F P), e₀.Soundness balance (fun _ _ => True)
      (ChunkFwd (JoinB.Bnd D.qB Fs k)
        ((mfG D (AG C e) (rhoG e) (fun _ => hc0) lab r0 wk n0).cut 0) k k) :=
  fun balance c hts ha hst =>
    entry_pt D C e rd hc0 lab r0 wk n0 hWB hBB hrd Fs h1 h2 hph c (he balance c hts ha hst)

end Inst

end FlashVerify.Lane.Layers.K5G
