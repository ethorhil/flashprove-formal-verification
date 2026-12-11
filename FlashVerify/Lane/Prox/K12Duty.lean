import FlashVerify.Lane.Prox.K12DutyGen
import FlashVerify.Lane.Prox.K12ChunkValueLaw
import FlashVerify.Lane.Prox.K12ChunkSeqG

/-!
# K12-DUTY: K12-C's chunks as one `JoinB.Duty` over chain 1's `L_c` (instance `proof_1_2`)

**Re-typed onto the run stack (Gate C; rulings 134/184, route (A), route (i)).** Chain 1's sequence
is `Lc₁ FD K lab` with static `K : Arm.BCfg`; its state is `(S₁ × ChainCarry) × Arm.RunCtx`, the
per-proof context (run value, statement, taken trees, `decl`) in the STATE. K12's local sequence is
the guarded `Lloc₁₂ K lab := K12ChunkSeqG.seqGR .proof_1_2 K lab 0` (state
`K12ChunkSeq.State × Arm.RunCtx`), whose parts check `armStepB`'s paths and words at
`Arm.BCtx.of K R` for the state's own `R`. No `BCtx` and no run value is a Lean argument here.

K12's instance `proof_1_2` is ONE block of chain 1: `chainPost[1]` (back = `[K2, K12, K13, K1]`),
at the flat index `k₁₂ FD = postIdx FD.first 1` (`blocks_at_post`, no `BlocksDecomp` needed).
Its `N` chunks (stage chunks, then BASE) all run inside that block.

* `mf₁₂`: the `MidFrame` (cells `Cells R`, digest law `d = H(sb.enc x)`, `Rel x t := relE.Rel x t.1
  ∧ Ctx x t.2`, frame `Fr` and local start `init` as parameters).
* `withCtx`: a `StateRelR` on `S` beside a context law `Ctx`, as a `StateRelR` on `S × RunCtx`
  (unique when `Ctx` pins the context up to a collision); `relER` is `withCtx relE`.
* `locFwd_of_fwdR`: K12-C's guarded forward clause (`FwdR`, over `seqGR` segments) plus `FrameCopy`
  is the duty's local framed chunk law.
* `chainSeq_segment_at_post`: a step of `chainSeq` at a back block (`blocks_at_post` +
  `chainSeq_step_iff`); `wholeStepS_of_lift`: the whole-step lemma from the named lift `K12ArmLift`.
* `k12Duty₁ : Duty (Q := Lc₁ FD K lab) B Fs (k₁₂ FD) (k₁₂ FD + 1)` and `k12Duty₁_sound`.

Named premises (`docs/lane-notes/PROX-GATEC-STATE.md`): `hK` (the guarded chunk soundness: K12-C's
forward clause over `seqGR`, (a) owner Prox; **discharged** by the guarded `chunkSoundR` twin in
`K12ChunkSoundG.hK_of_twin`, wired as `K12ChunkSoundG.k12Duty₁_sound_twin`, ruling 252), `hFr` (frame copy),
`hb` (stored chain 1's back slot 1), `hlift` (`K12ArmLift`, discharged by `K12DutyEns.k12ArmLift_of`),
`hE` (entry tie), `hX` (exit tie), `hkeep`, `hmakes`; and the context law `Ctx`.

**The context law `Ctx` (ruling 252 Q2, sharpened by ruling 261).** Because the K12-C kind's type
mentions `Ctx`, `Ctx` is in effect a CIRCUIT-FAMILY parameter, and it is sound only as the STATIC
relation `Ctx := fun x R => x.ctx.Holds E R` (the `ArmCut.RunCtxH` handle read from the cells,
`E : ArmCut.CtxEnc` the public context encoding). That is the instantiation obligation. `hCtx`
(injectivity) alone does NOT exclude a law that pins one proof's `R` (e.g. `fun _ R => R = R₀` is
injective and is forbidden: `R` is per-proof). **Paid by `K12ChunkValueLaw.ctxLaw`** (exactly that
form; `K12ChunkValueLaw.Cells` now carries the handle, `RecCut.ctx`) with `hCtx :=
K12ChunkValueLaw.ctxLaw_inj` (from `RunCtxH.holds_inj`, given `E.H.InStatement`); instantiated in
`K12Duty.relERctx` and `K12ChunkSoundG.k12Duty₁_sound_ctx`. Still open, at the CIRCUIT layer: that
K12-C's cells really carry the chain's handle (the `KC` rows' (a) duty: the handle cells are copied
from the cut, so `ctxLaw` holds at every cut), and which `CtxEnc` is used (ArmCut's instantiation
obligation on main).
The generic statements (`mf₁₂`/`FwdR`/`k12Duty₁`/`k12Duty₁_sound`) keep `Ctx` as a THEOREM VARIABLE;
the per-proof `R` lives in the STATE (`(… ) × Arm.RunCtx`), never in `Ctx`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12Duty

open FlashVerify.Contract FlashVerify.Contract.ChainSeq
open Air.Flat
open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Contract.Join (DigPred ChunkFwd)
open FlashVerify.Contract.JoinB (BFrame Facts Bnd dcut Duty)
open FlashVerify.Lane.Prox.K12DutyGen

/-! ## 1. A step of `L_c` at a back block -/

/-- The flat index of `chainPost c`'s block `m`. -/
def postIdx {S Cl : Type} (c : Chain S Cl) (m : ℕ) : ℕ :=
  (chainPre c).length + (c.links.flatMap Link.blocksInOrder).length + m

/-- **A back block's step as a segment of `chainSeq`** (`blocks_at_post` + `chainSeq_step_iff`),
the context `Rc` read from the state and kept. -/
theorem chainSeq_segment_at_post {S Cl : Type} (K : Arm.BCfg) (lab ft : ℕ) (c : Chain S Cl)
    (m : ℕ) (b : Block S Cl) (hb : (chainPost c)[m]? = some b) (s s' : S) (cr cr' : ChainCarry)
    (Rc : Arm.RunCtx) (w : BlockWit)
    (h : ∃ vs, FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds w.rounds =
        some (vs, cr') ∧
      Arm.opensOK (Arm.BCtx.of K Rc) cr.roots b.rounds (vs.map (·.drawn)) w.rounds w.leaves = true ∧
      Arm.wordsOK vs (w.leaves.map Arm.colOfLeaf) = true ∧
      blockStep ft b s (vs, w.leaves.map Arm.colOfLeaf) = some s') :
    (chainSeq K lab ft c.blocksInOrder).Segment (postIdx c m) (postIdx c m + 1) ((s, cr), Rc)
      ((s', cr'), Rc) := by
  obtain ⟨vs, hr, ho, hwd, hs⟩ := h
  apply segment_of_step K lab ft c.blocksInOrder _ _ _ w
  rw [chainSeq_step_iff]
  exact ⟨rfl, b, vs, (blocks_at_post c m).trans hb, hr, ho, hwd, hs⟩

/-! ## 2. The facts made in a span, `posFact` shape -/

/-- **`makes` for a `posFact` family** (§19.2 item 3: `posFact j` made at `j`): in a span
`k … k+1` the only fact made is `pf (k+1)`. -/
theorem makes_of_posFact {Q : SeqSpec} (pf : ℕ → JoinB.Fact Q) (hm : ∀ j, (pf j).made = j)
    (k : ℕ) (Pre : Q.σ → Q.σ → Prop)
    (h : ∀ s s', Pre s s' → (pf (k + 1)).P s') :
    ∀ (i : (⟨ℕ, pf⟩ : Facts Q).ι) s s', Pre s s' →
      ((⟨ℕ, pf⟩ : Facts Q).fact i).made = k + 1 → ((⟨ℕ, pf⟩ : Facts Q).fact i).P s' := by
  intro i s s' hp hmi
  have hi : (i : ℕ) = k + 1 := (hm i).symm.trans hmi
  subst hi
  exact h s s' hp

/-! ## 3. A cell relation beside the context -/

/-- **A state relation beside a context law**: `Rl` on the local state, `Ctx` on the context
(the cells' context handle stands for `R`). Unique (up to `E` on the state, exactly on the
context) when `Ctx` pins the context up to a collision, as `ArmCut.RunCtxH.holds_inj` does. -/
def withCtx {S : Type} {E : S → S → Prop} (Rl : StateRelR S E)
    (Ctx : Rl.Cells (F P) → Arm.RunCtx → Prop)
    (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision) :
    StateRelR (S × Arm.RunCtx) (fun a b => E a.1 b.1 ∧ a.2 = b.2) where
  Cells := Rl.Cells
  Rel x a := Rl.Rel x a.1 ∧ Ctx x a.2
  unique x a b ha hb := by
    rcases Rl.unique x a.1 b.1 ha.1 hb.1 with h1 | h1
    · rcases hCtx x a.2 b.2 ha.2 hb.2 with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h2
    · exact Or.inr h1

/-! ## 4. K12's mid frame at chain 1 -/

section Chain1

variable {Xi : Type} (FD : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ)
variable {V : Type} {formVals : OnBytes.Form → V} (RB : Ledger.BlobFor T12)
  (HL : K12ChunkValueLaw.HistLaw formVals) (R : ℕ) (H : CutHashI) (hH : H.InStatement)
  {Lb : ℕ} (sb : StateBytes (K12ChunkValueLaw.Cells R) Lb)
variable {nP nO : ℕ}

/-- K12's guarded local sequence for `proof_1_2` (chain 1: first own tree `0`), context in the
state. -/
abbrev Lloc₁₂ : SeqSpec := K12ChunkSeqG.seqGR .proof_1_2 K lab 0

/-- Chain 1's K12 block: `chainPost[1]`. -/
abbrev k₁₂ : ℕ := postIdx FD.first 1

/-- **K12's cell relation with the context**: `relE` on the local state beside `Ctx`. -/
def relER (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
    (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision) :
    StateRelR (K12ChunkSeq.State × Arm.RunCtx)
      (fun a b => K12ChunkViewParts.stateEquiv K12ChunkValueLaw.ErasedEq12 a.1 b.1 ∧ a.2 = b.2) :=
  withCtx (K12ChunkValueLaw.relE RB R H hH HL) Ctx hCtx

/-- **`relER` at K12's context law** (ruling 252 Q2 / 261): `Ctx := K12ChunkValueLaw.ctxLaw R E`
(`fun x R => x.ctx.Holds E R`, the `ArmCut.RunCtxH` handle read from the cells), `hCtx` from
`K12ChunkValueLaw.ctxLaw_inj`. `E` is the public context encoding (static). -/
def relERctx (E : ArmCut.CtxEnc) (hEH : E.H.InStatement) :
    StateRelR (K12ChunkSeq.State × Arm.RunCtx)
      (fun a b => K12ChunkViewParts.stateEquiv K12ChunkValueLaw.ErasedEq12 a.1 b.1 ∧ a.2 = b.2) :=
  relER RB HL R H hH (K12ChunkValueLaw.ctxLaw R E) (K12ChunkValueLaw.ctxLaw_inj R E hEH)

/-- `relERctx` unfolded: `relE` on the local state and the context handle on the context. -/
theorem relERctx_rel_iff (E : ArmCut.CtxEnc) (hEH : E.H.InStatement)
    {x : K12ChunkValueLaw.Cells R (F P)} {t : K12ChunkSeq.State × Arm.RunCtx} :
    (relERctx RB HL R H hH E hEH).Rel x t ↔
      (K12ChunkValueLaw.relE RB R H hH HL).Rel x t.1 ∧ x.ctx.Holds E t.2 :=
  Iff.rfl

/-- **K12's `MidFrame` at chain 1**: cells `Cells R`, `W pub d x := d = H(sb.enc x)`,
`Rel x t := relE.Rel x t.1 ∧ Ctx x t.2`; `Fr` (frame), `init` (local start from the block's start
state) and `Ctx` (the context law) are parameters. -/
def mf₁₂ (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ)
    (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop) :
    MidFrame nP nO (Lc₁ FD K lab) (Lloc₁₂ K lab) where
  X := K12ChunkValueLaw.Cells R (F P)
  W _ d x := digestOf d = stateHash (sb.enc x)
  Frame := Fr
  Rel x t := (K12ChunkValueLaw.relE RB R H hH HL).Rel x t.1 ∧ Ctx x t.2
  init := init

/-- **K12-C's guarded forward clause** for chunk `i`: every record behind `digIn` standing for a
local state and context goes to a record behind `digOut` standing for a state reached by a
**guarded** (`seqGR`) segment, at the same context. -/
def FwdR (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop) {N : ℕ}
    (cs : Cuts (Lloc₁₂ K lab) N)
    (Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ (x : K12ChunkValueLaw.Cells R (F P)) (t : K12ChunkSeq.State × Arm.RunCtx),
    digestOf c.digIn = stateHash (sb.enc x) →
    (K12ChunkValueLaw.relE RB R H hH HL).Rel x t.1 ∧ Ctx x t.2 →
    (∃ (x' : K12ChunkValueLaw.Cells R (F P)) (t' : K12ChunkSeq.State × Arm.RunCtx),
      digestOf c.digOut = stateHash (sb.enc x') ∧
      ((K12ChunkValueLaw.relE RB R H hH HL).Rel x' t'.1 ∧ Ctx x' t'.2) ∧
      (Lloc₁₂ K lab).Segment (cs.pos i.val) (cs.pos (i.val + 1)) t t' ∧
      (i.val + 1 = N → Finish c.pub x')) ∨ HashCollision

/-- A chunk spec at `relER` (the guarded twin's shape) gives the forward clause. -/
theorem fwdR_of_chunkSpecR (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
    (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision) {N : ℕ}
    (cs : Cuts (Lloc₁₂ K lab) N)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P))
    (h : ChunkSpecR (relER RB HL R H hH Ctx hCtx) cs sb Start Finish i c) :
    FwdR K lab RB HL R H hH sb Ctx cs Finish i c :=
  h.2

/-- **Frame copy** (a chunk's rows copy the frame): every record behind `digIn` framing `s` has
every record behind `digOut` framing `s` too. -/
def FrameCopy (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ x x' s, digestOf c.digIn = stateHash (sb.enc x) → digestOf c.digOut = stateHash (sb.enc x') →
    Fr x s → Fr x' s

/-- **The duty's local framed chunk law from K12-C's guarded forward clause and the frame copy.** -/
theorem locFwd_of_fwdR (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ)
    (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop) {N : ℕ}
    (cs : Cuts (Lloc₁₂ K lab) N)
    (Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P)) (h : FwdR K lab RB HL R H hH sb Ctx cs Finish i c)
    (hf : FrameCopy FD K lab R sb Fr c) :
    LocFwd (mf₁₂ FD K lab RB HL R H hH sb (nP := nP) (nO := nO) Fr init Ctx) Finish
      (cs.pos i.val) (cs.pos (i.val + 1)) (i.val + 1 = N) c := by
  intro x t s hW hF hR
  rcases h x t hW hR with ⟨x', t', hW', hR', hseg, hfin⟩ | hc
  · exact Or.inl ⟨x', t', hW', hf x x' s hW hW' hF, hR', hseg, hfin⟩
  · exact Or.inr hc.toBlake2b

/-! ## 5. The whole step -/

/-- **Named premise `K12ArmLift`** (the lift of K12's guarded local run to `armStepR`): a whole
local run from `init s` to `t` with `Done s t s'` keeps the context and gives one chain witness `w`
whose `readRounds` on the chain carry reads `b.rounds` to `s'.1.2`, whose opened leaves pass
`opensOK` at `BCtx.of K s.2` (the state's context), whose views and columns pass `wordsOK`, and whose
`blockStep` of the chain block `b` goes `s.1.1 ↦ s'.1.1`. **Discharged** by
`K12DutyEns.k12ArmLift_of` via `K12ArmLift.armLift` from `SeatShape` ((c), 4.4) alone: the leaves,
`opensOK` and `wordsOK` come from the guarded run (route (A)); no `OpensTie`. -/
def K12ArmLift (b : Block FD.S₁ FD.Cl) (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ)
    (Done : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ → (Lc₁ FD K lab).σ → Prop) : Prop :=
  ∀ s t s', (Lloc₁₂ K lab).Segment 0 (Lloc₁₂ K lab).len (init s) t → Done s t s' →
    s'.2 = s.2 ∧ ∃ (w : BlockWit) (vs : List Fmt.RoundView),
      FlashVerify.Lane.Head.RoundChannel.readRounds lab s.1.2 b.rounds w.rounds =
        some (vs, s'.1.2) ∧
      Arm.opensOK (Arm.BCtx.of K s.2) s.1.2.roots b.rounds (vs.map (·.drawn)) w.rounds
        w.leaves = true ∧
      Arm.wordsOK vs (w.leaves.map Arm.colOfLeaf) = true ∧
      blockStep 0 b s.1.1 (vs, w.leaves.map Arm.colOfLeaf) = some s'.1.1

/-- **The whole-step lemma at chain 1's K12 block**, from the chain layout `hb` and the lift. -/
theorem wholeStepS_of_lift (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ)
    (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
    (Done : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ → (Lc₁ FD K lab).σ → Prop)
    (b : Block FD.S₁ FD.Cl) (hb : (chainPost FD.first)[1]? = some b)
    (hlift : K12ArmLift FD K lab b init Done) :
    WholeStepS (mf₁₂ FD K lab RB HL R H hH sb (nP := nP) (nO := nO) Fr init Ctx) (k₁₂ FD) Done := by
  intro s t s' hseg hD
  obtain ⟨hR, w, vs, hr, ho, hwd, hs⟩ := hlift s t s' hseg hD
  obtain ⟨⟨s1, c1⟩, R1⟩ := s
  obtain ⟨⟨s1', c1'⟩, R1'⟩ := s'
  simp only at hR
  subst hR
  exact chainSeq_segment_at_post K lab 0 FD.first 1 b hb s1 s1' c1 c1' R1' w
    ⟨vs, hr, ho, hwd, hs⟩

/-! ## 6. The duty -/

/-- **K12's duty at chain 1** (`proof_1_2`): `N` chunks over the one block `k₁₂ … k₁₂ + 1` of
`Lc₁ FD K lab`, mid cuts `mf₁₂.cut (cs.pos j)` (zero `L_c` steps). -/
def k12Duty₁ (B : BFrame nP nO (Lc₁ FD K lab)) (Fs : Facts (Lc₁ FD K lab))
    (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ)
    (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop) {N : ℕ} (hN : 0 < N)
    (cs : Cuts (Lloc₁₂ K lab) N)
    (Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (Out : (Lc₁ FD K lab).σ → Prop)
    (Done : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ → (Lc₁ FD K lab).σ → Prop)
    (b : Block FD.S₁ FD.Cl) (hb : (chainPost FD.first)[1]? = some b)
    (hlift : K12ArmLift FD K lab b init Done)
    (hE : EntryTie B Fs (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init Ctx))
    (hX : ExitTie B (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init Ctx) Finish Out Done)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (hK : ∀ (i : Fin N) (balance : Balance (F P)), (ens i).Soundness balance (fun _ _ => True)
      (FwdR K lab RB HL R H hH sb Ctx cs Finish i))
    (hFr : ∀ (i : Fin N) (balance : Balance (F P)), (ens i).Soundness balance (fun _ _ => True)
      (FrameCopy FD K lab R sb Fr))
    (hkeep : ∀ s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → B.Keep s')
    (hmakes : ∀ i s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → Out s' →
      (Fs.fact i).made = k₁₂ FD + 1 → k₁₂ FD + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    Duty B Fs (k₁₂ FD) (k₁₂ FD + 1) :=
  blockDutyN B Fs (mf₁₂ FD K lab RB HL R H hH sb Fr init Ctx) cs (k₁₂ FD) Finish Out Done hN hE
    (wholeStepS_of_lift FD K lab RB HL R H hH sb Fr init Ctx Done b hb hlift) hX ens
    (fun i balance => soundness_mono (soundness_and (hK i balance) (hFr i balance))
      (fun c h => locFwd_of_fwdR FD K lab RB HL R H hH sb Fr init Ctx cs Finish i c h.1 h.2))
    hkeep hmakes

/-- **K12's duty at chain 1 is a sound span** (`Duty.sound`). -/
theorem k12Duty₁_sound (B : BFrame nP nO (Lc₁ FD K lab)) (Fs : Facts (Lc₁ FD K lab))
    (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ)
    (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop) {N : ℕ} (hN : 0 < N)
    (cs : Cuts (Lloc₁₂ K lab) N)
    (Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (Out : (Lc₁ FD K lab).σ → Prop)
    (Done : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ → (Lc₁ FD K lab).σ → Prop)
    (b : Block FD.S₁ FD.Cl) (hb : (chainPost FD.first)[1]? = some b)
    (hlift : K12ArmLift FD K lab b init Done)
    (hE : EntryTie B Fs (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init Ctx))
    (hX : ExitTie B (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init Ctx) Finish Out Done)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (hK : ∀ (i : Fin N) (balance : Balance (F P)), (ens i).Soundness balance (fun _ _ => True)
      (FwdR K lab RB HL R H hH sb Ctx cs Finish i))
    (hFr : ∀ (i : Fin N) (balance : Balance (F P)), (ens i).Soundness balance (fun _ _ => True)
      (FrameCopy FD K lab R sb Fr))
    (hkeep : ∀ s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → B.Keep s')
    (hmakes : ∀ i s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → Out s' →
      (Fs.fact i).made = k₁₂ FD + 1 → k₁₂ FD + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    JoinB.SpanSound B Fs (k₁₂ FD) (k₁₂ FD + 1)
      (k12Duty₁ FD K lab RB HL R H hH sb B Fs Fr init Ctx hN cs Finish Out Done b hb hlift hE hX
        ens hK hFr hkeep hmakes).Acc :=
  (k12Duty₁ FD K lab RB HL R H hH sb B Fs Fr init Ctx hN cs Finish Out Done b hb hlift hE hX ens
    hK hFr hkeep hmakes).sound

end Chain1

end FlashVerify.Lane.Prox.K12Duty
