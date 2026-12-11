import FlashVerify.Lane.Layers.K5GroupMid
import FlashVerify.Lane.Layers.K5SeatStored
import FlashVerify.Front.QChains
import FlashVerify.Lane.Layers.K5GroupWords

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 group Duty, piece P3: the whole-step glue at the run `Q` (ruling 260)

**Layer: the block-duty layer over the run `Q`**, at chain 1 (`lensProof .one`). P2's `mfG` is a
`MidFrame` whose local sequence is K5's group run `Q5G`; `blockDutyPlaced` needs its whole-step
lemma: a whole local run plus a `Done` fact is ONE step of `Q` at K5's position `k`. This file
proves it (`wholeStepG`) from the chain-layer step (`stepG_of_run`), which reads K5's step off
`seated_stored` part (3) and `ChainSeq.chainSeq_step_at_link`.

## What is proved
* `stepG_of_run` (**chain layer**, chain 1 = `chainSeq K lab ft bs`): a run of `Q5G` from
  `⟨rhoC t₀, hc t₀ with ev := []⟩` to `t`, with `DoneG t₀ t u`, is chain 1's step at
  `|chainPre c| + linkOff linkOf (2g+1) + 3` (link `2g+1`, slot 3 = `hear[2]`, `link_slot_hear`).
  The chain witness is CONSTRUCTED (`⟨wr, []⟩`), so no conjunct about `w.leaves` is needed: the
  step is an existential over witnesses and we pick no leaves. (Honest runs have no leaves at K5
  anyway: `groupsOf_rounds = []`, so `blockStep` refuses any column; not used here.)
* `wholeStepG` (**block-duty layer over `Q`**): `mfG.WholeStepW k (Ph ∧ ∃ u, DoneG … ∧ s' = put s u)`
  by `QBlock.wholeStepQ` (P2's `mfG` unfolds to `midQ`; this tests it) and `stepG_of_run`.
* `seatStep_stored` (**stored files**): `SeatStep n0 b` at the stored chain 1's K5 blocks, every
  `g < 12`, every `n0`, cited from `seated_stored` part (3). It is the closer for `wholeStepG`'s `hS`.

## Hypotheses by provenance
Static (configuration / plan / stored files; none bound to prover state):
* `Pc : ChainsPub …`, `bnd`: the run stack's chain record; `St := ⟨qChains J Pc, bnd⟩` so chain 1's
  sequence is `chainSeq Pc.KB (Pc.labB .one) 0 Pc.bsB₁` by `rfl` (`qChains_LB_one`).
* `hlab : Pc.labB .one = lab` (K5's static label = chain 1's; `ChainsPub.StoredB.labB` fixes it to
  `0x46524d01 = 1179798785`, which is K5's `labS`: arithmetic checked by hand, not by Lean).
* `hbs : Pc.bsB₁ = c.blocksInOrder` (chain 1's blocks are the stored chain's: instantiation, run stack).
* `hD : BlocksDecomp c n linkOf` (NAMED, unproved; owner Front run stack, ruling 260 Q6).
* `hj : 2g+1 < n`, `hLk : c.links[2g+1]? = some Lk`, `hb : Lk.hear[2]? = some b` (from
  `seated_stored` / `seatStep_stored`, at the stored files).
* `hS : SeatStep n0 b` (closed by `seatStep_stored`).
* `hV : ViewTie lab r0 wk n0 b` (**OPEN, static, named**: see below).
* `hlo`, `hhi`, `hpos` (K5's position `k` in chain 1's lens; `hpos` = `lpos k = |chainPre c| +
  linkOff linkOf (2g+1) + 3`).
State facts at `t₀` (in `DoneG`; P4/P5 must establish them by in-circuit checks): `SeatOk`,
`aw.F.next = n0`, `FreeIn aw.F n0 (n0+1072)`, the two size equalities, `rhoC t₀ = cr.rho`,
`cr.round = r0`, and `u`'s value. (`WordsAt` was a `DoneG` conjunct until P5, 16 Nov: it is now
DISCHARGED inside `stepG_of_run` by `K5G.wordsAt`, `K5GroupWords.lean`, whose statement is its body.)

## Open, named (NOT done here)
* **`ViewTie lab r0 wk n0 b`** (static): K5's chain run `crun` from a carry at round `r0` gives
  exactly the views `readRounds lab cr b.rounds wr` gives for some chain witness `wr`, the carry
  after is `carryAfter r0 cr rho'`, the views fit `b.rounds`, and `opensOK … wr []` holds. This is
  the "`crun ↔ readRounds`" glue of the sizing note's P3 row: per round it needs `kindOf` of the
  declared name = `kindC`, `d.items` = the item shape of `nWC` words, `messageBytesOf (itemsOf ws)
  = wordsBA ws`, `d.entry.work = workC wk s`, `callsOf d k = KbC s`, the entry up to its name
  (`drawRound_rename`), `queryW`'s round = `r0 + p` (upstream `Rules5`: round + 1 per query), and no
  roots. It is about the stored block `b` only through `b.rounds`, which `seated_stored` hides
  (`k5AtN_rounds` is inside its proof). Not proved; owner Layers.
* ~~**`WordsAt`** (a `DoneG` conjunct)~~ **CLOSED 16 Nov (P5): `K5G.wordsAt` proves it, `stepG_of_run`
  cites it, and `DoneG` no longer carries it. The paragraph below is kept as the record.** The chain step needs `Arm.wordsOK rs [] = true` (upstream
  `viewWordsBelowPrime`: every sent word `< P`). `Q5G`'s witnesses are raw `UInt64` words and its
  step checks no range, so **no fact about a `Q5G` run gives it**, and no exit chunk can check it (it
  is about the whole group's witnesses, which are not in any cut). So `WordsAt` is a conjunct that
  **no chunk can establish** as `Q5G` stands. The fix is a check the K5 group chunk must perform
  (words `< P`, the `value < P` family, `docs/obligations.md`), carried into `Q5G`'s step; then
  `WordsAt` follows from the run and leaves `DoneG`. Needs a ruling.
* Erasure congruence of K5's step (rulings 214/218/220): chain 1's cut is `firstRelH`, related up to
  `ErasedEq`; the converters P4/P5 must show K5's step respects it. Not done here.
* Converters (P4/P5), `hkeep`/`hmakes` (P6), the 12 instances (P7).

**Non-vacuity.** `stepG_of_run` rules out that a K5 run accepted with `DoneG` fails to be the
verifier's step at K5's block of chain 1: its conclusion is a step of the chain at the stored block
`b` to the state `u` that `DoneG` names (K5's laid record and ledger, carry after 162 rounds). If it
were false, the duty's exit cut would claim a chain-1 state the verifier never reaches. `wholeStepG`
rules out the same at `Q`'s position `k`. `seatStep_stored` is stated at the stored files'
blocks, for all `g < 12`.
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Contract
open FlashVerify.Contract.ChainSeq (MidFrame chainSeq BlocksDecomp linkOff chainPre
  chainSeq_step_at_link link_slot_hear)
open FlashVerify.Front.RunSt
open FlashVerify.Front.RunSt.QBlock
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (writesOf)
open FlashVerify.Pilot.K3Tie (applyW)
open VerifiableInference.Desc (Block Chain Link roundsFit)
open VerifiableInference.Desc.First (S AttOwn)
open FlashVerify.Lane.Layers.HA (chalsOf)
open FlashVerify.Lane.Layers.K5 (SeatOk laid)
open VerifierAndGoals (storedPublicFiles)
open Air.Flat

/-! ## 1. The definitions -/

/-- Chain 1's state: block state, carry, run context. -/
abbrev CS : Type := (S × ChainCarry) × Arm.RunCtx

/-- K5's laid record and ledger from the hearing log `ev` (`seated_stored`'s end state). -/
def laidG (n0 : ℕ) (s : S) (aw : AttOwn) (ev : List K3Log.Ev) : S :=
  laid s aw (heardOf5 n0 (chalsOf ev)) (applyW { aw.F with next := n0 + 1072 } (writesOf ev ++ skelG n0))

/-- The carry after K5's 162 rounds: the chain value the run ends at, round `r0 + 162`. -/
def carryAfter (r0 : ℕ) (cr : ChainCarry) (rho' : ByteArray) : ChainCarry :=
  { cr with rho := rho', round := r0 + 162 }

/-- **K5's block step, from the seat** (`seated_stored` part (3), at one block `b` and slot `n0`). -/
def SeatStep {Cl : Type} (n0 : ℕ) (b : Block S Cl) : Prop :=
  ∀ {s : S} {aw : AttOwn}, SeatOk s aw → aw.F.next = n0 →
    VerifiableInference.Desc.Part.MaskedSum.FreeIn aw.F n0 (n0 + 1072) → aw.F.vp.size = aw.F.ns → aw.F.mf.size = aw.F.ns →
    ∀ (ft : ℕ) (h0 h' : HS), h0.ev = [] → ∀ (rs : List Fmt.RoundView),
      hrun (planG n0) h0 rs = some h' →
      (FlashVerify.Contract.blockStep ft b s (rs, []) = some (laidG n0 s aw h'.ev) ↔
        roundsFit b.rounds rs = true)

/-- **OPEN, static: K5's chain run is the chain's reading of `b`'s rounds** (header, "Open"). -/
def ViewTie {Cl : Type} (lab r0 wk n0 : ℕ) (b : Block S Cl) : Prop :=
  ∀ (cr : ChainCarry) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) (rho' : ByteArray)
    (rs : List Fmt.RoundView), cr.round = r0 → crun lab r0 wk n0 ws 0 162 cr.rho = some (rho', rs) →
      roundsFit b.rounds rs = true ∧
      ∃ wr, FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds wr =
          some (rs, carryAfter r0 cr rho') ∧
        ∀ X : Arm.BCtx, Arm.opensOK X cr.roots b.rounds (rs.map (·.drawn)) wr [] = true

/-- **The words conjunct** (header, "Open"): every run of `Q5G` from `σ` to `t` reads views whose
sent words are below `P`. NO chunk can establish this as `Q5G` stands. -/
def WordsAt (lab r0 wk n0 : ℕ) (σ t : GS) : Prop :=
  ∀ (ws : ∀ j, (Q5G lab r0 wk n0).ω j) (rho' : ByteArray) (rs : List Fmt.RoundView),
    (Q5G lab r0 wk n0).runFrom ws 0 162 σ = some t →
    crun lab r0 wk n0 ws 0 162 σ.rho = some (rho', rs) → Arm.wordsOK rs [] = true

/-- **`DoneG`: what the exit side must establish about K5's whole step.** At chain 1's start state
`t₀ = ((s, cr), R)`, K5's local end state `t` and chain 1's end state `u`: the live seat `aw` with
its ledger facts (state; ~~checked in `e₀`, ruling 260 Q3/Q5~~ checked in `e₁` under Option B, ruling 291:
`E1Spec`, `K5GroupExit.lean`), K5's start chain value is the carry's
(`rhoC t₀ = cr.rho`) at round `r0`, and `u` is K5's laid state with the carry
after 162 rounds and the same run context. `n0`, `r0`, `lab`, `wk` are static. -/
def DoneG (lab r0 wk n0 : ℕ) (rhoC : CS → ByteArray) (hc : CS → HS) (t₀ : CS) (t : GS)
    (u : CS) : Prop :=
  ∃ aw : AttOwn,
    SeatOk t₀.1.1 aw ∧ aw.F.next = n0 ∧ VerifiableInference.Desc.Part.MaskedSum.FreeIn aw.F n0 (n0 + 1072) ∧
    aw.F.vp.size = aw.F.ns ∧ aw.F.mf.size = aw.F.ns ∧
    rhoC t₀ = t₀.1.2.rho ∧ t₀.1.2.round = r0 ∧
    u = ((laidG n0 t₀.1.1 aw t.h.ev, carryAfter r0 t₀.1.2 t.rho), t₀.2)

/-! ## 2. The chain layer -/

/-- One step is a one-position segment (as `JoinB.segment_one_of_step`, which this file does not
import). -/
theorem stepSeg (Q : SeqSpec) {k : ℕ} {s s' : Q.σ} (w : Q.ω k) (h : Q.step k s w = some s') :
    Q.Segment k (k + 1) s s' :=
  ⟨Function.update (fun j => Classical.choice (Q.inh j)) k w, by
    rw [Nat.add_sub_cancel_left]
    simp [SeqSpec.runFrom, h]⟩

/-- **K5's whole run is chain 1's step at K5's block** (chain layer). See the header. -/
theorem stepG_of_run {Cl : Type} (K : Arm.BCfg) (lab ft r0 wk n0 : ℕ) {c : Chain S Cl}
    (bs : List (Block S Cl)) (hbs : bs = c.blocksInOrder) {n : ℕ} {linkOf : ℕ → Link S Cl}
    (hD : BlocksDecomp c n linkOf) {g : ℕ} (hj : 2 * g + 1 < n) {Lk : Link S Cl}
    {b : Block S Cl} (hLk : c.links[2 * g + 1]? = some Lk) (hb : Lk.hear[2]? = some b)
    (hS : SeatStep n0 b) (hV : ViewTie lab r0 wk n0 b)
    (rhoC : CS → ByteArray) (hc : CS → HS) (t₀ : CS) (t : GS) (u : CS)
    (hseg : (Q5G lab r0 wk n0).Segment 0 162 ⟨rhoC t₀, { hc t₀ with ev := [] }⟩ t)
    (hd : DoneG lab r0 wk n0 rhoC hc t₀ t u) :
    (chainSeq K lab ft bs).Segment ((chainPre c).length + linkOff linkOf (2 * g + 1) + 3)
      ((chainPre c).length + linkOff linkOf (2 * g + 1) + 3 + 1) t₀ u := by
  subst hbs
  obtain ⟨aw, hs, hn0, hfree, hv, hm, hrho, hround, rfl⟩ := hd
  obtain ⟨ws, hrun⟩ := hseg
  have hrun' : (Q5G lab r0 wk n0).runFrom ws 0 162 ⟨rhoC t₀, { hc t₀ with ev := [] }⟩ =
      some t := hrun
  obtain ⟨rs, hcr, hh⟩ := crun_of_runFrom lab r0 wk n0 ws 162 0 _ t (by norm_num) hrun'
  rw [List.drop_zero] at hh
  have hcr' : crun lab r0 wk n0 ws 0 162 t₀.1.2.rho = some (t.rho, rs) := hrho ▸ hcr
  obtain ⟨hfit, wr, hrr, hop⟩ := hV t₀.1.2 ws t.rho rs hround hcr'
  have hstep := (hS hs hn0 hfree hv hm ft { hc t₀ with ev := [] } t.h rfl rs hh).mpr hfit
  have hwo : Arm.wordsOK rs [] = true := wordsAt lab r0 wk n0 _ t ws t.rho rs hrun' hcr
  have hLk' : linkOf (2 * g + 1) = Lk := by
    have h1 : c.links[2 * g + 1]? = some (linkOf (2 * g + 1)) := by
      rw [hD]; simp [hj]
    rw [hLk] at h1
    exact (Option.some.inj h1).symm
  subst hLk'
  have hh2 : 2 < (linkOf (2 * g + 1)).hear.length := (List.getElem?_eq_some_iff.mp hb).1
  have hbi : (linkOf (2 * g + 1)).blocksInOrder[3]? = some b := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, link_slot_hear _ hh2, hb]
  have hi : 3 < (linkOf (2 * g + 1)).blocksInOrder.length := (List.getElem?_eq_some_iff.mp hbi).1
  obtain ⟨⟨s, cr⟩, R⟩ := t₀
  have h1 := (chainSeq_step_at_link K lab ft hD hj hi hbi s _ cr _ R R ⟨wr, []⟩).mpr
    ⟨rfl, rs, hrr, hop _, hwo, hstep⟩
  exact stepSeg (chainSeq K lab ft c.blocksInOrder) (⟨wr, []⟩ : BlockWit) h1

/-! ## 3. At the stored files: the seat's step at every group -/

/-- **`SeatStep` at the stored chain 1's K5 blocks** (closer for `hS`), from `seated_stored` (3). -/
theorem seatStep_stored :
    ∃ (F : VerifiableInference.Desc.FileDescription ProofFile.Inst) (Z : ProofFile.Pub)
      (W : OnBytes.Model.Verify.Public)
      (c : Chain S ProofFile.Cl)
      (A : ProofFile.SharedSeat) (B : ProofFile.SecondSeat),
      ProofFile.onlineDescription OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.lay storedPublicFiles.KL = .ok F ∧
      F = ProofFile.fileDescBy OnBytes.secondHashFunction ProofFile.pureRoad.links Z A B
          (fun s => s) (ProofFile.startS Z) c ∧
      VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.KL (some storedPublicFiles.lay) = .ok W ∧
      ∀ g < 12, ∃ (Lk : Link S ProofFile.Cl) (b : Block S ProofFile.Cl),
        c.links[2 * g + 1]? = some Lk ∧ Lk.hear[2]? = some b ∧ ∀ n0, SeatStep n0 b := by
  obtain ⟨F, Z, W, c, A, B, h1, h2, h3, h⟩ := seated_stored
  refine ⟨F, Z, W, c, A, B, h1, h2, h3, fun g hg => ?_⟩
  obtain ⟨Lk, b, e1, e2, hb⟩ := h g hg
  exact ⟨Lk, b, e1, e2, fun n0 {_s} {_aw} hs hn0 hfree hv hm =>
    (hb hs n0 hn0 hfree hv hm).2.2⟩

/-! ## 4. The block-duty layer over `Q` -/

section Q

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)}
  (J : ChainsJunk) {ClT ClL : Type} (Pc : ChainsPub ClT ClL ProofFile.Cl)
  (bnd : (k : ℕ) → RunSt → BW k → Option RunSt)

/-- The run's steps with the concrete chains `qChains J Pc` (chain 1 is `chainSeq` by `rfl`). -/
abbrev StG : QSteps BW := ⟨qChains J Pc, bnd⟩

/-- **The whole-step lemma of K5's `MidFrame` at `Q`** (block-duty layer). See the header for every
hypothesis's provenance. -/
theorem wholeStepG (D : QFrameData nP nO y BW inhB (StG J Pc bnd))
    (A : Digest32 (F P) → CS → Prop) (rhoC : CS → ByteArray) (hc : CS → HS)
    (lab r0 wk n0 : ℕ) (hlab : Pc.labB .one = lab) {c : Chain S ProofFile.Cl}
    (hbs : Pc.bsB₁ = c.blocksInOrder) {n : ℕ} {linkOf : ℕ → Link S ProofFile.Cl}
    (hD : BlocksDecomp c n linkOf) {g : ℕ} (hj : 2 * g + 1 < n) {Lk : Link S ProofFile.Cl}
    {b : Block S ProofFile.Cl} (hLk : c.links[2 * g + 1]? = some Lk) (hb : Lk.hear[2]? = some b)
    (hS : SeatStep n0 b) (hV : ViewTie lab r0 wk n0 b) {k : ℕ}
    (hlo : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lo ≤ k)
    (hhi : k < (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).hi)
    (hpos : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lpos k =
      (chainPre c).length + linkOff linkOf (2 * g + 1) + 3) :
    (mfG D A rhoC hc lab r0 wk n0).WholeStepW k (fun s t _ s' =>
      (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).Ph s ∧
      ∃ u, DoneG lab r0 wk n0 rhoC hc
        ((lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).get s) t u ∧
        s' = (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).put s u) := by
  subst hlab
  unfold mfG midF
  refine wholeStepQ (lensProof .one) D.W (D.fhB .one) A _ _ _ _ _ _ hlo hhi ?_
  intro t₀ t u hseg hd
  rw [hpos]
  exact stepG_of_run Pc.KB (Pc.labB .one) 0 r0 wk n0 Pc.bsB₁ hbs hD hj hLk hb hS hV rhoC hc
    t₀ t u hseg hd

end Q

end FlashVerify.Lane.Layers.K5G
