import FlashVerify.Lane.Layers.K5GroupEntry
import FlashVerify.Lane.Layers.K5ViewTie2
import FlashVerify.Lane.Layers.K5LawKeep

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 group Duty, piece P5: the exit converter e₁ at SPEC level (ruling 260, Option B of ruling 291)

**Layer: the block-duty layer over the run `Q`**, from a CHUNK-SPEC hypothesis. No circuit here.
This file states `E1Spec`, the abstract statement e₁'s circuit will prove about its public cells
(its digest in, its digest out, everything else hidden), and proves that any ensemble sound for
`E1Spec` gives `dutyG`'s `h₁`:

  `ChunkFwd ((mfG D (AG C id) (rhoG (St := StG J Pc bnd) id) (fun _ => hc0) lab r0 wk n0).cut (0 + (Q5G …).len))
     (fun pub d s => D.qB.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)`

at the SAME `mfG` instance as P4's `entry_fwd` (`A := AG C e`, `rhoC := rhoG e`, `hc := fun _ => hc0`),
here with the concrete chains `StG J Pc bnd` (where chain 1's state type is `CS`, so the cast `e` is
`id`) and chain 1's cut `C := ArmCut.cut₁ …` (the template `cutOf` with chain 1's law `claimRelD`).

**`Out := fun _ => True` is a NAMED PLACEHOLDER** (ruling 291(5); register row owned by Composition):
it is NOT counted as carried. When the run's `Facts` family names what K5 owes later blocks, `Out`
is strengthened (plan §4: `∃ a, s.here = .att a ∧ a.heard5.isSome`, cheap on the new blob 1).

## What it CITES (the point of P5: first citer of each)

* P3's whole step with `ViewTie` discharged: `wholeStepG_rounds` (`K5ViewTie2.lean`), via
  `MidFrame.fwd_endW`;
* `wordsAt` (`K5GroupWords.lean`): through `DoneG`, which no longer carries `WordsAt` (dropped in
  this change; `stepG_of_run` cites `wordsAt` itself);
* LawKeepK5: `K5.lawKeepK5` from the three named laws, then `K5.claimRelD_laid` for chain 1's cut at
  `u` (`K5LawKeep.lean`);
* `QBlock.cutQ_put_of_frame` and `QFrameData.qCut_proofOne` for the exit cut at `k + 1`.

## What e₁ proves (`E1Spec`), step by step (plan §4)

1. opens its input digest into the mid record `xo` (`frameSb`), the frame object `fr = ⟨run, hnd⟩`
   behind `xo.handle` (`bfG`) and K5's local cells `g` behind `xo.inner` (`sbG`);
2. re-opens chain 1's ENTRY cut behind `run`: `W run di (digestOf hnd)` and `di`'s cells `yc`;
3. (Option B) checks the seat facts on the opened entry state: `SeatOk`, `aw.F.next = n0`,
   `FreeIn aw.F n0 (n0+1072)`, `vp.size = ns`, `mf.size = ns`, `cr.round = r0`;
4. computes chain 1's record for `u = laidG n0 s aw ev`: new core cells `c'` holding the handle of
   `u`'s erased core (the circuit's route to it is the erasure congruence of `K5Erase` /
   `firstRelH_frame_move`, below this layer), rest cells, witness handle, front and context cells
   COPIED (as `claimRelD_laid` needs), and new carry cells `cr'` standing for `carryAfter r0 cr t.rho`;
5. hashes them into `di'` and wraps with the SAME handle cells: `W digOut di' (digestOf hnd)`.

Step 3–4's facts are stated for EVERY state the opened cells stand for (`∀ t₀ t, C.Rel yc t₀ →
R5G.Rel g t → …`), each with a `Blake2bCollision` exit: the circuit checks cells, and the cells
determine the opened state only up to a collision (`ChainCut.at_open`).

## Hypotheses, by provenance (each NAMED)

* `hWB : WBind D.W` — **Composition** (concrete `QFrameData`, ruling 291(1); `wrapF_bind` at
  `composition/wrapf` c89e083e once `D.W = wrapF`, a format-only instantiation obligation).
* `hBB : ∀ i pub di t, C.At di t → (D.BB .one).ArmCut i pub di t` — **Composition** (chain 1's
  `BFrame` is `armB` at `C`, where this is `Iff.rfl`; P4 uses the other direction).
* `h1 : y.lb < k`, `h2 : k < y.c12` — **Composition / `BlocksDecomp`** (both `k` and `k+1` are chain-1
  cuts, `qCut_proofOne`; plan §0).
* `hlab`, `hbs`, `hD`, `hj`, `hLk`, `hb`, `hlo`, `hhi`, `hpos` — **Composition / run stack** (K5's block
  `b` is link `2g+1`'s third hearing block of chain 1, at lens position `k`); as in `wholeStepG`.
* `hS : SeatStep n0 b` — closed at the stored files by `seatStep_stored` (Layers, `K5GroupStep.lean`).
* `p`, `hp : p.own = K5.ownW`, `hwk : p.work = wk`, `hrd : b.rounds = rounds p` — **Layers'
  instantiation obligations** (`wk` = the stored work value; `rounds_stored`/`viewTie_stored`).
* `hSK : ShapeKeepK5 ShapeOk`, `hRK : RowsKeepK5 RowsValid`, `hCK : ClaimKeepK5 pl I` — **LawKeepK5's
  three named laws** (ruling 291(4): bound hypotheses; owners and dischargers in the register row,
  `docs/obligations.md`). If `I.ahead`/`I.pendingDoor` read `heard5`/`F`, `ClaimKeepK5` is false and
  a moved-witness variant is needed (plan §12).
* `E1Spec …` itself — **class (a) checks of the future e₁ circuit** (hashes, copies and checks on
  cells it holds). `W`, the cut parameters, `lab r0 wk n0` are static.

No static parameter is bound to state, and no honest run is a premise.

## Non-vacuity

`exit_pt` concludes `ArmCut (k+1)` at `put s u` behind `digOut`, where `u` is K5's laid state with the
carry after 162 rounds, and `s ↦ put s u` is one step of `Q` (`wholeStepG_rounds`). If it were false,
e₁ could (a) wrap a chain digest with a handle other than the run frame's (rejected: `fr = x.2` by
`bfG`'s handle, and `frameQ` pins `x.2.hnd` to `fh (frame s)`), (b) write a cut for a state other than
K5's step from the entry state (rejected: `WBind` and `at_open` pin `yc` to `get s`, `sbG` pins `g` to
the mid run's end state `t`, and `claimRelD_laid` needs `c'` to be the handle of `u`'s erased core),
or (c) skip a seat check (each is a premise of `DoneG`, which `wholeStepG_rounds` needs). Each
rejection is up to a BLAKE2b collision, the `ChunkFwd` exit.
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Contract
open FlashVerify.Contract.Join (DigPred Wrap ChunkFwd FrameCells frameSb)
open FlashVerify.Contract.ChainSeq (MidFrame BlocksDecomp linkOff chainPre)
open FlashVerify.Contract.ArmCut (ChainCut ChainSt CarryCutH CutCells cut₁ claimRelD)
open FlashVerify.Front.RunSt
open FlashVerify.Front.RunSt.QBlock
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (writesOf)
open FlashVerify.Pilot.K3Tie (applyW)
open VerifiableInference.Desc (Block Chain Link)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn)
open FlashVerify.Lane.Layers.HA (chalsOf)
open FlashVerify.Lane.Layers.K5 (SeatOk laid)
open FlashVerify.Serial (eraseForms firstCore FPos)
open FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit (CoreHCut cbF)
open Air.Flat

section Spec

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}
  {FC : TypeMap} [ProvableType FC] {FrontOk : FC (F P) → Prop}
  {encD : I.DeclC → ByteArray} {E : ArmCut.CtxEnc} {Lb : ℕ}

/-- **e₁'s chunk spec** (Option B; the statement its circuit will prove about its public cells).
Witness: the mid record `xo`, the frame object `fr`, K5's local cells `g`, chain 1's entry digest
`di` and cells `yc`, the new core cells `c'`, the new carry cells `cr'`, and the exit digest `di'`.
Checks (module doc, steps 1–5): the record's openings (`frameSb`, `bfG`, `sbG`), the re-opening of
chain 1's entry cut (`W`, `sb`), the seat facts and the new core / carry cells for every state the
opened cells stand for (each up to a collision), the exit cells (front, rest, witness handle and
context COPIED from `yc`) hashed into `di'`, and the wrap of `di'` with the same handle cells.
All parameters are static (format, configuration or plan data; no per-proof data). -/
def E1Spec {nP nO : ℕ} (W : Wrap)
    (sb : StateBytes (CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC
      absH).Cells) Lb)
    (lab r0 wk n0 : ℕ) (c : ChunkPub nP nO (F P)) : Prop :=
  ∃ (xo : FrameCells (F P)) (fr : RunFr (F P)) (g : GCut (F P)) (di di' : Digest32 (F P))
    (yc : CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P))
    (c' : CoreHCut (F P)) (cr' : CarryCutH (F P)),
    digestOf c.digIn = stateHash (frameSb.enc xo) ∧
    digestOf xo.handle = bfG.handle stateHashI fr ∧
    digestOf xo.inner = stateHash (sbG.enc g) ∧
    W fr.run di (digestOf fr.hnd) ∧
    digestOf di = stateHash (sb.enc yc) ∧
    (∀ (t₀ : CS) (t : GS),
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).Rel yc t₀ →
      R5G.Rel g t →
      (∃ aw : AttOwn, SeatOk t₀.1.1 aw ∧ aw.F.next = n0 ∧
        VerifiableInference.Desc.Part.MaskedSum.FreeIn aw.F n0 (n0 + 1072) ∧
        aw.F.vp.size = aw.F.ns ∧ aw.F.mf.size = aw.F.ns ∧ t₀.1.2.round = r0 ∧
        digestOf c'.coreH = FlashVerify.Serial.FirstSplit.firstSplit.handleC H cbF
          (firstCore (eraseForms (laidG n0 t₀.1.1 aw t.h.ev))) ∧
        cr'.Holds (carryAfter r0 t₀.1.2 t.rho)) ∨ Blake2bCollision) ∧
    digestOf di' = stateHash (sb.enc (yc.1, (((c', yc.2.1.1.2), yc.2.1.2), (cr', yc.2.2.2)))) ∧
    W c.digOut di' (digestOf fr.hnd)

end Spec

/-! ## The forward fact -/

section Inst

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)}
  (J : ChainsJunk) {ClT ClL : Type} (Pc : ChainsPub ClT ClL ProofFile.Cl)
  (bnd : (k : ℕ) → RunSt → BW k → Option RunSt)
  (D : QFrameData nP nO y BW inhB (StG J Pc bnd))

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop)
  (H : CutHashI) (hH : H.InStatement)
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)
  (I : ClaimIface Pl NL StageH ops)
  {kw : Nat} {Wc : Type} (ws : WitSplit (CutW I) kw Wc) (cb : Wc → ByteArray)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)
  (FC : TypeMap) [ProvableType FC] (FrontOk : FC (F P) → Prop)
  (encD : I.DeclC → ByteArray) (E : ArmCut.CtxEnc) {Lb : ℕ}
  (sb : StateBytes (CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC
      absH).Cells) Lb)
  (hc0 : HS) (lab r0 wk n0 : ℕ)

/-- **The exit converter's forward fact, pointwise** (block-duty layer, from e₁'s chunk spec): a
chunk whose public cells meet `E1Spec` carries K5's mid cut at local `162` behind its input digest
to `ArmCut (k+1) ∧ True` (`Out := True`, the NAMED placeholder of ruling 291(5)) behind its output
digest, over one step of `Q` (`k … k+1`), or a BLAKE2b collision. Hypotheses and non-vacuity:
module doc. -/
theorem exit_pt (hWB : WBind D.W)
    (hBB : ∀ i pub di (t : CS),
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di t →
      (D.BB .one).ArmCut i pub di t)
    {k : ℕ} (h1 : y.lb < k) (h2 : k < y.c12)
    (hlab : Pc.labB .one = lab) {c : Chain S ProofFile.Cl}
    (hbs : Pc.bsB₁ = c.blocksInOrder) {n : ℕ} {linkOf : ℕ → Link S ProofFile.Cl}
    (hD : BlocksDecomp c n linkOf) {g : ℕ} (hj : 2 * g + 1 < n) {Lk : Link S ProofFile.Cl}
    {b : Block S ProofFile.Cl} (hLk : c.links[2 * g + 1]? = some Lk) (hb : Lk.hear[2]? = some b)
    (hS : SeatStep n0 b) (p : Par) (hp : p.own = K5.ownW) (hwk : p.work = wk)
    (hrd : b.rounds = rounds p)
    (hlo : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lo ≤ k)
    (hhi : k < (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).hi)
    (hpos : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lpos k =
      (chainPre c).length + linkOff linkOf (2 * g + 1) + 3)
    (hSK : K5.ShapeKeepK5 ShapeOk) (hRK : K5.RowsKeepK5 RowsValid) (hCK : K5.ClaimKeepK5 pl I)
    (cp : ChunkPub nP nO (F P))
    (hs : E1Spec (FrontOk := FrontOk) (encD := encD) (E := E) D.W sb lab r0 wk n0 cp) :
    ChunkFwd
      ((mfG D (AG (St := StG J Pc bnd) (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb) id)
        (rhoG (St := StG J Pc bnd) id) (fun _ => hc0) lab r0 wk n0).cut (0 + (Q5G lab r0 wk n0).len))
      (fun pub d s => D.qB.ArmCut (k + 1) pub d s ∧ (fun _ => True) s) k (k + 1) cp := by
  have hL : K5.LawKeepK5 ShapeOk RowsValid formVals Pt pl I :=
    K5.lawKeepK5 ShapeOk RowsValid formVals Pt pl I hSK hRK hCK
  have hW := wholeStepG_rounds J Pc bnd D
    (AG (St := StG J Pc bnd) (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb) id)
    (rhoG (St := StG J Pc bnd) id) (fun _ => hc0) lab r0 wk n0 hlab hbs hD hj hLk hb hS p hp hwk hrd hlo hhi hpos
  intro s hcut
  refine MidFrame.fwd_endW _ (E := Blake2bCollision) (d' := cp.digOut)
    (Bout := fun pub d s => D.qB.ArmCut (k + 1) pub d s ∧ (fun _ => True) s) (Nat.le_of_eq (Nat.zero_add _)) hW ?_ s hcut
  intro x t s hWx hF hR
  obtain ⟨xo, fr, g', di, di', yc, c', cr', ho, hh, hin, hWr, hyc, hst, hdi', hWo⟩ := hs
  obtain ⟨hdx, hhx⟩ := hWx
  obtain ⟨gy, hgy, hRy⟩ := hR
  have hF' := hF
  obtain ⟨hPh, -, di₀, hW₀, hA₀⟩ := hF
  -- the record: `xo = x.1`, `fr = x.2`, `g' = gy`, each up to a collision
  rcases FlashVerify.Contract.eq_or_collision frameSb (ho.symm.trans hdx) with rfl | hcol
  swap; · exact Or.inr hcol.toBlake2b
  rcases Ledger.BlobFor.eq_or_hashCollision bfG (hh.symm.trans hhx) with rfl | hcol
  swap; · exact Or.inr hcol.toBlake2b
  rcases FlashVerify.Contract.eq_or_collision sbG (hin.symm.trans hgy) with rfl | hcol
  swap; · exact Or.inr hcol.toBlake2b
  -- chain 1's entry cut: `WBind` pins `di₀ = di`, `at_open` pins `yc` to `get s`
  rcases hWB _ _ _ _ _ hW₀ hWr with ⟨rfl, -⟩ | hcol
  swap; · exact Or.inr hcol
  rcases ArmCut.ChainCut.at_open hA₀ hyc with hrel | hcol
  swap; · exact Or.inr hcol.toBlake2b
  rcases hst _ t hrel hRy with ⟨aw, hseat, hn0, hfree, hv, hm, hround, hcore, hcar⟩ | hcol
  swap; · exact Or.inr hcol
  obtain ⟨hfr, hlaw, -, hctx⟩ := hrel
  have hlaw' := K5.claimRelD_laid hL hlaw hseat (heardOf5 n0 (chalsOf t.h.ev))
    (applyW { aw.F with next := n0 + 1072 } (writesOf t.h.ev ++ skelG n0)) c' hcore
  refine Or.inl ⟨t, Classical.choice ((Q y BW inhB (StG J Pc bnd)).inh k), _,
    (by rw [Nat.zero_add]; exact (Q5G lab r0 wk n0).segment_refl _ t),
    ⟨hPh, _, ⟨aw, hseat, hn0, hfree, hv, hm, rfl, hround, rfl⟩, rfl⟩, ?_, trivial⟩
  rw [QFrameData.qB_armCut, D.qCut_proofOne (by omega) (by omega)]
  exact cutQ_put_of_frame hF' hWo (hBB _ _ _ _ ⟨_, hdi', hfr, hlaw', hcar, hctx⟩)

/-- **The exit converter's forward fact at the ensemble** (`dutyG`'s `h₁` at `Out := fun _ => True`,
the NAMED placeholder of ruling 291(5)): an ensemble sound for `E1Spec` (at every balance check) is
sound for `ChunkFwd (mf.cut (0 + 162)) (ArmCut (k+1) ∧ True) k (k+1)`. -/
theorem exit_fwd (hWB : WBind D.W)
    (hBB : ∀ i pub di (t : CS),
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di t →
      (D.BB .one).ArmCut i pub di t)
    {k : ℕ} (h1 : y.lb < k) (h2 : k < y.c12)
    (hlab : Pc.labB .one = lab) {c : Chain S ProofFile.Cl}
    (hbs : Pc.bsB₁ = c.blocksInOrder) {n : ℕ} {linkOf : ℕ → Link S ProofFile.Cl}
    (hD : BlocksDecomp c n linkOf) {g : ℕ} (hj : 2 * g + 1 < n) {Lk : Link S ProofFile.Cl}
    {b : Block S ProofFile.Cl} (hLk : c.links[2 * g + 1]? = some Lk) (hb : Lk.hear[2]? = some b)
    (hS : SeatStep n0 b) (p : Par) (hp : p.own = K5.ownW) (hwk : p.work = wk)
    (hrd : b.rounds = rounds p)
    (hlo : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lo ≤ k)
    (hhi : k < (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).hi)
    (hpos : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lpos k =
      (chainPre c).length + linkOff linkOf (2 * g + 1) + 3)
    (hSK : K5.ShapeKeepK5 ShapeOk) (hRK : K5.RowsKeepK5 RowsValid) (hCK : K5.ClaimKeepK5 pl I)
    (e₁ : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e₁.Soundness balance (fun _ _ => True)
      (E1Spec (FrontOk := FrontOk) (encD := encD) (E := E) D.W sb lab r0 wk n0)) :
    ∀ balance : Balance (F P), e₁.Soundness balance (fun _ _ => True)
      (ChunkFwd
        ((mfG D (AG (St := StG J Pc bnd) (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb) id)
          (rhoG (St := StG J Pc bnd) id) (fun _ => hc0) lab r0 wk n0).cut (0 + (Q5G lab r0 wk n0).len))
        (fun pub d s => D.qB.ArmCut (k + 1) pub d s ∧ (fun _ => True) s) k (k + 1)) :=
  fun balance cp hts ha hst =>
    exit_pt J Pc bnd D ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb
      hc0 lab r0 wk n0 hWB hBB h1 h2 hlab hbs hD hj hLk hb hS p hp hwk hrd hlo hhi hpos hSK hRK hCK
      cp (he balance cp hts ha hst)

/-- **One K5 group's block duty, assembled** (P6 shape; block-duty layer): `dutyG` at the shared
`mfG` instance (`A := AG C id`, `rhoC := rhoG id`, `hc := fun _ => hc0`, chain 1's cut `C := cut₁ …`),
with `h₀ := entry_fwd` (P4, its `hrd` discharged by `rd_cutOf` at `rd := fun yc => yc.2.2.1`, since
`cut₁` is a `cutOf`) and `h₁ := exit_fwd` (P5) at `Out := fun _ => True` (the NAMED placeholder of
ruling 291(5)). `hBB` is the `Iff` of plan §1 (both directions used: P4 opens, P5 writes).
**Still hypotheses here** (each named): `hkeep`, `hmakes` — **Composition's `Keep` / run `Facts`**
(P6); `hph` — Composition (`phaseFacts`); the two chunk specs `he₀`, `he₁` — class (a) of the future
e₀/e₁ circuits; `hwk5 hlab5 hr5 hA5` — the mid chunk's static side conditions (`dutyG`); everything
else as `exit_pt`. This is the shape P7 instantiates per group, not a closed duty. -/
noncomputable def dutyK5 (hWB : WBind D.W)
    (hBB : ∀ i pub di (t : CS), (D.BB .one).ArmCut i pub di t ↔
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di t)
    (Fs : JoinB.Facts (Q y BW inhB (StG J Pc bnd)))
    {k : ℕ} (h1 : y.lb < k) (h2 : k < y.c12)
    (hph : ∀ s, Fs.Inv k s → PhaseAt y (StG J Pc bnd).C k s)
    (hlab : Pc.labB .one = lab) {c : Chain S ProofFile.Cl}
    (hbs : Pc.bsB₁ = c.blocksInOrder) {n : ℕ} {linkOf : ℕ → Link S ProofFile.Cl}
    (hD : BlocksDecomp c n linkOf) {g : ℕ} (hj : 2 * g + 1 < n) {Lk : Link S ProofFile.Cl}
    {b : Block S ProofFile.Cl} (hLk : c.links[2 * g + 1]? = some Lk) (hb : Lk.hear[2]? = some b)
    (hS : SeatStep n0 b) (p : Par) (hp : p.own = K5.ownW) (hwk : p.work = wk)
    (hrd : b.rounds = rounds p)
    (hlo : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lo ≤ k)
    (hhi : k < (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).hi)
    (hpos : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lpos k =
      (chainPre c).length + linkOff linkOf (2 * g + 1) + 3)
    (hSK : K5.ShapeKeepK5 ShapeOk) (hRK : K5.RowsKeepK5 RowsValid) (hCK : K5.ClaimKeepK5 pl I)
    (hwk5 : wk = 0 ∨ (16 ≤ wk ∧ wk ≤ 32)) (hlab5 : lab < 2 ^ 48) (hr5 : r0 + 163 < P)
    (hA5 : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P) (b5 : Balance (F P))
    (e₀ e₁ : Ensemble (F P) (ChunkPub nP nO))
    (he₀ : ∀ balance : Balance (F P), e₀.Soundness balance (fun _ _ => True)
      (E0Spec D.W (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb)
        (fun yc => yc.2.2.1) hc0))
    (he₁ : ∀ balance : Balance (F P), e₁.Soundness balance (fun _ _ => True)
      (E1Spec (FrontOk := FrontOk) (encD := encD) (E := E) D.W sb lab r0 wk n0))
    (hkeep : ∀ s s', Fs.Inv k s → D.qB.Keep s → (Q y BW inhB (StG J Pc bnd)).Segment k (k + 1) s s' →
      D.qB.Keep s')
    (hmakes : ∀ i s s', Fs.Inv k s → D.qB.Keep s →
      (Q y BW inhB (StG J Pc bnd)).Segment k (k + 1) s s' →
      (fun _ => True) s' → k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 →
      k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    JoinB.Duty D.qB Fs k (k + 1) :=
  dutyG D (AG (St := StG J Pc bnd)
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb) id)
    (rhoG (St := StG J Pc bnd) id) (fun _ => hc0) lab r0 wk n0 hwk5 hlab5 hr5 hA5 b5 Fs k
    (fun _ => True) e₀ e₁
    (entry_fwd D (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb) id
      (fun yc => yc.2.2.1) hc0 lab r0 wk n0 hWB (fun i pub di t h => (hBB i pub di t).mp h)
      rd_cutOf Fs h1 h2 hph e₀ he₀)
    (exit_fwd J Pc bnd D ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb
      hc0 lab r0 wk n0 hWB (fun i pub di t h => (hBB i pub di t).mpr h) h1 h2 hlab hbs hD hj hLk hb
      hS p hp hwk hrd hlo hhi hpos hSK hRK hCK e₁ he₁)
    hkeep hmakes

end Inst

end FlashVerify.Lane.Layers.K5G
