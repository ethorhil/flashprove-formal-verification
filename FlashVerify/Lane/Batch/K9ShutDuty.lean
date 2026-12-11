import FlashVerify.Contract.QBlockStep
import FlashVerify.Contract.QBlock
import FlashVerify.Lane.Batch.K9ShutForms
import FlashVerify.Lane.Batch.K9ShutPlace
import FlashVerify.Serial.ClaimFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Close[2]'s one-chunk duty: K9's `shut` as a block duty over `Q` (Batch (8), ruling 309)

Ruling 309: `exit_claimRelD_shut'` (close[2]'s exit law) had no caller, so close[2] was PROVED, NOT WIRED. This
file is its caller: the **one-chunk block duty** (`QBlock.Duty.oneChunk`) for K9's `shut` at a link's close[2],
whose forward chunk produces the exit cut by `K9ShutForms.exit_claimRelD_shut'`.

* `chunkFwd_lens`: D3's reduction for ANY lens into the run (`QOneChunk.chunkFwd_proofOne` is the `QFrameData`
  case): a forward chunk from its chain-local content, given that the frame's cuts at `k`, `k+1` are "a run digest
  wrapping a chain digest under the frame handle" (`hin`, `hout`).
* `shutCells`: the exit cut cells: the entry's, with the core handle cells replaced (front, rest log, hist cells,
  carry and context handle copied).
* `rel_shut`: the exit cells stand for the chain state after `shut` (cites `exit_claimRelD_shut'` and
  `orderAll_shut`; the carry and context unchanged).
* **`ShutCirc c`**: what chunk `c`'s circuit must establish: from the entry, opened into cells standing for the
  chain state, an exit digest wrapping the hash of `shutCells` under the same frame handle, with the new core
  handle `shutCore (erased core)`, and the link open. **This is the circuit obligation (D5-for-close[2]); no
  circuit is built here.**
* **`shut_fwd`**, **`shutDuty`**: the forward chunk and the duty.

**Hypotheses, each a row (owner Batch, OPEN) or an instantiation obligation:**
- `hin`/`hout`/`hph`: the run frame's cut at `k`/`k+1` is chain 1's `cut₁` under the lens (instantiation: the
  concrete `QFrameData`, `qCut_proofOne` + `armB`; "Concrete `QFrameData`" row).
- `hb`, `hr`, `hstep`: the chain's block at `ℓ.lpos k` has no rounds and steps as `shut` with a link open and no
  failure mark. DISCHARGED by `K9ShutPlace.close2_step` in `shut_fwd_of_place` / `shutDuty_of_place`, which take
  instead the driver facts (`hsame`, `linkAt`, the proof file's block at close[2]'s place) and `hlink` (the chain's
  block at `ℓ.lpos k` is the guarded link's close[2]: `BlocksDecomp` + D7's index).
- `hShape`, `hRows`: `ShapeOk`/`RowsValid` survive `shut` (`InvF`'s other two conjuncts; ruling 302's `Inv s'`).
- `hpend`, `hahead`, `hother`: the `ClaimIface` laws (rows added at `64d05a03`).
- `he`: the ensemble's soundness gives `ShutCirc` (the circuit).
- `keeps`, `makes`: `Duty.oneChunk`'s own; `Out := True` is a NAMED placeholder.

**First caller:** the join table's duty at each close[2] index (the run stack's `mainB` assembly). Until the
concrete run instantiates it, the duty is PROVED, NOT INSTANTIATED; the exit theorems are now CITED by it.
-/

namespace FlashVerify.Lane.Batch.K9ShutDuty

open FlashVerify.Contract
open FlashVerify.Contract.ArmCut
open FlashVerify.Contract.ChainSeq
open Air.Flat
open FlashVerify.Contract.Join (DigPred Wrap ChunkFwd)
open FlashVerify.Contract.JoinB (QLens BFrame Facts Bnd)
open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit
open OnBytes
open VerifiableInference.Desc (Block)
open FlashVerify.Front.RunSt.QBlock (segmentQ_of_plainBlock)
open VerifiableInference.Desc.First (S Here)

/-- **D3 for any lens**: a forward chunk at `k … k+1` from its chain-local content. -/
theorem chunkFwd_lens {nP nO : ℕ} {Q L : SeqSpec} (ℓ : QLens Q L) (B : BFrame nP nO Q) (Fs : Facts Q)
    {k : ℕ} (fh : ℓ.Fr → ByteArray) (W : Wrap) {A : Digest32 (F P) → L.σ → Prop}
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧ A di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) → A di (ℓ.get s) → B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s) {Out : Q.σ → Prop} (c : ChunkPub nP nO (F P))
    (hloc : ∀ (s : Q.σ) (di : Digest32 (F P)), ℓ.Ph s → Fs.Inv k s → B.Keep s →
      W c.digIn di (fh (ℓ.frame s)) → A di (ℓ.get s) →
      (∃ (di' : Digest32 (F P)) (u : L.σ), W c.digOut di' (fh (ℓ.frame s)) ∧ A di' u ∧
        Q.Segment k (k + 1) s (ℓ.put s u) ∧ Out (ℓ.put s u)) ∨ Blake2bCollision) :
    ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1) c := by
  intro s ⟨hA0, hI, hK⟩
  obtain ⟨di, hW, hB⟩ := hin _ _ _ hA0
  rcases hloc s di (hph s hI) hI hK hW hB with ⟨di', u, hW', hA', hseg, hO⟩ | hc
  · refine Or.inl ⟨_, ⟨hout _ _ _ di' ?_ ?_, hO⟩, hseg⟩
    · rw [QLens.frame_put]; exact hW'
    · rw [QLens.get_put]; exact hA'
  · exact Or.inr hc

section Shut

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}
  {FC : TypeMap} [ProvableType FC] {FrontOk : FC (F P) → Prop}
  {encD : I.DeclC → ByteArray} {E : CtxEnc} {Lb : ℕ}
  {sb : StateBytes
    (CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells) Lb}

/-- **The exit cut cells after `shut`**: the entry's with the core handle cells replaced. -/
def shutCells
    (yc : CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P))
    (c' : CoreHCut (F P)) :
    CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P) :=
  (yc.1, ((c', yc.2.1.1.2), yc.2.1.2), yc.2.2)

/-- **The exit cells stand for the chain state after `shut`.** -/
theorem rel_shut
    {yc : CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {x : S} {cr : ChainCarry} {R : Arm.RunCtx}
    (h : (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).Rel yc
      ((x, cr), R))
    {L : Model.LinkCtx} (hL : x.link? = some L) (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH = firstSplit.handleC H cbF (K9ShutErase.shutCore (firstCore (eraseForms x))))
    (hShape : (∀ p c, formAt x p = some c → ShapeOk x p c) →
      ∀ p c, formAt (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p = some c →
        ShapeOk (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p c)
    (hRows : RowsValid (eraseForms x) →
      RowsValid (eraseForms (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))))
    (hpend : ∀ d p, I.pendingDoor pl d p (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) =
      I.pendingDoor pl d p x)
    (hahead : ∀ d hh, I.ahead pl d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) hh =
      I.ahead pl d x hh)
    (hother : ∀ d, I.OtherOk d x →
      I.OtherOk d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))) :
    (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).Rel
      (shutCells yc c') ((x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame), cr), R) := by
  obtain ⟨hF, hD, hcar, hctx⟩ := h
  have hInv : InvF ShapeOk RowsValid x := hD.1.2.2
  refine ⟨hF, ?_, hcar, hctx⟩
  exact K9ShutForms.exit_claimRelD_shut' hD hL c' hc
    ⟨K9ShutForms.orderAll_shut x L hL hInv.1, hShape hInv.2.1, hRows hInv.2.2⟩ hpend hahead hother

variable {nP nO : ℕ} {Q : SeqSpec} {Cl : Type} {K : Arm.BCfg} {lab ft : ℕ} {bs : List (Block S Cl)}

/-- **What chunk `c`'s circuit must establish** (the circuit obligation for close[2]; no circuit is built
here): from an entry digest wrapping, under the frame handle, the hash of cells standing for the chain state,
an exit digest wrapping, under the SAME handle, the hash of `shutCells` with the new core handle
`shutCore (erased core)`; a link is open; and the state carries no failure mark (read from the `here`
blob's `failed`; `guardMark` refuses a marked state). -/
def ShutCirc (ℓ : QLens Q (chainSeq K lab ft bs)) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ (s : Q.σ) (di : Digest32 (F P))
    (yc : CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)),
    ℓ.Ph s → W c.digIn di (fh (ℓ.frame s)) → digestOf di = stateHash (sb.enc yc) →
    (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).Rel yc (ℓ.get s) →
    (∃ (di' : Digest32 (F P)) (c' : CoreHCut (F P)),
      W c.digOut di' (fh (ℓ.frame s)) ∧ digestOf di' = stateHash (sb.enc (shutCells yc c')) ∧
      digestOf c'.coreH =
        firstSplit.handleC H cbF (K9ShutErase.shutCore (firstCore (eraseForms (ℓ.get s).1.1))) ∧
      (∃ L, (ℓ.get s).1.1.link? = some L) ∧ (ℓ.get s).1.1.failed = none) ∨ Blake2bCollision

/-- **Close[2]'s forward chunk**: `ShutCirc` and the block/law hypotheses give the one-chunk forward step,
with the exit cut from `exit_claimRelD_shut'` (through `rel_shut`). -/
theorem shut_fwd (ℓ : QLens Q (chainSeq K lab ft bs)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {b : Block S Cl} (hb : bs[ℓ.lpos k]? = some b) (hr : b.rounds = [])
    (hstep : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → x.failed = none →
      blockStep ft b x ([], []) = some (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (hShape : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L →
      (∀ p c, formAt x p = some c → ShapeOk x p c) →
      ∀ p c, formAt (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p = some c →
        ShapeOk (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p c)
    (hRows : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → RowsValid (eraseForms x) →
      RowsValid (eraseForms (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))))
    (hpend : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d p,
      I.pendingDoor pl d p (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) =
        I.pendingDoor pl d p x)
    (hahead : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d hh,
      I.ahead pl d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) hh = I.ahead pl d x hh)
    (hother : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d, I.OtherOk d x →
      I.OtherOk d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (c : ChunkPub nP nO (F P))
    (hc : ShutCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W c) :
    ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ True) k (k + 1) c := by
  refine chunkFwd_lens ℓ B Fs fh W hin hout hph c ?_
  intro s di hPh _ _ hW hAt
  obtain ⟨yc, hy, hR⟩ := hAt
  rcases hc s di yc hPh hW hy hR with ⟨di', c', hW', hy', hcore, ⟨L, hL⟩, hfl⟩ | hcol
  · refine Or.inl ⟨di', (((ℓ.get s).1.1.putLink (VerifiableInference.Desc.K9.closed L L.check.frame),
      (ℓ.get s).1.2), (ℓ.get s).2), hW', ⟨shutCells yc c', hy', ?_⟩, ?_, trivial⟩
    · exact rel_shut hR hL c' hcore (hShape _ L hL) (hRows _ L hL) (hpend _ L hL) (hahead _ L hL)
        (hother _ L hL)
    · refine segmentQ_of_plainBlock ℓ hlo hhi hb (by rw [hr]; simp) hPh (rfl) (rws := []) (vs := [])
        (by rw [hr]; rfl) (by rfl) (hstep _ L hL hfl)
  · exact Or.inr hcol

/-- **`shut_fwd` from the driver's facts** (`hb`/`hr`/`hstep` discharged by `K9ShutPlace.close2_step`). -/
theorem shut_fwd_of_place {bsP : List (Block S ProofFile.Cl)} (ℓ : QLens Q (chainSeq K lab ft bsP)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {Hb : VerifiableInference.Desc.First.Blocks S ProofFile.Cl} (hsame : Hb.same = ProofFile.sameReply)
    {l : ℕ} {sub : VerifiableInference.Desc.First.ModelPart}
    {Lk : VerifiableInference.Desc.Link S ProofFile.Cl}
    (hLk : VerifiableInference.Desc.First.linkAt Hb l sub = some Lk)
    {p : VerifiableInference.Desc.K9.Where} {piece : ℕ}
    (hbH : Hb.block ⟨1, some l, (VerifiableInference.Desc.First.kindsBeforeBatching sub (l == 0)).length + 3 + 2,
      .K9⟩ = some (ProofFile.guardMark (VerifiableInference.Desc.K9.shut p piece)))
    (hlink : bsP[ℓ.lpos k]? =
      (VerifiableInference.Desc.Link.guarded Hb.same VerifiableInference.Desc.First.hearsReply Lk).close[2]?)
    (hShape : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L →
      (∀ p c, formAt x p = some c → ShapeOk x p c) →
      ∀ p c, formAt (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p = some c →
        ShapeOk (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p c)
    (hRows : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → RowsValid (eraseForms x) →
      RowsValid (eraseForms (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))))
    (hpend : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d p,
      I.pendingDoor pl d p (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) =
        I.pendingDoor pl d p x)
    (hahead : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d hh,
      I.ahead pl d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) hh = I.ahead pl d x hh)
    (hother : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d, I.OtherOk d x →
      I.OtherOk d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (c : ChunkPub nP nO (F P))
    (hc : ShutCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W c) :
    ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ True) k (k + 1) c := by
  obtain ⟨b, hb2, hr, hstep⟩ := K9ShutPlace.close2_step hsame hLk hbH
  exact shut_fwd ℓ B Fs hlo hhi fh W hin hout hph (hlink.trans hb2) hr (hstep ft) hShape hRows hpend hahead
    hother c hc

/-- **Close[2]'s one-chunk duty** (`QBlock.Duty.oneChunk`): the ensemble's soundness gives `ShutCirc`, and
the forward chunk is `shut_fwd`, which cites close[2]'s exit law. `Out := True` is a NAMED placeholder. -/
def shutDuty (ℓ : QLens Q (chainSeq K lab ft bs)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {b : Block S Cl} (hb : bs[ℓ.lpos k]? = some b) (hr : b.rounds = [])
    (hstep : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → x.failed = none →
      blockStep ft b x ([], []) = some (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (hShape : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L →
      (∀ p c, formAt x p = some c → ShapeOk x p c) →
      ∀ p c, formAt (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p = some c →
        ShapeOk (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p c)
    (hRows : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → RowsValid (eraseForms x) →
      RowsValid (eraseForms (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))))
    (hpend : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d p,
      I.pendingDoor pl d p (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) =
        I.pendingDoor pl d p x)
    (hahead : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d hh,
      I.ahead pl d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) hh = I.ahead pl d x hh)
    (hother : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d, I.OtherOk d x →
      I.OtherOk d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (e : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ShutCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W))
    (keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (makes : ∀ i s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → True →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    FlashVerify.Contract.JoinB.Duty B Fs k (k + 1) :=
  FlashVerify.Front.RunSt.QBlock.Duty.oneChunk B Fs (fun _ => True) e
    (fun balance c hts ha hst => shut_fwd ℓ B Fs hlo hhi fh W hin hout hph hb hr hstep hShape hRows hpend
      hahead hother c (he balance c hts ha hst)) keeps makes


/-- **Close[2]'s one-chunk duty from the driver's facts** (`shut_fwd_of_place`; block identification by
`K9ShutPlace.close2_step`). -/
def shutDuty_of_place {bsP : List (Block S ProofFile.Cl)} (ℓ : QLens Q (chainSeq K lab ft bsP)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {Hb : VerifiableInference.Desc.First.Blocks S ProofFile.Cl} (hsame : Hb.same = ProofFile.sameReply)
    {l : ℕ} {sub : VerifiableInference.Desc.First.ModelPart}
    {Lk : VerifiableInference.Desc.Link S ProofFile.Cl}
    (hLk : VerifiableInference.Desc.First.linkAt Hb l sub = some Lk)
    {p : VerifiableInference.Desc.K9.Where} {piece : ℕ}
    (hbH : Hb.block ⟨1, some l, (VerifiableInference.Desc.First.kindsBeforeBatching sub (l == 0)).length + 3 + 2,
      .K9⟩ = some (ProofFile.guardMark (VerifiableInference.Desc.K9.shut p piece)))
    (hlink : bsP[ℓ.lpos k]? =
      (VerifiableInference.Desc.Link.guarded Hb.same VerifiableInference.Desc.First.hearsReply Lk).close[2]?)
    (hShape : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L →
      (∀ p c, formAt x p = some c → ShapeOk x p c) →
      ∀ p c, formAt (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p = some c →
        ShapeOk (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p c)
    (hRows : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → RowsValid (eraseForms x) →
      RowsValid (eraseForms (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))))
    (hpend : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d p,
      I.pendingDoor pl d p (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) =
        I.pendingDoor pl d p x)
    (hahead : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d hh,
      I.ahead pl d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) hh = I.ahead pl d x hh)
    (hother : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → ∀ d, I.OtherOk d x →
      I.OtherOk d (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (e : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ShutCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W))
    (keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (makes : ∀ i s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → True →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    FlashVerify.Contract.JoinB.Duty B Fs k (k + 1) :=
  FlashVerify.Front.RunSt.QBlock.Duty.oneChunk B Fs (fun _ => True) e
    (fun balance c hts ha hst => shut_fwd_of_place ℓ B Fs hlo hhi fh W hin hout hph hsame hLk hbH hlink
      hShape hRows hpend hahead hother c (he balance c hts ha hst)) keeps makes


/-- **Close[2]'s one-chunk duty with ONE claim-field law** (Composition's L1, `Serial/ClaimFrame.lean`): `shut`
keeps `ClaimFrame` (the three fields `pendingDoor`, `ahead`, `OtherOk`), in place of `hpend`/`hahead`/`hother`.
With a `ClaimView` for the chain-1 instance (ruling 312, Batch's), `frame_of_view` gives `hf` from
`view (shut x) = view x`. -/
def shutDuty_frame {bsP : List (Block S ProofFile.Cl)} (ℓ : QLens Q (chainSeq K lab ft bsP)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {Hb : VerifiableInference.Desc.First.Blocks S ProofFile.Cl} (hsame : Hb.same = ProofFile.sameReply)
    {l : ℕ} {sub : VerifiableInference.Desc.First.ModelPart}
    {Lk : VerifiableInference.Desc.Link S ProofFile.Cl}
    (hLk : VerifiableInference.Desc.First.linkAt Hb l sub = some Lk)
    {p : VerifiableInference.Desc.K9.Where} {piece : ℕ}
    (hbH : Hb.block ⟨1, some l, (VerifiableInference.Desc.First.kindsBeforeBatching sub (l == 0)).length + 3 + 2,
      .K9⟩ = some (ProofFile.guardMark (VerifiableInference.Desc.K9.shut p piece)))
    (hlink : bsP[ℓ.lpos k]? =
      (VerifiableInference.Desc.Link.guarded Hb.same VerifiableInference.Desc.First.hearsReply Lk).close[2]?)
    (hShape : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L →
      (∀ p c, formAt x p = some c → ShapeOk x p c) →
      ∀ p c, formAt (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p = some c →
        ShapeOk (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p c)
    (hRows : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L → RowsValid (eraseForms x) →
      RowsValid (eraseForms (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))))
    (hf : ∀ (x : S) (L : Model.LinkCtx), x.link? = some L →
      ClaimFrame I pl x (x.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (e : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ShutCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W))
    (keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (makes : ∀ i s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → True →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    FlashVerify.Contract.JoinB.Duty B Fs k (k + 1) :=
  shutDuty_of_place ℓ B Fs hlo hhi fh W hin hout hph hsame hLk hbH hlink hShape hRows
    (fun x L hL => (hf x L hL).1) (fun x L hL => (hf x L hL).2.1) (fun x L hL => (hf x L hL).2.2) e he
    keeps makes

end Shut

end FlashVerify.Lane.Batch.K9ShutDuty
