import FlashVerify.Lane.Batch.K9ShutDuty
import FlashVerify.Lane.Batch.K10QExit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chunk D's one-chunk duty: K10's closing (close[1]) as a block duty over `Q` (Batch (8), ruling 309)

Ruling 309: `exit_claimRelD` (chunk D's exit law, `K10QExit`) had no caller, so close[1]'s write half was PROVED, NOT
WIRED. This file is its caller: chunk D's **one-chunk block duty** (`QBlock.Duty.oneChunk`), whose forward chunk produces
the exit cut by `K10QExit.exit_claimRelD` (→ `write_putRec` → `K10QErase.putRec_erasedCore`; → `K10QHist.claimRelD_close`).
It is the close[1] counterpart of `K9ShutDuty.shutDuty`.

* `closeCells`: the exit cut cells: the entry's with the core handle, hist and carry cells replaced (front, rest log
  and context handle copied).
* `rel_close`: the exit cells stand for the chain state after the closing (cites `exit_claimRelD`).
* **`KCirc c`**: what chunk `c`'s circuit must establish (D5 for close[1]; no circuit is built here): the entry opened
  into cells standing for the chain state; the exit digest wrapping the hash of `closeCells` under the same frame handle;
  the new core handle `closeCore (erased core) r`; the entry's hist witness `w` opened from the hist cells; the drawn
  χ/ε/γ of the closed link equal to `declC`'s; the new hist handle; the new carry; and the block's own step on its rounds
  returning `putRec x r` (with `readRounds` on the carry and `wordsOK`). **That `r` is the record the closing computes
  from the state is part of this obligation: proving it from the erased record is close[1]'s kind-step erasure half
  (ruling 303), OPEN.**
* **`close_fwd`**, **`closeDuty`**: the forward chunk and the duty.

**Hypotheses, each a row (owner Batch, OPEN) or an instantiation obligation:** `he` (`KCirc`, the circuit = D5);
`hb`/`hplain` (the block at `ℓ.lpos k` is close[1] and stores/opens nothing: `K10Place.close1_step` + `BlocksDecomp`, D7);
`hin`/`hout`/`hph` (frame instantiation); `hcb` (the hist split's cell bytes injective); `hI` (`InvF` after the closing,
ruling 302's `Inv s'`); `hrun`/`hp`/`hA`/`ho`/`hft` (the D4b laws, rows since `94c9d4db`; with Batch's chain-1
`ClaimIface` instance, ruling 312); `keeps`/`makes`; `Out := True` NAMED.

**First caller:** the join table's duty at each link's close[1] (Composition's instantiation). Until then the duty is
PROVED, NOT INSTANTIATED; the exit theorems are now CITED by it.
-/

namespace FlashVerify.Lane.Batch.K10QDuty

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

section Close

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

/-- **The exit cut cells after the closing**: the entry's with the core handle, hist and carry cells replaced. -/
def closeCells
    (yc : CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P))
    (c' : CoreHCut (F P)) (c2 : HC (F P)) (car' : CarryCutH (F P)) :
    CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P) :=
  (yc.1, ((c', yc.2.1.1.2), c2), (car', yc.2.2.2))

/-- **The exit cells stand for the chain state after the closing** (cites `K10QExit.exit_claimRelD`). -/
theorem rel_close
    {yc : CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {x : S} {cr cr' : ChainCarry} {R : Arm.RunCtx}
    (h : (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).Rel yc
      ((x, cr), R))
    (r : VerifiableInference.Desc.First.Close.Rec) (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH =
      firstSplit.handleC H cbF (K10QErase.closeCore (firstCore (eraseForms x)) r))
    (hI : InvF ShapeOk RowsValid (VerifiableInference.Desc.K9.putRec x r))
    {w : CutW I} {hh : Hist NL StageH} (hd : encD w.declC = R.decl)
    (ht : ClaimTie I pl w hh x) (n : Fin NL) (l : LinkH)
    (hchi : l.chi = I.chiAt w.declC n) (heps : l.eps = I.epsAt w.declC n)
    (hgam : l.gamma = I.gammaAt w.declC n)
    (hrun : I.claimRun pl w.declC (hh.close n l) = I.claimRun pl w.declC hh)
    (hp : I.pendingDoor pl w.declC w.pend (VerifiableInference.Desc.K9.putRec x r) =
      I.pendingDoor pl w.declC w.pend x)
    (hA : I.ahead pl w.declC (VerifiableInference.Desc.K9.putRec x r) (hh.close n l) =
      I.ahead pl w.declC x hh)
    (ho : I.OtherOk w.declC (VerifiableInference.Desc.K9.putRec x r))
    (hft : FormTie formVals Pt pl (hh.close n l) (VerifiableInference.Desc.K9.putRec x r))
    (c2 : HC (F P)) (hc2 : absH c2 = ws.handleC H cb { w with cur := (none, []) })
    (car' : CarryCutH (F P)) (hcar : car'.Holds cr') :
    (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).Rel
      (closeCells yc c' c2 car') ((VerifiableInference.Desc.K9.putRec x r, cr'), R) :=
  ⟨h.1, K10QExit.exit_claimRelD h.2.1 r c' hc hI hd ht n l hchi heps hgam hrun hp hA ho hft c2 hc2, hcar,
    h.2.2.2⟩

variable {nP nO : ℕ} {Q : SeqSpec} {Cl : Type} {K : Arm.BCfg} {lab ft : ℕ} {bs : List (Block S Cl)}

/-- **What chunk `c`'s circuit must establish** at close[1] (D5; no circuit is built here). -/
def KCirc (ℓ : QLens Q (chainSeq K lab ft bs)) (fh : ℓ.Fr → ByteArray) (W : Wrap) (b : Block S Cl)
    (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ (s : Q.σ) (di : Digest32 (F P))
    (yc : CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)),
    ℓ.Ph s → W c.digIn di (fh (ℓ.frame s)) → digestOf di = stateHash (sb.enc yc) →
    (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).Rel yc (ℓ.get s) →
    (∃ (di' : Digest32 (F P)) (c' : CoreHCut (F P)) (c2 : HC (F P)) (car' : CarryCutH (F P))
      (r : VerifiableInference.Desc.First.Close.Rec) (w : CutW I) (n : Fin NL) (l : LinkH)
      (rws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView) (cr' : ChainCarry),
      W c.digOut di' (fh (ℓ.frame s)) ∧ digestOf di' = stateHash (sb.enc (closeCells yc c' c2 car')) ∧
      digestOf c'.coreH =
        firstSplit.handleC H cbF (K10QErase.closeCore (firstCore (eraseForms (ℓ.get s).1.1)) r) ∧
      absH yc.2.1.2 = ws.handleC H cb w ∧
      l.chi = I.chiAt w.declC n ∧ l.eps = I.epsAt w.declC n ∧ l.gamma = I.gammaAt w.declC n ∧
      absH c2 = ws.handleC H cb { w with cur := (none, []) } ∧ car'.Holds cr' ∧
      FlashVerify.Lane.Head.RoundChannel.readRounds lab (ℓ.get s).1.2 b.rounds rws = some (vs, cr') ∧
      Arm.wordsOK vs [] = true ∧
      blockStep ft b (ℓ.get s).1.1 (vs, []) =
        some (VerifiableInference.Desc.K9.putRec (ℓ.get s).1.1 r)) ∨ Blake2bCollision

/-- **Chunk D's forward chunk**: `KCirc` and the block/law hypotheses give the one-chunk forward step, with the exit cut
from `K10QExit.exit_claimRelD` (through `rel_close`). -/
theorem close_fwd (ℓ : QLens Q (chainSeq K lab ft bs)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {b : Block S Cl} (hb : bs[ℓ.lpos k]? = some b)
    (hplain : ∀ d ∈ b.rounds, d.stored = [] ∧ d.opens = [])
    (hcb : Function.Injective cb)
    (hI : ∀ (x : S) r vs, blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      InvF ShapeOk RowsValid x → InvF ShapeOk RowsValid (VerifiableInference.Desc.K9.putRec x r))
    (hrun : ∀ (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      l.chi = I.chiAt w.declC n → l.eps = I.epsAt w.declC n → l.gamma = I.gammaAt w.declC n →
      I.claimRun pl w.declC (hh.close n l) = I.claimRun pl w.declC hh)
    (hp : ∀ (x : S) r vs (w : CutW I),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.pendingDoor pl w.declC w.pend (VerifiableInference.Desc.K9.putRec x r) = I.pendingDoor pl w.declC w.pend x)
    (hA : ∀ (x : S) r vs (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.ahead pl w.declC (VerifiableInference.Desc.K9.putRec x r) (hh.close n l) = I.ahead pl w.declC x hh)
    (ho : ∀ (x : S) r vs (d : I.DeclC),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.OtherOk d (VerifiableInference.Desc.K9.putRec x r))
    (hft : ∀ (x : S) r vs (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      FormTie formVals Pt pl hh x → FormTie formVals Pt pl (hh.close n l) (VerifiableInference.Desc.K9.putRec x r))
    (c : ChunkPub nP nO (F P))
    (hc : KCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W b c) :
    ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ True) k (k + 1) c := by
  refine K9ShutDuty.chunkFwd_lens ℓ B Fs fh W hin hout hph c ?_
  intro s di hPh _ _ hW hAt
  obtain ⟨yc, hy, hR⟩ := hAt
  rcases hc s di yc hPh hW hy hR with
    ⟨di', c', c2, car', r, w, n, l, rws, vs, cr', hW', hy', hcore, hw0, hchi, heps, hgam, hc2, hcar, hrr, hwo,
      hst⟩ | hcol
  · rcases K10QHist.claimRelD_wit hcb hR.2.1 hw0 with ⟨hd, hh, hft0, ht⟩ | hcl
    · refine Or.inl ⟨di', ((VerifiableInference.Desc.K9.putRec (ℓ.get s).1.1 r, cr'), (ℓ.get s).2), hW',
        ⟨closeCells yc c' c2 car', hy', ?_⟩, ?_, trivial⟩
      · exact rel_close hR r c' hcore (hI _ _ _ hst hR.2.1.1.2.2) hd ht n l hchi heps hgam
          (hrun w hh n l hchi heps hgam) (hp _ _ _ w hst) (hA _ _ _ w hh n l hst) (ho _ _ _ _ hst)
          (hft _ _ _ hh n l hst hft0) c2 hc2 car' hcar
      · exact segmentQ_of_plainBlock ℓ hlo hhi hb hplain hPh rfl hrr hwo hst
    · exact Or.inr (hH hcl).toBlake2b
  · exact Or.inr hcol


/-- **Chunk D's one-chunk duty** (`QBlock.Duty.oneChunk`): the ensemble's soundness gives `KCirc`, and the forward
chunk is `close_fwd`, which cites chunk D's exit law. `Out := True` is a NAMED placeholder. -/
def closeDuty (ℓ : QLens Q (chainSeq K lab ft bs)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {b : Block S Cl} (hb : bs[ℓ.lpos k]? = some b)
    (hplain : ∀ d ∈ b.rounds, d.stored = [] ∧ d.opens = [])
    (hcb : Function.Injective cb)
    (hI : ∀ (x : S) r vs, blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      InvF ShapeOk RowsValid x → InvF ShapeOk RowsValid (VerifiableInference.Desc.K9.putRec x r))
    (hrun : ∀ (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      l.chi = I.chiAt w.declC n → l.eps = I.epsAt w.declC n → l.gamma = I.gammaAt w.declC n →
      I.claimRun pl w.declC (hh.close n l) = I.claimRun pl w.declC hh)
    (hp : ∀ (x : S) r vs (w : CutW I),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.pendingDoor pl w.declC w.pend (VerifiableInference.Desc.K9.putRec x r) = I.pendingDoor pl w.declC w.pend x)
    (hA : ∀ (x : S) r vs (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.ahead pl w.declC (VerifiableInference.Desc.K9.putRec x r) (hh.close n l) = I.ahead pl w.declC x hh)
    (ho : ∀ (x : S) r vs (d : I.DeclC),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.OtherOk d (VerifiableInference.Desc.K9.putRec x r))
    (hft : ∀ (x : S) r vs (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft b x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      FormTie formVals Pt pl hh x → FormTie formVals Pt pl (hh.close n l) (VerifiableInference.Desc.K9.putRec x r))
    (e : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (KCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W b))
    (keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (makes : ∀ i s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → True →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    FlashVerify.Contract.JoinB.Duty B Fs k (k + 1) :=
  FlashVerify.Front.RunSt.QBlock.Duty.oneChunk B Fs (fun _ => True) e
    (fun balance c hts ha hst => close_fwd ℓ B Fs hlo hhi fh W hin hout hph hb hplain hcb hI hrun hp hA ho hft c
      (he balance c hts ha hst)) keeps makes

end Close

end FlashVerify.Lane.Batch.K10QDuty
