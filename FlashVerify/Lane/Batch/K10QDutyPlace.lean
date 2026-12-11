import FlashVerify.Lane.Batch.K10QDuty

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chunk D's duty from the driver's facts (close[1] block identification by `close1_step`; Batch (8), ruling 309)

`K10QDuty.closeDuty` takes the chain's block `b` at chunk D's position abstractly (`hb`, `hplain`). Here it is
identified from the driver: in a link built from `H`, behind the guard, close[1] is a block whose step is
`K10Chunk.member P`'s (**`K10Place.close1_step`**, D2) and whose rounds are `member P`'s (`close1_rounds`). So the
circuit obligation is stated for the CONCRETE block `member P` (`KCirc … (member P)`, what D5 must meet), and
transferred to the chain's block by `kcirc_congr`.

* `close1_rounds`: close[1]'s rounds are `member P`'s.
* `kcirc_congr`: `KCirc` moves between two blocks with the same rounds and the same `blockStep`.
* **`close_fwd_of_place`**, **`closeDuty_of_place`**: chunk D's forward chunk and duty from the driver's facts
  (`hsame`, `linkAt`, the proof file's block at close[1]'s place, and `hlink`: the chain's block at `ℓ.lpos k` is the
  guarded link's close[1], `BlocksDecomp` + D7's index). Cite `close1_step` and `close1_rounds`.

**Still bound (rows):** `hplain` for `member P`'s rounds (an upstream fact about K10's rounds), `KCirc` (D5), the frame
facts, `hcb`, `hI`, the D4b laws (now about `member P`), keeps/makes; `Out := True` named.

**First caller:** the join table's duty at each close[1] (Composition's instantiation). Until then PROVED, NOT
INSTANTIATED.
-/

namespace FlashVerify.Lane.Batch.K10QDutyPlace

open FlashVerify.Contract
open FlashVerify.Contract.ArmCut
open FlashVerify.Contract.ChainSeq
open Air.Flat
open FlashVerify.Contract.Join (DigPred Wrap ChunkFwd)
open FlashVerify.Contract.JoinB (QLens BFrame Facts Bnd)
open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit
open OnBytes
open VerifiableInference.Desc (Block Link)
open VerifiableInference.Desc.First (S Here)
open FlashVerify.Lane.Batch.K10Place
open FlashVerify.Lane.Batch.K10QDuty

/-- **Close[1]'s rounds are `member P`'s** (the guard and the re-placing keep the rounds). -/
theorem close1_rounds {H : VerifiableInference.Desc.First.Blocks S ProofFile.Cl}
    {l : ℕ} {sub : VerifiableInference.Desc.First.ModelPart} {L : Link S ProofFile.Cl}
    (hL : VerifiableInference.Desc.First.linkAt H l sub = some L) {P : VerifiableInference.Desc.First.Close.Par}
    (hb : H.block ⟨1, some l, (VerifiableInference.Desc.First.kindsBeforeBatching sub (l == 0)).length + 3 + 1,
      .K10⟩ = some (ProofFile.guardMark (VerifiableInference.Desc.K9.closing P)))
    {b : Block S ProofFile.Cl}
    (hbb : (Link.guarded H.same VerifiableInference.Desc.First.hearsReply L).close[1]? = some b) :
    b.rounds = (K10Chunk.member P).rounds := by
  have hc := linkAt_close hL
  rw [closeAddresses_eq] at hc
  simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure] at hc
  split at hc
  · exact absurd hc (by simp)
  · split at hc
    · exact absurd hc (by simp)
    · rename_i b1 hb1
      split at hc
      · exact absurd hc (by simp)
      · simp only [Option.some.injEq] at hc
        rw [guarded_close_getElem, ← hc] at hbb
        simp only [VerifiableInference.Desc.First.blockAt, hb, Option.map_some, Option.some.injEq] at hb1
        subst hb1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hbb
        subst hbb
        rfl

section Place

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
  {nP nO : ℕ} {Q : SeqSpec} {Cl : Type} {K : Arm.BCfg} {lab ft : ℕ} {bs : List (Block S Cl)}

/-- **`KCirc` moves between two blocks** with the same rounds and the same `blockStep`. -/
theorem kcirc_congr (ℓ : QLens Q (chainSeq K lab ft bs)) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    {b b' : Block S Cl} (hr : b.rounds = b'.rounds)
    (hs : ∀ x w, blockStep ft b x w = blockStep ft b' x w) (c : ChunkPub nP nO (F P))
    (h : KCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W b' c) :
    KCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W b c := by
  intro s di yc hPh hW hy hR
  rcases h s di yc hPh hW hy hR with
    ⟨di', c', c2, car', r, w, n, l, rws, vs, cr', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ | hc
  · exact Or.inl ⟨di', c', c2, car', r, w, n, l, rws, vs, cr', h1, h2, h3, h4, h5, h6, h7, h8, h9,
      by rw [hr]; exact h10, h11, (hs _ _).trans h12⟩
  · exact Or.inr hc


/-- **Chunk D's forward chunk from the driver's facts**: close[1] identified by `K10Place.close1_step` (step) and
`close1_rounds` (rounds); the circuit obligation stated for `K10Chunk.member Pc`. -/
theorem close_fwd_of_place {bsP : List (Block S ProofFile.Cl)} (ℓ : QLens Q (chainSeq K lab ft bsP)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {Hb : VerifiableInference.Desc.First.Blocks S ProofFile.Cl} (hsame : Hb.same = ProofFile.sameReply)
    {l : ℕ} {sub : VerifiableInference.Desc.First.ModelPart} {Lk : Link S ProofFile.Cl}
    (hLk : VerifiableInference.Desc.First.linkAt Hb l sub = some Lk) {Pc : VerifiableInference.Desc.First.Close.Par}
    (hbH : Hb.block ⟨1, some l, (VerifiableInference.Desc.First.kindsBeforeBatching sub (l == 0)).length + 3 + 1,
      .K10⟩ = some (ProofFile.guardMark (VerifiableInference.Desc.K9.closing Pc)))
    (hlink : bsP[ℓ.lpos k]? = (Link.guarded Hb.same VerifiableInference.Desc.First.hearsReply Lk).close[1]?)
    (hplain : ∀ d ∈ (K10Chunk.member Pc).rounds, d.stored = [] ∧ d.opens = [])
    (hcb : Function.Injective cb)
    (hI : ∀ (x : S) r vs, blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      InvF ShapeOk RowsValid x → InvF ShapeOk RowsValid (VerifiableInference.Desc.K9.putRec x r))
    (hrun : ∀ (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      l.chi = I.chiAt w.declC n → l.eps = I.epsAt w.declC n → l.gamma = I.gammaAt w.declC n →
      I.claimRun pl w.declC (hh.close n l) = I.claimRun pl w.declC hh)
    (hp : ∀ (x : S) r vs (w : CutW I),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.pendingDoor pl w.declC w.pend (VerifiableInference.Desc.K9.putRec x r) = I.pendingDoor pl w.declC w.pend x)
    (hA : ∀ (x : S) r vs (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.ahead pl w.declC (VerifiableInference.Desc.K9.putRec x r) (hh.close n l) = I.ahead pl w.declC x hh)
    (ho : ∀ (x : S) r vs (d : I.DeclC),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.OtherOk d (VerifiableInference.Desc.K9.putRec x r))
    (hft : ∀ (x : S) r vs (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      FormTie formVals Pt pl hh x → FormTie formVals Pt pl (hh.close n l) (VerifiableInference.Desc.K9.putRec x r))
    (c : ChunkPub nP nO (F P))
    (hc : KCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W (K10Chunk.member Pc) c) :
    ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ True) k (k + 1) c := by
  obtain ⟨b, hb2, hstep⟩ := close1_step hsame hLk hbH
  have hr : b.rounds = (K10Chunk.member Pc).rounds := close1_rounds hLk hbH hb2
  have hbs : ∀ x w, blockStep ft b x w = blockStep ft (K10Chunk.member Pc) x w := by
    intro x w; unfold blockStep; rw [hstep]
  have tr : ∀ x w y, blockStep ft b x w = y → blockStep ft (K10Chunk.member Pc) x w = y :=
    fun x w y h => (hbs x w).symm.trans h
  exact close_fwd ℓ B Fs hlo hhi fh W hin hout hph (hlink.trans hb2) (hr ▸ hplain) hcb
    (fun x r vs h => hI x r vs (tr _ _ _ h)) hrun (fun x r vs w h => hp x r vs w (tr _ _ _ h))
    (fun x r vs w hh n l h => hA x r vs w hh n l (tr _ _ _ h)) (fun x r vs d h => ho x r vs d (tr _ _ _ h))
    (fun x r vs hh n l h => hft x r vs hh n l (tr _ _ _ h)) c (kcirc_congr ℓ fh W hr hbs c hc)

/-- **Chunk D's one-chunk duty from the driver's facts.** -/
def closeDuty_of_place {bsP : List (Block S ProofFile.Cl)} (ℓ : QLens Q (chainSeq K lab ft bsP)) (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ}
    (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (hin : ∀ pub d s, B.ArmCut k pub d s → ∃ di, W d di (fh (ℓ.frame s)) ∧
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s))
    (hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) →
      (cut₁ ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH FC FrontOk encD E sb).At di (ℓ.get s) →
      B.ArmCut (k + 1) pub d s)
    (hph : ∀ s, Fs.Inv k s → ℓ.Ph s)
    {Hb : VerifiableInference.Desc.First.Blocks S ProofFile.Cl} (hsame : Hb.same = ProofFile.sameReply)
    {l : ℕ} {sub : VerifiableInference.Desc.First.ModelPart} {Lk : Link S ProofFile.Cl}
    (hLk : VerifiableInference.Desc.First.linkAt Hb l sub = some Lk) {Pc : VerifiableInference.Desc.First.Close.Par}
    (hbH : Hb.block ⟨1, some l, (VerifiableInference.Desc.First.kindsBeforeBatching sub (l == 0)).length + 3 + 1,
      .K10⟩ = some (ProofFile.guardMark (VerifiableInference.Desc.K9.closing Pc)))
    (hlink : bsP[ℓ.lpos k]? = (Link.guarded Hb.same VerifiableInference.Desc.First.hearsReply Lk).close[1]?)
    (hplain : ∀ d ∈ (K10Chunk.member Pc).rounds, d.stored = [] ∧ d.opens = [])
    (hcb : Function.Injective cb)
    (hI : ∀ (x : S) r vs, blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      InvF ShapeOk RowsValid x → InvF ShapeOk RowsValid (VerifiableInference.Desc.K9.putRec x r))
    (hrun : ∀ (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      l.chi = I.chiAt w.declC n → l.eps = I.epsAt w.declC n → l.gamma = I.gammaAt w.declC n →
      I.claimRun pl w.declC (hh.close n l) = I.claimRun pl w.declC hh)
    (hp : ∀ (x : S) r vs (w : CutW I),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.pendingDoor pl w.declC w.pend (VerifiableInference.Desc.K9.putRec x r) = I.pendingDoor pl w.declC w.pend x)
    (hA : ∀ (x : S) r vs (w : CutW I) (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.ahead pl w.declC (VerifiableInference.Desc.K9.putRec x r) (hh.close n l) = I.ahead pl w.declC x hh)
    (ho : ∀ (x : S) r vs (d : I.DeclC),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      I.OtherOk d (VerifiableInference.Desc.K9.putRec x r))
    (hft : ∀ (x : S) r vs (hh : Hist NL StageH) (n : Fin NL) (l : LinkH),
      blockStep ft (K10Chunk.member Pc) x (vs, []) = some (VerifiableInference.Desc.K9.putRec x r) →
      FormTie formVals Pt pl hh x → FormTie formVals Pt pl (hh.close n l) (VerifiableInference.Desc.K9.putRec x r))
    (e : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (KCirc (FC := FC) (FrontOk := FrontOk) (encD := encD) (E := E) (sb := sb) ℓ fh W (K10Chunk.member Pc)))
    (keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (makes : ∀ i s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → True →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    FlashVerify.Contract.JoinB.Duty B Fs k (k + 1) :=
  FlashVerify.Front.RunSt.QBlock.Duty.oneChunk B Fs (fun _ => True) e
    (fun balance c hts ha hst => close_fwd_of_place ℓ B Fs hlo hhi fh W hin hout hph hsame hLk hbH hlink hplain hcb
      hI hrun hp hA ho hft c (he balance c hts ha hst)) keeps makes

end Place

end FlashVerify.Lane.Batch.K10QDutyPlace
