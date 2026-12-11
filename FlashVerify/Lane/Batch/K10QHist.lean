import FlashVerify.Contract.ArmCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chunk D's exit cut, hist half: `claimRelD` across the closing (D4b; Batch (8), ruling 243 + Lead 7's ack)

Chain 1's cut law `ArmCut.claimRelD` (composite 4) is the core (`firstRelHS`, D4 read/write in
`FirstSplitRead`/`FirstSplitWrite`) **and** a hist witness `w`: `encD w.declC = R.decl`, a hist `h`
with `FormTie … h s` and `ClaimTie I pl w h s`, and the hist cells holding `ws.handleC H cb w`. On the
run-Q route chunk D writes the exit cut, so it re-establishes the hist half at the new state:

* **`claimRelD_wit`**: the entry's witness is the one the chunk opens from the hist cells
  (`absH x.2 = ws.handleC H cb w₀`), or a collision of the cut hash; so its `declC` and its tie hold
  for `w₀`.
* **`claimRelD_close`**: the exit relation at the closing. The witness becomes
  `{ w with cur := (none, []) }` and the hist `h.close n l` (`claimTie_close`,
  `Serial/ClaimTie.lean:289`); the context `R` and so `declC`'s pin are unchanged.

**What the circuit checks (class (a)):** `hchi`, `heps`, `hgam`: the drawn χ/ε/γ of link `n` equal
`declC`'s (opened from the hist handle); the new hist handle (`hc2`).
**Bound as hypotheses here, NOT closed (rows in `docs/obligations.md`, owner Batch, OPEN):** the
`ClaimIface` instance laws `hrun` (closing with the declared coins keeps `claimRun`), `hp` (the closing
keeps the pending door term), `hA` (the closing keeps the ahead term), `ho` (`OtherOk` at the new
state); and `hft` (`FormTie` at the new state and the closed hist). Batch's `ClaimIfaceInst` is not on
main (checked 15 Nov ~22:30 with `claimTie_close` as the known-present control), so these stay
hypotheses until it lands with the consumer.

**First caller (ruling 216):** Batch's chunk D exit (D4b of `docs/lane-notes/batch8-chunkD-q-plan.md`
§7), inside the one-chunk duty at each link's close[1]. Until it cites this file, PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.K10QHist

open FlashVerify.Contract
open FlashVerify.Contract.ArmCut
open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Serial.ValueLaw
open VerifiableInference.Desc.First (S)

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}
  {encD : I.DeclC → ByteArray}

/-- **The entry's witness is the opened one**, or a collision of the cut hash. -/
theorem claimRelD_wit (hcb : Function.Injective cb)
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S} {R : Arm.RunCtx}
    (h : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R)
    {w₀ : CutW I} (h0 : absH x.2 = ws.handleC H cb w₀) :
    (encD w₀.declC = R.decl ∧ ∃ hh, FormTie formVals Pt pl hh s ∧ ClaimTie I pl w₀ hh s) ∨
      H.Collision := by
  obtain ⟨-, w, hd, ht, hw⟩ := h
  rcases ws.handleC_inj H cb hcb (hw.symm.trans h0) with rfl | c
  · exact Or.inl ⟨hd, ht⟩
  · exact Or.inr c

/-- **The exit relation at the closing of link `n`**: the new core cells standing for `s'`, the
coins drawn equal to `declC`'s, the instance laws, `FormTie` at the closed hist, and hist cells
holding the handle of `{ w with cur := (none, []) }`. -/
theorem claimRelD_close
    {x1' : (FirstSplit.firstRelHS (InvF ShapeOk RowsValid) H hH).Cells (F P)} {s s' : S}
    {R : Arm.RunCtx}
    (hx' : (FirstSplit.firstRelHS (InvF ShapeOk RowsValid) H hH).Rel x1' s')
    {w : CutW I} {hh : Hist NL StageH} (hd : encD w.declC = R.decl)
    (ht : ClaimTie I pl w hh s) (n : Fin NL) (l : LinkH)
    (hchi : l.chi = I.chiAt w.declC n) (heps : l.eps = I.epsAt w.declC n)
    (hgam : l.gamma = I.gammaAt w.declC n)
    (hrun : I.claimRun pl w.declC (hh.close n l) = I.claimRun pl w.declC hh)
    (hp : I.pendingDoor pl w.declC w.pend s' = I.pendingDoor pl w.declC w.pend s)
    (hA : I.ahead pl w.declC s' (hh.close n l) = I.ahead pl w.declC s hh)
    (ho : I.OtherOk w.declC s')
    (hft : FormTie formVals Pt pl (hh.close n l) s')
    (c2 : HC (F P)) (hc2 : absH c2 = ws.handleC H cb { w with cur := (none, []) }) :
    claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD (x1', c2) s' R :=
  ⟨hx', { w with cur := (none, []) }, hd,
    ⟨hh.close n l, hft, claimTie_close I ht n l hchi heps hgam hrun hp hA ho⟩, hc2⟩

end FlashVerify.Lane.Batch.K10QHist
