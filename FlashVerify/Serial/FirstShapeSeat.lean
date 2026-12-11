import FlashVerify.Serial.FirstShapeOpen
import Johnson.Desc.AtSeats.Fit.TidyTop
import Johnson.Desc.AtSeats.Fit.TidyStart
import Johnson.Desc.AtSeats.Fit.StQuiet
import Johnson.Top.H0.K2Hands.SampleChain
import Johnson.Top.H0.K2Hears.SentRows
import OnBytes.Slice.BlkSend

/-!
# The first chain's `ShapeOk`: every block keeps the open-row clause; the sample and start parts

Front 4.4, per-block preservation; plan in `docs/lane-notes/firstrelw-inst.md` ("Per-block
preservation: PLAN"). Instantiates upstream's per-block machinery
(`Johnson/Desc/AtSeats/Fit/TidySeat.lean`, `descPure_fits`) at `RO` (`FirstShapeOpen.lean`), on the
pattern of `Johnson/Desc/AtSeats/Fit/TidyTop.lean` (`TidyL`).

* `stQuiet_RO`, `admitOn_RO`, `atFinish_RO`, `k2_RO`: the four premises of `descPure_fits`.
* **`descPure_RO`**: at `onlineDescription … = .ok F`, every block of the first chain's flat list
  (`c.blocksInOrder`, front AND back) whose plan test passes has `Fits (ByS RO) b`. `Fits` is a
  statement about rounds that FIT (`roundsFit`); the consumer supplies that.
* **`stOkSample_of_rowsInv`**: `RowsInv QGoodS st → StOkSample st` (a `QGoodS` row is a
  `Send.form` row with a new target, and `Send.form` rows have no form, `Slice.form_parts`).
* **`stOk_of_empty`, `stOk_firstRecord`, `stOk_start`, `stOk_blank`, `stOk_startS`**: the start.

**Not here (named gaps):** the combination with `BothFrontS.keepsBoth_front` (which carries
`RowsInv QGoodS` over the FRONT only, on drawn-canonical rounds): its chain `c` is a separate
existential from `descPure_RO`'s, and identifying the two needs a lemma that `fileDescBy` determines
`c`, not attempted here. The BACK's sample part (K12/K13 behind the last link) is not covered.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.FirstShapeOk

open OnBytes
open VerifiableInference.Desc (Block Chain FileDescription)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.Keeps (Fits Decides)
open Meaning.K2 (ByS)

/-- The four fields of `StQuiet` at `RO` (`begun`'s extra premise is not needed). -/
theorem stQuiet_RO : VerifiableInference.Desc.K13.Law.StQuiet RO where
  quiet := groundKeeps_RO.quiet
  begun := fun T g G _ => ro_begun T g G
  row := fun _ _ _ _ _ _ _ _ h => ro_pendingRowO h

/-- The admitting of a sample keeps `RO` (at any rows, so at rows on the message). -/
theorem admitOn_RO : VerifiableInference.Desc.K1.AdmitOn RO :=
  fun d d' o rows h _ => groundKeeps_RO.admit d d' o rows h

/-- The first chain's last proximity test keeps `RO`. -/
theorem atFinish_RO (p : VerifiableInference.Desc.K12.P12) :
    Decides (ByS RO) (VerifiableInference.Desc.K12.atFinish p) :=
  VerifiableInference.Desc.K13.Law.atFinish_keeps stKeeps_RO p

/-- Kind K2's sub-protocol with rounds keeps `RO` (its yes, `K2.yes_keeps_whole`). -/
theorem k2_RO (p : VerifiableInference.Desc.First.K2.P2) (_h0 : p.firstTree = 0) :
    Fits (ByS RO) (VerifiableInference.Desc.First.K2.codeSwitchKind p : Block S Unit) :=
  fun _ _ _ _ _ _ h => VerifiableInference.Desc.First.K2.yes_keeps_whole groundKeeps_RO h

/-- **AT THE PROOF FILE's SEAT: EVERY SUB-PROTOCOL OF THE FIRST CHAIN keeps `StOkOpen`** on rounds
that fit, where its plan test passes. -/
theorem descPure_RO {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {F : FileDescription ProofFile.Inst}
    (h : ProofFile.onlineDescription o pol lay KL = .ok F) :
    ∃ (Z : ProofFile.Pub) (A : ProofFile.SharedSeat) (B : ProofFile.SecondSeat)
      (c : Chain S ProofFile.Cl),
      ProofFile.pureRoad.pub o pol lay KL = .ok Z ∧
      F = ProofFile.fileDescBy o ProofFile.pureRoad.links Z A B (fun s => s) (ProofFile.startS Z) c ∧
        ∀ b ∈ c.blocksInOrder, b.planOk = true → Fits (ByS RO) b :=
  Meaning.K2.descPure_fits stQuiet_RO admitOn_RO k2_RO atFinish_RO h

/-! ## The sample rows -/

/-- **Rows of the program's `Send.form` hold no main form, so `StOkSample` holds vacuously.** -/
theorem stOkSample_of_rowsInv {st : Statement}
    (h : VerifiableInference.Desc.First.K2.RowsInv VerifiableInference.Desc.First.K2.QGoodS st) :
    StOkSample st := by
  intro o r m f hf
  exfalso
  simp only [stMainAt] at hf
  cases hx : st.oracles[o]? with
  | none => rw [hx] at hf; simp at hf
  | some x =>
    rw [hx] at hf
    simp only [Option.bind_some, rowMainAt] at hf
    obtain ⟨row, hrow, hfm⟩ := Option.bind_eq_some_iff.1 hf
    have hr : r < x.sampleRows.size := by
      by_contra hc
      rw [Array.getElem?_eq_none (by omega)] at hrow
      cases hrow
    obtain ⟨seeds, ⟨hsize, hall⟩, -⟩ := h o x hx (by omega)
    obtain ⟨seed, row0, y, -, hform, hrow0⟩ := hall r (by rw [← hsize]; exact hr)
    rw [hrow0] at hrow
    have e := Option.some.inj hrow
    subst e
    have h0 : row0.forms = #[] := (OnBytes.Slice.form_parts _ _ _ _ _ _ hform).2.2
    have hfm' : row0.forms[m]? = some f := hfm
    rw [h0] at hfm'
    simp at hfm'

/-! ## The start -/

/-- A statement with no group and no message has no stored main form. -/
theorem stOk_of_empty {st : Statement} (hg : st.groups = #[]) (ho : st.oracles = #[]) : StOk st := by
  intro p f hf
  cases p with
  | sample o r m => simp [stMainAt, ho] at hf
  | «open» g r m => simp [stMainAt, hg] at hf
  | rowsC _ => trivial
  | rowsKept _ _ => trivial
  | finRowC => trivial
  | finRowKept _ => trivial

theorem stOk_firstRecord (codes : OnBytes.Codes) (shape : OnBytes.Params.ReqShape)
    (layout : OnBytes.Params.ReqLayout) :
    StOk (VerifiableInference.Desc.First.S.firstRecord codes shape layout).st :=
  stOk_of_empty rfl rfl

theorem stOk_start (codes : OnBytes.Codes) (check : OnBytes.Model.ChainCheck) :
    StOk (VerifiableInference.Desc.First.S.start codes check).st :=
  stOk_of_empty rfl rfl

theorem stOk_blank : StOk VerifiableInference.Desc.First.S.blank.st :=
  stOk_of_empty rfl rfl

/-- **The first chain's first state, at every public part of an instance** (`ProofFile.startS`:
the public part's first state with the request laid, or the blank state). -/
theorem stOk_startS {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {Z : ProofFile.Pub} (h : ProofFile.pureRoad.pub o pol lay KL = .ok Z) (p : ProofFile.InstPub) :
    StOk (ProofFile.startS Z p).st := by
  unfold ProofFile.startS
  dsimp only
  split
  · rw [Meaning.K2.s0_firstT h]
    exact stOk_of_empty rfl rfl
  · exact stOk_of_empty rfl rfl

end FlashVerify.Serial.FirstShapeOk
