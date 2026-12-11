import FlashVerify.Lane.Prox.RecordStoredProducerStorage
import FlashVerify.Lane.Prox.RecordStorageCover

/-! Combined carrier capacities. Storage is monotone in the carrier, so every
producer budget lifts to one pointwise maximum. The combined stored source
carrier covers both stored folded-index makers and both location makers at
the proof and key layouts, is canonical, and lies in the general row checker's
domain: the fixed-layout fallback is never selected for it. -/
namespace FlashVerify.Lane.Prox.PartState
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Pointwise order on carriers. -/
structure RowSize.Le (a b : RowSize) : Prop where
  terms : a.terms ≤ b.terms
  singles : a.singles ≤ b.singles
  runs : a.runs ≤ b.runs
  forms : a.forms ≤ b.forms
  tensors : a.tensors ≤ b.tensors
  entries : a.entries ≤ b.entries
  pairs : a.pairs ≤ b.pairs
  dense : a.dense ≤ b.dense
  values : a.values ≤ b.values
  own : a.own ≤ b.own
  stretch : a.stretch ≤ b.stretch

theorem RowSize.Le.refl (a : RowSize) : RowSize.Le a a :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem RowSize.Le.trans {a b c : RowSize} (h : RowSize.Le a b) (k : RowSize.Le b c) :
    RowSize.Le a c :=
  ⟨h.terms.trans k.terms, h.singles.trans k.singles, h.runs.trans k.runs,
    h.forms.trans k.forms, h.tensors.trans k.tensors, h.entries.trans k.entries,
    h.pairs.trans k.pairs, h.dense.trans k.dense, h.values.trans k.values,
    h.own.trans k.own, h.stretch.trans k.stretch⟩

/-- Pointwise maximum: the combined capacity of two producer families. -/
def RowSize.join (a b : RowSize) : RowSize where
  terms := max a.terms b.terms
  singles := max a.singles b.singles
  runs := max a.runs b.runs
  forms := max a.forms b.forms
  tensors := max a.tensors b.tensors
  entries := max a.entries b.entries
  pairs := max a.pairs b.pairs
  dense := max a.dense b.dense
  values := max a.values b.values
  own := max a.own b.own
  stretch := max a.stretch b.stretch

theorem RowSize.le_join_left (a b : RowSize) : RowSize.Le a (a.join b) :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    le_max_left _ _⟩

theorem RowSize.le_join_right (a b : RowSize) : RowSize.Le b (a.join b) :=
  ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _⟩

theorem tensorStorage_mono {p d v p' d' v' : Nat} {t : OnBytes.Tensor}
    (h : TensorStorage p d v t) (hp : p ≤ p') (hd : d ≤ d') (hv : v ≤ v') :
    TensorStorage p' d' v' t :=
  ⟨h.pairCount.trans hp, h.denseCount.trans hd, h.valueCount.trans hv⟩

theorem formStorage_mono {a b : RowSize} (hab : RowSize.Le a b) {f : OnBytes.Form}
    (h : FormStorage a f) : FormStorage b f :=
  ⟨h.tensorCount.trans hab.tensors, h.entryCount.trans hab.entries,
    fun t ht => tensorStorage_mono (h.tensor t ht) hab.pairs hab.dense hab.values⟩

theorem coeffStorage_mono {o s o' s' : Nat} {c : OnBytes.Coeffs} (h : CoeffStorage o s c)
    (ho : o ≤ o') (hs : s ≤ s') : CoeffStorage o' s' c := by
  cases c with
  | own data => exact (show data.size ≤ o from h).trans ho
  | stretch data _ _ => exact (show data.size ≤ s from h).trans hs

/-- **Storage is monotone in the carrier.** -/
theorem RowStorage.mono {a b : RowSize} (hab : RowSize.Le a b) {r : OnBytes.Row}
    (h : RowStorage a r) : RowStorage b r :=
  ⟨h.termCount.trans hab.terms, h.singleCount.trans hab.singles, h.runCount.trans hab.runs,
    h.formCount.trans hab.forms,
    fun t ht => tensorStorage_mono (h.term t ht) hab.pairs hab.dense hab.values,
    fun v hv => coeffStorage_mono (h.run v hv) hab.own hab.stretch,
    fun f hf => formStorage_mono hab (h.form f hf)⟩

end FlashVerify.Lane.Prox.PartState

namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3 PartState Record
open OnBytes (SampleSeed Row E)

/-- The combined source carrier of the four stored source budgets
(folded-index and location rows, proof and key layouts). -/
def storedSourceRow : RowSize :=
  ((storedRecGammaSize .proof).join (storedRecGammaSize .key)).join
    ((storedLocXSize .proof).join (storedLocXSize .key))

theorem storedRecGamma_le_source (file : StoredFolded) :
    RowSize.Le (storedRecGammaSize file) storedSourceRow := by
  cases file
  · exact (RowSize.le_join_left _ _).trans (RowSize.le_join_left _ _)
  · exact (RowSize.le_join_right _ _).trans (RowSize.le_join_left _ _)

theorem storedLocX_le_source (file : StoredFolded) :
    RowSize.Le (storedLocXSize file) storedSourceRow := by
  cases file
  · exact (RowSize.le_join_left _ _).trans (RowSize.le_join_right _ _)
  · exact (RowSize.le_join_right _ _).trans (RowSize.le_join_right _ _)

theorem storedSourceRow_capacity : RowCapacity storedSourceRow := by
  constructor <;> decide +kernel

theorem storedSourceRow_general : GeneralRowSize storedSourceRow := by
  constructor <;> decide +kernel

theorem storedSourceRow_small : RowSmall storedSourceRow := by
  constructor <;> decide +kernel

theorem stored_recGamma_source (file : StoredFolded) (oracle : Nat)
    (seed : SampleSeed) (hs : seed.z.length ≤ (storedFoldedShape file).index.cubeBits)
    (answer : Nat) (weights targets : Array E) (row : Row)
    (h : _root_.Desc.K14.recGamma (storedFoldedShape file).index seed answer weights targets
      ⟨oracle, storedFoldedLay file⟩ = some row) :
    RowStorage storedSourceRow row :=
  RowStorage.mono (storedRecGamma_le_source file)
    (stored_recGamma_storage file oracle seed hs answer weights targets row h)

theorem stored_locX_source (file : StoredFolded) (oracle x : Nat)
    (weights : Array E) (column : Array OnBytes.F) (row : Row)
    (h : _root_.Desc.K14.locX (storedFoldedShape file) x weights column
      ⟨oracle, storedFoldedLay file⟩ = some row) : RowStorage storedSourceRow row :=
  RowStorage.mono (storedLocX_le_source file)
    (stored_locX_storage file oracle x weights column row h)

/-- A front whose row carrier is the combined source carrier selects the
general checker for every template. -/
theorem storedSource_no_fallback (w : FrontSize) (hw : w.row = storedSourceRow)
    (codes : OnBytes.Codes) (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (layout : RowInput (rowContextSize w codes) w.row (F P)) :
    (frontRow codes bounds capacity layout).main =
      rowLGeneralCircuit (rowContextSize w codes) w.row
        (frontRowShapeConfig codes bounds capacity (by rw [hw]; exact storedSourceRow_general))
        bounds.groups.le bounds.pads.le :=
  frontRow_general_main codes bounds capacity (by rw [hw]; exact storedSourceRow_general) layout

end FlashVerify.Lane.Prox.RecordFront
