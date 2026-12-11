import FlashVerify.Lane.Prox.RecordStorageCarrier
import FlashVerify.Lane.Prox.RecordStoreStorage
import FlashVerify.Lane.Prox.RecordFrontCover

/-! Stored front coverage. A front record whose open rows carry the stored
storage invariant and canonical words, and whose collections fit the front
capacities, is exactly represented with itself as frame. With a general row
carrier the front then runs rowLGeneral on every row: no fixed-layout fallback.

What is proved here versus assumed: the representation, the dispatch and the
store-level attachment of the K14 LAYS/LOC producers are proved. Per-entry
storage, canonical words and the skeleton counts at the nine seats enter as
the named premise `StoredEntryCarrier`; the part that owes each is named at its fields. -/
namespace FlashVerify.Lane.Prox.PartState
open FlashVerify.E3 VerifiableInference.Desc VerifiableInference.Desc.K12
open OnBytes (Oracle Group Row)
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- The count and number part of `GroupFits`; rows come from the store invariant. -/
structure GroupSkeleton (w : FrontSize) (G : Group) : Prop where
  memberCount : G.members.size ≤ w.members
  member : ∀ m ∈ G.members.toList, m < P
  kept : G.kept.size < P
  rowCount : G.rows.size ≤ w.rows

/-- `FrontFits` without its open-row payload part. -/
structure FrontSkeleton (w : FrontSize) (codes : OnBytes.Codes) (t : T12) : Prop where
  codes : t.st.codes = codes
  oracleCount : t.st.oracles.size ≤ w.oracles
  oracle : ∀ o ∈ t.st.oracles.toList, OracleFits w o
  groupCount : t.st.groups.size ≤ w.groups
  group : ∀ G ∈ t.st.groups.toList, GroupSkeleton w G
  placeCount : t.book.place.size ≤ w.places
  place : ∀ q ∈ t.book.place.toList, q.1 < P ∧ q.2 < P
  treeCount : t.book.trees.size ≤ w.trees
  tree : ∀ T ∈ t.book.trees.toList, T.lists < P
  roots : t.roots < P
  tested : t.g < P
  mask : ∀ m, t.mask = some m → m < P
  small : FrontSmall w

theorem frontFits_of {w : FrontSize} {codes : OnBytes.Codes} {t : T12}
    (hs : FrontSkeleton w codes t) (hst : RowsHold (RowStorage w.row) t.st)
    (hc : RowsHold RowCanon t.st) : FrontFits w codes t where
  codes := hs.codes
  oracleCount := hs.oracleCount
  oracle := hs.oracle
  groupCount := hs.groupCount
  group := by
    intro G hG
    obtain ⟨g, hget⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hG)
    have k := hs.group G hG
    exact ⟨k.memberCount, k.member, k.kept, k.rowCount,
      fun r hr => ⟨hst g G hget r hr, hc g G hget r hr⟩⟩
  placeCount := hs.placeCount
  place := hs.place
  treeCount := hs.treeCount
  tree := hs.tree
  roots := hs.roots
  tested := hs.tested
  mask := hs.mask
  small := hs.small

/-- **The remaining premise of stored carrier coverage at one front entry.**
`storage`: belongs to PX-R (storage induction along K12-6S's `EntryProvenance`,
whose producers are bounded here and in `RecordProducerStorage`).
`canon`: belongs to Enc (canonical carried words, as SW-3's `< P` column premise).
`skeleton`: belongs to PX-R with K12-6S (seat counts of the public shape). -/
structure StoredEntryCarrier (w : FrontSize) (codes : OnBytes.Codes) (t : T12) : Prop where
  storage : RowsHold (RowStorage w.row) t.st
  canon : RowsHold RowCanon t.st
  skeleton : FrontSkeleton w codes t

theorem storedEntry_frontFits {w : FrontSize} {codes : OnBytes.Codes} {t : T12}
    (h : StoredEntryCarrier w codes t) : FrontFits w codes t :=
  frontFits_of h.skeleton h.storage h.canon

/-! ### Store attachment of the K14 location producer -/

/-- The LOC step adds only actual `locX` rows: the store keeps storage. -/
theorem loc_rowsStorage (p : _root_.Desc.Plain.Par) (d out : _root_.Desc.K14.St)
    (r : Fmt.RoundView) (cols : List (Nat × List UInt64)) (w : RowSize)
    (hw : ∀ row, RowStorage (locXStorageSize p.S.fold d.loc.oU.lay) row → RowStorage w row)
    (h : _root_.Desc.K14.loc p d [r] [cols] = some out)
    (hA : RowsHold (RowStorage w) d.st) : RowsHold (RowStorage w) out.st := by
  simp only [_root_.Desc.K14.loc, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rows, hm, ha⟩ := h
  refine rowsHold_addRowsP ?_ ha hA
  apply storage_mapM _ _ _ rows hm
  intro x _ row hr
  simp only [Option.bind_eq_some_iff] at hr
  obtain ⟨c, _, hc⟩ := hr
  exact hw _ (locX_row_storage _ _ _ _ _ _ hc)


/-! ### The K14 fold producer and its SPLIT attachment -/

/-- A public budget for the K14 fold row: both value-dependent cuts are
charged at most `max 1 kRow` summands each. -/
def k14FoldStorageSize (S : OnBytes.Params.LinShape) (layOmega lay : OnBytes.VectorLay) : RowSize where
  terms := max 1 S.kRow + max 1 S.kRow
  singles := 0
  runs := 0
  forms := 0
  tensors := 0
  entries := 0
  pairs := S.kLo + S.kRow + layOmega.bits + lay.bits
  dense := 0
  values := 0
  own := 0
  stretch := 0

/-- Coverage of the actual K14 fold maker. The guard supplies the drawn
point's length; no row, tensor or value premise is used. -/
theorem k14Fold_row_storage (S : OnBytes.Params.LinShape) (l : _root_.Desc.K14.Lin)
    (layOmega : OnBytes.VectorLay) (row : Row)
    (h : _root_.Desc.K14.fold S l layOmega = some row) :
    RowStorage (k14FoldStorageSize S layOmega l.oU.lay) row := by
  unfold _root_.Desc.K14.fold at h
  obtain ⟨u0, hg, h⟩ := Option.bind_eq_some_iff.mp h
  have hok : Ground.ok (_root_.Desc.K14.foldL S l) = true := by
    by_contra hn
    simp [guard, hn] at hg
  simp only [Ground.ok, _root_.Desc.K14.foldL, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨onOmega, hO, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨onU, hU, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  let w := k14FoldStorageSize S layOmega l.oU.lay
  have hcO := tensorBelow_plain_storage (OnBytes.Tensor.eq l.zFd) rfl 0 S.kRow S.matrixRows
    onOmega hO
  have hcU := tensorBelow_plain_storage
    (OnBytes.Tensor.eq (l.psiSh.take S.kLo ++ l.zFd) (OnBytes.negE OnBytes.oneE)) rfl
    S.kLo S.kRow S.matrixRows onU hU
  have htO : ∀ t ∈ onOmega, TensorStorage w.pairs w.dense w.values t := by
    intro t hm
    have hv := hcO.2 t hm
    refine ⟨?_, by rw [hv.2.1]; exact Nat.zero_le _, by rw [hv.2.2]; exact Nat.zero_le _⟩
    rw [hv.1]
    simp only [OnBytes.Tensor.eq, List.length_map, w, k14FoldStorageSize]
    omega
  have htU : ∀ t ∈ onU, TensorStorage w.pairs w.dense w.values t := by
    intro t hm
    have hv := hcU.2 t hm
    refine ⟨?_, by rw [hv.2.1]; exact Nat.zero_le _, by rw [hv.2.2]; exact Nat.zero_le _⟩
    rw [hv.1]
    simp only [OnBytes.Tensor.eq, List.length_map, List.length_append, List.length_take,
      w, k14FoldStorageSize]
    omega
  have hs := rowStorage_addLaid { w with terms := 0 } l.oOmega layOmega
    (by dsimp [w, k14FoldStorageSize]; omega) onOmega {} (rowStorage_empty _) htO
  simp only [Nat.zero_add] at hs
  have hs' := rowStorage_addLaid { w with terms := onOmega.length } l.oU.oracle l.oU.lay
    (by dsimp [w, k14FoldStorageSize]; omega) onU _ hs htU
  exact rowStorage_counts hs' _ _ (Nat.add_le_add hcO.1 hcU.1) le_rfl


theorem rowStorage_target {w : RowSize} {r : Row} (h : RowStorage w r) (e : OnBytes.E) :
    RowStorage w { r with target := e } := h

/-- The SPLIT step adds only parts of the actual K14 fold row, each with one
mask unit: the store keeps storage at any carrier above that budget. -/
theorem split_rowsStorage (p : _root_.Desc.Plain.Par) (d out : _root_.Desc.K14.St)
    (rs : List Fmt.RoundView) (w : RowSize)
    (hle : RowSize.Le
      { k14FoldStorageSize p.S (OnBytes.linLayOmega d.st.codes p.S) d.loc.oU.lay with
        singles := 1 } w)
    (h : _root_.Desc.K14.split p d rs = some out)
    (hA : RowsHold (RowStorage w) d.st) : RowsHold (RowStorage w) out.st := by
  unfold _root_.Desc.K14.split at h
  dsimp only at h
  obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
  have hf := k14Fold_row_storage _ _ _ row hrow
  have hle0 : RowSize.Le (k14FoldStorageSize p.S (OnBytes.linLayOmega d.st.codes p.S)
      d.loc.oU.lay) w :=
    RowSize.Le.trans (b := { k14FoldStorageSize p.S (OnBytes.linLayOmega d.st.codes p.S)
        d.loc.oU.lay with singles := 1 })
      ⟨le_rfl, Nat.zero_le _, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
        le_rfl, le_rfl, le_rfl⟩ hle
  have hunit : ∀ (members : Array Nat) (mine : Bool) (o : Nat) (part : OnBytes.Part)
      (index : Nat) (coeff target : OnBytes.E),
      RowStorage w { (_root_.Desc.K14.part row members mine).addUnit o part index coeff with
        target := target } := by
    intro members mine o part index coeff target
    exact rowStorage_target (RowStorage.mono hle
      (rowStorage_addUnit (rowStorage_part hf members mine) o part index coeff)) target
  split at h
  · exact rowsHold_addRowP (RowStorage.mono hle0 hf) h hA
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨mu, -, G, -, u, -, ⟨kappa, d1⟩, hk, d2, h1, h2⟩
      exact rowsHold_addRowP (hunit _ _ _ _ _ _ _) h2
        (rowsHold_addRowP (hunit _ _ _ _ _ _ _) h1 (rowsHold_takeMaskP hk hA))
    · cases h
  · cases h

end FlashVerify.Lane.Prox.PartState

namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3 PartState Record
open VerifiableInference.Desc VerifiableInference.Desc.K12


/-! ### The stored K14 carrier: sources plus the SPLIT parts of the fold row -/

def storedLinShape : StoredFolded → OnBytes.Params.LinShape
  | .proof => VerifiableInference.PlanWritten.proofSizedFull.batch.shape
  | .key => Lk6.AtPlan.keyFull.once.shape

/-- The fold row's budget at a stored layout, with the SPLIT mask unit. -/
def storedSplitSize (file : StoredFolded) : RowSize :=
  { k14FoldStorageSize (storedLinShape file)
      (OnBytes.linLayOmega (storedFoldedCodes file) (storedLinShape file))
      (storedFoldedLay file) with singles := 1 }

/-- All stored K14 producers so far: folded-index, location and SPLIT rows,
at the proof and key layouts. -/
def storedK14Row : RowSize :=
  storedSourceRow.join ((storedSplitSize .proof).join (storedSplitSize .key))

theorem storedSource_le_k14 : RowSize.Le storedSourceRow storedK14Row :=
  RowSize.le_join_left _ _

theorem storedSplit_le_k14 (file : StoredFolded) :
    RowSize.Le (storedSplitSize file) storedK14Row := by
  cases file
  · exact (RowSize.le_join_left _ _).trans (RowSize.le_join_right _ _)
  · exact (RowSize.le_join_right _ _).trans (RowSize.le_join_right _ _)

theorem storedK14Row_capacity : RowCapacity storedK14Row := by
  constructor <;> decide +kernel

theorem storedK14Row_general : GeneralRowSize storedK14Row := by
  constructor <;> decide +kernel

theorem storedK14Row_small : RowSmall storedK14Row := by
  constructor <;> decide +kernel

/-- At a stored layout, LAYS, LOC and SPLIT each keep the storage invariant at
the combined K14 carrier. Only the public shape, codes and layout are attached. -/
theorem stored_split_rowsStorage (file : StoredFolded) (p : _root_.Desc.Plain.Par)
    (d out : _root_.Desc.K14.St) (rs : List Fmt.RoundView)
    (shape : p.S = storedLinShape file) (codes : d.st.codes = storedFoldedCodes file)
    (lay : d.loc.oU.lay = storedFoldedLay file)
    (h : _root_.Desc.K14.split p d rs = some out)
    (hA : RowsHold (RowStorage storedK14Row) d.st) : RowsHold (RowStorage storedK14Row) out.st := by
  refine split_rowsStorage p d out rs storedK14Row ?_ h hA
  have hs := storedSplit_le_k14 file
  rw [shape, codes, lay]
  exact hs

theorem stored_loc_rowsStorage (file : StoredFolded) (p : _root_.Desc.Plain.Par)
    (d out : _root_.Desc.K14.St) (r : Fmt.RoundView) (cols : List (Nat × List UInt64))
    (shape : p.S.fold = storedFoldedShape file) (lay : d.loc.oU.lay = storedFoldedLay file)
    (h : _root_.Desc.K14.loc p d [r] [cols] = some out)
    (hA : RowsHold (RowStorage storedK14Row) d.st) : RowsHold (RowStorage storedK14Row) out.st := by
  refine loc_rowsStorage p d out r cols storedK14Row (fun row hr => ?_) h hA
  rw [shape, lay] at hr
  exact RowStorage.mono ((storedLocX_le_source file).trans storedSource_le_k14) hr

theorem stored_laysRec_rowsStorage (file : StoredFolded) (p : _root_.Desc.Plain.Par)
    (d out : _root_.Desc.K14.St) (rs : List Fmt.RoundView)
    (shape : p.S.fold = storedFoldedShape file) (lay : d.loc.oU.lay = storedFoldedLay file)
    (h : _root_.Desc.K14.laysRec p d rs = some out)
    (hA : RowsHold (RowStorage storedK14Row) d.st) : RowsHold (RowStorage storedK14Row) out.st := by
  refine laysRec_rowsStorage p d out rs storedK14Row (fun row hr => ?_) h hA
  rw [shape, lay] at hr
  exact RowStorage.mono ((storedRecGamma_le_source file).trans storedSource_le_k14) hr

/-- **Stored front coverage.** At each of the nine written fronts, a record
meeting the entry premise has exact front cells with itself as frame. -/
theorem stored_front_cover (inst : StoredFront) (w : FrontSize) (t : T12)
    (h : StoredEntryCarrier w (storedCodes (instanceFile inst)) t) :
    ∃ x : FrontCells w (F P), t = frontAbs (storedCodes (instanceFile inst)) t x :=
  frontCells_cover (storedEntry_frontFits h)

/-- Coverage together with the circuit: the covered cells drive the stored
front circuit, every open row is checked by rowLGeneral (no fixed-layout
fallback), and the front's verdict holds for the actual record. -/
theorem stored_front_general_of_circuit (inst : StoredFront) (w : FrontSize)
    (small : GeneralRowSize w.row)
    (bounds : FrontBounds w (storedCodes (instanceFile inst)))
    (capacity : RowCapacity w.row) (layout : FrontCells w (F P)) (t : T12)
    (h : StoredEntryCarrier w (storedCodes (instanceFile inst)) t) :
    ∃ x : FrontCells w (F P), t = frontAbs (storedCodes (instanceFile inst)) t x ∧
      (∀ row : RowInput (rowContextSize w (storedCodes (instanceFile inst))) w.row (F P),
        (frontRow (storedCodes (instanceFile inst)) bounds capacity row).main =
          rowLGeneralCircuit (rowContextSize w (storedCodes (instanceFile inst))) w.row
            (frontRowShapeConfig (storedCodes (instanceFile inst)) bounds capacity small)
            bounds.groups.le bounds.pads.le) ∧
      ∀ (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
        (offset : Nat) (env : Environment (F P))
        (iv : Var (K12Front.Inputs w (storedCodes (instanceFile inst))) (F P)),
        eval env iv = fullInputOf (storedCodes (instanceFile inst)) x →
        ConstraintsHold.Soundness env
          ((storedFrontMain inst w bounds capacity layout iv).operations offset) →
        (guardedProximityTestParts.front (storedParams inst)).planOk = true ∧
          (guardedProximityTestParts.front (storedParams inst)).decide t rs gs = .ok t := by
  obtain ⟨x, hx⟩ := stored_front_cover inst w t h
  refine ⟨x, hx, fun row => frontRow_general_main _ bounds capacity small row, ?_⟩
  intro rs gs offset env iv hi hh
  exact stored_front_of_circuit inst w bounds capacity layout t x t hx rs gs offset env iv hi hh

end FlashVerify.Lane.Prox.RecordFront
