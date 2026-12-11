import FlashVerify.Lane.Prox.PartStateFront
import FlashVerify.Lane.Prox.RecordStorageCover

/-! Encoding coverage for a whole front record. With the record itself as
frame, every T12 whose open rows fit the row carrier, whose collections fit the
front capacities and whose words are canonical is exactly `frontAbs` of some
cells. These are representation facts, not front verdicts: no rowL, frontL,
pad or plan predicate appears among the premises. -/
namespace FlashVerify.Lane.Prox.PartState
open FlashVerify.E3 VerifiableInference.Desc.K12
open OnBytes (Oracle Group Statement TreeBook Tree)
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-! ### Generic helpers -/

theorem zip_cover {α β : Type} (d : α) (f : Nat → α → β) (n : Nat) (l : List β)
    (hl : l.length ≤ n) (h : ∀ i (hi : i < l.length), ∃ a, f i a = l[i]) :
    ∃ v : Vector α n, (v.toList.take l.length).zipIdx.map (fun z => f z.2 z.1) = l := by
  let cs : List α := List.ofFn fun i : Fin l.length => Classical.choose (h i.1 i.2)
  have hlen : cs.length = l.length := List.length_ofFn
  refine ⟨padVec d n cs, ?_⟩
  rw [← hlen, padVec_take d n cs (by omega)]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zipIdx, hlen]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, cs, List.getElem_ofFn]
    exact Classical.choose_spec (h i h2)

theorem array_zip_cover {α β : Type} [Inhabited β] (d : α) (f : β → α → β) (n : Nat)
    (a : Array β) (hl : a.size ≤ n) (h : ∀ b ∈ a.toList, ∃ x, f b x = b) :
    ∃ v : Vector α n,
      ((v.toList.take a.size).zipIdx.map (fun z => f (a.getD z.2 default) z.1)).toArray = a := by
  obtain ⟨v, hv⟩ := zip_cover d (fun i x => f (a.getD i default) x) n a.toList
    (by simpa only [Array.length_toList] using hl) (by
      intro i hi
      have hi' : i < a.size := by simpa only [Array.length_toList] using hi
      have hg : a.getD i default = a.toList[i] := by
        simp only [Array.getD, hi', dif_pos, Array.getElem_toList]
        try rfl
      simp only [hg]
      exact h _ (List.getElem_mem hi))
  refine ⟨v, ?_⟩
  rw [← Array.length_toList, hv, Array.toArray_toList]

theorem ofFn_getD {α : Type} (a : Array α) (d : α) (n : Nat) (hn : n = a.size) :
    Array.ofFn (fun k : Fin n => a.getD k.val d) = a := by
  subst hn
  apply Array.ext
  · simp only [Array.size_ofFn]
  · intro i h1 h2
    simp only [Array.getElem_ofFn, Array.getD, h2, dif_pos]
    try rfl

def boolCell (b : Bool) : F P := if b then 1 else 0

theorem boolCell_decide (b : Bool) : decide (boolCell b = 1) = b := by
  cases b
  · simp only [boolCell, Bool.false_eq_true, if_false, zero_ne_one_F, decide_false]
  · simp only [boolCell, if_true, decide_true]

/-! ### Capacities and data predicates -/

structure FrontSmall (w : FrontSize) : Prop where
  oracles : w.oracles < P
  groups : w.groups < P
  members : w.members < P
  memberships : w.memberships < P
  pads : w.pads < P
  rows : w.rows < P
  places : w.places < P
  trees : w.trees < P
  row : RowSmall w.row

structure OracleFits (w : FrontSize) (o : Oracle) : Prop where
  code : o.shape.code < P
  mainRows : o.shape.mainRows < P
  mainDeg : o.shape.mainDeg < P
  maskRows : o.shape.maskRows < P
  maskCode : o.shape.maskCode < P
  answers : o.shape.answers < P
  samples : o.sampleRows.size < P
  groupCount : o.groups.length ≤ w.memberships
  group : ∀ g ∈ o.groups, g < P
  padCount : o.pad.length ≤ w.pads
  pad : ∀ q ∈ o.pad, q.2 < P

structure GroupFits (w : FrontSize) (G : Group) : Prop where
  memberCount : G.members.size ≤ w.members
  member : ∀ m ∈ G.members.toList, m < P
  kept : G.kept.size < P
  rowCount : G.rows.size ≤ w.rows
  row : ∀ r ∈ G.rows.toList, RowStorage w.row r ∧ RowCanon r

/-- Everything the front carrier must hold. The open-row part is the stored
storage invariant; the rest are counts and canonical numbers. -/
structure FrontFits (w : FrontSize) (codes : OnBytes.Codes) (t : T12) : Prop where
  codes : t.st.codes = codes
  oracleCount : t.st.oracles.size ≤ w.oracles
  oracle : ∀ o ∈ t.st.oracles.toList, OracleFits w o
  groupCount : t.st.groups.size ≤ w.groups
  group : ∀ G ∈ t.st.groups.toList, GroupFits w G
  placeCount : t.book.place.size ≤ w.places
  place : ∀ q ∈ t.book.place.toList, q.1 < P ∧ q.2 < P
  treeCount : t.book.trees.size ≤ w.trees
  tree : ∀ T ∈ t.book.trees.toList, T.lists < P
  roots : t.roots < P
  tested : t.g < P
  mask : ∀ m, t.mask = some m → m < P
  small : FrontSmall w

/-! ### Components -/

theorem frontOracle_cover {w : FrontSize} {o : Oracle} (h : OracleFits w o)
    (hw : FrontSmall w) : ∃ x : FrontOracleCells w (F P), frontOracleAbs o x = o := by
  obtain ⟨gs, hgs⟩ := vec_cover (0 : F P) ZMod.val w.memberships o.groups h.groupCount
    (fun g hg => ⟨(g : F P), val_cast (h.group g hg)⟩)
  obtain ⟨ps, hps⟩ := vec_cover (default : PadCells (F P))
    (fun q : PadCells (F P) => (part q.part, q.index.val)) w.pads o.pad h.padCount (by
      intro q hq
      obtain ⟨c, hc⟩ := part_cover q.1
      exact ⟨⟨c, (q.2 : F P)⟩, Prod.ext hc (val_cast (h.pad q hq))⟩)
  refine ⟨⟨⟨(o.shape.code : F P), (o.shape.mainRows : F P), (o.shape.mainDeg : F P),
      (o.shape.maskRows : F P), (o.shape.maskCode : F P), (o.shape.answers : F P)⟩,
    boolCell o.sampled, (o.sampleRows.size : F P), boolCell o.spentAsMask,
    (o.groups.length : F P), gs, (o.pad.length : F P), ps⟩, ?_⟩
  have h1 := val_cast (show o.groups.length < P by
    have := h.groupCount; have := hw.memberships; omega)
  have h2 := val_cast (show o.pad.length < P by have := h.padCount; have := hw.pads; omega)
  have hs := ofFn_getD o.sampleRows default _ (val_cast h.samples)
  simp only [frontOracleAbs, shapeAbs, val_cast h.code, val_cast h.mainRows,
    val_cast h.mainDeg, val_cast h.maskRows, val_cast h.maskCode, val_cast h.answers,
    boolCell_decide, h1, h2, hgs, hps, hs]

theorem frontGroup_cover {w : FrontSize} {G : Group} (h : GroupFits w G)
    (hw : FrontSmall w) : ∃ x : FrontGroupCells w (F P), frontGroupAbs G x = G := by
  obtain ⟨ms, hms⟩ := array_cover (0 : F P) ZMod.val w.members G.members h.memberCount
    (fun m hm => ⟨(m : F P), val_cast (h.member m hm)⟩)
  obtain ⟨rs, hrs⟩ := zip_cover (default : RowCells w.row (F P))
    (fun i c => { rowAbs c with target := (G.rows.getD i default).target }) w.rows G.rows.toList
    (by simpa only [Array.length_toList] using h.rowCount) (by
      intro i hi
      have hi' : i < G.rows.size := by simpa only [Array.length_toList] using hi
      have hg : G.rows.getD i default = G.rows.toList[i] := by
        simp only [Array.getD, hi', dif_pos, Array.getElem_toList]
        try rfl
      obtain ⟨c, hc⟩ := rowCells_cover (h.row _ (List.getElem_mem hi)).1
        (h.row _ (List.getElem_mem hi)).2 hw.row
      exact ⟨c, by simp only [hg, ← hc]⟩)
  refine ⟨(⟨boolCell G.inRun, (G.members.size : F P), ms, (G.kept.size : F P),
    (G.rows.size : F P)⟩, rs), ?_⟩
  have h1 := val_cast (show G.members.size < P by
    have := h.memberCount; have := hw.members; omega)
  have h2 := val_cast (show G.rows.size < P by have := h.rowCount; have := hw.rows; omega)
  have hk := ofFn_getD G.kept false _ (val_cast h.kept)
  have hr : ((rs.toList.take G.rows.size).zipIdx.map fun z =>
      { rowAbs z.1 with target := (G.rows.getD z.2 default).target }).toArray = G.rows := by
    rw [← Array.length_toList, hrs, Array.toArray_toList]
  simp only [frontGroupAbs, FrontGroupCells.inRun, FrontGroupCells.memberCount,
    FrontGroupCells.members, FrontGroupCells.keptCount, FrontGroupCells.rowCount,
    FrontGroupCells.rows, h1, h2, hms, hk, hr]
  cases G with
  | mk code maskCode members kept rows inRun =>
    show OnBytes.Group.mk code maskCode members kept rows (decide (boolCell inRun = 1)) =
      OnBytes.Group.mk code maskCode members kept rows inRun
    cases inRun <;> simp [boolCell]

def passCell : Passing → F P
  | .nothing => 0
  | .claim _ _ => 1
  | .single _ _ => 2
  | .switched _ _ _ => 3

theorem passingAbs_passCell (p : Passing) : passingAbs p (passCell p) = p := by
  have h10 : (1 : F P) ≠ 0 := by decide
  have h20 : (2 : F P) ≠ 0 := by decide
  have h30 : (3 : F P) ≠ 0 := by decide
  have h31 : (3 : F P) ≠ 1 := by decide
  have h32 : (3 : F P) ≠ 2 := by decide
  cases p
  · simp only [passingAbs, passCell, ↓reduceIte]
  · simp only [passingAbs, passCell, if_neg h10, ↓reduceIte]
  · simp only [passingAbs, passCell, if_neg h20, if_neg two_ne_one_F, ↓reduceIte]
  · simp only [passingAbs, passCell, if_neg h30, if_neg h31, if_neg h32]

/-- **Front encoding coverage.** Every record meeting `FrontFits` is the exact
abstraction of some front cells, with the record itself as frame. -/
theorem frontCells_cover {w : FrontSize} {codes : OnBytes.Codes} {t : T12}
    (h : FrontFits w codes t) : ∃ x : FrontCells w (F P), t = frontAbs codes t x := by
  obtain ⟨os, hos⟩ := array_zip_cover (default : FrontOracleCells w (F P)) frontOracleAbs
    w.oracles t.st.oracles h.oracleCount (fun o ho => frontOracle_cover (h.oracle o ho) h.small)
  obtain ⟨gs, hgs⟩ := array_zip_cover (default : FrontGroupCells w (F P)) frontGroupAbs
    w.groups t.st.groups h.groupCount (fun G hG => frontGroup_cover (h.group G hG) h.small)
  obtain ⟨ps, hps⟩ := array_cover (default : FrontPlaceCells (F P))
    (fun q : FrontPlaceCells (F P) => (q.tree.val, q.part.val)) w.places t.book.place
    h.placeCount (fun q hq => ⟨⟨(q.1 : F P), (q.2 : F P)⟩,
      Prod.ext (val_cast (h.place q hq).1) (val_cast (h.place q hq).2)⟩)
  obtain ⟨ts, hts⟩ := array_zip_cover (default : FrontTreeCells (F P)) frontTreeAbs
    w.trees t.book.trees h.treeCount (fun T hT => ⟨⟨boolCell T.oneList, (T.lists : F P)⟩, by
      simp only [frontTreeAbs, boolCell_decide, val_cast (h.tree T hT)]⟩)
  refine ⟨(⟨(t.roots : F P), (t.g : F P), boolCell t.mask.isSome, ((t.mask.getD 0 : Nat) : F P),
    passCell t.pass, (t.st.oracles.size : F P), (t.st.groups.size : F P),
    (t.book.place.size : F P), (t.book.trees.size : F P)⟩, (os, (gs, (ps, ts)))), ?_⟩
  have h1 := val_cast (show t.st.oracles.size < P by
    have := h.oracleCount; have := h.small.oracles; omega)
  have h2 := val_cast (show t.st.groups.size < P by
    have := h.groupCount; have := h.small.groups; omega)
  have h3 := val_cast (show t.book.place.size < P by
    have := h.placeCount; have := h.small.places; omega)
  have h4 := val_cast (show t.book.trees.size < P by
    have := h.treeCount; have := h.small.trees; omega)
  have hm : (if boolCell t.mask.isSome = 1 then some ((t.mask.getD 0 : Nat) : F P).val
      else none) = t.mask := by
    cases hmask : t.mask with
    | none => simp only [Option.isSome_none, boolCell, Bool.false_eq_true, if_false,
        if_neg zero_ne_one_F]
    | some m =>
      simp only [Option.isSome_some, boolCell, if_true, Option.getD_some,
        val_cast (h.mask m hmask)]
  obtain ⟨⟨codes', oracles, groups⟩, ⟨trees, place⟩, roots, g, pass, mask⟩ := t
  have hc : codes' = codes := h.codes
  subst hc
  simp only [frontAbs, FrontCells.oracles, FrontCells.groups, FrontCells.places,
    FrontCells.trees, FrontCells.roots, FrontCells.group, FrontCells.maskPresent,
    FrontCells.mask, FrontCells.passing, FrontCells.oracleCount, FrontCells.groupCount,
    FrontCells.placeCount, FrontCells.treeCount, FrontCells.counts,
    h1, h2, h3, h4, hos, hgs, hps, hts, hm, passingAbs_passCell,
    val_cast h.roots, val_cast h.tested]

end FlashVerify.Lane.Prox.PartState
