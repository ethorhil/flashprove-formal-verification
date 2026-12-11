import FlashVerify.Lane.Prox.RecordFrontCircuit

/-! The row checker's context is a projection of the front's carried cells.
Only fixed public code words need representability bounds; no runtime shape
or row predicate is assumed. -/
namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def rowOracleView (x : OnBytes.Oracle) : OnBytes.Oracle :=
  { shape := { code := x.shape.code, maskCode := x.shape.maskCode, mainRows := x.shape.mainRows, maskRows := x.shape.maskRows }, pad := x.pad }

def rowGroupView (x : OnBytes.Group) : OnBytes.Group :=
  { code := 0, inRun := x.inRun, members := x.members }

def rowStatementView (s : OnBytes.Statement) : OnBytes.Statement :=
  { codes := s.codes, oracles := s.oracles.map rowOracleView, groups := s.groups.map rowGroupView }

theorem rowView_rows (o : OnBytes.Oracle) (p : OnBytes.Part) :
    (rowOracleView o).shape.rows p = o.shape.rows p := by
  cases p <;> rfl

theorem rowView_tableBits (s : OnBytes.Statement) (o : Nat) (p : OnBytes.Part) :
    (rowStatementView s).tableBits o p = s.tableBits o p := by
  simp only [OnBytes.Statement.tableBits, OnBytes.Statement.rowBits,
    OnBytes.Statement.placeBits, rowStatementView, Array.getElem?_map]
  cases h : s.oracles[o]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, rowView_rows]
    cases p <;> rfl

theorem rowView_tableThere (s : OnBytes.Statement) (o : Nat) (p : OnBytes.Part) :
    Own.tableThere (rowStatementView s) o p = Own.tableThere s o p := by
  simp only [Own.tableThere, rowStatementView, Array.getElem?_map, Option.any_map,
    Function.comp_def, rowView_rows]

theorem rowView_placeFits (s : OnBytes.Statement) (g : OnBytes.Group)
    (o : Nat) (p : OnBytes.Part) (vars index : Nat) :
    Own.placeFits (rowStatementView s) (rowGroupView g) o p vars index =
      Own.placeFits s g o p vars index := by
  simp only [Own.placeFits, rowGroupView, rowView_tableThere, rowView_tableBits]

theorem rowView_rowL (s : OnBytes.Statement) (g : Nat) (r : OnBytes.Row) :
    Ground.rowL (rowStatementView s) g r = Ground.rowL s g r := by
  have hs : (rowStatementView s).groups[g]? = (s.groups[g]?).map rowGroupView := by
    simp only [rowStatementView, Array.getElem?_map]
  have hp (o : Nat) : ((rowStatementView s).oracles[o]?).map (·.pad) =
      (s.oracles[o]?).map (·.pad) := by
    simp only [rowStatementView, Array.getElem?_map, Option.map_map, Function.comp_def,
      rowOracleView]
  simp only [Ground.rowL, hs]
  cases h : s.groups[g]? with
  | none => rfl
  | some G =>
    simp only [Option.map_some, Ground.has, Option.getD_some, Option.isSome_some]
    simp only [rowView_tableBits, rowView_placeFits, hp]
    rfl

def rowContextSize (w : FrontSize) (codes : OnBytes.Codes) : RowContextSize :=
  ⟨codes.base.size, codes.mask.size, w.oracles, w.groups, w.members, w.pads⟩

def publicCodeCells {K : Type} (lift : F P → K) (c : OnBytes.Code) : CodeCells K :=
  ⟨lift c.logN, lift c.ell, lift c.r⟩

def rowOracleOf {w : FrontSize} {F : Type} (x : FrontOracleCells w F) : RowOracleCells w.pads F :=
  ⟨x.shape.code, x.shape.maskCode, x.shape.mainRows, x.shape.maskRows, x.padCount, x.pads⟩

def rowGroupOf {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : RowGroupCells w.members F :=
  ⟨x.inRun, x.memberCount, x.members⟩

def rowContextOf {w : FrontSize} {K : Type} (codes : OnBytes.Codes) (lift : F P → K)
    (x : FrontCells w K) : RowContextCells (rowContextSize w codes) K where
  baseCodeCount := lift codes.base.size
  maskCodeCount := lift codes.mask.size
  oracleCount := x.oracleCount
  groupCount := x.groupCount
  baseCodes := ⟨codes.base.map (publicCodeCells lift), by simp [rowContextSize]⟩
  maskCodes := ⟨codes.mask.map (publicCodeCells lift), by simp [rowContextSize]⟩
  oracles := x.oracles.map rowOracleOf
  groups := x.groups.map rowGroupOf
  group := x.group

/-- PX-R boundary: representation bounds on fixed public code words. Runtime
metadata equality and validity are checked by rowLCircuit, never assumed. -/
structure RowCodeBounds (codes : OnBytes.Codes) : Prop where
  base : ∀ c ∈ codes.base, c.logN < P ∧ c.ell < P ∧ c.r < P
  mask : ∀ c ∈ codes.mask, c.logN < P ∧ c.ell < P ∧ c.r < P

theorem publicCodeCells_abs (c : OnBytes.Code)
    (h : c.logN < P ∧ c.ell < P ∧ c.r < P) :
    codeAbs (publicCodeCells id c) = c := by
  cases c
  simp_all [codeAbs, publicCodeCells, ZMod.val_natCast, Nat.mod_eq_of_lt]

theorem rowContextOf_abs {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (codeBounds : RowCodeBounds codes)
    (frame : T12) (x : FrontCells w (F P)) :
    rowStatementAbs (rowContextOf codes id x) = rowStatementView (frontAbs codes frame x).st := by
  have hb : codes.base.toList.map (fun c => codeAbs (publicCodeCells id c)) = codes.base.toList := by
    calc
      _ = codes.base.toList.map id := by
        apply List.map_congr_left
        intro c hc
        exact publicCodeCells_abs c (codeBounds.base c (by simpa using hc))
      _ = _ := List.map_id _
  have hm : codes.mask.toList.map (fun c => codeAbs (publicCodeCells id c)) = codes.mask.toList := by
    calc
      _ = codes.mask.toList.map id := by
        apply List.map_congr_left
        intro c hc
        exact publicCodeCells_abs c (codeBounds.mask c (by simpa using hc))
      _ = _ := List.map_id _
  have ho (f : OnBytes.Oracle) (v : FrontOracleCells w (F P)) :
      rowOracleView (frontOracleAbs f v) = rowOracleAbs (rowOracleOf v) := rfl
  have hg (f : OnBytes.Group) (v : FrontGroupCells w (F P)) :
      rowGroupView (frontGroupAbs f v) = rowGroupAbs (rowGroupOf v) := rfl
  have tb : codes.base.toList.take codes.base.size = codes.base.toList :=
    List.take_of_length_le (by simp)
  have tm : codes.mask.toList.take codes.mask.size = codes.mask.toList :=
    List.take_of_length_le (by simp)
  unfold rowStatementAbs rowStatementView
  congr 1
  · change OnBytes.Codes.mk _ _ = OnBytes.Codes.mk _ _
    congr 1 <;>
      apply Array.toList_inj.mp <;>
      simp [rowStatementAbs, rowContextOf, rowStatementView, frontAbs,
        ZMod.val_natCast, Nat.mod_eq_of_lt bounds.base, Nat.mod_eq_of_lt bounds.mask,
        Vector.toList, ← List.map_take, List.map_map, Function.comp_def, tb, tm, hb, hm]
  · simp only [rowStatementAbs, rowContextOf, rowStatementView, frontAbs,
      List.map_toArray, List.map_map, Function.comp_def, ho,
      Vector.toList_map, ← List.map_take]
    congr 1
    simpa only [List.map_map, Function.comp_def] using
      (congrArg (List.map (fun v => rowOracleAbs (rowOracleOf v)))
        (List.zipIdx_map_fst 0 (x.oracles.toList.take x.oracleCount.val))).symm
  · simp only [rowStatementAbs, rowContextOf, rowStatementView, frontAbs,
      List.map_toArray, List.map_map, Function.comp_def, hg,
      Vector.toList_map, ← List.map_take]
    congr 1
    simpa only [List.map_map, Function.comp_def] using
      (congrArg (List.map (fun v => rowGroupAbs (rowGroupOf v)))
        (List.zipIdx_map_fst 0 (x.groups.toList.take x.groupCount.val))).symm

end FlashVerify.Lane.Prox.RecordFront
