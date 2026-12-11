import FlashVerify.Lane.Batch.K13ValueCore
import FlashVerify.Lane.Batch.K13RowClauses
import OnBytes.Slice.BlkLinRead

/-!
# Plan-shaped decoder for K13's addLaid evaluation row

Only the point, mask coefficients and target are values. Mask slot ids, W's
id, vector layout, group and pad places are plan data. The decoder creates
the equality tensor and units; no Tensor or Row serialization is opened.

`seven_bind` removes the free TestsRep premise for this decoder: every
shape clause is a function of the plan and the decoded statement alone.
`pad_bind` removes the free PadRep premise for its coefficient view. This
view is a mathematical definition, NOT yet a coefficient-computation
circuit. Its cells must be produced by arithmetic on `Input` when wiring
the row. No carried-pad route is used here.
-/

set_option autoImplicit false
set_option Elab.async false

namespace FlashVerify.Lane.Batch.K13EvalShape

open FlashVerify.E3
open VerifiableInference.Desc
open OnBytes (Statement Group Row Slot E Tensor VectorLay LinClaim)
open OnBytes.Slice (readE ofE)
open K13Effects (Tests TestsSpec TestsRep)

structure Input (n m : Nat) (F : Type) where
  point : Vector (Ext F) n
  masks : Vector (Ext F) m
  target : Ext F
deriving ProvableStruct

def word (x : Ext (F P)) : E := E.ofTriple (ofE (toE x))

theorem word_read (x : Ext (F P)) : readE (word x) = toE x := by
  rw [word, OnBytes.Slice.readE_ofTriple, OnBytes.Slice.toE_ofE]

def maskForm {n m : Nat} (slots : Vector Slot m) (x : Input n m (F P)) : OnBytes.MaskForm :=
  (slots.zip x.masks).toList.map fun q => (q.1, word q.2)

def row {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m)
    (x : Input n m (F P)) : Row :=
  OnBytes.addLaid (({ target := word x.target } : Row).addMasks (maskForm slots x))
    w lay [Tensor.eq (x.point.toList.map word)]

def claim {n m : Nat} (slots : Vector Slot m) (x : Input n m (F P)) : LinClaim :=
  { psi := x.point.toList.map word,
    masks := ((maskForm slots x).map OnBytes.Slice.singleOf).toArray, target := word x.target }

theorem row_is_eval {n m : Nat} (S : OnBytes.Params.LinShape) (lay : VectorLay)
    (w : Nat) (slots : Vector Slot m) (x : Input n m (F P)) (hn : n = S.kCol) :
    K13.Own.evalRow S (claim slots x) w lay = .ok (row lay w slots x) := by
  simp only [K13.Own.evalRow, claim, List.length_map, Vector.length_toList, hn,
    beq_self_eq_true, K13.Own.need, ite_true]
  rw [row, OnBytes.Slice.addMasks_eq]
  simp

/-- The seven flags contain no point, target or mask coefficient. -/
def seven (S : Statement) (g w : Nat) (lay : VectorLay) {m : Nat} (slots : Vector Slot m) :
    Ground.Clauses :=
  let G := S.groups[g]?
  [("addRow: the group is there", G.isSome),
   ("addRow: no test has begun", Ground.has G (!·.inRun)),
   ("addRow: no sample row", true),
   ("addRow: the terms fit their places", Ground.has G fun G =>
     decide (lay.bits ≤ 63) && Own.placeFits S G w .main lay.bits 0),
   ("addRow: the single entries fit their places", Ground.has G fun G =>
     slots.toList.all fun s => Own.placeFits S G s.oracle .mask (S.tableBits s.oracle .mask) s.index),
   ("addRow: the runs fit their places", Ground.has G fun _ => true),
   ("addRow: the forms fit their places", Ground.has G fun _ => true)]

theorem seven_length (S : Statement) (g w : Nat) (lay : VectorLay) {m : Nat}
    (slots : Vector Slot m) : (seven S g w lay slots).length = 7 := rfl

theorem row_seven {n m : Nat} (S : Statement) (g w : Nat) (lay : VectorLay)
    (slots : Vector Slot m) (x : Input n m (F P)) (hn : n ≤ lay.bits) :
    (Ground.rowL S g (row lay w slots x)).take 7 = seven S g w lay slots := by
  have ht := OnBytes.Slice.onTable_vars lay (Tensor.eq (x.point.toList.map word)) rfl
    (by simpa [Tensor.vars, Tensor.eq] using hn)
  have ho : Own.tensorInOrder (lay.onTable (Tensor.eq (x.point.toList.map word))) =
      decide (lay.bits ≤ 63) := by
    unfold Own.tensorInOrder
    rw [show (lay.onTable (Tensor.eq (x.point.toList.map word))).pairs.length = lay.bits from ht.1,
      ht.2]
    simp
  simp only [row, OnBytes.Slice.addMasks_eq, OnBytes.addLaid, List.foldl_cons, List.foldl_nil,
    OnBytes.Row.add, Array.empty_append]
  have hu (G : Group) : ((maskForm slots x).map OnBytes.Slice.singleOf).all
      (fun a => Own.placeFits S G a.oracle a.part (S.tableBits a.oracle a.part) a.index) =
      slots.toList.all (fun s =>
        Own.placeFits S G s.oracle .mask (S.tableBits s.oracle .mask) s.index) := by
    simp only [List.all_map, maskForm, OnBytes.Slice.singleOf, Function.comp_def]
    rw [show (fun q : Slot × Ext (F P) => Own.placeFits S G q.1.oracle .mask
      (S.tableBits q.1.oracle .mask) q.1.index) =
      (fun s : Slot => Own.placeFits S G s.oracle .mask
        (S.tableBits s.oracle .mask) s.index) ∘ Prod.fst from rfl, ← List.all_map]
    congr 1
    simpa only [Vector.toList_zip] using
      List.map_fst_zip (l₁ := slots.toList) (l₂ := x.masks.toList) (by simp)
  simp [Ground.rowL, seven, Ground.has, ho, ht.1, hu]

def sevenCells (S : Statement) (g w : Nat) (lay : VectorLay) {m : Nat}
    (slots : Vector Slot m) : Tests 7 (F P) :=
  (K13Effects.testsCells (seven S g w lay slots)).cast (seven_length S g w lay slots)

theorem seven_bind {n m : Nat} (S : Statement) (g w : Nat) (lay : VectorLay)
    (slots : Vector Slot m) (x : Input n m (F P)) (hn : n ≤ lay.bits) :
    TestsRep (sevenCells S g w lay slots) ((Ground.rowL S g (row lay w slots x)).take 7) := by
  rw [row_seven S g w lay slots x hn]
  exact K13Effects.testsCells_rep _

def pads (S : Statement) (G : Group) : List (Nat × OnBytes.Part × Nat) :=
  G.members.toList.flatMap fun o =>
    (((S.oracles[o]?).map (·.pad)).getD []).map fun q => (o, q.1, q.2)

def fieldExt (x : Cb.Gl.E) : Ext (F P) := ⟨x.c0, x.c1, x.c2⟩

theorem fieldExt_read (x : Cb.Gl.E) : toE (fieldExt x) = x := rfl

/-- Exact coefficient view, to be computed in circuit from the same Input. -/
def padValues {n m : Nat} (S : Statement) (G : Group) (lay : VectorLay) (w : Nat)
    (slots : Vector Slot m) (x : Input n m (F P)) : K13RowClauses.Pads (pads S G).length (F P) :=
  Vector.ofFn fun j => fieldExt (OnBytes.Slice.coefAt (row lay w slots x)
    (pads S G)[j].1 (pads S G)[j].2.1 (pads S G)[j].2.2)

theorem pad_bind {n m : Nat} (S : Statement) (G : Group) (lay : VectorLay) (w : Nat)
    (slots : Vector Slot m) (x : Input n m (F P)) :
    K13RowClauses.PadRep (padValues S G lay w slots x) (pads S G).toArray.toVector
      S G (row lay w slots x) := by
  refine ⟨by simp [pads], fun j => ?_⟩
  simp [padValues, fieldExt_read]

/-- No free TestsRep or PadRep hypotheses remain for the decoded row.
The two specs still need circuit checks, especially arithmetic producing padValues. -/
theorem checked {n m : Nat} (S : Statement) (g w : Nat) (G : Group) (lay : VectorLay)
    (slots : Vector Slot m) (x : Input n m (F P)) (hg : S.groups[g]? = some G)
    (hn : n ≤ lay.bits) (h7 : TestsSpec (sevenCells S g w lay slots))
    (h8 : K13RowClauses.PadsSpec (padValues S G lay w slots x)) :
    Ground.ok (Ground.rowL S g (row lay w slots x)) = true :=
  K13RowClauses.rowL_checked hg h7 (seven_bind S g w lay slots x hn)
    (pad_bind S G lay w slots x) h8

theorem input_size (n m : Nat) : ProvableType.size (Input n m) = 3 * (n + m + 1) := by
  change n * 3 + (m * 3 + 3) = _
  omega

/-- The plan fixes the layout, so parsing is a wire reinterpretation;
there are no prover-supplied lengths, shape flags or coefficients. -/
theorem parse_serialize {n m : Nat} (x : Input n m (F P)) :
    (ProvableType.fromElements (ProvableType.toElements x) : Input n m (F P)) = x :=
  ProvableType.fromElements_toElements x

end FlashVerify.Lane.Batch.K13EvalShape
