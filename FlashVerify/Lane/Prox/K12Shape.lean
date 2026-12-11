import Johnson.Desc.First.Shape.SwitchRowsMk
import Johnson.Desc.First.Shape.Ones

/-!
K12-6S: coefficient-free shapes and the exact boundary of shape-only checks.

The upstream shape retains tensor order, pair counts, dense-variable indices, slice sizes and
offsets, and ordered entry indices (including duplicates). Pair *values* are deliberately absent.
Consequently the unrestricted `formFits = formFitsS ∘ shape` is false: `onesF` is also read.
The valid identity below requires an order invariant; it is not an axiom or a circuit witness.

`ClosingPlan` is a coefficient-free batch-input skeleton. Its attachment to the stored public
first-chain/K12 plan is a separate obligation, not hidden by defining the plan from live forms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape

open OnBytes VerifiableInference.Desc
namespace Sh
export VerifiableInference.Desc.First.Shape
  (FormSh TensorSh formSh formFitsS foldRowFitsS onesF formFits_split onesF_of_order
   OrderG groupMk foldRowFits_split onesG_of_order formSh_scale formSh_plus formSh_fixLow
   formSh_insertChoice formIntoS mainMk formInto_mk batchS rowMk batch_mk switchLiftS
   switchLift_mk swCarriedS singleSh swCarried_mk swFormOnS swFormOn_mk gensS gens_mk
   formMadeS formMade_mk batch_order RowMk GroupMk)
end Sh
open OnBytes.Slice.ProxRun (OrderForm OrderRow)

abbrev FormShape := Sh.FormSh
abbrev TensorShape := Sh.TensorSh
abbrev shape : Form → FormShape := Sh.formSh
abbrev formFitsS := Sh.formFitsS
abbrev foldRowFitsS := Sh.foldRowFitsS

/-- The exact check for arbitrary forms: the omitted comparison is displayed. -/
theorem formFits_split (f : Form) (v : Nat) :
    Own.formFits f v = (formFitsS (shape f) v && Sh.onesF f) :=
  Sh.formFits_split f v

/-- On maker-produced forms an order proof removes the comparison without any cells. -/
theorem formFits_eq {f : Form} (hf : OrderForm f) (v : Nat) :
    Own.formFits f v = formFitsS (shape f) v := by
  rw [formFits_split, Sh.onesF_of_order hf, Bool.and_true]

theorem foldRowFits_eq {S : Statement} {F : FoldShape} {row : GroupRow}
    (hr : Sh.OrderG row) :
    Own.foldRowFits S F row =
      foldRowFitsS (S.codes.base.getD F.code default).ell
        (S.codes.mask.getD F.maskCode default).ell (fun o => S.tableBits o .main)
        F (Sh.groupMk row) := by
  rw [Sh.foldRowFits_split, Sh.onesG_of_order hr, Bool.and_true]

/-- The order invariant itself survives a fold, without using the fold's acceptance check. -/
theorem order_fixLow {f : Form} (hf : OrderForm f) (g : List E) (times : E) :
    OrderForm (f.fixLow g times) := by
  rw [Form.fixLow_eq_plain]
  intro t ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
  exact (Tensor.fixLow_shape _ g ((hf v hv).scale times)).2

theorem shape_scale (f : Form) (x : E) : shape (f.scale x) = shape f :=
  Sh.formSh_scale f x

theorem shape_plus (f g : Form) : shape (f.plus g) = (shape f).plus (shape g) :=
  Sh.formSh_plus f g

theorem shape_fixLow (f : Form) (g : List E) (times : E) :
    shape (f.fixLow g times) = (shape f).fixLow g.length :=
  Sh.formSh_fixLow f g times

theorem shape_insertChoice (f : Form) (pos count value : Nat) :
    shape (f.insertChoice pos count value) = (shape f).insertChoice pos count value :=
  Sh.formSh_insertChoice f pos count value

theorem shape_formInto (S : Statement) (L : GroupLayout) (x : E)
    (acc : GroupRow) (f : MainForm) :
    (Own.formInto S L x acc f).map Sh.groupMk =
      Sh.formIntoS S.rowBits L (Sh.groupMk acc) (Sh.mainMk f) :=
  Sh.formInto_mk S L x acc f

theorem shape_batch (S : Statement) (g : Nat) (input : RunInput) (chi : E) :
    (Own.batch S g input chi).map Sh.groupMk =
      Sh.batchS S.rowBits g input.layout (input.rows.toList.map Sh.rowMk) :=
  Sh.batch_mk S g input chi

theorem shape_switchLift (c : Form) (vars : Nat) (cut : RowCut) (trb tb : Nat) :
    shape (switchLift c vars cut trb tb) = Sh.switchLiftS (shape c) vars cut trb tb :=
  Sh.switchLift_mk c vars cut trb tb

theorem shape_swCarried (W : SwitchFrame) (old : SingleRows) :
    (Own.swCarried W old).map Sh.rowMk = Sh.swCarriedS W (Sh.singleSh old) :=
  Sh.swCarried_mk W old

theorem shape_swFormOn (o : Nat) (row : Row) :
    (Own.swFormOn o row).map shape = Sh.swFormOnS o (Sh.rowMk row) :=
  Sh.swFormOn_mk o row

/-- The generator's position and the symbols do not enter its row shapes. -/
theorem shape_generators (W : SwitchFrame) (old : SingleRows) (x : Nat)
    (symbols : Nat → E) :
    (switchGenerators W old x symbols).map Sh.rowMk = Sh.gensS W old.masks :=
  Sh.gens_mk W old x symbols

theorem shape_send (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (i : Nat) :
    (Own.formMade codes s o seed i).map Sh.rowMk = Sh.formMadeS codes s o seed.z.length :=
  Sh.formMade_mk codes s o seed i

theorem shape_send_form (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (i : Nat) :
    (Send.form codes s o seed i).map Sh.rowMk = Sh.formMadeS codes s o seed.z.length :=
  shape_send codes s o seed i

/-- Replacing every coefficient and chi preserves the entire batched-row shape. -/
theorem batch_shape_independent {S T : Statement} {g : Nat} {a b : RunInput}
    (hbits : S.rowBits = T.rowBits) (hlayout : a.layout = b.layout)
    (hrows : a.rows.toList.map Sh.rowMk = b.rows.toList.map Sh.rowMk)
    {x y : E} {r s : GroupRow}
    (ha : Own.batch S g a x = some r) (hb : Own.batch T g b y = some s) :
    Sh.groupMk r = Sh.groupMk s := by
  have h1 := shape_batch S g a x
  have h2 := shape_batch T g b y
  rw [ha, Option.map_some, hbits, hlayout, hrows] at h1
  rw [hb, Option.map_some] at h2
  exact Option.some.inj (h1.trans h2.symm)

theorem closing_shape_independent {S T : Statement} {g : Nat} {a b : RunInput}
    (hbits : S.rowBits = T.rowBits) (hlayout : a.layout = b.layout)
    (hrows : a.rows.toList.map Sh.rowMk = b.rows.toList.map Sh.rowMk)
    {x y : E} {r s : GroupRow}
    (ha : Own.batch S g a x = some r) (hb : Own.batch T g b y = some s)
    (gamma delta : List E) (hlen : gamma.length = delta.length) (eps eta : E) :
    shape (r.c.fixLow gamma eps) = shape (s.c.fixLow delta eta) := by
  have hc : shape r.c = shape s.c :=
    congrArg First.Shape.GroupMk.c (batch_shape_independent hbits hlayout hrows ha hb)
  rw [shape_fixLow, shape_fixLow, hc, hlen]

/-- Challenge coordinates disappear; their length remains. -/
theorem shape_fold (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat)
    (eps : E) (gamma : List E) (claim : E) :
    shape (foldOutput S F row fresh eps gamma claim).c = (shape row.c).fixLow gamma.length :=
  shape_fixLow row.c gamma eps

/-- Shape and order of the BASE form, including its extra low-coordinate fix. -/
theorem base_formFits_eq {c : Form} (hc : OrderForm c) (v : Nat) :
    Own.formFits (c.fixLow [zeroE]) v = formFitsS ((shape c).fixLow 1) v := by
  rw [formFits_eq (order_fixLow hc [zeroE] oneE), shape_fixLow]
  rfl

theorem batch_foldRowFits_eq {S : Statement} {g : Nat} {input : RunInput} {chi : E}
    {row : GroupRow} (hrows : ∀ r ∈ input.rows.toList, OrderRow r)
    (hb : Own.batch S g input chi = some row) (F : FoldShape) :
    Own.foldRowFits S F row =
      foldRowFitsS (S.codes.base.getD F.code default).ell
        (S.codes.mask.getD F.maskCode default).ell (fun o => S.tableBits o .main)
        F (Sh.groupMk row) :=
  foldRowFits_eq (Sh.batch_order hrows hb)

theorem closing_order {S : Statement} {g : Nat} {input : RunInput} {chi : E}
    {row : GroupRow} (hrows : ∀ r ∈ input.rows.toList, OrderRow r)
    (hb : Own.batch S g input chi = some row) (gamma : List E) (eps : E) :
    OrderForm (row.c.fixLow gamma eps) :=
  order_fixLow (Sh.batch_order hrows hb).1 gamma eps

/-! Structural induction for the form-valued makers. The syntax holds numbers and code
parameters; realizations hold field values. Scaling adds no shape instruction. -/

inductive FormPlan where
  | empty
  | eq (vars : Nat)
  | generator (code : Code)
  | plus (left right : FormPlan)
  | fixLow (source : FormPlan) (count : Nat)
  | lift (source : FormPlan) (vars : Nat) (cut : RowCut) (rowBits tableBits : Nat)

def FormPlan.shape : FormPlan → FormShape
  | .empty => ⟨[], []⟩
  | .eq n => ⟨[⟨n, [], 0, 0⟩], []⟩
  | .generator c => First.Shape.onMessageS c
  | .plus a b => a.shape.plus b.shape
  | .fixLow a n => a.shape.fixLow n
  | .lift a n cut rb tb => Sh.switchLiftS a.shape n cut rb tb

/-- Evidence from actual upstream maker calls, not from equality of their output shapes. -/
inductive Made : FormPlan → Form → Prop where
  | empty : Made .empty {}
  | eq (z : List E) (s : E) : Made (.eq z.length) (Form.ofTensor (Tensor.eq z s))
  | generator (c : Code) (x : Nat) : Made (.generator c)
      (Form.ofTensor (Tensor.product ((generatorAt c x).f.take c.logEll)
        (ofF (generatorAt c x).messageScale)))
  | plus {a b : FormPlan} {f g : Form} : Made a f → Made b g → Made (.plus a b) (f.plus g)
  | scale {a : FormPlan} {f : Form} : Made a f → (x : E) → Made a (f.scale x)
  | fixLow {a : FormPlan} {f : Form} : Made a f → (g : List E) → (x : E) →
      Made (.fixLow a g.length) (f.fixLow g x)
  | lift {a : FormPlan} {f : Form} : Made a f → (vars : Nat) → (cut : RowCut) →
      (rb tb : Nat) → Made (.lift a vars cut rb tb) (switchLift f vars cut rb tb)

theorem made_shape {p : FormPlan} {f : Form} (h : Made p f) : shape f = p.shape := by
  induction h with
  | empty => rfl
  | eq z s =>
      show (⟨[First.Shape.tensorSh (Tensor.eq z s)], []⟩ : FormShape) = _
      rw [First.Shape.tensorSh_eq]
      rfl
  | generator c x => exact First.Shape.onMessage_mk c x
  | plus ha hb iha ihb => rw [shape_plus, iha, ihb]; rfl
  | scale ha x ih => rw [shape_scale, ih]
  | fixLow ha g x ih => rw [shape_fixLow, ih]; rfl
  | lift ha vars cut rb tb ih => rw [shape_switchLift, ih]; rfl

theorem made_order {p : FormPlan} {f : Form} (h : Made p f) : OrderForm f := by
  induction h with
  | empty => exact OnBytes.Slice.ProxRun.orderForm_empty
  | eq z s =>
      intro v hv
      have he : v = Tensor.eq z s := List.mem_singleton.1 hv
      subst v
      exact OnBytes.Slice.ProxRun.inOrder_of_plain rfl
  | generator c x =>
      intro v hv
      have he : v = Tensor.product ((generatorAt c x).f.take c.logEll)
          (ofF (generatorAt c x).messageScale) := List.mem_singleton.1 hv
      subst v
      exact OnBytes.Slice.ProxRun.inOrder_of_plain rfl
  | plus ha hb iha ihb =>
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact ihb v hv
      · exact iha v hv
  | scale ha x ih => exact OnBytes.Slice.ProxRun.orderForm_scale ih x
  | fixLow ha g x ih => exact order_fixLow ih g x
  | lift ha vars cut rb tb ih =>
      unfold switchLift
      exact OnBytes.Slice.ProxRun.orderForm_insertChoice
        (OnBytes.Slice.ProxRun.orderForm_insertChoice ih _ _ _) _ _ _

/-- Every realized form expression has its checks decided by its coefficient-free plan. -/
theorem made_formFits {p : FormPlan} {f : Form} (h : Made p f) (v : Nat) :
    Own.formFits f v = formFitsS p.shape v := by
  rw [formFits_eq (made_order h), made_shape h]

theorem made_base_formFits {p : FormPlan} {f : Form} (h : Made p f) (v : Nat) :
    Own.formFits (f.fixLow [zeroE]) v = formFitsS (p.shape.fixLow 1) v := by
  rw [base_formFits_eq (made_order h), made_shape h]

/-! A plan recipe contains only numerical/layout skeletons, never challenge or coefficient data. -/

structure ClosingPlan where
  rowBits : Nat → Part → Nat
  group : Nat
  layout : GroupLayout
  rows : List Sh.RowMk
  gammaCount : Nat

def ClosingPlan.batch (p : ClosingPlan) : Option Sh.GroupMk :=
  Sh.batchS p.rowBits p.group p.layout p.rows

def ClosingPlan.closed (p : ClosingPlan) : Option FormShape :=
  p.batch.map fun row => row.c.fixLow p.gammaCount

/-- Failure remains explicit, rather than silently substituting the empty form. -/
def shapeRecipe (plan : List ClosingPlan) (i : Nat) : Option FormShape :=
  plan[i]?.bind ClosingPlan.closed

/-- This is a SHAPE tie for input rows, not ExactRows and not an equality of output shapes. -/
structure InputsMatch (p : ClosingPlan) (S : Statement) (g : Nat) (input : RunInput)
    (gamma : List E) : Prop where
  bits : S.rowBits = p.rowBits
  group : g = p.group
  layout : input.layout = p.layout
  rows : input.rows.toList.map Sh.rowMk = p.rows
  count : gamma.length = p.gammaCount

theorem closing_shape {p : ClosingPlan} {S : Statement} {g : Nat} {input : RunInput}
    {gamma : List E} (hm : InputsMatch p S g input gamma) {chi : E} {row : GroupRow}
    (hb : Own.batch S g input chi = some row) (eps : E) :
    p.closed = some (shape (row.c.fixLow gamma eps)) := by
  have h := shape_batch S g input chi
  rw [hb, Option.map_some, hm.bits, hm.group, hm.layout, hm.rows] at h
  unfold ClosingPlan.closed ClosingPlan.batch
  rw [← h, Option.map_some, shape_fixLow, hm.count]
  rfl

theorem closing_shape_at {plan : List ClosingPlan} {i : Nat} {p : ClosingPlan}
    (hp : plan[i]? = some p) {S : Statement} {g : Nat} {input : RunInput}
    {gamma : List E} (hm : InputsMatch p S g input gamma) {chi : E} {row : GroupRow}
    (hb : Own.batch S g input chi = some row) (eps : E) :
    shapeRecipe plan i = some (shape (row.c.fixLow gamma eps)) := by
  unfold shapeRecipe
  rw [hp]
  exact closing_shape hm hb eps

/-! Counterexample to the unrestricted identity in contract section 17. The two forms have
identical coefficient-free shape and differ only in the pair at their single dense variable. -/

def denseForm (pair : E × E) : Form :=
  { tensors := [{ pairs := [pair], denseVars := [0], values := #[zeroE, zeroE] }] }

theorem denseForm_shape (a b : E × E) : shape (denseForm a) = shape (denseForm b) := rfl

theorem denseForm_fits (pair : E × E) :
    Own.formFits (denseForm pair) 1 = (pair == (oneE, oneE)) := by
  simp [Own.formFits, Own.tensorInOrder, denseForm]

theorem zeroE_ne_oneE : zeroE ≠ oneE := by
  intro h
  have h0 : (0 : UInt64) = 1 := congrArg (fun x : E => x.c0) h
  exact (by decide : (0 : UInt64) ≠ 1) h0

theorem shape_does_not_determine_formFits :
    ∃ a b : Form, shape a = shape b ∧ Own.formFits a 1 ≠ Own.formFits b 1 := by
  refine ⟨denseForm (zeroE, zeroE), denseForm (oneE, oneE), rfl, ?_⟩
  rw [denseForm_fits, denseForm_fits]
  decide

end FlashVerify.Lane.Prox.K12Shape
