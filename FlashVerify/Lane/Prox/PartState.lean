import FlashVerify.Field.E3
import FlashVerify.Contract.State
import Johnson.Desc.First.Base.Ground

/-!
# PX-R: cells for the data read by a row check

This is the row component of the Prox part state, not yet the complete K12/K14
state. Sizes describe container capacities, never predicate values or a witness
Statement. Numeric metadata and coefficients are cells. Dense vectors have a
`BlobFor` in `PartStateBlob`; opening and threading their handles belongs to composition.

The abstraction spells field elements canonically. Thus its image contains
canonical coefficient words; this is a representation choice, not an assumed
canonicality predicate on an independently supplied upstream row. Producers
still have to establish this representation for the rows they make.
-/

namespace FlashVerify.Lane.Prox.PartState

open FlashVerify.E3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Canonical upstream words of the three cells. -/
def element (x : Ext (F P)) : OnBytes.E :=
  OnBytes.E.ofTriple (OnBytes.Slice.ofE (toE x))

theorem element_triple (x : Ext (F P)) :
    (element x).triple = OnBytes.Slice.ofE (toE x) := rfl

theorem element_read (x : Ext (F P)) :
    OnBytes.Slice.toE (element x).triple = toE x :=
  OnBytes.Slice.toE_ofE _

theorem element_canonical (x : Ext (F P)) :
    Fmt.Fld.two.okE (element x).triple = true := okE_ofE _

/-- Part tags are decoded by equality with 1; the circuit checks the tag when
it needs equality of the encoding as well as equality of the decoded part. -/
def part (x : F P) : OnBytes.Part := if x = 1 then .mask else .main

structure TensorCells (pairs dense values : Nat) (F : Type) where
  scalar : Ext F
  pairCount : F
  denseCount : F
  valueCount : F
  factors : Vector (Pair F) pairs
  denseVars : Vector F dense
  first : F
  data : Vector (Ext F) values
deriving ProvableStruct

def tensorAbs {pairs dense values : Nat}
    (x : TensorCells pairs dense values (F P)) : OnBytes.Tensor where
  scalar := element x.scalar
  pairs := (x.factors.toList.take x.pairCount.val).map fun p => (element p.a, element p.b)
  denseVars := (x.denseVars.toList.take x.denseCount.val).map ZMod.val
  first := x.first.val
  values := (x.data.toList.take x.valueCount.val).toArray.map element

structure EntryCells (F : Type) where
  index : F
  coeff : Ext F
deriving ProvableStruct

structure FormCells (tensors entries pairs dense values : Nat) (F : Type) where
  tensorCount : F
  entryCount : F
  terms : Vector (TensorCells pairs dense values F) tensors
  singles : Vector (EntryCells F) entries
deriving ProvableStruct

def formAbs {tensors entries pairs dense values : Nat}
    (x : FormCells tensors entries pairs dense values (F P)) : OnBytes.Form where
  tensors := (x.terms.toList.take x.tensorCount.val).map tensorAbs
  entries := (x.singles.toList.take x.entryCount.val).map fun u => (u.index.val, element u.coeff)

structure SingleCells (F : Type) where
  oracle : F
  part : F
  index : F
  coeff : Ext F
deriving ProvableStruct

def singleAbs (x : SingleCells (F P)) : OnBytes.Single :=
  ⟨x.oracle.val, part x.part, x.index.val, element x.coeff⟩

structure TermCells (pairs dense values : Nat) (F : Type) where
  oracle : F
  part : F
  tensor : TensorCells pairs dense values F
deriving ProvableStruct

def termAbs {pairs dense values : Nat}
    (x : TermCells pairs dense values (F P)) : OnBytes.Term :=
  ⟨x.oracle.val, part x.part, tensorAbs x.tensor⟩

structure RunCells (own stretch : Nat) (F : Type) where
  oracle : F
  part : F
  first : F
  step : F
  isStretch : F
  start : F
  count : F
  ownCount : F
  stretchCount : F
  ownData : Vector (Ext F) own
  stretchData : Vector F stretch
deriving ProvableStruct

def runAbs {own stretch : Nat} (x : RunCells own stretch (F P)) : OnBytes.Run where
  oracle := x.oracle.val
  part := part x.part
  first := x.first.val
  step := x.step.val
  coeffs := if x.isStretch = 1 then
    .stretch ((x.stretchData.toList.take x.stretchCount.val).toArray.map OnBytes.Slice.ofF)
      x.start.val x.count.val
    else .own ((x.ownData.toList.take x.ownCount.val).toArray.map element)

structure MainFormCells (tensors entries pairs dense values : Nat) (F : Type) where
  oracle : F
  form : FormCells tensors entries pairs dense values F
deriving ProvableStruct

def mainFormAbs {tensors entries pairs dense values : Nat}
    (x : MainFormCells tensors entries pairs dense values (F P)) : OnBytes.MainForm :=
  ⟨x.oracle.val, formAbs x.form⟩

/-- Container capacities only. No stored-file bounds on these capacities are claimed. -/
structure RowSize where
  terms : Nat
  singles : Nat
  runs : Nat
  forms : Nat
  tensors : Nat
  entries : Nat
  pairs : Nat
  dense : Nat
  values : Nat
  own : Nat
  stretch : Nat

structure RowCells (w : RowSize) (F : Type) where
  kind : F
  termCount : F
  singleCount : F
  runCount : F
  formCount : F
  terms : Vector (TermCells w.pairs w.dense w.values F) w.terms
  singles : Vector (SingleCells F) w.singles
  runs : Vector (RunCells w.own w.stretch F) w.runs
  forms : Vector (MainFormCells w.tensors w.entries w.pairs w.dense w.values F) w.forms
deriving ProvableStruct

/-- `rowL` and `Row.coefficient` do not read the target. It is framed out. -/
def rowAbs {w : RowSize} (x : RowCells w (F P)) : OnBytes.Row where
  kind := if x.kind = 1 then .sample else if x.kind = 2 then .generator else .plain
  terms := (x.terms.toList.take x.termCount.val).toArray.map termAbs
  units := (x.singles.toList.take x.singleCount.val).toArray.map singleAbs
  runs := (x.runs.toList.take x.runCount.val).toArray.map runAbs
  forms := (x.forms.toList.take x.formCount.val).toArray.map mainFormAbs

def rowRel (w : RowSize) : Contract.StateRel OnBytes.Row where
  Cells := RowCells w
  abs := rowAbs

structure CodeCells (F : Type) where
  logN : F
  ell : F
  randomness : F
deriving ProvableStruct

def codeAbs (x : CodeCells (F P)) : OnBytes.Code :=
  ⟨x.logN.val, x.ell.val, x.randomness.val⟩

structure PadCells (F : Type) where
  part : F
  index : F
deriving ProvableStruct

/-- Only the four oracle-shape fields and pads read by `rowL`. -/
structure RowOracleCells (pads : Nat) (F : Type) where
  code : F
  maskCode : F
  mainRows : F
  maskRows : F
  padCount : F
  pad : Vector (PadCells F) pads
deriving ProvableStruct

def rowOracleAbs {pads : Nat} (x : RowOracleCells pads (F P)) : OnBytes.Oracle where
  shape := { code := x.code.val, maskCode := x.maskCode.val, mainRows := x.mainRows.val, maskRows := x.maskRows.val }
  pad := (x.pad.toList.take x.padCount.val).map fun p => (part p.part, p.index.val)

/-- Only the two group fields read by `rowL`. -/
structure RowGroupCells (members : Nat) (F : Type) where
  inRun : F
  memberCount : F
  member : Vector F members
deriving ProvableStruct

def rowGroupAbs {members : Nat} (x : RowGroupCells members (F P)) : OnBytes.Group where
  code := 0
  inRun := decide (x.inRun = 1)
  members := (x.member.toList.take x.memberCount.val).toArray.map ZMod.val

structure RowContextSize where
  baseCodes : Nat
  maskCodes : Nat
  oracles : Nat
  groups : Nat
  members : Nat
  pads : Nat

structure RowContextCells (w : RowContextSize) (F : Type) where
  baseCodeCount : F
  maskCodeCount : F
  oracleCount : F
  groupCount : F
  baseCodes : Vector (CodeCells F) w.baseCodes
  maskCodes : Vector (CodeCells F) w.maskCodes
  oracles : Vector (RowOracleCells w.pads F) w.oracles
  groups : Vector (RowGroupCells w.members F) w.groups
  group : F
deriving ProvableStruct

def rowStatementAbs {w : RowContextSize} (x : RowContextCells w (F P)) : OnBytes.Statement where
  codes := ⟨(x.baseCodes.toList.take x.baseCodeCount.val).toArray.map codeAbs,
    (x.maskCodes.toList.take x.maskCodeCount.val).toArray.map codeAbs⟩
  oracles := (x.oracles.toList.take x.oracleCount.val).toArray.map rowOracleAbs
  groups := (x.groups.toList.take x.groupCount.val).toArray.map rowGroupAbs

abbrev RowInput (w : RowContextSize) (r : RowSize) :=
  ProvablePair (RowContextCells w) (RowCells r)

/-- The upstream argument tuple for a row predicate, with unused fields framed out. -/
def rowInputRel (w : RowContextSize) (r : RowSize) :
    Contract.StateRel (OnBytes.Statement × Nat × OnBytes.Row) where
  Cells := RowInput w r
  abs x := (rowStatementAbs x.1, x.1.group.val, rowAbs x.2)

theorem rowL_target_frame (S : OnBytes.Statement) (g : Nat) (r : OnBytes.Row)
    (target : OnBytes.E) :
    VerifiableInference.Desc.Ground.rowL S g { r with target := target } =
      VerifiableInference.Desc.Ground.rowL S g r := rfl

theorem coefficient_target_frame (r : OnBytes.Row) (target : OnBytes.E)
    (o : Nat) (p : OnBytes.Part) (j : Nat) :
    ({ r with target := target } : OnBytes.Row).coefficient o p j = r.coefficient o p j := rfl

/-- A fixed tensor geometry. Only the variable positions and slice offset are
layout parameters; scalar, both halves of every pair, and dense values remain
cells. This is a consumer representation for a known geometry, not a claim
that all tensors in the carried state already have that geometry. -/
structure TensorLayout where
  pairs : Nat
  denseVars : List Nat
  first : Nat
  values : Nat

structure TensorPayload (w : TensorLayout) (F : Type) where
  scalar : Ext F
  factors : Vector (Pair F) w.pairs
  data : Vector (Ext F) w.values
deriving ProvableStruct

def tensorPayloadAbs {w : TensorLayout} (x : TensorPayload w (F P)) : OnBytes.Tensor where
  scalar := element x.scalar
  pairs := x.factors.toList.map fun p => (element p.a, element p.b)
  denseVars := w.denseVars
  first := w.first
  values := x.data.toArray.map element

def tensorPayloadRel (w : TensorLayout) : Contract.StateRel OnBytes.Tensor where
  Cells := TensorPayload w
  abs := tensorPayloadAbs

/-- Recover the variable-length representation at full capacity. The bounds
here are representation bounds on constants, not predicate hypotheses. -/
def tensorPayloadCells {w : TensorLayout} (x : TensorPayload w (F P)) :
    TensorCells w.pairs w.denseVars.length w.values (F P) where
  scalar := x.scalar
  pairCount := w.pairs
  denseCount := w.denseVars.length
  valueCount := w.values
  factors := x.factors
  denseVars := ⟨w.denseVars.toArray.map (fun n : Nat => (n : F P)), by simp⟩
  first := w.first
  data := x.data

theorem tensorPayloadCells_abs {w : TensorLayout} (x : TensorPayload w (F P))
    (hp : w.pairs < P) (hd : w.denseVars.length < P) (hv : w.values < P)
    (hf : w.first < P) (hds : ∀ d ∈ w.denseVars, d < P) :
    tensorAbs (tensorPayloadCells x) = tensorPayloadAbs x := by
  have hmap : w.denseVars.map (fun n : Nat => n % P) = w.denseVars := by
    calc
      _ = w.denseVars.map id := by
        apply List.map_congr_left
        intro d hd'
        simp only [Nat.mod_eq_of_lt (hds d hd'), id_eq]
      _ = _ := List.map_id w.denseVars
  have hpf : x.factors.toArray.toList.take w.pairs = x.factors.toArray.toList :=
    List.take_of_length_le (by simp)
  have hpd : x.data.toArray.toList.take w.values = x.data.toArray.toList :=
    List.take_of_length_le (by simp)
  simp [tensorAbs, tensorPayloadCells, tensorPayloadAbs, ZMod.val_natCast,
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt hf, Vector.toList, hmap, ← List.map_take, hpf, hpd,
    Function.comp_def, ← Array.toList_map]

/-- The geometry of the actual decoded cell prefixes, including saturation of
oversized counts. This definition is a value-level transport, not an assertion
that a circuit may branch on these values during elaboration. -/
def tensorGeometry {pairs dense values : Nat}
    (x : TensorCells pairs dense values (F P)) : TensorLayout where
  pairs := min x.pairCount.val pairs
  denseVars := (x.denseVars.toList.take x.denseCount.val).map ZMod.val
  first := x.first.val
  values := min x.valueCount.val values

def tensorPayloadOfCells {pairs dense values : Nat}
    (x : TensorCells pairs dense values (F P)) : TensorPayload (tensorGeometry x) (F P) where
  scalar := x.scalar
  factors := x.factors.take x.pairCount.val
  data := x.data.take x.valueCount.val

/-- Exact transport for every cell count and slice offset. It introduces no
geometry, coefficient, canonicality, or upstream-predicate hypothesis. -/
theorem tensorPayloadOfCells_abs {pairs dense values : Nat}
    (x : TensorCells pairs dense values (F P)) :
    tensorPayloadAbs (tensorPayloadOfCells x) = tensorAbs x := by
  simp only [tensorPayloadAbs, tensorPayloadOfCells, tensorGeometry, tensorAbs,
    Vector.toList_take, Vector.toArray_take]
  congr 1
  apply Array.toList_inj.mp
  simp [Array.toList_map, List.map_take, Vector.toList]

end FlashVerify.Lane.Prox.PartState
