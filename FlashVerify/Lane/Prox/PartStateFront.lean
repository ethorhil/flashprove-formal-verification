import FlashVerify.Lane.Prox.PartState
import Johnson.Desc.K12.Join

/-!
Front metadata is data, never the result of a record predicate. Codes are a
fixed public parameter. Container counts use the same saturating prefixes as
the row representation. Payloads not read at the front are copied from a frame.
-/

namespace FlashVerify.Lane.Prox.PartState

open FlashVerify.E3 VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

structure ShapeCells (F : Type) where
  code : F
  mainRows : F
  mainDeg : F
  maskRows : F
  maskCode : F
  answers : F
deriving ProvableStruct

def shapeAbs (x : ShapeCells (F P)) : OnBytes.OracleShape :=
  ⟨x.code.val, x.mainRows.val, x.mainDeg.val, x.maskRows.val,
    x.maskCode.val, x.answers.val⟩

structure FrontSize where
  oracles : Nat
  groups : Nat
  members : Nat
  memberships : Nat
  pads : Nat
  rows : Nat
  places : Nat
  trees : Nat
  row : RowSize

structure FrontOracleCells (w : FrontSize) (F : Type) where
  shape : ShapeCells F
  sampled : F
  sampleCount : F
  spentAsMask : F
  membershipCount : F
  memberships : Vector F w.memberships
  padCount : F
  pads : Vector (PadCells F) w.pads
deriving ProvableStruct

/-- The front observes the size of sampleRows, but none of their payload.
The frame supplies that payload; it cannot supply the size. -/
def frontOracleAbs {w : FrontSize} (frame : OnBytes.Oracle)
    (x : FrontOracleCells w (F P)) : OnBytes.Oracle :=
  { frame with
    shape := shapeAbs x.shape
    sampled := decide (x.sampled = 1)
    sampleRows := Array.ofFn fun k : Fin x.sampleCount.val => frame.sampleRows.getD k.val default
    spentAsMask := decide (x.spentAsMask = 1)
    groups := (x.memberships.toList.take x.membershipCount.val).map ZMod.val
    pad := (x.pads.toList.take x.padCount.val).map fun q => (part q.part, q.index.val) }

structure FrontGroupMetaCells (w : FrontSize) (F : Type) where
  inRun : F
  memberCount : F
  members : Vector F w.members
  keptCount : F
  rowCount : F
deriving ProvableStruct

abbrev FrontGroupCells (w : FrontSize) :=
  ProvablePair (FrontGroupMetaCells w) (ProvableVector (RowCells w.row) w.rows)

def FrontGroupCells.inRun {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : F :=
  x.1.inRun
def FrontGroupCells.memberCount {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : F :=
  x.1.memberCount
def FrontGroupCells.members {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : Vector F w.members :=
  x.1.members
def FrontGroupCells.keptCount {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : F :=
  x.1.keptCount
def FrontGroupCells.rowCount {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : F :=
  x.1.rowCount
def FrontGroupCells.rows {w : FrontSize} {F : Type} (x : FrontGroupCells w F) :
    Vector (RowCells w.row F) w.rows := x.2

def frontGroupAbs {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P)) : OnBytes.Group :=
  { frame with
    inRun := decide (x.inRun = 1)
    members := (x.members.toList.take x.memberCount.val).toArray.map ZMod.val
    kept := Array.ofFn fun k : Fin x.keptCount.val => frame.kept.getD k.val false
    rows := ((x.rows.toList.take x.rowCount.val).zipIdx.map fun z =>
      { rowAbs z.1 with target := (frame.rows.getD z.2 default).target }).toArray }

structure FrontTreeCells (F : Type) where
  oneList : F
  lists : F
deriving ProvableStruct

def frontTreeAbs (frame : OnBytes.Tree) (x : FrontTreeCells (F P)) : OnBytes.Tree :=
  { frame with oneList := decide (x.oneList = 1), lists := x.lists.val }

structure FrontPlaceCells (F : Type) where
  tree : F
  part : F
deriving ProvableStruct

structure FrontMetaCells (F : Type) where
  roots : F
  group : F
  maskPresent : F
  mask : F
  passing : F
  oracleCount : F
  groupCount : F
  placeCount : F
  treeCount : F
deriving ProvableStruct

/- Pair composition avoids re-elaborating the full nested row dictionary in
the heterogeneous-list deriving handler. It uses the existing lawful pair
and vector encodings, with no local instance or transparency changes. -/
abbrev FrontCollections (w : FrontSize) :=
  ProvablePair (ProvableVector (FrontOracleCells w) w.oracles)
    (ProvablePair (ProvableVector (FrontGroupCells w) w.groups)
      (ProvablePair (ProvableVector FrontPlaceCells w.places)
        (ProvableVector FrontTreeCells w.trees)))

abbrev FrontCells (w : FrontSize) := ProvablePair FrontMetaCells (FrontCollections w)

def FrontCells.counts {w : FrontSize} {F : Type} (x : FrontCells w F) : FrontMetaCells F := x.1
def FrontCells.oracles {w : FrontSize} {F : Type} (x : FrontCells w F) :
    Vector (FrontOracleCells w F) w.oracles := x.2.1
def FrontCells.groups {w : FrontSize} {F : Type} (x : FrontCells w F) :
    Vector (FrontGroupCells w F) w.groups := x.2.2.1
def FrontCells.places {w : FrontSize} {F : Type} (x : FrontCells w F) :
    Vector (FrontPlaceCells F) w.places := x.2.2.2.1
def FrontCells.trees {w : FrontSize} {F : Type} (x : FrontCells w F) :
    Vector (FrontTreeCells F) w.trees := x.2.2.2.2

def FrontCells.roots {w : FrontSize} {F : Type} (x : FrontCells w F) : F := x.counts.roots
def FrontCells.group {w : FrontSize} {F : Type} (x : FrontCells w F) : F := x.counts.group
def FrontCells.maskPresent {w : FrontSize} {F : Type} (x : FrontCells w F) : F :=
  x.counts.maskPresent
def FrontCells.mask {w : FrontSize} {F : Type} (x : FrontCells w F) : F := x.counts.mask
def FrontCells.passing {w : FrontSize} {F : Type} (x : FrontCells w F) : F := x.counts.passing
def FrontCells.oracleCount {w : FrontSize} {F : Type} (x : FrontCells w F) : F :=
  x.counts.oracleCount
def FrontCells.groupCount {w : FrontSize} {F : Type} (x : FrontCells w F) : F :=
  x.counts.groupCount
def FrontCells.placeCount {w : FrontSize} {F : Type} (x : FrontCells w F) : F :=
  x.counts.placeCount
def FrontCells.treeCount {w : FrontSize} {F : Type} (x : FrontCells w F) : F :=
  x.counts.treeCount

/-- All four tags remain distinct even if the frame has a different tag.
Only the payload of the selected tag is framed. -/
def passingAbs (frame : Passing) (tag : F P) : Passing :=
  if tag = 0 then .nothing
  else if tag = 1 then
    match frame with
    | .claim r l => .claim r l
    | _ => .claim default default
  else if tag = 2 then
    match frame with
    | .single rs g => .single rs g
    | _ => .single default 0
  else
    match frame with
    | .switched out theta g => .switched out theta g
    | _ => .switched default OnBytes.zeroE 0

def frontAbs {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) : T12 where
  st := {
    codes := codes
    oracles := ((x.oracles.toList.take x.oracleCount.val).zipIdx.map fun z =>
      frontOracleAbs (frame.st.oracles.getD z.2 default) z.1).toArray
    groups := ((x.groups.toList.take x.groupCount.val).zipIdx.map fun z =>
      frontGroupAbs (frame.st.groups.getD z.2 default) z.1).toArray }
  book := {
    place := (x.places.toList.take x.placeCount.val).toArray.map fun q =>
      (q.tree.val, q.part.val)
    trees := ((x.trees.toList.take x.treeCount.val).zipIdx.map fun z =>
      frontTreeAbs (frame.book.trees.getD z.2 default) z.1).toArray }
  roots := x.roots.val
  g := x.group.val
  pass := passingAbs frame.pass x.passing
  mask := if x.maskPresent = 1 then some x.mask.val else none

def frontRel (w : FrontSize) (codes : OnBytes.Codes) (frame : T12) :
    Contract.StateRel T12 where
  Cells := FrontCells w
  abs := frontAbs codes frame

theorem passingAbs_nothing_iff (frame : Passing) (tag : F P) :
    passingAbs frame tag = .nothing ↔ tag = 0 := by
  unfold passingAbs
  split
  · simp_all
  · split
    · cases frame <;> simp_all
    · split <;> cases frame <;> simp_all

theorem frontAbs_codes {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) : (frontAbs codes frame x).st.codes = codes := rfl

theorem frontAbs_roots_lt {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) : (frontAbs codes frame x).roots < P := by
  change x.roots.val < P
  exact ZMod.val_lt _

theorem frontAbs_oracle_count {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) :
    (frontAbs codes frame x).st.oracles.size = min x.oracleCount.val w.oracles := by
  simp [frontAbs]

theorem frontAbs_group_count {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) :
    (frontAbs codes frame x).st.groups.size = min x.groupCount.val w.groups := by
  simp [frontAbs]

theorem frontAbs_place_count {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) :
    (frontAbs codes frame x).book.place.size = min x.placeCount.val w.places := by
  simp [frontAbs]

theorem frontAbs_tree_count {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) :
    (frontAbs codes frame x).book.trees.size = min x.treeCount.val w.trees := by
  simp [frontAbs]

theorem frontOracleAbs_sample_count {w : FrontSize} (frame : OnBytes.Oracle)
    (x : FrontOracleCells w (F P)) :
    (frontOracleAbs frame x).sampleRows.size = x.sampleCount.val := by
  simp [frontOracleAbs]

theorem frontGroupAbs_member_count {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P)) :
    (frontGroupAbs frame x).members.size = min x.memberCount.val w.members := by
  simp [frontGroupAbs]

theorem frontGroupAbs_kept_count {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P)) :
    (frontGroupAbs frame x).kept.size = x.keptCount.val := by
  simp [frontGroupAbs]

theorem frontGroupAbs_row_count {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P)) :
    (frontGroupAbs frame x).rows.size = min x.rowCount.val w.rows := by
  simp [frontGroupAbs]

theorem frontGroupAbs_rowL {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P)) (S : OnBytes.Statement) (g : Nat)
    (k : Nat) (hk : k < min x.rowCount.val w.rows) :
    VerifiableInference.Desc.Ground.rowL S g
      ((frontGroupAbs frame x).rows[k]'(by rw [frontGroupAbs_row_count]; exact hk)) =
      VerifiableInference.Desc.Ground.rowL S g (rowAbs x.rows[k]) := by
  simp [frontGroupAbs, hk, show k < x.rowCount.val by omega,
    show k < w.rows by omega, rowL_target_frame]

/-- The framed group fields cannot change the three scalar front reads. -/
theorem frontGroupAbs_header_frame {w : FrontSize} (a b : OnBytes.Group)
    (x : FrontGroupCells w (F P)) :
    (frontGroupAbs a x).inRun = (frontGroupAbs b x).inRun ∧
    (frontGroupAbs a x).members = (frontGroupAbs b x).members ∧
    (frontGroupAbs a x).kept.size = (frontGroupAbs b x).kept.size := by
  simp [frontGroupAbs]

/-- No oracle read used by frontL is supplied by the frame. -/
theorem frontOracleAbs_front_frame {w : FrontSize} (a b : OnBytes.Oracle)
    (x : FrontOracleCells w (F P)) :
    (frontOracleAbs a x).shape = (frontOracleAbs b x).shape ∧
    (frontOracleAbs a x).sampled = (frontOracleAbs b x).sampled ∧
    (frontOracleAbs a x).sampleRows.size = (frontOracleAbs b x).sampleRows.size ∧
    (frontOracleAbs a x).groups = (frontOracleAbs b x).groups ∧
    (frontOracleAbs a x).pad = (frontOracleAbs b x).pad ∧
    (frontOracleAbs a x).spentAsMask = (frontOracleAbs b x).spentAsMask := by
  simp [frontOracleAbs]

theorem frontTreeAbs_front_frame (a b : OnBytes.Tree) (x : FrontTreeCells (F P)) :
    (frontTreeAbs a x).oneList = (frontTreeAbs b x).oneList ∧
      (frontTreeAbs a x).lists = (frontTreeAbs b x).lists := by
  simp [frontTreeAbs]

end FlashVerify.Lane.Prox.PartState
