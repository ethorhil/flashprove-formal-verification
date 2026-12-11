import FlashVerify.Lane.Prox.RecordBatPost

/-! Data cells for BAT's gpOk/labelsOk tests. The fixed-metadata circuit
checks the complete snapshot, including every code, member/kept mark, place,
tree number/depth and symbol-count prefix read by those tests. Coefficient
payloads and tree digest bytes are framed and are not locked by this circuit.
The selected-mask-none branch runs the exact public receive calculation. -/
namespace FlashVerify.Lane.Prox.RecordBatTrees
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure GroupCells (n : Nat) (F : Type) where
  code : F
  maskCode : F
  inRun : F
  memberCount : F
  members : Vector F n
  keptCount : F
  kept : Vector F n
deriving ProvableStruct

structure TreeCells (n : Nat) (F : Type) where
  number : F
  logN : F
  logNzk : F
  mainCount : F
  maskCount : F
  mainSymbols : Vector F n
  maskSymbols : Vector F n
deriving ProvableStruct

abbrev Inputs (w : FrontSize) (symbols : Nat) := ProvablePair FrontMetaCells
  (ProvablePair (ProvableVector ShapeCells w.oracles)
    (ProvablePair (ProvableVector (GroupCells w.members) w.groups)
      (ProvablePair (ProvableVector FrontPlaceCells w.places)
        (ProvableVector (TreeCells symbols) w.trees))))

def groupAbs {n : Nat} (frame : OnBytes.Group) (i : GroupCells n (F P)) : OnBytes.Group :=
  { frame with
    code := i.code.val
    maskCode := i.maskCode.val
    inRun := decide (i.inRun = 1)
    members := ((i.members.toList.take i.memberCount.val).map ZMod.val).toArray,
    kept := ((i.kept.toList.take i.keptCount.val).map fun x => decide (x = 1)).toArray }

def treeAbs {n : Nat} (frame : OnBytes.Tree) (i : TreeCells n (F P)) : OnBytes.Tree :=
  { frame with
    number := i.number.val
    shape := {
      logN := i.logN.val
      logNzk := i.logNzk.val
      mainSymbols := ((i.mainSymbols.toList.take i.mainCount.val).map ZMod.val).toArray
      maskSymbols := ((i.maskSymbols.toList.take i.maskCount.val).map ZMod.val).toArray } }

def abs {w : FrontSize} {symbols : Nat} (codes : OnBytes.Codes) (frame : T12)
    (i : Inputs w symbols (F P)) : T12 where
  st := {
    codes := codes
    oracles := ((i.2.1.toList.take i.1.oracleCount.val).zipIdx.map fun z =>
      { frame.st.oracles.getD z.2 default with shape := shapeAbs z.1 }).toArray
    groups := ((i.2.2.1.toList.take i.1.groupCount.val).zipIdx.map fun z =>
      groupAbs (frame.st.groups.getD z.2 default) z.1).toArray }
  book := {
    place := ((i.2.2.2.1.toList.take i.1.placeCount.val).map fun p => (p.tree.val, p.part.val)).toArray
    trees := ((i.2.2.2.2.toList.take i.1.treeCount.val).zipIdx.map fun z =>
      treeAbs (frame.book.trees.getD z.2 default) z.1).toArray }
  g := i.1.group.val
  roots := i.1.roots.val
  mask := if i.1.maskPresent = 1 then some i.1.mask.val else none
  pass := frame.pass

def check {w : FrontSize} {symbols : Nat} (p : P12) (codes : OnBytes.Codes)
    (frame : T12) (i : Inputs w symbols (F P)) : Bool :=
  let t := abs codes frame i
  let G := (t.st.groups[t.g]?).getD default
  H2K.First.gpOk p (K12Bat.after p t G default) &&
    H2K.First.labelsOk p (K12Bat.after p t G default)

def circuit {w : FrontSize} {symbols : Nat} (p : P12) (codes : OnBytes.Codes)
    (frame : T12) (expected : Inputs w symbols (F P)) :
    GeneralFormalCircuit (F P) (Inputs w symbols) unit :=
  projectedLock id id (fun _ _ => rfl) expected (check p codes frame expected)

theorem labels_row (p : P12) (t : T12) (G : OnBytes.Group) (row : OnBytes.GroupRow) :
    H2K.First.labelsOk p (K12Bat.after p t G row) =
      H2K.First.labelsOk p (K12Bat.after p t G default) := by
  cases hs : p.nums.stages <;>
    simp only [H2K.First.labelsOk, H2K.First.labelsL, K12Bat.after, hs] <;> rfl

theorem gp_row (p : P12) (t : T12) (G : OnBytes.Group) (row : OnBytes.GroupRow)
    (hk : row.kept = #[]) :
    H2K.First.gpOk p (K12Bat.after p t G row) =
      H2K.First.gpOk p (K12Bat.after p t G default) := by
  cases hs : p.nums.stages with
  | nil => simp only [H2K.First.gpOk, H2K.First.gpAll, K12Bat.after, hs]
  | cons a rest =>
    simp only [H2K.First.gpOk, H2K.First.gpAll, K12Bat.after, hs]
    have heq : H2K.First.gpOf p (K12Bat.after p t G row) a (K12Bat.inputFor t G).layout =
        H2K.First.gpOf p (K12Bat.after p t G default) a (K12Bat.inputFor t G).layout := rfl
    change H2K.First.ok (match H2K.First.gpOf p (K12Bat.after p t G row) a
      (K12Bat.inputFor t G).layout with
      | some D => H2K.First.gpL p a row D
      | none => _) = H2K.First.ok (match H2K.First.gpOf p (K12Bat.after p t G default) a
      (K12Bat.inputFor t G).layout with
      | some D => H2K.First.gpL p a default D
      | none => _)
    rw [heq]
    cases H2K.First.gpOf p (K12Bat.after p t G default) a (K12Bat.inputFor t G).layout <;>
      simp only [H2K.First.gpL, hk] <;> rfl

theorem trees_of_spec {w : FrontSize} {symbols : Nat} (p : P12) (codes : OnBytes.Codes)
    (frame : T12) (expected i : Inputs w symbols (F P)) (t : T12) (G : OnBytes.Group)
    (state : t = abs codes frame i) (hg : t.st.groups[t.g]? = some G)
    (d : ProverData (F P)) (h : (circuit p codes frame expected).Spec i () d)
    (row : OnBytes.GroupRow) (hk : row.kept = #[]) :
    H2K.First.gpOk p (K12Bat.after p t G row) = true ∧
      H2K.First.labelsOk p (K12Bat.after p t G row) = true := by
  obtain ⟨heq, hcheck⟩ := h
  change i = expected at heq
  change check p codes frame expected = true at hcheck
  rw [← heq] at hcheck
  have hget : G = (t.st.groups[t.g]?).getD default := by rw [hg]; rfl
  rw [gp_row p t G row hk, labels_row]
  simpa only [check, ← state, ← hget, Bool.and_eq_true] using hcheck

end FlashVerify.Lane.Prox.RecordBatTrees
