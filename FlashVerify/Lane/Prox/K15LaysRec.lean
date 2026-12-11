import FlashVerify.Lane.Prox.K14LaysRec
import FlashVerify.Lane.Prox.K14Loc
import Johnson.Desc.K15.K15

/-! K15-2a: recGamma twice. Arithmetic is exactly K14's checked record fold.
`RecordOk` is an explicit PX-R obligation on the actual successive statements;
there are no check cells, assumed targets, or assumed successful recGamma calls.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace FlashVerify.Lane.Prox.K15LaysRec
open FlashVerify.E3
open Desc.K15
open OnBytes
open VerifiableInference.Desc.Ground

def rows (p : Par15) (key : TableKey) (o : FoldedRow)
    (x : Nat → K14LaysRec.Input p.S.table (F P)) (ts : Nat → List Tensor) : List Row :=
  key.seeds.zipIdx.map fun a => K14LaysRec.row p.S.table a.1 a.2 o (ts a.2)
    (K14LaysRec.word (x a.2).sum.sums[p.S.table.rows])

def joined (d : St) (o : FoldedRow) (g : Group) : St :=
  { d with st := OnBytes.Slice.withMessageInGroup d.st d.loc.g o.oracle false g }

def nextOne (p : Par15) (d : St) (key : TableKey) (o : FoldedRow)
    (x : Nat → K14LaysRec.Input p.S.table (F P)) (ts : Nat → List Tensor) (g : Group) : St :=
  K14Loc.appendRows d.loc.g (rows p key o x ts) (joined d o g)

/-- Owner PX-R: group/ledger/row admission, on data rather than supplied flags. -/
structure RecordOk (p : Par15) (d : St) (key : TableKey) (o : FoldedRow)
    (x : Nat → K14LaysRec.Input p.S.table (F P)) (ts : Nat → List Tensor) (g : Group) : Prop where
  group : d.st.groups[d.loc.g]? = some g
  join : ok (joinL d.st d.loc.g o.oracle false) = true
  groupRows : ok (rowsL (joined d o g).st d.loc.g) = true
  eachRow : K14Loc.RowGuards d.loc.g (rows p key o x ts) (joined d o g)

/-- Owner K15-C state relation: decoded coordinates and record words only.
Tensor decompositions are recipes, never independently supplied coefficient cells. -/
structure Bindings (p : Par15) (d : St) (key : TableKey)
    (x : Nat → K14LaysRec.Input p.S.table (F P)) (ts : Nat → List Tensor) : Prop where
  slices : ∀ a ∈ key.seeds.zipIdx,
    tensorBelow (Tensor.eq a.1.z) 0 p.S.table.cubeBits p.S.table.code.ell = some (ts a.2)
  inputs : ∀ a ∈ key.seeds.zipIdx,
    K14LaysRec.Bindings p.S.table a.1 a.2 d.loc.gamma key.record (x a.2)

def Spec (p : Par15) (key : TableKey) (x : Nat → K14LaysRec.Input p.S.table (F P)) : Prop :=
  ∀ a ∈ key.seeds.zipIdx, K14LaysRec.Spec (K14LaysRec.places p.S.table) a.2 (x a.2)

theorem laysOne_of_spec (p : Par15) (d : St) (key : TableKey) (o : FoldedRow)
    (x : Nat → K14LaysRec.Input p.S.table (F P)) (ts : Nat → List Tensor) (g : Group)
    (hb : Bindings p d key x ts) (hs : Spec p key x)
    (hr : RecordOk p d key o x ts g) :
    laysOne p d key o = some (nextOne p d key o x ts g) := by
  have hm : key.seeds.zipIdx.mapM (fun a => Desc.K14.recGamma p.S.table a.1 a.2
      (weights d.loc) key.record o) = some (rows p key o x ts) := by
    apply K14LaysRec.mapM_eq_map
    intro a ha
    exact K14LaysRec.recGamma_of_spec _ _ _ _ _ _ _ _ (hb.slices a ha) (hb.inputs a ha) (hs a ha)
  simp only [laysOne, joinP, hr.join, if_true, hr.group, Option.map_some]
  change (key.seeds.zipIdx.mapM (fun a => Desc.K14.recGamma p.S.table a.1 a.2
    (weights d.loc) key.record o)).bind (fun rs => addRowsP (joined d o g) d.loc.g rs) = _
  rw [hm]
  exact K14Loc.addRowsP_eq _ _ _ hr.groupRows hr.eachRow

theorem nextOne_frame (p : Par15) (d : St) (key : TableKey) (o : FoldedRow)
    (x : Nat → K14LaysRec.Input p.S.table (F P)) (ts : Nat → List Tensor) (g : Group) :
    (nextOne p d key o x ts g).loc = d.loc ∧
    (nextOne p d key o x ts g).book = d.book ∧
    (nextOne p d key o x ts g).roots = d.roots ∧
    (nextOne p d key o x ts g).opened = d.opened :=
  K14Loc.appendRows_frame _ _ _

theorem laysRec_of_specs (p : Par15) (d : St) (rs : List Fmt.RoundView)
    (x0 x1 : Nat → K14LaysRec.Input p.S.table (F P)) (ts0 ts1 : Nat → List Tensor) (g0 g1 : Group)
    (hkey : ok (laysRecL p d.loc) = true)
    (hb0 : Bindings p d d.loc.key0 x0 ts0) (hs0 : Spec p d.loc.key0 x0)
    (hr0 : RecordOk p d d.loc.key0 d.loc.o0 x0 ts0 g0)
    (hb1 : Bindings p (nextOne p d d.loc.key0 d.loc.o0 x0 ts0 g0) d.loc.key1 x1 ts1)
    (hs1 : Spec p d.loc.key1 x1)
    (hr1 : RecordOk p (nextOne p d d.loc.key0 d.loc.o0 x0 ts0 g0)
      d.loc.key1 d.loc.o1 x1 ts1 g1) :
    laysRec p d rs = some (nextOne p (nextOne p d d.loc.key0 d.loc.o0 x0 ts0 g0)
      d.loc.key1 d.loc.o1 x1 ts1 g1) := by
  have h0 := laysOne_of_spec p d _ _ x0 ts0 g0 hb0 hs0 hr0
  have h1 := laysOne_of_spec p (nextOne p d d.loc.key0 d.loc.o0 x0 ts0 g0)
    d.loc.key1 d.loc.o1 x1 ts1 g1 hb1 hs1 hr1
  have hf := (nextOne_frame p d d.loc.key0 d.loc.o0 x0 ts0 g0).1
  simp [laysRec, hkey, h0, hf, h1]

/-- The existing batch assertion checks every seed, with no assumed computed sum. -/
theorem spec_of_batch (p : Par15) (key : TableKey) (x : Nat → K14LaysRec.Input p.S.table (F P))
    (h : K14LaysRec.BatchSpec (Vector.ofFn fun j : Fin key.seeds.length => x j.val)) : Spec p key x := by
  intro a ha
  have hn : a.2 < key.seeds.length :=
    (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)).1
  simpa [K14LaysRec.BatchSpec, K14LaysRec.BatchRawSpec] using h ⟨a.2, hn⟩

/-- Acceptance of the reused batch circuit supplies every record sum, rather
than assuming its result. This adapter is reusable at either intermediate state. -/
theorem laysOne_of_circuit (p : Par15) (d : St) (key : TableKey) (o : FoldedRow)
    (x : Nat → K14LaysRec.Input p.S.table (F P)) (ts : Nat → List Tensor) (g : Group)
    (hb : Bindings p d key x ts) (hr : RecordOk p d key o x ts g) :
    FormalAssertion.Soundness (F P) (K14LaysRec.batchMain p.S.table key.seeds.length)
      (fun xs => xs = Vector.ofFn (fun j : Fin key.seeds.length => x j.val))
      (fun _ => laysOne p d key o = some (nextOne p d key o x ts g)) := by
  intro offset env iv i hi ha hh
  obtain ⟨hs, hreq⟩ := K14LaysRec.batch_soundness p.S.table key.seeds.length
    offset env iv i hi trivial hh
  refine ⟨laysOne_of_spec p d key o x ts g hb ?_ hr, hreq⟩
  apply spec_of_batch p key x
  rwa [← ha]

structure PairInput (v k n m q0 q1 : Nat) (F : Type) where
  first : Vector (K14LaysRec.Rec v k n m F) q0
  second : Vector (K14LaysRec.Rec v k n m F) q1
deriving ProvableStruct

abbrev Both (s : OnBytes.Params.IndexShape) (q0 q1 : Nat) :=
  PairInput s.v s.cubeBits s.rows (K14LaysRec.padList s).length q0 q1

def pairMain (s : OnBytes.Params.IndexShape) (q0 q1 : Nat)
    (i : Var (Both s q0 q1) (F P)) : Circuit (F P) Unit := do
  K14LaysRec.laysRecCircuit s q0 i.first
  K14LaysRec.laysRecCircuit s q1 i.second

instance pairElaborated (s : OnBytes.Params.IndexShape) (q0 q1 : Nat) :
    ElaboratedCircuit (F P) (Both s q0 q1) unit (pairMain s q0 q1) := by
  elaborate_circuit

def PairSpec {s : OnBytes.Params.IndexShape} {q0 q1 : Nat}
    (i : Both s q0 q1 (F P)) : Prop :=
  K14LaysRec.BatchSpec i.first ∧ K14LaysRec.BatchSpec i.second

theorem pair_soundness (s : OnBytes.Params.IndexShape) (q0 q1 : Nat) :
    FormalAssertion.Soundness (F P) (pairMain s q0 q1) (fun _ => True) PairSpec := by
  circuit_proof_start [pairMain, K14LaysRec.laysRecCircuit, K14LaysRec.batchRawCircuit, PairSpec]
  exact h_holds

theorem pair_completeness (s : OnBytes.Params.IndexShape) (q0 q1 : Nat) :
    FormalAssertion.Completeness (F P) (pairMain s q0 q1) (fun _ => True) PairSpec := by
  circuit_proof_start [pairMain, K14LaysRec.laysRecCircuit, K14LaysRec.batchRawCircuit]
  exact h_spec

def pairCircuit (s : OnBytes.Params.IndexShape) (q0 q1 : Nat) :
    FormalAssertion (F P) (Both s q0 q1) where
  main := pairMain s q0 q1
  Spec := PairSpec
  soundness := pair_soundness s q0 q1
  completeness := pair_completeness s q0 q1

theorem laysRec_of_circuit (p : Par15) (d : St) (rs : List Fmt.RoundView)
    (x0 x1 : Nat → K14LaysRec.Input p.S.table (F P)) (ts0 ts1 : Nat → List Tensor) (g0 g1 : Group)
    (hkey : ok (laysRecL p d.loc) = true)
    (hb0 : Bindings p d d.loc.key0 x0 ts0)
    (hr0 : RecordOk p d d.loc.key0 d.loc.o0 x0 ts0 g0)
    (hb1 : Bindings p (nextOne p d d.loc.key0 d.loc.o0 x0 ts0 g0) d.loc.key1 x1 ts1)
    (hr1 : RecordOk p (nextOne p d d.loc.key0 d.loc.o0 x0 ts0 g0)
      d.loc.key1 d.loc.o1 x1 ts1 g1) :
    FormalAssertion.Soundness (F P)
      (pairMain p.S.table d.loc.key0.seeds.length d.loc.key1.seeds.length)
      (fun xs => xs.first = Vector.ofFn (fun j : Fin d.loc.key0.seeds.length => x0 j.val) ∧
        xs.second = Vector.ofFn (fun j : Fin d.loc.key1.seeds.length => x1 j.val))
      (fun _ => laysRec p d rs = some (nextOne p (nextOne p d d.loc.key0 d.loc.o0 x0 ts0 g0)
        d.loc.key1 d.loc.o1 x1 ts1 g1)) := by
  intro offset env iv i hi hb hh
  obtain ⟨hs, hreq⟩ := pair_soundness p.S.table _ _ offset env iv i hi trivial hh
  refine ⟨laysRec_of_specs p d rs x0 x1 ts0 ts1 g0 g1 hkey hb0 ?_ hr0 hb1 ?_ hr1, hreq⟩
  · apply spec_of_batch p d.loc.key0 x0
    rw [← hb.1]
    exact hs.1
  · apply spec_of_batch p d.loc.key1 x1
    rw [← hb.2]
    exact hs.2

end FlashVerify.Lane.Prox.K15LaysRec
