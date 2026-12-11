import FlashVerify.Lane.Prox.K14Loc
import FlashVerify.Lane.Head.RoundChannel.Facts
import Johnson.Desc.K15.K15

/-! K15-2b: two LOC passes, sharing gamma but retaining separate lookup groups.
The circuit is K14Loc.circuit, twice. `Bindings` carries decoded data only;
`RecordOk` belongs to PX-R. RC-1 owns round/forest authentication.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
namespace FlashVerify.Lane.Prox.K15Link
open FlashVerify.E3
open Desc.K15
open OnBytes
open OnBytes.Slice (readE readL readV toF)
open VerifiableInference.Desc.Ground
open FlashVerify.Contract (ColCells colsOf)
open FlashVerify.Lane.Head

def stored (S : OnBytes.Params.LinkShape) (further : Bool) : Fmt.Stored :=
  K14Loc.readsAt (S.side further 0) (if further then 1 else 0)
    (if further then S.columnsFirst else 0)

theorem readsAtLink_eq (S : OnBytes.Params.LinkShape) :
    readsAtLink S = [stored S false, stored S true] := rfl

theorem stored_part (S : OnBytes.Params.LinkShape) (xs : List Nat) :
    Fmt.partOf (stored S false) xs = xs.take S.columnsFirst ∧
    Fmt.partOf (stored S true) xs = (xs.drop S.columnsFirst).take S.columnsFurther := by
  simp [stored, K14Loc.readsAt, Fmt.partOf, OnBytes.Params.LinkShape.side]

/-- Both table descriptors retain their own item, draw slice, shape and salt. -/
theorem stored_fields (S : OnBytes.Params.LinkShape) (further : Bool) :
    (stored S further).item = (if further then 1 else 0) ∧
    (stored S further).lo = (if further then S.columnsFirst else 0) ∧
    (stored S further).count = (if further then S.columnsFurther else S.columnsFirst) := by
  cases further <;> exact ⟨rfl, rfl, rfl⟩

theorem stored_shape_salt (S : OnBytes.Params.LinkShape) (further : Bool) :
    (stored S further).sh = S.table.tree ∧
      (stored S further).salt = S.table.saltBytes := ⟨rfl, rfl⟩

/-- RC-1 §5b, specialized independently to either LINK table. The root and
forest premises remain inside StoredRead, rather than a descriptor equality. -/
theorem stored_read_facts (S : OnBytes.Params.LinkShape) (further : Bool)
    (cfg statement root : ByteArray) (dr : Fmt.Drawn) {N : Nat}
    (sl : Vector (ColCells (stored S further).sh.W (F P)) N)
    (salts : Fin N → ByteArray)
    (msg : RoundChannel.OpenMsgOf N (stored S further).sh.a (F P))
    (h : RoundChannel.StoredRead cfg statement root (stored S further) dr sl salts msg) :
    (colsOf sl.toList).map RoundChannel.colShape = RoundChannel.storedWant (stored S further) dr ∧
      ∀ x, x ∈ Fmt.listOf ((Fmt.partOf (stored S further) dr.poss).map
          (· % 2 ^ (stored S further).sh.a)) ↔
        ∃ j : Fin N, Merkle.GridRow.posN msg.base.b[j] = x :=
  ⟨RoundChannel.storedMatch cfg statement root _ dr sl salts msg h,
    RoundChannel.storedIdx cfg statement root _ dr sl salts msg h⟩

/-- LINK owes two groups in descriptor order, even if either has no positions. -/
theorem stored_groups (ft : Nat) (S : OnBytes.Params.LinkShape)
    (d : Fmt.DeclaredRound) (dr : Fmt.Drawn)
    (hs : d.stored = readsAtLink S) (ho : d.opens = []) :
    VerifiableInference.Desc.groupsOf ft [d] [dr] =
      [RoundChannel.storedWant (stored S false) dr,
       RoundChannel.storedWant (stored S true) dr] := by
  rw [RoundChannel.groupsCons, RoundChannel.storedGroups, hs, readsAtLink_eq, ho]
  rfl

/-- Shape facts from the two independent StoredRead proofs discharge the full
column match; no column can be omitted or moved into the other table's group. -/
theorem stored_colsMatch (ft : Nat) (S : OnBytes.Params.LinkShape)
    (d : Fmt.DeclaredRound) (r : Fmt.RoundView)
    (cs0 cs1 : List VerifiableInference.Desc.OpenedColumn)
    (hs : d.stored = readsAtLink S) (ho : d.opens = [])
    (h0 : cs0.map RoundChannel.colShape = RoundChannel.storedWant (stored S false) r.drawn)
    (h1 : cs1.map RoundChannel.colShape = RoundChannel.storedWant (stored S true) r.drawn) :
    RoundChannel.ColsMatch ft [d] [r] (cs0 ++ cs1) := by
  change (cs0 ++ cs1).map RoundChannel.colShape =
    (VerifiableInference.Desc.groupsOf ft [d] [r.drawn]).flatMap id
  rw [stored_groups ft S d r.drawn hs ho, List.map_append, h0, h1]
  simp

/-- Preserve the complete words and the two group boundaries, including empty
groups. Repeated draws may share a first-match column within their own table. -/
theorem stored_groupedCols (ft : Nat) (S : OnBytes.Params.LinkShape)
    (d : Fmt.DeclaredRound) (r : Fmt.RoundView)
    (cs0 cs1 : List VerifiableInference.Desc.OpenedColumn)
    (hs : d.stored = readsAtLink S) (ho : d.opens = [])
    (h0 : cs0.map RoundChannel.colShape = RoundChannel.storedWant (stored S false) r.drawn)
    (h1 : cs1.map RoundChannel.colShape = RoundChannel.storedWant (stored S true) r.drawn) :
    RoundChannel.groupedCols ft [d] [r] (cs0 ++ cs1) =
      [cs0.map (fun c => (c.2.1, c.2.2)), cs1.map (fun c => (c.2.1, c.2.2))] := by
  have hn0 : cs0.length = (RoundChannel.storedWant (stored S false) r.drawn).length := by
    simpa only [List.length_map] using congrArg List.length h0
  have hn1 : cs1.length = (RoundChannel.storedWant (stored S true) r.drawn).length := by
    simpa only [List.length_map] using congrArg List.length h1
  change VerifiableInference.Desc.regroup
    ((VerifiableInference.Desc.groupsOf ft [d] [r.drawn]).map (·.length)) (cs0 ++ cs1) = _
  rw [stored_groups ft S d r.drawn hs ho]
  simp [← hn0, ← hn1, VerifiableInference.Desc.regroup]

def positions (p : Par15) (r : Fmt.RoundView) (further : Bool) : List Nat :=
  let q := r.drawn.poss.map (· % 2 ^ p.S.table.code.logN)
  if further then (q.drop p.S.columnsFirst).take p.S.columnsFurther
  else q.take p.S.columnsFirst

/-- The record rows use exactly their stored descriptor's draw slice. Mapping
before taking a slice agrees with RC-1's slice followed by modular reduction. -/
theorem positions_eq_stored (p : Par15) (r : Fmt.RoundView) (further : Bool) :
    positions p r further = (Fmt.partOf (stored p.S further) r.drawn.poss).map
      (· % 2 ^ (stored p.S further).sh.a) := by
  cases further <;>
    simp [positions, stored, K14Loc.readsAt, Fmt.partOf, OnBytes.Params.LinkShape.side,
      OnBytes.Params.IndexShape.tree, List.map_take, List.map_drop]

def rows (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) : List Row :=
  qs.map fun x => K14Loc.rowAt (p.S.side further p.samples) x (weights d.loc)
    ((cols.lookup x).getD []).toArray o

def nextOne (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) : St :=
  K14Loc.appendRows d.loc.g (rows p d further qs cols o) d

structure Bindings {k m : Nat} (d : St) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (i : K14Loc.Inputs k m (F P)) : Prop where
  draws : qs.length = m
  gamma_length : d.loc.gamma.length = k
  gamma_values : ∀ t, toE (i.gamma.toList.getD t ⟨0, 0, 0⟩) = readL d.loc.gamma t
  columns : ∀ j : Fin m, ∃ c : List UInt64,
    cols.lookup (qs[j.val]'(by rw [draws]; exact j.isLt)) = some c ∧
      2 ^ k ≤ c.length ∧ ∀ t : Fin (2 ^ k), i.columns[j][t] = toF (c.getD t.val 0)

/-- PX-R's actual record predicates, at the current statement. -/
structure RecordOk (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) : Prop where
  group : ok (rowsL d.st d.loc.g) = true
  rows : K14Loc.RowGuards d.loc.g (rows p d further qs cols o) d

theorem locOne_rows {k m : Nat} (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) (i : K14Loc.Inputs k m (F P))
    (hb : Bindings d qs cols i) :
    locOne p d further qs cols o = addRowsP d d.loc.g (rows p d further qs cols o) := by
  have hm : qs.mapM (fun x => do
      Desc.K14.locX (p.S.side further p.samples) x (weights d.loc)
        (← cols.lookup x).toArray o) = some (rows p d further qs cols o) := by
    apply K14Loc.mapM_some
    intro x hx
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hx
    have hjm : j < m := by simpa [hb.draws] using hj
    obtain ⟨c, hc, hn, _⟩ := hb.columns ⟨j, hjm⟩
    have hc' : cols.lookup x = some c := by simpa [he] using hc
    have hw : (weights d.loc).size ≤ c.toArray.size := by
      simpa [weights, OnBytes.Slice.size_eqTable, hb.gamma_length] using hn
    simpa [hc'] using K14Loc.locX_rowAt (p.S.side further p.samples) x
      (weights d.loc) c.toArray o hw
  change (qs.mapM (fun x => do
    Desc.K14.locX (p.S.side further p.samples) x (weights d.loc)
      (← cols.lookup x).toArray o)).bind (fun rs => addRowsP d d.loc.g rs) = _
  rw [hm]
  rfl

theorem targets_of_spec {k m : Nat} (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) (i : K14Loc.Inputs k m (F P))
    (out : Vector (Ext (F P)) m) (hb : Bindings d qs cols i) (hs : K14Loc.Spec i out)
    (j : Fin m) :
    readE ((rows p d further qs cols o)[j.val]'(by
      simp [rows, hb.draws])).target = toE out[j] := by
  obtain ⟨c, hc, hn, hv⟩ := hb.columns j
  have hw : (weights d.loc).size = 2 ^ k := by
    simp [weights, OnBytes.Slice.size_eqTable, hb.gamma_length]
  simp only [rows, List.getElem_map, hc, Option.getD_some]
  rw [K14Loc.rowAt_target _ _ _ _ _ (by simpa [hw] using hn), hw, hs j]
  rw [← List.map_coe_finRange_eq_range (n := 2 ^ k), List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have ht : readV (weights d.loc) t.val =
      OnBytes.Slice.eqW k (fun a => toE (i.gamma.toList.getD a ⟨0, 0, 0⟩)) t.val := by
    simp only [weights, OnBytes.Slice.readV_eqTable, hb.gamma_length, if_pos t.isLt]
    congr 1
    exact (funext hb.gamma_values).symm
  simpa [Function.comp_apply, ht] using
    congrArg (· • OnBytes.Slice.eqW k
      (fun a => toE (i.gamma.toList.getD a ⟨0, 0, 0⟩)) t.val) (hv t).symm

theorem locOne_of_spec {k m : Nat} (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) (i : K14Loc.Inputs k m (F P))
    (out : Vector (Ext (F P)) m) (hb : Bindings d qs cols i) (hs : K14Loc.Spec i out)
    (hr : RecordOk p d further qs cols o) :
    locOne p d further qs cols o = some (nextOne p d further qs cols o) ∧
      ∀ j : Fin m, readE ((rows p d further qs cols o)[j.val]'(by
        simp [rows, hb.draws])).target = toE out[j] := by
  exact ⟨(locOne_rows p d further qs cols o i hb).trans
    (K14Loc.addRowsP_eq _ _ _ hr.group hr.rows), targets_of_spec p d further qs cols o i out hb hs⟩

theorem locOne_of_circuit (k m : Nat) (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) (hr : RecordOk p d further qs cols o) :
    Soundness (F P) (K14Loc.main k m) (Bindings d qs cols)
      (fun _ out => locOne p d further qs cols o = some (nextOne p d further qs cols o) ∧
        (rows p d further qs cols o).map (fun row => readE row.target) = out.toList.map toE) := by
  intro offset env iv i hi hb hh
  obtain ⟨hs, hreq⟩ := K14Loc.soundness k m offset env iv i hi trivial hh
  obtain ⟨hl, ht⟩ := locOne_of_spec p d further qs cols o i _ hb hs hr
  refine ⟨⟨hl, ?_⟩, hreq⟩
  apply List.ext_getElem
  · simp [rows, hb.draws]
  · intro j hj hj'
    have hjm : j < m := by simpa using hj'
    simpa using ht ⟨j, hjm⟩

theorem nextOne_frame (p : Par15) (d : St) (further : Bool) (qs : List Nat)
    (cols : List (Nat × List UInt64)) (o : FoldedRow) :
    (nextOne p d further qs cols o).loc = d.loc ∧
    (nextOne p d further qs cols o).book = d.book ∧
    (nextOne p d further qs cols o).roots = d.roots ∧
    (nextOne p d further qs cols o).opened = d.opened :=
  K14Loc.appendRows_frame _ _ _

def next (p : Par15) (d : St) (r : Fmt.RoundView)
    (cs0 cs1 : List (Nat × List UInt64)) : St :=
  nextOne p (nextOne p d false (positions p r false) cs0 d.loc.o0)
    true (positions p r true) cs1 d.loc.o1

theorem link_of_specs {k m0 m1 : Nat} (p : Par15) (d : St) (r : Fmt.RoundView)
    (cs0 cs1 : List (Nat × List UInt64))
    (i0 : K14Loc.Inputs k m0 (F P)) (out0 : Vector (Ext (F P)) m0)
    (i1 : K14Loc.Inputs k m1 (F P)) (out1 : Vector (Ext (F P)) m1)
    (hb0 : Bindings d (positions p r false) cs0 i0) (hs0 : K14Loc.Spec i0 out0)
    (hr0 : RecordOk p d false (positions p r false) cs0 d.loc.o0)
    (hb1 : Bindings (nextOne p d false (positions p r false) cs0 d.loc.o0)
      (positions p r true) cs1 i1) (hs1 : K14Loc.Spec i1 out1)
    (hr1 : RecordOk p (nextOne p d false (positions p r false) cs0 d.loc.o0)
      true (positions p r true) cs1 d.loc.o1) :
    link p d [r] [cs0, cs1] = some (next p d r cs0 cs1) := by
  have h0 := (locOne_of_spec p d false (positions p r false) cs0 d.loc.o0 i0 out0 hb0 hs0 hr0).1
  have h1 := (locOne_of_spec p (nextOne p d false (positions p r false) cs0 d.loc.o0)
    true (positions p r true) cs1 d.loc.o1 i1 out1 hb1 hs1 hr1).1
  have hf := (nextOne_frame p d false (positions p r false) cs0 d.loc.o0).1
  change (locOne p d false (positions p r false) cs0 d.loc.o0).bind _ = _
  rw [h0]
  simpa only [Option.bind_some, hf, next] using h1

theorem link_wrong_groups (p : Par15) (d : St) (r : Fmt.RoundView)
    (cs : List (Nat × List UInt64)) : link p d [r] [cs] = none := rfl

end FlashVerify.Lane.Prox.K15Link
