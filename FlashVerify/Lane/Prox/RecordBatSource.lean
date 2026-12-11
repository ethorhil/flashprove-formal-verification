import FlashVerify.Lane.Prox.RecordBatRows
import FlashVerify.Lane.Prox.RecordGroup

/-! BAT's run array as a fixed wiring of carried source cells.

The carried state is the front encoding with one more cell block: the
payload of every oracle's sample rows (`Samples`). The run array handed to
the per-row checker is then a projection of these cells, in upstream
`runRows` order: the group's plain rows, every member's sample rows, the
group's generator rows. The projection depends only on fixed metadata
(`Meta`): the selected group, its row count, row kinds, member list and every
oracle's sample count. `lockCheck` constrains the carried metadata cells to
equal that layout, so the order and every coefficient of the run array follow
from constraints and the state's cell representation. There is no raw
run-array equation, and no row or batch predicate is assumed. Varying
metadata needs a different layout; that is the same fixed-metadata boundary
as `rowLCircuit`. -/
namespace FlashVerify.Lane.Prox.RecordBatSource
open FlashVerify.E3 PartState Record RecordFront RecordExecution
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Sample-row payload cells: a fixed capacity of rows for every oracle. -/
abbrev Samples (w : FrontSize) (cap : Nat) := Vector (Vector (RowCells w.row (F P)) cap) w.oracles

/-- An oracle whose sample-row payloads are decoded from cells. Targets are
not read by BAT's row checks and stay framed. -/
def sampleOracle {r : RowSize} {cap : Nat} (f : OnBytes.Oracle)
    (xs : Vector (RowCells r (F P)) cap) : OnBytes.Oracle :=
  { f with sampleRows := Array.ofFn fun k : Fin cap =>
      { rowAbs xs[k] with target := (f.sampleRows.getD k.val default).target } }

def sampleOracles {w : FrontSize} {cap : Nat} (frame : T12) (samples : Samples w cap) :
    Array OnBytes.Oracle :=
  Array.ofFn fun o : Fin w.oracles => sampleOracle (frame.st.oracles.getD o.val default) samples[o]

def withSamples {w : FrontSize} {cap : Nat} (frame : T12) (samples : Samples w cap) : T12 :=
  { frame with st := { frame.st with oracles := sampleOracles frame samples } }

/-- The carried state: front cells plus sample-row payload cells. The front
reads the sample counts; the payloads come from `samples`, not the frame. -/
def abs {w : FrontSize} {cap : Nat} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (samples : Samples w cap) : T12 :=
  frontAbs codes (withSamples frame samples) x

/-- Run metadata: group index, row count, member count, row kinds, members
and every oracle's sample count. -/
abbrev Meta (w : FrontSize) :=
  ProvablePair field (ProvablePair field (ProvablePair field
    (ProvablePair (fields w.rows) (ProvablePair (fields w.members) (fields w.oracles)))))

def metaOf {w : FrontSize} (j : Fin w.groups) (x : FrontCells w (F P)) : Meta w (F P) :=
  (x.group, (x.groups[j].rowCount, (x.groups[j].memberCount,
    (x.groups[j].rows.map (·.kind), (x.groups[j].members, x.oracles.map (·.sampleCount))))))

/-- Constraints: the carried run metadata equals the fixed layout. -/
def lockCheck {w : FrontSize} (layout : Meta w (F P)) : Checked (Meta w) :=
  ⟨lock layout, fun _ _ => trivial⟩

theorem lockCheck_spec {w : FrontSize} (layout i : Meta w (F P)) (d : ProverData (F P))
    (h : (lockCheck layout).circuit.Spec i () d) : i = layout := h

/-- Static conditions on the fixed layout alone. -/
structure Fits {w : FrontSize} (cap : Nat) (j : Fin w.groups) (layout : Meta w (F P)) : Prop where
  group : layout.1.val = j.val
  samples : ∀ o : Fin w.oracles, layout.2.2.2.2.2[o].val ≤ cap

inductive Source (w : FrontSize) (cap : Nat) where
  | row (k : Fin w.rows)
  | sample (o : Fin w.oracles) (k : Fin cap)

def kindOf (x : F P) : OnBytes.RowKind :=
  if x = 1 then .sample else if x = 2 then .generator else .plain

def rowsOf {w : FrontSize} {cap : Nat} (layout : Meta w (F P)) (kind : OnBytes.RowKind) :
    List (Source w cap) :=
  (((List.finRange w.rows).take layout.2.1.val).filter
    fun k => kindOf layout.2.2.2.1[k] == kind).map .row

def samplesOf {w : FrontSize} {cap : Nat} (layout : Meta w (F P)) (o : Fin w.oracles) :
    List (Source w cap) :=
  ((List.finRange cap).take layout.2.2.2.2.2[o].val).map (.sample o)

def memberOracle (no : Nat) (o : F P) : Option (Fin no) :=
  if h : o.val < no then some ⟨o.val, h⟩ else none

/-- The fixed run schedule, in upstream `runRows` order. -/
def schedule {w : FrontSize} {cap : Nat} (layout : Meta w (F P)) : List (Source w cap) :=
  rowsOf layout .plain ++
    ((layout.2.2.2.2.1.toList.take layout.2.2.1.val).filterMap (memberOracle w.oracles)).flatMap
      (samplesOf layout) ++
    rowsOf layout .generator

def sourceRow {w : FrontSize} {cap : Nat} (j : Fin w.groups) (x : FrontCells w (F P))
    (samples : Samples w cap) : Source w cap → RowCells w.row (F P)
  | .row k => x.groups[j].rows[k]
  | .sample o k => samples[o][k]

/-- BAT's row check reads rows with their kind erased. -/
def runRow {r : RowSize} (c : RowCells r (F P)) : RowCells r (F P) := { c with kind := 0 }

def runInputOf {w : FrontSize} {cap : Nat} (codes : OnBytes.Codes) (j : Fin w.groups)
    (x : FrontCells w (F P)) (samples : Samples w cap) (s : Source w cap) :
    RowInput (rowContextSize w codes) w.row (F P) :=
  (rowContextOf codes id x, runRow (sourceRow j x samples s))

/-- The run array: a projection of the carried cells by the fixed schedule. -/
def runInputs {w : FrontSize} {cap : Nat} (codes : OnBytes.Codes) (j : Fin w.groups)
    (x : FrontCells w (F P)) (samples : Samples w cap) (layout : Meta w (F P)) {n : Nat}
    (h : (schedule (cap := cap) layout).length = n) :
    Vector (RowInput (rowContextSize w codes) w.row (F P)) n :=
  ⟨((schedule layout).map (runInputOf codes j x samples)).toArray, by simp [h]⟩

theorem zero_ne_two : (0 : F P) ≠ 2 := by
  intro h
  have hv := congrArg ZMod.val h
  have hv2 : (2 : F P).val = 2 := ZMod.val_ofNat_of_lt (by norm_num [P, Code.pGold_eq])
  rw [ZMod.val_zero, hv2] at hv
  omega

theorem erase_rowAbs {r : RowSize} (c : RowCells r (F P)) (t : OnBytes.E) :
    RecordBatRows.erase { rowAbs c with target := t } = rowAbs (runRow c) := by
  have h1 : (0 : F P) ≠ 1 := zero_ne_one
  simp only [RecordBatRows.erase, rowAbs, runRow, if_neg h1, if_neg zero_ne_two]

theorem rowAbs_kind {r : RowSize} (c : RowCells r (F P)) : (rowAbs c).kind = kindOf c.kind := rfl

theorem take_zipIdx {α β : Type} {n : Nat} (v : Vector α n) (c : Nat) (f : α × Nat → β) :
    (v.toList.take c).zipIdx.map f = ((List.finRange n).take c).map fun k => f (v[k], k.val) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem getElem?_zipIdx_take {α β : Type} {n : Nat} (v : Vector α n) (c k : Nat)
    (f : α × Nat → β) (hk : k < n) :
    ((v.toList.take c).zipIdx.map f).toArray[k]? = if k < c then some (f (v[k], k)) else none := by
  by_cases hc : k < c
  · simp [hc, hk]
  · simp [hc]

theorem foldl_append (f : Nat → Array OnBytes.Row) (l : List Nat) (a : Array OnBytes.Row) :
    (l.foldl (fun a o => a ++ f o) a).toList = a.toList ++ l.flatMap fun o => (f o).toList := by
  induction l generalizing a with
  | nil => simp
  | cons o l ih => simp [List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]

theorem flatMap_members {β : Type} {no : Nat} (l : List (F P)) (F : Nat → List β)
    (G : Fin no → List β) (h : ∀ o ∈ l, ∃ ho : o.val < no, F o.val = G ⟨o.val, ho⟩) :
    (l.map ZMod.val).flatMap F = (l.filterMap (memberOracle no)).flatMap G := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨ho, he⟩ := h o List.mem_cons_self
    have hmo : memberOracle no o = some ⟨o.val, ho⟩ := by simp [memberOracle, ho]
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, hmo, he]
    rw [ih (fun o' hm => h o' (List.mem_cons_of_mem _ hm))]

theorem ofFn_take {β : Type} {cap s : Nat} (hs : s ≤ cap) (g : Fin cap → β) :
    List.ofFn (fun k : Fin s => g ⟨k.val, by omega⟩) = ((List.finRange cap).take s).map g := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h1 h2
    simp

theorem group_of_get {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (j : Fin w.groups) (G : OnBytes.Group)
    (hg : (frontAbs codes frame x).st.groups[j.val]? = some G) :
    G = frontGroupAbs (frame.st.groups.getD j.val default) x.groups[j] := by
  simp only [frontAbs] at hg
  rw [getElem?_zipIdx_take x.groups x.groupCount.val j.val _ j.isLt] at hg
  split_ifs at hg
  exact (Option.some.inj hg).symm

theorem oracle_of_lt {w : FrontSize} {cap : Nat} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (samples : Samples w cap) (o : Nat)
    (h : o < (abs codes frame x samples).st.oracles.size) :
    ∃ ho : o < w.oracles, (abs codes frame x samples).st.oracles[o]? =
      some (frontOracleAbs (sampleOracle (frame.st.oracles.getD o default) samples[o])
        x.oracles[o]) := by
  have hs := frontAbs_oracle_count codes (withSamples frame samples) x
  change o < (frontAbs codes (withSamples frame samples) x).st.oracles.size at h
  rw [hs] at h
  have ho : o < w.oracles := by omega
  have hc : o < x.oracleCount.val := by omega
  refine ⟨ho, ?_⟩
  change (frontAbs codes (withSamples frame samples) x).st.oracles[o]? = _
  simp only [frontAbs]
  rw [getElem?_zipIdx_take x.oracles x.oracleCount.val o _ ho, if_pos hc]
  simp [withSamples, sampleOracles, ho]

theorem sampleRows_erase {w : FrontSize} {r : RowSize} {cap : Nat} (f : OnBytes.Oracle)
    (xs : Vector (RowCells r (F P)) cap) (y : FrontOracleCells w (F P))
    (hs : y.sampleCount.val ≤ cap) :
    (frontOracleAbs (sampleOracle f xs) y).sampleRows.toList.map RecordBatRows.erase =
      ((List.finRange cap).take y.sampleCount.val).map fun k => rowAbs (runRow xs[k]) := by
  rw [← ofFn_take hs]
  simp only [frontOracleAbs, sampleOracle, Array.toList_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  have hk : k.val < cap := by omega
  simp [hk, erase_rowAbs]

theorem groupRows_erase {w : FrontSize} {cap : Nat} (fr : OnBytes.Group) (j : Fin w.groups)
    (x : FrontCells w (F P)) (samples : Samples w cap) (kind : OnBytes.RowKind) :
    ((frontGroupAbs fr x.groups[j]).rows.filter (·.kind == kind)).toList.map RecordBatRows.erase =
      (rowsOf (cap := cap) (metaOf j x) kind).map
        fun s => rowAbs (runRow (sourceRow j x samples s)) := by
  simp only [frontGroupAbs, rowsOf, metaOf, Array.toList_filter,
    take_zipIdx, List.filter_map, List.map_map]
  -- `congr` closes the coefficient maps by `erase_rowAbs`'s defining equation.
  congr 1
  apply List.filter_congr
  intro k _
  simp [rowAbs_kind]

theorem runRows_erase {w : FrontSize} {cap : Nat} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (samples : Samples w cap) (j : Fin w.groups)
    (layout : Meta w (F P)) (fits : Fits cap j layout) (lockEq : metaOf j x = layout)
    (G : OnBytes.Group)
    (hg : (abs codes frame x samples).st.groups[j.val]? = some G)
    (hm : G.members.all (fun o => decide (o < (abs codes frame x samples).st.oracles.size)) = true) :
    (OnBytes.Slice.runRows (abs codes frame x samples).st G).toList.map RecordBatRows.erase =
      (schedule layout).map fun s => rowAbs (runRow (sourceRow j x samples s)) := by
  subst lockEq
  have hG := group_of_get codes (withSamples frame samples) x j G hg
  subst hG
  simp only [OnBytes.Slice.runRows, Array.toList_append, List.map_append, schedule]
  rw [groupRows_erase, groupRows_erase]
  congr 2
  rw [← Array.foldl_toList, foldl_append, List.map_append, List.map_flatMap, List.map_flatMap]
  simp only [List.map_nil, List.nil_append]
  have hmem : (frontGroupAbs ((withSamples frame samples).st.groups.getD j.val default)
      x.groups[j]).members.toList =
      ((metaOf j x).2.2.2.2.1.toList.take (metaOf j x).2.2.1.val).map ZMod.val := by
    simp [frontGroupAbs, metaOf]
  rw [hmem]
  apply flatMap_members
  intro o ho
  have hin : o.val ∈ (frontGroupAbs ((withSamples frame samples).st.groups.getD j.val default)
      x.groups[j]).members := by
    rw [← Array.mem_toList_iff, hmem]
    exact List.mem_map_of_mem ho
  have hlt := Array.all_eq_true_iff_forall_mem.mp hm o.val hin
  simp only [decide_eq_true_eq] at hlt
  obtain ⟨hw, hget⟩ := oracle_of_lt codes frame x samples o.val hlt
  refine ⟨hw, ?_⟩
  rw [hget, Option.map_some, Option.getD_some]
  have hcap := fits.samples ⟨o.val, hw⟩
  simp only [metaOf, Fin.getElem_fin, Vector.getElem_map] at hcap
  rw [sampleRows_erase _ _ _ hcap]
  simp [samplesOf, metaOf, sourceRow, Function.comp_def]

theorem runInputs_get {w : FrontSize} {cap : Nat} (codes : OnBytes.Codes) (j : Fin w.groups)
    (x : FrontCells w (F P)) (samples : Samples w cap) (layout : Meta w (F P)) {n : Nat}
    (h : (schedule (cap := cap) layout).length = n) (k : Fin n) :
    (runInputs codes j x samples layout h)[k] =
      runInputOf codes j x samples ((schedule layout)[k.val]'(by omega)) := by
  simp [runInputs]

/-- The run array read by BAT's row checks is exactly `runRows` of the
carried state, from the lock constraints and the cell representation. -/
theorem reading {w : FrontSize} {cap : Nat} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (codeBounds : RowCodeBounds codes) (frame : T12)
    (x : FrontCells w (F P)) (samples : Samples w cap) (j : Fin w.groups)
    (layout : Meta w (F P)) (fits : Fits cap j layout) (lockEq : metaOf j x = layout)
    {n : Nat} (hlen : (schedule (cap := cap) layout).length = n)
    (t : T12) (G : OnBytes.Group)
    (state : t.st = (abs codes frame x samples).st) (index : t.g = x.group.val)
    (hg : t.st.groups[t.g]? = some G)
    (hm : G.members.all (fun o => decide (o < t.st.oracles.size)) = true) :
    RecordBatRows.Reading (runInputs codes j x samples layout hlen) t G where
  states k := by
    rw [runInputs_get, state]
    exact rowContextOf_abs codes bounds codeBounds (withSamples frame samples) x
  groups k := by
    rw [runInputs_get, index]
    rfl
  rows := by
    have hj : t.g = j.val := by
      rw [index, ← fits.group, ← lockEq]
      rfl
    rw [state, hj] at hg
    rw [state] at hm
    apply Array.toList_inj.mp
    have hr := runRows_erase codes frame x samples j layout fits lockEq G hg hm
    simp only [K12Bat.inputFor, Array.toList_map, state]
    rw [hr]
    simp [runInputs, runInputOf, Function.comp_def]

end FlashVerify.Lane.Prox.RecordBatSource
