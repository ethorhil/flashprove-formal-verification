import FlashVerify.Field.DotConst
import FlashVerify.Lane.Prox.K14Exists
import Johnson.Desc.K14.Law.Condition

/-!
# K14-2: LOC, and the column fold shared with K15

The arithmetic computes all equality weights once and folds every opened column.
Generator rows are upstream recipes (no coefficient cells): their exact structure is
retained, and their targets are represented by the circuit's outputs. Positions and
columns must be bound to the round/forest channels; row admission is an explicit
state invariant. Repeated draws produce repeated rows, using the same first-match
lookup in the opened columns as `Desc.K14.loc`.
-/

namespace FlashVerify.Lane.Prox.K14Loc

open FlashVerify.E3
open OnBytes.Slice (readE readV readL toF withRow)
open VerifiableInference.Desc.Ground

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Column (n : Nat) (F : Type) where
  weights : Vector (Ext F) n
  values : Vector F n
deriving ProvableStruct

def columnExpr (n : Nat) (i : Var (Column n) (F P)) : Var Ext (F P) :=
  ⟨exprSum ((List.finRange n).map fun j => i.values[j] * i.weights[j].c0),
   exprSum ((List.finRange n).map fun j => i.values[j] * i.weights[j].c1),
   exprSum ((List.finRange n).map fun j => i.values[j] * i.weights[j].c2)⟩

def columnMain (n : Nat) (i : Var (Column n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  witnessEq (columnExpr n i)

instance columnElaborated (n : Nat) :
    ElaboratedCircuit (F P) (Column n) Ext (columnMain n) := by elaborate_circuit

def ColumnSpec {n : Nat} (i : Column n (F P)) (o : Ext (F P)) : Prop :=
  toE o = ((List.finRange n).map fun j => i.values[j] • toE i.weights[j]).sum

theorem column_soundness (n : Nat) :
    Soundness (F P) (columnMain n) (fun _ => True) ColumnSpec := by
  circuit_proof_start [columnMain, witnessEq, columnExpr]
  obtain ⟨hw, hv⟩ := h_input
  obtain ⟨h0, h1, h2⟩ := h_holds
  have he (j : Fin n) : ProvableStruct.eval env input_var_weights[j.val] = input_weights[j.val] := by
    rw [← hw, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  have hc (j : Fin n) : Expression.eval env input_var_values[j.val] = input_values[j.val] := by
    rw [← hv, Vector.getElem_map]
  apply Code.Cubic.ext
  · simp only [toE, sum_c0, Code.Cubic.smul_c0]
    rw [h0, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    have h := congrArg Ext.c0 (he j)
    simp only [Function.comp_apply, circuit_norm, hc j]
    exact congrArg (input_values[j] * ·) h
  · simp only [toE, sum_c1, Code.Cubic.smul_c1]
    rw [h1, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    have h := congrArg Ext.c1 (he j)
    simp only [Function.comp_apply, circuit_norm, hc j]
    exact congrArg (input_values[j] * ·) h
  · simp only [toE, sum_c2, Code.Cubic.smul_c2]
    rw [h2, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    have h := congrArg Ext.c2 (he j)
    simp only [Function.comp_apply, circuit_norm, hc j]
    exact congrArg (input_values[j] * ·) h

theorem column_completeness (n : Nat) :
    Completeness (F P) (columnMain n) (fun _ => True) := by
  circuit_proof_start [columnMain, witnessEq, columnExpr]
  simp_all

/-- Reusable K14/K15 column arithmetic, with variable base-field symbols. -/
def locX (n : Nat) : FormalCircuit (F P) (Column n) Ext where
  main := columnMain n
  Spec := ColumnSpec
  soundness := column_soundness n
  completeness := column_completeness n

abbrev Symbols (n : Nat) (F : Type) := Vector F n

structure InputsRaw (k n m : Nat) (F : Type) where
  gamma : Vector (Ext F) k
  columns : Vector (Symbols n F) m
deriving ProvableStruct

abbrev Inputs (k m : Nat) := InputsRaw k (2 ^ k) m

def main (k m : Nat) (i : Var (Inputs k m) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext m) (F P)) := do
  let w ← EqTable k i.gamma
  Circuit.map i.columns fun c => locX (2 ^ k) ⟨w, c⟩

instance elaborated (k m : Nat) :
    ElaboratedCircuit (F P) (Inputs k m) (ProvableVector Ext m) (main k m) := by
  elaborate_circuit

def Spec {k m : Nat} (i : Inputs k m (F P)) (o : Vector (Ext (F P)) m) : Prop :=
  ∀ j : Fin m, toE o[j] = ((List.finRange (2 ^ k)).map fun t =>
    i.columns[j][t] • OnBytes.Slice.eqW k
      (fun a => toE (i.gamma.toList.getD a ⟨0, 0, 0⟩)) t.val).sum

theorem soundness (k m : Nat) :
    Soundness (F P) (main k m) (fun _ => True) Spec := by
  circuit_proof_start [main, locX, ColumnSpec]
  obtain ⟨hg, hc⟩ := h_input
  obtain ⟨hw, ho⟩ := h_holds
  have hW := eqTable_spec k (hw ((eqTableP k).2.1 _))
  refine ⟨?_, Or.inr ((eqTableP k).2.1 _)⟩
  intro j
  have hj := ho j
  simp only [circuit_norm, explicit_provable_type, EqTable, FormalCircuitBase.localLength] at hj
  simp only [eval_vector, Vector.getElem_map, Vector.getElem_mapIdx,
    circuit_norm, explicit_provable_type]
  refine hj.trans ?_
  congr 1; apply List.map_congr_left; intro t _
  have hC : eval env input_var_columns[j.val] = input_columns[j.val] := by
    rw [← hc, eval_vector, Vector.getElem_map]
  have ht := congrArg (fun v : Symbols (2 ^ k) (F P) => v[t.val]) hC
  exact congrArg₂ (· • ·) (by simpa [circuit_norm] using ht) (hW t.val t.isLt)

theorem completeness (k m : Nat) :
    Completeness (F P) (main k m) (fun _ => True) := by
  circuit_proof_start [main, locX]
  exact (eqTableP k).2.1 _

def circuit (k m : Nat) : FormalCircuit (F P) (Inputs k m) (ProvableVector Ext m) where
  main := main k m
  requirementsChannelsLawful := by
    simp [main, locX, circuit_norm, EqTable, (eqTableP k).2.2.2]
  Spec := Spec
  soundness := soundness k m
  completeness := completeness k m

/-! Stored-read descriptors are shared with K15, which selects two disjoint slices. -/

def readsAt (S : OnBytes.Params.FoldeqShape) (item lo : Nat) : Fmt.Stored :=
  ⟨S.index.tree, S.index.saltBytes, item, lo, S.columns⟩

abbrev readsAtLoc := Desc.K14.readsAtLoc

theorem readsAtLoc_eq (S : OnBytes.Params.FoldeqShape) (item : Nat) :
    readsAtLoc S item = readsAt S item 0 := rfl

theorem readsAt_part (S : OnBytes.Params.FoldeqShape) (item lo : Nat) (xs : List Nat) :
    Fmt.partOf (readsAt S item lo) xs = (xs.drop lo).take S.columns := rfl

theorem readsAtLoc_all (S : OnBytes.Params.FoldeqShape) (item : Nat) (xs : List Nat)
    (h : xs.length = S.columns) : Fmt.partOf (readsAtLoc S item) xs = xs := by
  simp [Desc.K14.readsAtLoc, Fmt.partOf, ← h]

/-- The optional lookup fold is total when each requested symbol and weight is present. -/
theorem fold_read (w : Array OnBytes.E) (c : Array UInt64) (rs : List Nat)
    (a : OnBytes.E) (h : ∀ r ∈ rs, r < w.size ∧ r < c.size) :
    ((rs.foldlM (fun s r => do
      pure (OnBytes.maddS s (← c[r]?) (← w[r]?))) a).map readE) =
      some (readE a + (rs.map fun r => toF (c.getD r 0) • readV w r).sum) := by
  induction rs generalizing a with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hw, hc⟩ := h r (by simp)
    simp only [List.foldlM_cons, Array.getElem?_eq_getElem hc,
      Array.getElem?_eq_getElem hw, bind, Option.bind, pure]
    exact (ih _ (fun t ht => h t (by simp [ht]))).trans (by
      simp [OnBytes.Slice.readE_maddS, readV, Array.getD, hw, hc, add_assoc])

/-- An exact upstream generator recipe, with its actual word target. -/
def rowAt (S : OnBytes.Params.FoldeqShape) (x : Nat) (w : Array OnBytes.E)
    (c : Array UInt64) (u : OnBytes.FoldedRow) : OnBytes.Row :=
  (Desc.K14.locX S x w c u).getD {}

theorem locX_rowAt (S : OnBytes.Params.FoldeqShape) (x : Nat) (w : Array OnBytes.E)
    (c : Array UInt64) (u : OnBytes.FoldedRow) (hc : w.size ≤ c.size) :
    Desc.K14.locX S x w c u = some (rowAt S x w c u) := by
  obtain ⟨row, hr⟩ := K14Exists.locX_some S x w c u hc
  simp [rowAt, hr]

theorem rowAt_target (S : OnBytes.Params.FoldeqShape) (x : Nat) (w : Array OnBytes.E)
    (c : Array UInt64) (u : OnBytes.FoldedRow) (hc : w.size ≤ c.size) :
    readE (rowAt S x w c u).target =
      ((List.range w.size).map fun t => toF (c.getD t 0) • readV w t).sum := by
  obtain ⟨A, tail, s, _, _, hs, hr⟩ :=
    Desc.K14.Law.locX_inv S x w c u _ (locX_rowAt S x w c u hc)
  have hf := fold_read w c (List.range w.size) OnBytes.zeroE (by
    intro r hr
    exact ⟨List.mem_range.mp hr, lt_of_lt_of_le (List.mem_range.mp hr) hc⟩)
  rw [hs] at hf
  simpa [hr, OnBytes.Slice.readE_zero] using Option.some.inj hf

/-- Field bindings alone suffice; arbitrary noncanonical upstream words are allowed. -/
theorem locX_of_spec {n : Nat} (S : OnBytes.Params.FoldeqShape) (x : Nat)
    (w : Array OnBytes.E) (c : Array UInt64) (u : OnBytes.FoldedRow)
    (i : Column n (F P)) (o : Ext (F P)) (hn : w.size = n) (hc : n ≤ c.size)
    (hw : ∀ t : Fin n, toE i.weights[t] = readV w t.val)
    (hv : ∀ t : Fin n, i.values[t] = toF (c.getD t.val 0))
    (hs : ColumnSpec i o) :
    Desc.K14.locX S x w c u = some (rowAt S x w c u) ∧
      readE (rowAt S x w c u).target = toE o := by
  refine ⟨locX_rowAt S x w c u (by omega), ?_⟩
  rw [rowAt_target S x w c u (by omega), hn, hs]
  rw [← List.map_coe_finRange_eq_range (n := n), List.map_map]
  congr 1; apply List.map_congr_left; intro t _
  simpa only [Function.comp_apply] using
    (congrArg₂ (· • ·) (hv t) (hw t)).symm

/-- K14 uses residues, without sorting or removing repeated draws. -/
def positions (p : Desc.Plain.Par) (r : Fmt.RoundView) : List Nat :=
  r.drawn.poss.map (· % 2 ^ p.S.fold.index.code.logN)

def rows (p : Desc.Plain.Par) (d : Desc.K14.St) (r : Fmt.RoundView)
    (cols : List (Nat × List UInt64)) : List OnBytes.Row :=
  (positions p r).map fun x => rowAt p.S.fold x (Desc.K14.weights p.S d.loc)
    ((cols.lookup x).getD []).toArray d.loc.oU

theorem rows_length (p : Desc.Plain.Par) (d : Desc.K14.St) (r : Fmt.RoundView)
    (cols : List (Nat × List UInt64)) : (rows p d r cols).length = r.drawn.poss.length := by
  simp [rows, positions]

/-- Bindings supplied by the incoming state, round and stored-forest channels.
`lookup` is first-match, so duplicate draws cannot be bound to inconsistent columns. -/
structure Bindings {k m : Nat} (p : Desc.Plain.Par) (d : Desc.K14.St)
    (r : Fmt.RoundView) (cols : List (Nat × List UInt64)) (i : Inputs k m (F P)) : Prop where
  draws : r.drawn.poss.length = m
  planned : m = p.S.fold.columns
  gamma_length : (Desc.K14.gamma p.S d.loc).length = k
  gamma_values : ∀ t, toE (i.gamma.toList.getD t ⟨0, 0, 0⟩) =
    readL (Desc.K14.gamma p.S d.loc) t
  columns : ∀ j : Fin m, ∃ c : List UInt64,
    cols.lookup ((positions p r)[j.val]'(by simp [positions, draws])) = some c ∧
      2 ^ k ≤ c.length ∧ ∀ t : Fin (2 ^ k), i.columns[j][t] = toF (c.getD t.val 0)

theorem bindings_lookup {k m : Nat} {p : Desc.Plain.Par} {d : Desc.K14.St}
    {r : Fmt.RoundView} {cols : List (Nat × List UInt64)} {i : Inputs k m (F P)}
    (h : Bindings p d r cols i) (x : Nat) (hx : x ∈ positions p r) :
    ∃ c, cols.lookup x = some c ∧ (Desc.K14.weights p.S d.loc).size ≤ c.length := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hx
  have hjm : j < m := by simpa [positions, h.draws] using hj
  obtain ⟨c, hc, hn, _⟩ := h.columns ⟨j, hjm⟩
  refine ⟨c, ?_, ?_⟩
  · simpa [he] using hc
  · simpa [Desc.K14.weights, OnBytes.Slice.size_eqTable, h.gamma_length] using hn

theorem mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- The entire row list is produced, in draw order, by the actual upstream `locX`. -/
theorem loc_rows {k m : Nat} {p : Desc.Plain.Par} {d : Desc.K14.St}
    {r : Fmt.RoundView} {cols : List (Nat × List UInt64)} {i : Inputs k m (F P)}
    (h : Bindings p d r cols i) :
    Desc.K14.loc p d [r] [cols] = addRowsP d d.loc.gU (rows p d r cols) := by
  have hm : (positions p r).mapM (fun x => do
      Desc.K14.locX p.S.fold x (Desc.K14.weights p.S d.loc)
        (← cols.lookup x).toArray d.loc.oU) = some (rows p d r cols) := by
    apply mapM_some
    intro x hx
    obtain ⟨c, hc, hn⟩ := bindings_lookup h x hx
    simpa [hc] using locX_rowAt p.S.fold x (Desc.K14.weights p.S d.loc)
      c.toArray d.loc.oU (by simpa using hn)
  change ((positions p r).mapM (fun x => do
    Desc.K14.locX p.S.fold x (Desc.K14.weights p.S d.loc)
      (← cols.lookup x).toArray d.loc.oU)).bind
        (fun rs => addRowsP d d.loc.gU rs) = _
  rw [hm]
  rfl

/-- Every appended target is exactly the corresponding circuit result in the field. -/
theorem targets_of_spec {k m : Nat} {p : Desc.Plain.Par} {d : Desc.K14.St}
    {r : Fmt.RoundView} {cols : List (Nat × List UInt64)} {i : Inputs k m (F P)}
    {o : Vector (Ext (F P)) m} (h : Bindings p d r cols i) (hs : Spec i o)
    (j : Fin m) :
    readE ((rows p d r cols)[j.val]'(by rw [rows_length, h.draws]; exact j.isLt)).target =
      toE o[j] := by
  obtain ⟨c, hc, hn, hv⟩ := h.columns j
  have hw : (Desc.K14.weights p.S d.loc).size = 2 ^ k := by
    simp [Desc.K14.weights, OnBytes.Slice.size_eqTable, h.gamma_length]
  simp only [rows, List.getElem_map, hc, Option.getD_some]
  rw [rowAt_target _ _ _ _ _ (by simpa [hw] using hn), hw, hs j]
  rw [← List.map_coe_finRange_eq_range (n := 2 ^ k), List.map_map]
  congr 1; apply List.map_congr_left; intro t _
  have ht : readV (Desc.K14.weights p.S d.loc) t.val =
      OnBytes.Slice.eqW k (fun a => toE (i.gamma.toList.getD a ⟨0, 0, 0⟩)) t.val := by
    simp only [Desc.K14.weights, OnBytes.Slice.readV_eqTable, h.gamma_length,
      if_pos t.isLt]
    congr 1
    exact (funext h.gamma_values).symm
  simpa [Function.comp_apply, ht] using
    congrArg (· • OnBytes.Slice.eqW k
      (fun a => toE (i.gamma.toList.getD a ⟨0, 0, 0⟩)) t.val) (hv t).symm

/-- Exact state update: only the statement changes, by the upstream row appender. -/
def appendRows {L : Type} (g : Nat) : List OnBytes.Row → Desc.Plain.DState L → Desc.Plain.DState L
  | [], d => d
  | row :: rs, d => appendRows g rs { d with st := withRow d.st g row }

/-- The row-admission clauses at the actual successive states; no acceptance premise. -/
def RowGuards {L : Type} (g : Nat) : List OnBytes.Row → Desc.Plain.DState L → Prop
  | [], _ => True
  | row :: rs, d => ok (rowL d.st g row) = true ∧
      RowGuards g rs { d with st := withRow d.st g row }

theorem addRowsFrom_eq {L : Type} (g : Nat) (rs : List OnBytes.Row)
    (d : Desc.Plain.DState L) (h : RowGuards g rs d) :
    addRowsFrom g rs d = some (appendRows g rs d) := by
  induction rs generalizing d with
  | nil => rfl
  | cons row rs ih =>
    simp only [RowGuards] at h
    simp [addRowsFrom, addRowP, h.1, appendRows, ih _ h.2]

theorem addRowsP_eq {L : Type} (g : Nat) (rs : List OnBytes.Row)
    (d : Desc.Plain.DState L) (hgroup : ok (rowsL d.st g) = true)
    (hrows : RowGuards g rs d) : addRowsP d g rs = some (appendRows g rs d) := by
  simp [addRowsP, hgroup, addRowsFrom_eq g rs d hrows]

def next (p : Desc.Plain.Par) (d : Desc.K14.St) (r : Fmt.RoundView)
    (cols : List (Nat × List UInt64)) : Desc.K14.St :=
  appendRows d.loc.gU (rows p d r cols) d

theorem appendRows_frame {L : Type} (g : Nat) (rs : List OnBytes.Row)
    (d : Desc.Plain.DState L) :
    (appendRows g rs d).loc = d.loc ∧ (appendRows g rs d).book = d.book ∧
      (appendRows g rs d).roots = d.roots ∧ (appendRows g rs d).opened = d.opened := by
  induction rs generalizing d with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons row rs ih => exact ih { d with st := withRow d.st g row }

/-- Conditional refinement to `Text.loc`, with every appended row target represented. -/
theorem loc_of_spec {k m : Nat} (p : Desc.Plain.Par) (d : Desc.K14.St)
    (r : Fmt.RoundView) (cols : List (Nat × List UInt64))
    (i : Inputs k m (F P)) (o : Vector (Ext (F P)) m)
    (hb : Bindings p d r cols i) (hs : Spec i o)
    (hg : ok (rowsL d.st d.loc.gU) = true)
    (hr : RowGuards d.loc.gU (rows p d r cols) d) :
    Desc.K14.loc p d [r] [cols] = some (next p d r cols) ∧
      ∀ j : Fin m, readE ((rows p d r cols)[j.val]'(by
        rw [rows_length, hb.draws]; exact j.isLt)).target = toE o[j] := by
  exact ⟨(loc_rows hb).trans (addRowsP_eq _ _ _ hg hr), targets_of_spec hb hs⟩

theorem loc_of_circuit (k m : Nat) (p : Desc.Plain.Par) (d : Desc.K14.St)
    (r : Fmt.RoundView) (cols : List (Nat × List UInt64))
    (hg : ok (rowsL d.st d.loc.gU) = true)
    (hr : RowGuards d.loc.gU (rows p d r cols) d) :
    Soundness (F P) (main k m) (Bindings p d r cols)
      (fun _ o => Desc.K14.loc p d [r] [cols] = some (next p d r cols) ∧
        (rows p d r cols).map (fun row => readE row.target) = o.toList.map toE) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hreq⟩ := soundness k m offset env input_var input hi trivial hh
  obtain ⟨hl, ht⟩ := loc_of_spec p d r cols input _ hb hs hg hr
  refine ⟨⟨hl, ?_⟩, hreq⟩
  apply List.ext_getElem
  · simp [rows_length, hb.draws]
  · intro j hj hj'
    have hjm : j < m := by simpa using hj'
    simpa using ht ⟨j, hjm⟩

end FlashVerify.Lane.Prox.K14Loc
