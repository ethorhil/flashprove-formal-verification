import FlashVerify.Tables.TableAt
import OnBytes.Model.Look
import OnBytes.Model.LayerLayout

/-!
# The TableAt circuit computes `Forest.tableAt` of the layer layout's calls

`tableAt_of_spec`: for a call with an explicit table (`c.tau = some rows`), the output of
`E3.TableAt k (τ words)` reads as `Forest.tableAt c u` (`OnBytes/Model/Look.lean:283`).
Per call kind of a layer layout (`Lay.callRecord`, `OnBytes/Model/LayerLayout.lean:572`): FL, FS, FC
carry the layout's tables `tauFL`, `tauFS`, `tauFC`; at a layout that `layout` returns these are the
written-out formulas of `layoutBase` (`tables_of_layout`, copied from upstream's
`Meaning.P34.tables_of_layout`, `Johnson/Goal/Meaning/PadScope.lean:85,128`, whose module has a large
unbuilt closure).
-/

namespace FlashVerify.Tables
open OnBytes OnBytes.Model OnBytes.Model.Layer OnBytes.Slice

/-- FlashProve's `eqTab` is the body read in TableAt.lean (the `let` is zeta-reduced). -/
theorem eqTab_eq_body (u : Array E) : eqTab u = eqTabBody u := by
  unfold eqTab eqTabStep eqTabBody; rfl

/-- `Forest.tableAt` with an explicit table is `tableBody`. -/
theorem tableAt_eq_body (c : Call) (rows : Array UInt64) (hτ : c.tau = some rows) (u : Array E) :
    Forest.tableAt c u = tableBody rows u := by
  unfold Forest.tableAt tableBody
  rw [hτ, eqTab_eq_body]

/-- **The circuit computes `Forest.tableAt c u`.** -/
theorem tableAt_of_spec (k : ℕ) (c : Call) (rows : Array UInt64) (hτ : c.tau = some rows)
    (u : Array E) (hu : u.size = k) (v : Vector (E3.Ext (F E3.P)) k)
    (hv : ∀ j (hj : j < k), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (h : (E3.TableAt k fun t => toF (rows.getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt c u) := by
  rw [tableAt_eq_body c rows hτ]
  exact tableBody_of_spec k rows u hu v hv o h

/-! ## The call records of a layer layout -/

/-- An FL call's record carries the layout's FL table (`Lay.callRecord`, LayerLayout.lean:572). -/
theorem callRecord_tau_FL (y : Lay) (q : ℕ) (cd : CallD) (hk : cd.kind = "FL") :
    (y.callRecord q cd).tau = some y.tauFL := by
  unfold Lay.callRecord Lay.tauOf
  simp [hk]

theorem callRecord_tau_FS (y : Lay) (q : ℕ) (cd : CallD) (hk : cd.kind = "FS") :
    (y.callRecord q cd).tau = some y.tauFS := by
  unfold Lay.callRecord Lay.tauOf
  simp [hk]

theorem callRecord_tau_FC (y : Lay) (q : ℕ) (cd : CallD) (hk : cd.kind = "FC") :
    (y.callRecord q cd).tau = some y.tauFC := by
  unfold Lay.callRecord Lay.tauOf
  simp [hk]

/-- Any other kind (R16, R8) is a range table. -/
theorem callRecord_tau_range (y : Lay) (q : ℕ) (cd : CallD) (h1 : cd.kind ≠ "FC")
    (h2 : cd.kind ≠ "FL") (h3 : cd.kind ≠ "FS") : (y.callRecord q cd).tau = none := by
  unfold Lay.callRecord Lay.tauOf
  simp [h1, h2, h3]

/-! ## The tables of a layout that the verifier returns

Copied from upstream (`Johnson/Road/FormsKeysLaid.lean:67,74,82,238`,
`Johnson/Goal/Meaning/PadScope.lean:85,128`). -/

theorem ok_of_bind {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem false_of_refuseIf {b : Bool} {n : String} {a : Unit} (h : refuseIf b n = .ok a) :
    b = false := by
  cases b with
  | false => rfl
  | true => cases h

theorem ok_of_refuse {β : Type} {b : Bool} {n : String} {f : Unit → Except String β} {y : β}
    (h : (refuseIf b n >>= f) = .ok y) : b = false ∧ f () = .ok y := by
  obtain ⟨a, h1, h2⟩ := ok_of_bind h
  exact ⟨false_of_refuseIf h1, h2⟩

/-- The second half of the layout keeps the first half's fields. -/
theorem look_keeps {y y' : Lay} (hy : layoutLook y = .ok y') :
    ∃ fo kbm, y' = { y with
      cl := y.calls.mapIdx fun q cd => y.callRecord q cd, fo := fo, kbm := kbm } := by
  unfold layoutLook at hy
  obtain ⟨u, hu, hy⟩ := ok_of_bind hy
  obtain ⟨fo, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨kbm, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨pub, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  cases hy
  exact ⟨_, _, rfl⟩

/-- At a layout that `layoutBase` returns: the shape is kept, the gate tables are `gateTables` at
the shape's numbers, and the FL, FS, FC words are the formulas of `layoutBase` (LayerLayout.lean:475). -/
theorem tables_of_base {h : Shape} {pc : List (List String)} {y : Lay}
    (hy : layoutBase h pc = .ok y) :
    y.h = h ∧ y.silu = (gateTables h.eg h.smax h.p3 h.gcl).1 ∧
    y.fs = (gateTables h.eg h.smax h.p3 h.gcl).2 ∧
    y.tauFL = (Array.range 65536).map (fun t => (t + y.silu.getD t 0 * 2 ^ 28).toUInt64) ∧
    y.tauFS = (if y.h.p3 then (Array.range 65536).map (fun t =>
      (rowFS y.h.gcl y.fs t).toUInt64) else #[]) ∧
    y.tauFC = (Array.range 65536).map (fun t => (rowFC t).toUInt64) := by
  unfold layoutBase at hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨taken, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  obtain ⟨-, hy⟩ := ok_of_refuse hy
  generalize gateTables h.eg h.smax h.p3 h.gcl = gt at hy ⊢
  obtain ⟨silu, fs⟩ := gt
  cases hy
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The tables of a layer layout** that the verifier's `layout` returns. -/
theorem tables_of_layout {h : Shape} {pc : List (List String)} {y : Lay}
    (hy : layout h pc = .ok y) :
    y.h = h ∧ y.silu = (gateTables h.eg h.smax h.p3 h.gcl).1 ∧
    y.fs = (gateTables h.eg h.smax h.p3 h.gcl).2 ∧
    y.tauFL = (Array.range 65536).map (fun t => (t + y.silu.getD t 0 * 2 ^ 28).toUInt64) ∧
    y.tauFS = (if y.h.p3 then (Array.range 65536).map (fun t =>
      (rowFS y.h.gcl y.fs t).toUInt64) else #[]) ∧
    y.tauFC = (Array.range 65536).map (fun t => (rowFC t).toUInt64) := by
  unfold layout at hy
  obtain ⟨y0, h0, h1⟩ := ok_of_bind hy
  have L := tables_of_base h0
  obtain ⟨fo, kbm, rfl⟩ := look_keeps h1
  exact L

/-- The FL words at a layout that `layoutBase` returns, in the shape's numbers (as upstream's
`Meaning.P34.tables_of_base`, first conjunct). -/
theorem tauFL_of_base {h : Shape} {pc : List (List String)} {y : Lay}
    (hy : layoutBase h pc = .ok y) :
    y.tauFL = (Array.range 65536).map (fun t =>
      (t + (gateTables h.eg h.smax h.p3 h.gcl).1.getD t 0 * 2 ^ 28).toUInt64) := by
  obtain ⟨-, hs, -, hL, -⟩ := tables_of_base hy
  rw [hL, hs]

/-- The layout's records of its calls (upstream `OnBytes.Road.cl_of_layout`,
`Johnson/Road/FormsKeysLaid.lean:302`). -/
theorem cl_of_layout {h : Shape} {pc : List (List String)} {y : Lay}
    (hy : layout h pc = .ok y) : y.cl = y.calls.mapIdx fun q cd => y.callRecord q cd := by
  unfold layout at hy
  obtain ⟨y0, -, h1⟩ := ok_of_bind hy
  obtain ⟨fo, kbm, rfl⟩ := look_keeps h1
  rfl

theorem cl_getElem? {h : Shape} {pc : List (List String)} {y : Lay}
    (hy : layout h pc = .ok y) (q : ℕ) : y.cl[q]? = (y.calls[q]?).map (y.callRecord q) := by
  rw [cl_of_layout hy, Array.getElem?_mapIdx]

/-- A test `if c then throw e` that goes on (upstream `Johnson/Road/FormsKeysCap.lean:62`). -/
theorem ok_of_jp {c : Prop} [Decidable c] {e : String} {β : Type}
    {jp : PUnit.{1} → Except String β} {y : β}
    (h : (if c then (throw e >>= jp) else (pure PUnit.unit >>= jp)) = .ok y) :
    ¬ c ∧ jp PUnit.unit = .ok y := by
  by_cases hc : c
  · rw [if_pos hc] at h
    have h' : (Except.error e : Except String β) = .ok y := h
    cases h'
  · rw [if_neg hc] at h
    exact ⟨hc, h⟩

/-- `Forest.shape` keeps the calls it is given (upstream `OnBytes.Road.shape_calls`,
`Johnson/Road/FormsKeysShape.lean:65`). `Forest.pad` (Look.lean:369) reads the tables `tableAt` of
these calls (Look.lean:414); the layer sub-proof passes `y.cl` (Layer.lean:126). -/
theorem shape_calls {calls : Array Call} {lid : ℕ} {fo : Forest.Shape}
    (h : Forest.shape calls lid = .ok fo) : fo.calls = calls ∧ fo.NC = calls.size := by
  unfold Forest.shape at h
  obtain ⟨-, -, h⟩ := ok_of_bind h
  obtain ⟨-, h⟩ := ok_of_jp h
  obtain ⟨-, h⟩ := ok_of_jp h
  obtain ⟨-, h⟩ := ok_of_jp h
  obtain ⟨-, h⟩ := ok_of_jp h
  obtain ⟨-, h⟩ := ok_of_jp h
  obtain ⟨r, -, h⟩ := ok_of_bind h
  obtain ⟨callOf, first, free⟩ := r
  obtain ⟨-, h⟩ := ok_of_jp h
  have e := (Except.ok.inj h).symm
  subst e
  exact ⟨rfl, rfl⟩

/-! ## The three explicit layer tables at the stored files

The words are upstream's `tauFLw`, `tauFSw` (`Johnson/Meaning/GateLut.lean:30,34`, the premises of
`isLut_FL`, `isLut_FS`), copied here with the same bodies. The premises `y.silu = …`, `y.fs = …`,
`y.h.p3 = true` are upstream's `Johnson.Unfolds.tables_at_scan` (TablesAtLayout.lean:107) at a scan
of the stored policy file; `y.h.gcl = true` is its `shape_of_scan` (the shape `hKF`). -/

/-- The FL words at the stored files. -/
def tauFLw : Array UInt64 :=
  (Array.range 65536).map fun t => (t + (gateTables 8 4095 true true).1.getD t 0 * 2 ^ 28).toUInt64

/-- The FS words at the stored files. -/
def tauFSw : Array UInt64 :=
  (Array.range 65536).map fun t => (rowFS true (gateTables 8 4095 true true).2 t).toUInt64

/-- The FC words (no shape number enters). -/
def tauFCw : Array UInt64 := (Array.range 65536).map fun t => (rowFC t).toUInt64

theorem cl_tau_FL {h : Shape} {pc : List (List String)} {y : Lay} (hy : layout h pc = .ok y)
    (hsilu : y.silu = (gateTables 8 4095 true true).1) {q : ℕ} {cd : CallD}
    (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FL") :
    ∃ c, y.cl[q]? = some c ∧ c.tau = some tauFLw := by
  refine ⟨_, by rw [cl_getElem? hy, hcq]; rfl, ?_⟩
  rw [callRecord_tau_FL y q cd hk, (tables_of_layout hy).2.2.2.1, hsilu]
  rfl

theorem cl_tau_FS {h : Shape} {pc : List (List String)} {y : Lay} (hy : layout h pc = .ok y)
    (hp3 : y.h.p3 = true) (hgcl : y.h.gcl = true) (hfs : y.fs = (gateTables 8 4095 true true).2)
    {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FS") :
    ∃ c, y.cl[q]? = some c ∧ c.tau = some tauFSw := by
  refine ⟨_, by rw [cl_getElem? hy, hcq]; rfl, ?_⟩
  rw [callRecord_tau_FS y q cd hk, (tables_of_layout hy).2.2.2.2.1, hp3, hgcl, hfs, if_pos rfl]
  rfl

theorem cl_tau_FC {h : Shape} {pc : List (List String)} {y : Lay} (hy : layout h pc = .ok y)
    {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FC") :
    ∃ c, y.cl[q]? = some c ∧ c.tau = some tauFCw := by
  refine ⟨_, by rw [cl_getElem? hy, hcq]; rfl, ?_⟩
  rw [callRecord_tau_FC y q cd hk, (tables_of_layout hy).2.2.2.2.2]
  rfl

/-- **The circuit with the FL words computes the layer lookup's FL table value** at a layout of the
stored files: for call q of kind FL, `E3.TableAt 16 tauFLw` outputs `Forest.tableAt (y.cl[q]) u`. -/
theorem tableAt_FL {h : Shape} {pc : List (List String)} {y : Lay} (hy : layout h pc = .ok y)
    (hsilu : y.silu = (gateTables 8 4095 true true).1) {q : ℕ} {cd : CallD}
    (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FL")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt 16 fun t => toF (tauFLw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) := by
  obtain ⟨c, hc, hτ⟩ := cl_tau_FL hy hsilu hcq hk
  exact ⟨c, hc, tableAt_of_spec 16 c tauFLw hτ u hu v hv o hs⟩

theorem tableAt_FS {h : Shape} {pc : List (List String)} {y : Lay} (hy : layout h pc = .ok y)
    (hp3 : y.h.p3 = true) (hgcl : y.h.gcl = true) (hfs : y.fs = (gateTables 8 4095 true true).2)
    {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FS")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt 16 fun t => toF (tauFSw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) := by
  obtain ⟨c, hc, hτ⟩ := cl_tau_FS hy hp3 hgcl hfs hcq hk
  exact ⟨c, hc, tableAt_of_spec 16 c tauFSw hτ u hu v hv o hs⟩

theorem tableAt_FC {h : Shape} {pc : List (List String)} {y : Lay} (hy : layout h pc = .ok y)
    {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FC")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt 16 fun t => toF (tauFCw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) := by
  obtain ⟨c, hc, hτ⟩ := cl_tau_FC hy hcq hk
  exact ⟨c, hc, tableAt_of_spec 16 c tauFCw hτ u hu v hv o hs⟩

end FlashVerify.Tables
