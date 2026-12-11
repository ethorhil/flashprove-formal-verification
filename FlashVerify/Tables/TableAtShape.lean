import FlashVerify.Tables.TableAtTie

/-!
# The layer tables FL, FS at the stored shape

`tableAt_FL`/`tableAt_FS` (TableAtTie.lean) take the premises that upstream's
`Johnson.Unfolds.tables_at_scan` gives: `y.silu`, `y.fs` are the gate tables at (8, 4095, true,
true), and `y.h.p3`, `y.h.gcl`. Here they are reduced to the layer shape: `tables_of_layout` gives
`y.silu`, `y.fs` from the shape's `eg`, `smax`, `p3`, `gcl`, and the hand-written shape of the stored
parameter file (upstream `hKF`, `Johnson/Road/FormsKeysRunK.lean:279`, copied as `hKFc`) has those
values. So the one premise left is upstream's `Johnson.Unfolds.shape_of_scan`
(TablesAtLayout.lean:89): `layerShape P = { hKF with eps1, eps2, epsF }` at a scan P of the stored
policy file; its module closure is not built (docs/tables-design.md A3).
-/

namespace FlashVerify.Tables
open OnBytes OnBytes.Model OnBytes.Model.Layer OnBytes.Slice

/-- Upstream's `hKF` (`Johnson/Road/FormsKeysRunK.lean:279`), the same body. -/
def hKFc : Shape :=
  { prof := 4, lt := 10, L := 48, ll := 2, d := 5120, H := 40, Gk := 8, dh := 128, f := 16384,
    fe := 8192, NE := 128, eps1 := 53687, eps2 := 53687, epsF := 53687, cs := 12, theta0 := 500000,
    hq := 2, hv := 1, ho := 1, hgD := 1, huD := 1, hdD := 1, hr := 1, ut := 1, la := 16, nmin := 20,
    D := 2048, tau := 128, lmaf := 16, NAf := 3, lmad := 15, NAd := 1, lmar := 13, lmb := 16,
    lmq := 16, lmx := 16, wb := Array.replicate 12 13, iota := #[1, 1, 1, 2, 1, 1, 0, 0], seed := 1,
    gcl := true, rcl := true, xl := 5, lidb := 28 }

/-- The four numbers the gate tables read, at the stored shape (whatever the free eps numbers). -/
theorem gate_numbers (e1 e2 eF : ℕ) :
    ({ hKFc with eps1 := e1, eps2 := e2, epsF := eF } : Shape).eg = 8 ∧
    ({ hKFc with eps1 := e1, eps2 := e2, epsF := eF } : Shape).smax = 4095 ∧
    ({ hKFc with eps1 := e1, eps2 := e2, epsF := eF } : Shape).p3 = true ∧
    ({ hKFc with eps1 := e1, eps2 := e2, epsF := eF } : Shape).gcl = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **FL at a layout of the stored shape**: the premises are the shape's numbers alone. -/
theorem tableAt_FL_of_shape {h : Shape} {pc : List (List String)} {y : Lay}
    (hy : layout h pc = .ok y) (he : h.eg = 8) (hs : h.smax = 4095) (hp : h.p3 = true)
    (hg : h.gcl = true) {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FL")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFLw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) := by
  have hsilu := (tables_of_layout hy).2.1
  rw [he, hs, hp, hg] at hsilu
  exact tableAt_FL hy hsilu hcq hk u hu v hv o hsp

/-- **FS at a layout of the stored shape.** -/
theorem tableAt_FS_of_shape {h : Shape} {pc : List (List String)} {y : Lay}
    (hy : layout h pc = .ok y) (he : h.eg = 8) (hs : h.smax = 4095) (hp : h.p3 = true)
    (hg : h.gcl = true) {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FS")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFSw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) := by
  obtain ⟨hh, -, hfs, -⟩ := tables_of_layout hy
  rw [he, hs, hp, hg] at hfs
  exact tableAt_FS hy (by rw [hh, hp]) (by rw [hh, hg]) hfs hcq hk u hu v hv o hsp

/-- **At a scan of the stored policy file**: if the layer shape is the stored one but for the free
eps numbers (upstream's `shape_of_scan`, stated with `hKF`), the FL and FS calls' table values are
what `TableAt` with `tauFLw`/`tauFSw` computes. -/
theorem tableAt_FL_FS_of_hKF {e1 e2 eF : ℕ} {pc : List (List String)} {y : Lay}
    (hy : layout { hKFc with eps1 := e1, eps2 := e2, epsF := eF } pc = .ok y) :
    (∀ {q : ℕ} {cd : CallD}, y.calls[q]? = some cd → cd.kind = "FL" → ∀ (u : Array E),
      u.size = 16 → ∀ (v : Vector (E3.Ext (F E3.P)) 16),
      (∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) → ∀ (o : E3.Ext (F E3.P)),
      (E3.TableAt 16 fun t => toF (tauFLw.getD t.val 0)).Spec v o →
      ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u)) ∧
    (∀ {q : ℕ} {cd : CallD}, y.calls[q]? = some cd → cd.kind = "FS" → ∀ (u : Array E),
      u.size = 16 → ∀ (v : Vector (E3.Ext (F E3.P)) 16),
      (∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) → ∀ (o : E3.Ext (F E3.P)),
      (E3.TableAt 16 fun t => toF (tauFSw.getD t.val 0)).Spec v o →
      ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u)) := by
  obtain ⟨he, hs, hp, hg⟩ := gate_numbers e1 e2 eF
  exact ⟨fun hcq hk u hu v hv o hsp => tableAt_FL_of_shape hy he hs hp hg hcq hk u hu v hv o hsp,
    fun hcq hk u hu v hv o hsp => tableAt_FS_of_shape hy he hs hp hg hcq hk u hu v hv o hsp⟩

end FlashVerify.Tables
