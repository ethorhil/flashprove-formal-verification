import FlashVerify.Tables.TableAtShape
import Johnson.Unfolds.TablesAtLayout
import Johnson.Goal.Meaning.ScopeCore

/-!
# The layer tables FL, FS, FC at the public files in scope

Upstream's `Johnson.Unfolds.tables_at_scan` and `shape_of_scan` (`Johnson/Unfolds/TablesAtLayout.lean`)
give the gate tables and the shape at a scan of `policyFile v`; `OnBytes.Road.Hd.policy_of_scope`
(`Johnson/Goal/Meaning/ScopeCore.lean:95`) says that in scope the parameter file is
`policyFile (freeLinesOf pp)`. So the premises of `tableAt_FL`/`tableAt_FS` hold at every public file
set in scope (the stored full-size example's among them, `VerifierAndGoals.inScope_full`). What is
left is what the verifier itself does: the files are read (`readFiles`), the parameter file is
scanned (`polScan`) and the layer layout returns.
-/

namespace FlashVerify.Tables.Files
open OnBytes OnBytes.Model OnBytes.Model.Layer OnBytes.Slice

/-- Our copy of the stored shape is upstream's. -/
theorem hKFc_eq : hKFc = OnBytes.Road.hKF := rfl

section
variable {Z : VerifierAndGoals.PublicFiles} {pp : Inst.Model.ScalesAndPolicy}
  (hZ : VerifierAndGoals.InScope Z = true) (hR : VerifierAndGoals.readFiles Z = .ok pp)
  {P : PolScan} (hs : polScan Z.pol = .ok P)
  {y : Lay} (hy : layout (Verify.layerShape P) P.polCalls = .ok y)
include hZ hR hs hy

/-- **The gate tables at the files in scope.** -/
theorem tables_at_files :
    y.h.p3 = true ∧ y.h.gcl = true ∧ y.silu = (gateTables 8 4095 true true).1 ∧
      y.fs = (gateTables 8 4095 true true).2 := by
  have s : polScan (VerifierAndGoals.policyFile (VerifierAndGoals.freeLinesOf pp)) = .ok P := by
    rw [← OnBytes.Road.Hd.policy_of_scope hZ hR]; exact hs
  obtain ⟨hp, hsi, hfs, -⟩ := Johnson.Unfolds.tables_at_scan s hy
  have hh := (tables_of_layout hy).1
  refine ⟨hp, ?_, hsi, hfs⟩
  rw [hh, Johnson.Unfolds.shape_of_scan s]
  rfl

/-- **FL at the files in scope**: call q of kind FL; the circuit `TableAt 16 tauFLw` computes the
lookup's table value. No premise on the layer. -/
theorem tableAt_FL_files {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FL")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFLw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) :=
  tableAt_FL hy (tables_at_files hZ hR hs hy).2.2.1 hcq hk u hu v hv o hsp

/-- **FS at the files in scope.** -/
theorem tableAt_FS_files {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FS")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFSw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) := by
  obtain ⟨hp, hg, -, hfs⟩ := tables_at_files hZ hR hs hy
  exact tableAt_FS hy hp hg hfs hcq hk u hu v hv o hsp

omit pp hZ hR hs in
/-- **FC at the files in scope** (the FC table needs no premise at all). -/
theorem tableAt_FC_files {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FC")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFCw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) :=
  tableAt_FC hy hcq hk u hu v hv o hsp

end

end FlashVerify.Tables.Files
