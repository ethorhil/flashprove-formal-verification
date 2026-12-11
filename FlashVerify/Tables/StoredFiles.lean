import FlashVerify.Tables.TablesAtFiles
import FlashVerify.Tables.AttAtRef
import Johnson.Goal.Meaning.ScalesReturn
import Johnson.Goal.Files.ScopeExample
import OnBytes.Model.AttentionConfig
import OnBytes.Tie.Pv.Plan.PlanKits

/-!
# The table circuits at the stored full-size files

Layers: the stored public files are in scope and are read (`VerifierAndGoals.filesRead.full`,
`inScope_full`), and the strict scan of the stored parameter file returns the written value `PWc`
(the proof of upstream's `scan_zFull`, `Johnson/AtFull/Public/Values.lean:729`, repeated: that
module is not built). So `tableAt_FL/FS/FC` hold at every layout that the verifier's
`layout (layerShape PWc) PWc.polCalls` returns. That the layout returns is upstream's
`Values.layout_returns` (kernel evaluation; its module and 26 others are not built), kept as premise.

Attention: a group's configuration is `Attention.fill PWc y s lines g` (`AttentionConfig.lean:142`).
Its S, rx, kFD are the scan's (12, 8, 16 by kernel evaluation of `PWc`), and at the stored scale
words `scalesF` every layer's shift is 8. So the KR and KFD calls of the attention shape have shift
8, and their words are fixed constants.
-/

namespace FlashVerify.Tables.Stored
open OnBytes OnBytes.Model OnBytes.Model.Layer OnBytes.Slice

/-- The strict scan's written value at the stored free numbers (upstream's `Values.PW`). -/
def PWc : PolScan :=
  VerifierAndGoals.Lines.scanAt VerifierAndGoals.Lines.frameRef VerifierAndGoals.storedLines

/-- **The strict scan of the stored parameter file returns `PWc`** (upstream's `scan_zFull`). -/
theorem scan_stored : polScan VerifierAndGoals.storedPublicFiles.pol = .ok PWc := by
  obtain ⟨hZ, pp, hR, -⟩ := VerifierAndGoals.filesRead.full
  obtain ⟨P, hP, -⟩ := Meaning.Ret.shape_of_read hZ hR
  rw [hP]
  rw [VerifierAndGoals.pol_zFull] at hP
  exact congrArg Except.ok (VerifierAndGoals.Lines.scan_closed hP)

/-- The gate tables at every layer layout of the stored files. -/
theorem tables_stored {y : Lay} (hy : layout (Verify.layerShape PWc) PWc.polCalls = .ok y) :
    y.h.p3 = true ∧ y.h.gcl = true ∧ y.silu = (gateTables 8 4095 true true).1 ∧
      y.fs = (gateTables 8 4095 true true).2 := by
  obtain ⟨hZ, pp, hR, -⟩ := VerifierAndGoals.filesRead.full
  exact Files.tables_at_files hZ hR scan_stored hy

/-- **FL at the stored files.** -/
theorem tableAt_FL_stored {y : Lay} (hy : layout (Verify.layerShape PWc) PWc.polCalls = .ok y)
    {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FL")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFLw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) :=
  tableAt_FL hy (tables_stored hy).2.2.1 hcq hk u hu v hv o hsp

/-- **FS at the stored files.** -/
theorem tableAt_FS_stored {y : Lay} (hy : layout (Verify.layerShape PWc) PWc.polCalls = .ok y)
    {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FS")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFSw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) := by
  obtain ⟨hp, hg, -, hfs⟩ := tables_stored hy
  exact tableAt_FS hy hp hg hfs hcq hk u hu v hv o hsp

/-- **FC at the stored files.** -/
theorem tableAt_FC_stored {y : Lay} (hy : layout (Verify.layerShape PWc) PWc.polCalls = .ok y)
    {q : ℕ} {cd : CallD} (hcq : y.calls[q]? = some cd) (hk : cd.kind = "FC")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFCw.getD t.val 0)).Spec v o) :
    ∃ c, y.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) :=
  tableAt_FC hy hcq hk u hu v hv o hsp

/-! ## The attention configuration at the stored files -/

/-- The scan's softmax numbers and kFD, by kernel evaluation of `PWc`. -/
theorem pw_att : PWc.h.Sx = 12 ∧ PWc.h.rx = 8 ∧ PWc.h.kFD = 16 := by decide +kernel

/-- What `fill` puts in a group's configuration. -/
theorem fill_cfg {P : PolScan} {y : Lay} {s : Scales} {lines : List Attention.Line} {g : ℕ}
    {cf : Attention.Cfg} (h : Attention.fill P y s lines g = .ok cf) :
    cf.S = P.h.Sx ∧ cf.rx = P.h.rx ∧ cf.kFD = P.h.kFD ∧
      cf.sh = (Array.range y.Lam).map fun lam => s.klSh (g * y.Lam + lam) := by
  unfold Attention.fill at h
  obtain ⟨-, h⟩ := Att.ok_of_refuse h
  obtain ⟨-, h⟩ := Att.ok_of_refuse h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- At the stored scale words every layer's shift is 8 (kernel evaluation). -/
theorem shifts_stored : (scalesOf (Verify.layerShape PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray).map
    (fun s => (List.range 48).all fun l => s.klSh l == 8) = .ok true := by decide +kernel

theorem klSh_stored {s : Scales}
    (hs : scalesOf (Verify.layerShape PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok s)
    (l : ℕ) (hl : l < 48) : s.klSh l = 8 := by
  have h := shifts_stored
  rw [hs] at h
  have h' : ((List.range 48).all fun l => s.klSh l == 8) = true := by
    simpa [Except.map] using h
  have := List.all_eq_true.mp h' l (List.mem_range.mpr hl)
  simpa using this

/-- **The attention configuration of group g at the stored files**: S = 12, rx = 8, kFD = 16, and
every shift is 8 (for the stored scale words, and groups whose layers lie below 48). -/
theorem cfg_stored {y : Lay} {s : Scales} {lines : List Attention.Line} {g : ℕ} {cf : Attention.Cfg}
    (h : Attention.fill PWc y s lines g = .ok cf)
    (hs : scalesOf (Verify.layerShape PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok s)
    (hg : (g + 1) * y.Lam ≤ 48) :
    cf.S = 12 ∧ cf.rx = 8 ∧ cf.kFD = 16 ∧ ∀ x ∈ cf.sh.toList, x = 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := fill_cfg h
  obtain ⟨p1, p2, p3⟩ := pw_att
  refine ⟨h1.trans p1, h2.trans p2, h3.trans p3, fun x hx => ?_⟩
  rw [h4] at hx
  simp only [Array.toList_map, List.mem_map, Array.toList_range, List.mem_range] at hx
  obtain ⟨lam, hlam, rfl⟩ := hx
  exact klSh_stored hs _ (by nlinarith)

/-! ## The attention calls at the stored files -/

/-- A call whose table depends on the shift has a shift of its configuration. -/
theorem sh_mem {cf : Attention.Cfg} {S : Attention.Shape} (h : Attention.shape cf = .ok S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hb : a.kind.bySh = true) :
    a.sh ∈ cf.sh.toList := by
  obtain ⟨calls, hM, e⟩ := Att.calls_of_shape h
  rw [e, List.getElem?_toArray] at ha
  obtain ⟨x, hx, hl⟩ := Att.mapM_getElem? _ _ _ hM q a ha
  obtain ⟨hk, hsh, -⟩ := Att.layCall_eq hl
  have hxm : x ∈ cf.lines.flatMap (Attention.expandLine (Att.shsOf cf)) := List.mem_of_getElem? hx
  rw [List.mem_flatMap] at hxm
  obtain ⟨l, -, hxl⟩ := hxm
  unfold Attention.expandLine at hxl
  split at hxl
  · rename_i hlb
    obtain ⟨sh, hsh', rfl⟩ := List.mem_map.mp hxl
    rw [hsh]
    unfold Att.shsOf at hsh'
    rw [List.mem_eraseDups, List.mem_mergeSort] at hsh'
    exact hsh'
  · rename_i hlb
    rw [List.mem_singleton] at hxl
    subst hxl
    rw [hk] at hb
    exact absurd hb hlb

/-- **KR at the stored files**: the words are `rowKR 8`. -/
theorem tableAt_KR_stored {y : Lay} {s : Scales} {lines : List Attention.Line} {g : ℕ}
    {cf : Attention.Cfg} (hf : Attention.fill PWc y s lines g = .ok cf)
    (hs : scalesOf (Verify.layerShape PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok s)
    (hg : (g + 1) * y.Lam ≤ 48) {S : Attention.Shape} (h : Attention.shape cf = .ok S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .kr)
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF ((Att.rowsOf 16 (Attention.rowKR 8)).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  have h8 := (cfg_stored hf hs hg).2.2.2 _ (sh_mem h ha (by rw [hk]; rfl))
  rw [← h8] at hsp
  exact Att.tableAt_KR h ha hk u hu v hv o hsp

/-- **WH at the stored files** (no number of the configuration enters). -/
theorem tableAt_WH_stored {cf : Attention.Cfg} {S : Attention.Shape} (h : Attention.shape cf = .ok S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .wh)
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF ((Att.rowsOf 16 Attention.rowWH).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) :=
  Att.tableAt_WH h ha hk u hu v hv o hsp

/-- **KFD at the stored files**: the words are `rowKFD refL (shdOf 2307 Smax 8) 8`, on
`cf.kFD` coordinates, and `cf.kFD = 16` (`cfg_stored`). -/
theorem tableAt_KFD_stored {y : Lay} {s : Scales} {lines : List Attention.Line} {g : ℕ}
    {cf : Attention.Cfg} (hf : Attention.fill PWc y s lines g = .ok cf)
    (hs : scalesOf (Verify.layerShape PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok s)
    (hg : (g + 1) * y.Lam ≤ 48) {S : Attention.Shape} (h : Attention.shape cf = .ok S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .kfd)
    (u : Array E) (hu : u.size = cf.kFD) (v : Vector (E3.Ext (F E3.P)) cf.kFD)
    (hv : ∀ j (hj : j < cf.kFD), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt cf.kFD fun t => toF ((Att.rowsOf cf.kFD
      (Attention.rowKFD OnBytes.Road.L5.refL.toArray (Attention.shdOf 2307 (Att.smOf cf) 8) 8)).getD
        t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  obtain ⟨hS, hr, -, hsh⟩ := cfg_stored hf hs hg
  have h8 := hsh _ (sh_mem h ha (by rw [hk]; rfl))
  rw [← h8] at hsp
  exact Att.tableAt_KFD_ref h hS hr ha hk u hu v hv o hsp

end FlashVerify.Tables.Stored
