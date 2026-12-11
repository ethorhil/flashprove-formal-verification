import FlashVerify.Tables.StoredFiles
import Johnson.AtFull.Public.Values
import Johnson.AtFull.Public.AttAtW
import Johnson.Road.HeadMade
import Johnson.Road.Lane5AttPlan

/-!
# The table circuits at the stored full-size files, closed

The layer layout at the stored parameter file is upstream's closed value `Values.yFull`
(`polLayout_W`, `Johnson/AtFull/Public/Values.lean:841`, by kernel evaluation upstream; with
`Hd.layout_of_polLayout`, `Johnson/Road/HeadMade.lean:74`). The attention's configuration returns
at those values with twelve plans (`AttAtW.config_returns`, `Johnson/AtFull/Public/AttAtW.lean:179`,
with its certificate `attB_W`); each plan's lookup reads the calls of an attention shape whose
configuration has S = 12, rx = 8, kFD = 16 and shift 8. The theorems here have no premise but the
call and the circuit's readings.
-/

set_option maxRecDepth 100000

namespace FlashVerify.Tables.Closed
open OnBytes OnBytes.Model OnBytes.Model.Layer OnBytes.Slice
open OnBytes.Road.K4.Trial

/-- **The layer layout at the stored files** is upstream's closed value `yFull`. -/
theorem layout_stored :
    layout (Verify.layerShape Stored.PWc) Stored.PWc.polCalls = .ok Values.yFull :=
  OnBytes.Road.Hd.layout_of_polLayout Values.polLayout_W

/-- **FL at the stored files, closed.** -/
theorem tableAt_FL {q : ℕ} {cd : CallD} (hcq : Values.yFull.calls[q]? = some cd)
    (hk : cd.kind = "FL") (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFLw.getD t.val 0)).Spec v o) :
    ∃ c, Values.yFull.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) :=
  Stored.tableAt_FL_stored layout_stored hcq hk u hu v hv o hsp

/-- **FS at the stored files, closed.** -/
theorem tableAt_FS {q : ℕ} {cd : CallD} (hcq : Values.yFull.calls[q]? = some cd)
    (hk : cd.kind = "FS") (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFSw.getD t.val 0)).Spec v o) :
    ∃ c, Values.yFull.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) :=
  Stored.tableAt_FS_stored layout_stored hcq hk u hu v hv o hsp

/-- **FC at the stored files, closed.** -/
theorem tableAt_FC {q : ℕ} {cd : CallD} (hcq : Values.yFull.calls[q]? = some cd)
    (hk : cd.kind = "FC") (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFCw.getD t.val 0)).Spec v o) :
    ∃ c, Values.yFull.cl[q]? = some c ∧ E3.toE o = readE (Forest.tableAt c u) :=
  Stored.tableAt_FC_stored layout_stored hcq hk u hu v hv o hsp

/-! ## The attention at the stored files -/

theorem base_noFill :
    Layer.baseNoFill AttAtW.hW VerifierAndGoals.Lines.callsRef = .ok Values.yBase :=
  (Values.base_eq _ _ (Values.fill_of_check _ Values.streamW)
    (Values.fill_of_check _ Values.qaW)).symm.trans Values.base_W

/-- The forest's twin without the tests on the calls returns where the forest returns. -/
theorem shapeNoAsk_of_shape {calls : Array Call} {lid : ℕ} {fo : Forest.Shape}
    (h : Forest.shape calls lid = .ok fo) : Forest.shapeNoAsk calls lid = .ok fo := by
  unfold Forest.shape at h
  obtain ⟨-, -, h⟩ := Tables.ok_of_bind h
  unfold Forest.shapeNoAsk
  exact h

theorem shapeNoAsk_W :
    Forest.shapeNoAsk (AttAtW.clOf Values.yBase) Values.yBase.h.lidb = .ok Values.foW :=
  shapeNoAsk_of_shape Values.shape_W

theorem planeCols_W : Forest.planeCols Values.foW Values.yBase.h.lmb = .ok Values.kbmW :=
  Values.values_W.2.2.1

theorem yFull_eq : AttAtW.lookC Values.yBase Values.foW Values.kbmW = Values.yFull := rfl

theorem scales_W : ∃ s, scalesOf AttAtW.hW OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok s := by
  have h : (scalesOf AttAtW.hW OnBytes.Tie.Pv.Plan.scalesF.toArray).map
      (fun s => (List.range 48).all fun l => s.klSh l == 8) = .ok true := Stored.shifts_stored
  cases e : scalesOf AttAtW.hW OnBytes.Tie.Pv.Plan.scalesF.toArray with
  | error x => rw [e] at h; cases h
  | ok s => exact ⟨s, rfl⟩

theorem expHeld_W : VerifiableInference.PlanWritten.tableHeldO secondHashFunction AttAtW.PW
    .exp OnBytes.Road.L5.refL.toArray = .ok () := by
  have hs := Stored.scan_stored
  rw [VerifierAndGoals.pol_zFull] at hs
  exact Johnson.Unfolds.exp_held hs _ Att.expTable_W

theorem lam_W : onOk (Layer.baseNoFill AttAtW.hW VerifierAndGoals.Lines.callsRef)
    (fun y0 => y0.Lam == 4) = true := by decide +kernel

theorem ldh_W : onOk (Layer.baseNoFill AttAtW.hW VerifierAndGoals.Lines.callsRef)
    (fun y0 => y0.ldh == 7) = true := by decide +kernel

theorem fill_ldh {P : PolScan} {y : Lay} {s : Scales} {lines : List Attention.Line} {g : ℕ}
    {cf : Attention.Cfg} (h : Attention.fill P y s lines g = .ok cf) : cf.ldh = y.ldh := by
  unfold Attention.fill at h
  obtain ⟨-, h⟩ := Att.ok_of_refuse h
  obtain ⟨-, h⟩ := Att.ok_of_refuse h
  cases h
  rfl

/-- What `shapeHid` hands the lookup: the shape's calls, each with its number of trees set. -/
theorem hid_calls {lid : ℕ} {cf : Attention.Cfg} {S' : Attention.Shape} {fs : Forest.Shape}
    (h : Attention.shapeHid lid cf = .ok (S', fs)) :
    ∃ A, Attention.shape cf = .ok A ∧ fs.calls.size = A.calls.size ∧
      ∀ q (hq : q < A.calls.size), ∃ i, fs.calls[q]? = some { A.calls[q].call with iota := i } := by
  unfold Attention.shapeHid at h
  obtain ⟨A, hA, h⟩ := Att.ok_of_bind h
  obtain ⟨fh, -, h⟩ := Att.ok_of_bind h
  obtain ⟨-, h⟩ := Att.ok_of_refuse h
  obtain ⟨kbA, -, h⟩ := Att.ok_of_bind h
  obtain ⟨counted, -, h⟩ := Att.ok_of_bind h
  obtain ⟨-, -, h⟩ := Att.ok_of_bind h
  have e := (Prod.mk.inj (Except.ok.inj h)).2
  subst e
  refine ⟨A, hA, by simp, fun q hq => ⟨fh.iota.getD q 0, ?_⟩⟩
  simp [hq]

/-- **The attention at the stored files**: the configuration returns with twelve plans, and each
plan's lookup reads the calls of an attention shape whose configuration has S = 12, rx = 8,
kFD = 16 and shift 8 (with the calls' numbers of trees set). -/
theorem att_stored : ∃ (s : Scales) (l : List Attention.Line) (ps : List Attention.Plan),
    VerifiableInference.PlanWritten.Attention.configO secondHashFunction AttAtW.PW Values.yFull s (AttAtW.mqOf Values.yFull) = .ok { plans := ps.toArray, hCallsA := VerifiableInference.PlanWritten.Attention.callsDigestO secondHashFunction l } ∧
    ps.length = 12 ∧
    ∀ X ∈ ps, ∃ (cf : Attention.Cfg) (A : Attention.Shape), Attention.shape cf = .ok A ∧
      cf.S = 12 ∧ cf.rx = 8 ∧ cf.kFD = 16 ∧ (∀ x ∈ cf.sh.toList, x = 8) ∧ cf.ldh = 7 ∧
      X.fs.calls.size = A.calls.size ∧
      ∀ q (hq : q < A.calls.size), ∃ i, X.fs.calls[q]? = some { A.calls[q].call with iota := i } := by
  obtain ⟨s, hs⟩ := scales_W
  obtain ⟨l, ps, hl, hps, hlen, -, hcfg⟩ := AttAtW.config_returns secondHashFunction base_noFill
    shapeNoAsk_W planeCols_W hs expHeld_W
  refine ⟨s, l, ps, by rw [← yFull_eq]; exact hcfg, hlen, fun X hX => ?_⟩
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hX
  obtain ⟨g', hg', hgX⟩ := Att.mapM_getElem? _ _ _ hps g X hg
  have hg12 : g < 12 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hg).1
  rw [List.getElem?_range hg12] at hg'
  cases hg'
  have hA : attB (some OnBytes.Road.L5.refL.toArray) 4096 AttAtW.PW
      (AttAtW.lookC Values.yBase Values.foW Values.kbmW) s = true := by
    unfold AttAtW.lookC
    rw [AttAtW.attB_look]
    have h1 := AttLaws.onOk_ok AttAtW.attB_W base_noFill
    have h2 := AttLaws.onOk_ok h1 hs
    exact h2
  have hN : (AttAtW.lookC Values.yBase Values.foW Values.kbmW).NGr = 12 := by
    have h := AttLaws.onOk_ok AttAtW.twelve_W base_noFill
    exact beq_iff_eq.mp h
  have hgm : g ∈ List.range (AttAtW.lookC Values.yBase Values.foW Values.kbmW).NGr := by
    rw [hN]; exact List.mem_range.mpr hg12
  have hc := AttLaws.att_at hA hl hgm
  have hgrp : Attention.group AttAtW.PW (AttAtW.lookC Values.yBase Values.foW Values.kbmW) s
      (AttAtW.mqOf (AttAtW.lookC Values.yBase Values.foW Values.kbmW)) l g = .ok X := by
    rw [AttLaws.group_eq _ _ _ _ _ _ _ fun cf hcf => (hc cf hcf).2]
    exact hgX
  obtain ⟨cf, hf, hp, -⟩ := OnBytes.Road.L5.group_plan hgrp
  obtain ⟨hhid, -⟩ := OnBytes.Road.L5.plan_shape hp
  obtain ⟨A, hA', hsz, hcalls⟩ := hid_calls hhid
  have hlam : (AttAtW.lookC Values.yBase Values.foW Values.kbmW).Lam = 4 := by
    have h := AttLaws.onOk_ok lam_W base_noFill
    exact beq_iff_eq.mp h
  obtain ⟨c1, c2, c3, c4⟩ := Stored.cfg_stored (y := AttAtW.lookC Values.yBase Values.foW Values.kbmW)
    hf hs (by rw [hlam]; omega)
  have hldh : cf.ldh = 7 := by
    rw [fill_ldh hf]
    have h := AttLaws.onOk_ok ldh_W base_noFill
    exact beq_iff_eq.mp h
  exact ⟨cf, A, hA', c1, c2, c3, c4, hldh, hsz, hcalls⟩

/-! ## The attention circuits at the stored files, closed -/

/-- The table value ignores the call's number of trees. -/
theorem tableAt_iota (c : Call) (i : ℕ) (u : Array E) :
    Forest.tableAt { c with iota := i } u = Forest.tableAt c u := by
  unfold Forest.tableAt; rfl

/-- `tableAt_KFD_ref` at a number k of coordinates equal to kFD. -/
theorem tableAt_KFD_k {cf : Attention.Cfg} {S : Attention.Shape} (h : Attention.shape cf = .ok S)
    (hS : cf.S = 12) (hr : cf.rx = 8) {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a)
    (hk : a.kind = .kfd) (k : ℕ) (hkk : cf.kFD = k) (u : Array E) (hu : u.size = k)
    (v : Vector (E3.Ext (F E3.P)) k) (hv : ∀ j (hj : j < k), E3.toE v[j] = readL u.toList j)
    (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt k fun t => toF ((Att.rowsOf k
      (Attention.rowKFD OnBytes.Road.L5.refL.toArray (Attention.shdOf 2307 (Att.smOf cf) a.sh) a.sh)).getD
        t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  subst hkk
  exact Att.tableAt_KFD_ref h hS hr ha hk u hu v hv o hs

/-- The bound on a score at the stored attention (dh = 2^7). -/
def smaxW : ℕ := 2 ^ 7 * clamp * clamp

/-- **The attention's table values at the stored files, closed.** The configuration returns with
twelve plans; for every call c that a plan's lookup reads, its kind (that of the attention shape's
call a, with the same table) says which circuit computes `Forest.tableAt c u`: KR with words
`rowKR 8`, WH with `rowWH`, KFD with `rowKFD refL (shdOf 2307 smaxW 8) 8` (16 coordinates), and R16
is a range table. -/
theorem att_tables_stored : ∃ (s : Scales) (l : List Attention.Line) (ps : List Attention.Plan),
    VerifiableInference.PlanWritten.Attention.configO secondHashFunction AttAtW.PW Values.yFull s (AttAtW.mqOf Values.yFull) = .ok { plans := ps.toArray, hCallsA := VerifiableInference.PlanWritten.Attention.callsDigestO secondHashFunction l } ∧
    ps.length = 12 ∧
    ∀ X ∈ ps, ∀ (q : ℕ) (c : Call), X.fs.calls[q]? = some c → ∃ a : Attention.ACall,
      (a.kind = .kr → ∀ (u : Array E), u.size = 16 → ∀ (v : Vector (E3.Ext (F E3.P)) 16),
        (∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) → ∀ (o : E3.Ext (F E3.P)),
        (E3.TableAt 16 fun t => toF ((Att.rowsOf 16 (Attention.rowKR 8)).getD t.val 0)).Spec v o →
        E3.toE o = readE (Forest.tableAt c u)) ∧
      (a.kind = .wh → ∀ (u : Array E), u.size = 16 → ∀ (v : Vector (E3.Ext (F E3.P)) 16),
        (∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) → ∀ (o : E3.Ext (F E3.P)),
        (E3.TableAt 16 fun t => toF ((Att.rowsOf 16 Attention.rowWH).getD t.val 0)).Spec v o →
        E3.toE o = readE (Forest.tableAt c u)) ∧
      (a.kind = .kfd → ∀ (u : Array E), u.size = 16 → ∀ (v : Vector (E3.Ext (F E3.P)) 16),
        (∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) → ∀ (o : E3.Ext (F E3.P)),
        (E3.TableAt 16 fun t => toF ((Att.rowsOf 16 (Attention.rowKFD OnBytes.Road.L5.refL.toArray
          (Attention.shdOf 2307 smaxW 8) 8)).getD t.val 0)).Spec v o →
        E3.toE o = readE (Forest.tableAt c u)) ∧
      (a.kind = .r16 → c.tau = none) := by
  obtain ⟨s, l, ps, hcfg, hlen, hX⟩ := att_stored
  refine ⟨s, l, ps, hcfg, hlen, fun X hXm q c hc => ?_⟩
  obtain ⟨cf, A, hA, hS, hr, hK, hsh, hldh, hsz, hcalls⟩ := hX X hXm
  have hq : q < A.calls.size := by
    rw [← hsz]; exact (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨i, hi⟩ := hcalls q hq
  rw [hc] at hi
  cases hi
  have ha : A.calls[q]? = some A.calls[q] := Array.getElem?_eq_getElem hq
  refine ⟨A.calls[q], fun hk u hu v hv o hsp => ?_, fun hk u hu v hv o hsp => ?_,
    fun hk u hu v hv o hsp => ?_, fun hk => ?_⟩
  · rw [tableAt_iota]
    have h8 := hsh _ (Stored.sh_mem hA ha (by rw [hk]; rfl))
    rw [← h8] at hsp
    exact Att.tableAt_KR hA ha hk u hu v hv o hsp
  · rw [tableAt_iota]
    exact Att.tableAt_WH hA ha hk u hu v hv o hsp
  · rw [tableAt_iota]
    have h8 := hsh _ (Stored.sh_mem hA ha (by rw [hk]; rfl))
    have hsm : Att.smOf cf = smaxW := by unfold Att.smOf smaxW; rw [hldh]
    rw [← h8, ← hsm] at hsp
    exact tableAt_KFD_k hA hS hr ha hk 16 hK u hu v hv o hsp
  · exact Att.tau_R16 hA ha hk

end FlashVerify.Tables.Closed
