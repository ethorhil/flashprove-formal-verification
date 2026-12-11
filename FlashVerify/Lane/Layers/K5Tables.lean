import FlashVerify.Tables.StoredFiles
import FlashVerify.Tables.StoredClosed

/-!
# Step 4.6 K5-1: the attention tables at the stored files, as a K5 chunk cites them

K5's rounds read no table directly (`oracles := []`); its units' lookups go through the attention
sub-proof's calls KR, WH, KFD (R16 is a range table, `tau = none`). `Tables/StoredFiles.lean`
already ties the TableAt circuit to `Forest.tableAt` of these calls at the stored full-size files
(`PWc`, stored scale words `scalesF`), for a group's configuration `Attention.fill PWc y s lines g`.
This file restates them in the form a K5 chunk needs: one lemma per table, every word a closed
constant (shift 8, `refL`, and the score bound `Closed.smaxW = 2^7 · 2047 · 2047`), and KFD on
**16** coordinates (not `cf.kFD`).

The layout y is the verifier's layout at the stored files (`lay`); it is upstream's closed value
`Values.yFull` (`Closed.layout_stored`), whose ldh is 7 (kernel evaluation, `Closed.ldh_W`). So the
KFD score bound `Att.smOf cf = 2^cf.ldh · clamp²` is the constant `smaxW` (`smOf_eq`). The stored
scales return the closed value `sW` (`scales_stored`, from the kernel evaluation `shifts_stored`).
`AttAt.ofStored` builds the premises from the group's `fill` and `shape` at `yFull`, `sW` and
`g < 12` alone. The `fill` and `shape` returns stay premises (they are the group's own run).
-/

namespace FlashVerify.Lane.Layers.K5
open OnBytes OnBytes.Model OnBytes.Model.Layer OnBytes.Slice FlashVerify.Tables
open OnBytes.Road.K4.Trial

/-- The stored scales (what `scalesOf` returns at the stored shape and scale words). -/
def sW : Scales :=
  ⟨OnBytes.Tie.Pv.Plan.scalesF.toArray, if (Verify.layerShape Stored.PWc).p4 then 13 else 12,
    (Verify.layerShape Stored.PWc).L⟩

/-- **The stored scales return `sW`** (from the kernel evaluation `Stored.shifts_stored`). -/
theorem scales_stored :
    scalesOf (Verify.layerShape Stored.PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok sW := by
  have h := Stored.shifts_stored
  cases e : scalesOf (Verify.layerShape Stored.PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray with
  | error x => rw [e] at h; cases h
  | ok s =>
    have e' := e
    unfold scalesOf at e'
    obtain ⟨-, e'⟩ := ok_of_refuse e'
    cases e'
    rfl

/-- The stored layout's ldh is 7 (kernel evaluation `Closed.ldh_W`). -/
theorem yFull_ldh : Values.yFull.ldh = 7 := by
  have h := AttLaws.onOk_ok Closed.ldh_W Closed.base_noFill
  exact beq_iff_eq.mp h

/-- The stored layout has 4 layers per group (kernel evaluation `Closed.lam_W`). -/
theorem yFull_Lam : Values.yFull.Lam = 4 := by
  have h := AttLaws.onOk_ok Closed.lam_W Closed.base_noFill
  exact beq_iff_eq.mp h

/-- The premises of a K5 group's attention tables at the stored files. -/
structure AttAt (y : Lay) (s : Scales) (lines : List Attention.Line) (g : ℕ) (cf : Attention.Cfg)
    (S : Attention.Shape) : Prop where
  lay : layout (Verify.layerShape Stored.PWc) Stored.PWc.polCalls = .ok y
  fill : Attention.fill Stored.PWc y s lines g = .ok cf
  scales : scalesOf (Verify.layerShape Stored.PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok s
  below : (g + 1) * y.Lam ≤ 48
  shape : Attention.shape cf = .ok S

/-- **The premises at the stored values**: only the group's `fill` and `shape` and g < 12. -/
theorem AttAt.ofStored {lines : List Attention.Line} {g : ℕ} {cf : Attention.Cfg}
    {S : Attention.Shape} (hf : Attention.fill Stored.PWc Values.yFull sW lines g = .ok cf)
    (hg : g < 12) (hS : Attention.shape cf = .ok S) : AttAt Values.yFull sW lines g cf S :=
  ⟨Closed.layout_stored, hf, scales_stored, by rw [yFull_Lam]; omega, hS⟩

/-- The layout is the stored one. -/
theorem y_eq {y s lines g cf S} (A : AttAt y s lines g cf S) : y = Values.yFull :=
  Except.ok.inj (A.lay.symm.trans Closed.layout_stored)

/-- The scales are the stored ones. -/
theorem s_eq {y s lines g cf S} (A : AttAt y s lines g cf S) : s = sW :=
  Except.ok.inj (A.scales.symm.trans scales_stored)

/-- The group's ldh is 7. -/
theorem ldh_eq {y s lines g cf S} (A : AttAt y s lines g cf S) : cf.ldh = 7 := by
  rw [Closed.fill_ldh A.fill, y_eq A]
  exact yFull_ldh

/-- **The KFD score bound is the closed constant** `smaxW = 2^7 · clamp · clamp`. -/
theorem smOf_eq {y s lines g cf S} (A : AttAt y s lines g cf S) : Att.smOf cf = Closed.smaxW := by
  unfold Att.smOf Closed.smaxW
  rw [ldh_eq A]

/-- The group configuration's numbers: S = 12, rx = 8, kFD = 16, every shift 8. -/
theorem cfg {y s lines g cf S} (A : AttAt y s lines g cf S) :
    cf.S = 12 ∧ cf.rx = 8 ∧ cf.kFD = 16 ∧ ∀ x ∈ cf.sh.toList, x = 8 :=
  Stored.cfg_stored A.fill A.scales A.below

/-- **KR**: words `rowKR 8`. -/
theorem tableKR {y s lines g cf S} (A : AttAt y s lines g cf S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .kr)
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF ((Att.rowsOf 16 (Attention.rowKR 8)).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) :=
  Stored.tableAt_KR_stored A.fill A.scales A.below A.shape ha hk u hu v hv o hsp

/-- **WH**: words `rowWH`. -/
theorem tableWH {y s lines g cf S} (A : AttAt y s lines g cf S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .wh)
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF ((Att.rowsOf 16 Attention.rowWH).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) :=
  Stored.tableAt_WH_stored A.shape ha hk u hu v hv o hsp

/-- **KFD** on 16 coordinates: words `rowKFD refL (shdOf 2307 smaxW 8) 8`, all closed. -/
theorem tableKFD {y s lines g cf S} (A : AttAt y s lines g cf S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .kfd)
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF ((Att.rowsOf 16
      (Attention.rowKFD OnBytes.Road.L5.refL.toArray (Attention.shdOf 2307 Closed.smaxW 8) 8)).getD
        t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  rw [← smOf_eq A] at hsp
  have key := Stored.tableAt_KFD_stored A.fill A.scales A.below A.shape ha hk u
  have h16 : cf.kFD = 16 := (cfg A).2.2.1
  revert key
  generalize cf.kFD = n at h16 ⊢
  subst h16
  intro key
  exact key hu v hv o hsp

/-- R16 has no table words (`tau = none`). -/
theorem tableR16 {y s lines g cf S} (A : AttAt y s lines g cf S)
    {q : ℕ} {a : Attention.ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .r16) :
    a.call.tau = none :=
  Att.tau_R16 A.shape ha hk

end FlashVerify.Lane.Layers.K5
