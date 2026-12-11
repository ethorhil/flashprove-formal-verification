import FlashVerify.Tables.StoredClosed
import FlashVerify.Tables.TableAtHead

/-!
# The head's table circuits at the stored full-size files

The verifier's head layout is `Head.layout (headShape PW yFull) yFull.tauFC`
(`OnBytes/Model/VerifyPublic.lean:49`; upstream's ledger premise p13,
`Johnson/AtFull/Public/Ledger.lean:53`). At the stored files:
* `headShape PW yFull` is the closed record `hSW` (upstream's `{ Cond.hFull with lPd := 13 }`,
  `shape_at_stored`, `Johnson/Goal/Meaning/HeadAtFullIs.lean:44`, with `Values.lPd_W`), whose
  famF, digSh, tabS are 24, 8, 4 (kernel evaluation);
* `yFull.tauFC` is the FC words `tauFCw` (`layout_stored` and `tables_of_layout`).
So the FE and FC circuits compute `Forest.tableAt` of every FE / FC call of every head layout that
the verifier's routine returns there. That it returns is upstream's `AtFull.Head.layout_returns`
(`Johnson/AtFull/Head/LayoutAtFull.lean:263`), whose module is not built (1,218 unbuilt modules in
its closure); it is not needed for the value: the theorems quantify over the returned layout.
-/

set_option maxRecDepth 100000

namespace FlashVerify.Tables.HeadStored
open OnBytes OnBytes.Model OnBytes.Model.Layer OnBytes.Slice
open OnBytes.Road.K4.Trial

/-- The head's shape at the stored files: `headShape` at the stored scan, with lPd = 13. -/
def hSW : Head.Shape :=
  let P := Stored.PWc
  let h := P.h
  { lt := h.lt, la := h.la, d := h.d, lPd := 13, V := h.V, MF := h.MF, KF := h.KF,
    epsF := h.epsF, toksrc := h.toksrc, clipC := h.clipC, theta := h.theta, cap := h.cap,
    logS := h.logS, digSh := h.digSh, tabS := h.tabS, famF := h.famF, lmhf := h.lmhf,
    NHf := h.NHf, lmhd := h.lmhd, lmhr := h.lmhr, lmbH := h.lmbH, wbEmb := h.wbH.getD 0 0,
    wbHead := h.wbH.getD 1 0, iotaH := h.iotaH.toList, nmin := h.nmin,
    NMINH := P.settings.nminH, LIDB := P.settings.lidb, XL := P.XL, polCallsH := P.polCallsH }

/-- The layers' layout at the stored files has lPd = 13 (upstream `Values.lPd_W`). -/
theorem lPd_stored : Values.yFull.lPd = 13 := Values.lPd_W

/-- **The verifier's head shape at the stored files** is `hSW`. -/
theorem headShape_stored : Verify.headShape Stored.PWc Values.yFull = hSW := by
  unfold Verify.headShape hSW
  rw [lPd_stored]

/-- The FE table's numbers at the stored files, by kernel evaluation. -/
theorem hSW_FE : hSW.famF = 24 ∧ hSW.digSh = 8 ∧ hSW.tabS = 4 := by decide +kernel

/-- The FC words of the layers' layout at the stored files. -/
theorem tauFC_stored : Values.yFull.tauFC = tauFCw :=
  (tables_of_layout Closed.layout_stored).2.2.2.2.2

/-- The verifier's head layout at the stored files, at its closed shape and FC words. -/
theorem layout_closed {L : Head.HL}
    (hy : Head.layout (Verify.headShape Stored.PWc Values.yFull) Values.yFull.tauFC = .ok L) :
    Head.layout hSW tauFCw = .ok L := by
  rw [headShape_stored, tauFC_stored] at hy
  exact hy

/-- **FE at the stored files**: for every FE call c of the head layout that the verifier returns,
the circuit with the words `tauFEOf 24 8 4` computes `Forest.tableAt c u`. -/
theorem tableAt_FE {L : Head.HL}
    (hy : Head.layout (Verify.headShape Stored.PWc Values.yFull) Values.yFull.tauFC = .ok L)
    {q : ℕ} {c : Call} (hc : L.cl[q]? = some c) {cd : CallD} (hcq : L.calls[q]? = some cd)
    (hk : cd.kind = "FE")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (Head.tauFEw.getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt c u) := by
  obtain ⟨h1, h2, h3⟩ := hSW_FE
  exact Head.tableAt_FE (layout_closed hy) h1 h2 h3 hc hcq hk u hu v hv o hsp

/-- **FC at the stored files**: the words are the layers' FC words `tauFCw`. -/
theorem tableAt_FC {L : Head.HL}
    (hy : Head.layout (Verify.headShape Stored.PWc Values.yFull) Values.yFull.tauFC = .ok L)
    {q : ℕ} {c : Call} (hc : L.cl[q]? = some c) {cd : CallD} (hcq : L.calls[q]? = some cd)
    (hk : cd.kind = "FC")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFCw.getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt c u) :=
  Head.tableAt_FC (layout_closed hy) hc hcq hk u hu v hv o hsp

end FlashVerify.Tables.HeadStored
