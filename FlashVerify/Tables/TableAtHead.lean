import FlashVerify.Tables.TableAt
import OnBytes.Model.Look
import OnBytes.Model.HeadLayout

/-!
# The TableAt circuit computes `Forest.tableAt` of the head's calls FC and FE

The head's lookup records (`Head.lookups`, `OnBytes/Model/HeadLayout.lean:384`): an FC call carries
the table `tauFC` that the caller passes to `Head.layout` (the layers' FC table, `tauFCw` at the stored
files), an FE call the table `tauFEOf famF digSh tabS` (HeadLayout.lean:255). `cl_of_layoutH` is
copied from upstream (`Johnson/Road/HeadTabs.lean:388`, large unbuilt closure).
-/

namespace FlashVerify.Tables.Head
open OnBytes OnBytes.Model OnBytes.Slice FlashVerify.Tables

/-- `Forest.tableAt` with an explicit table is `tableBody` (as `Tables.tableAt_eq_body` in
TableAtTie.lean; restated so this file needs no unbuilt file of ours). -/
theorem tableAt_eq_body' (c : Call) (rows : Array UInt64) (hτ : c.tau = some rows) (u : Array E) :
    Forest.tableAt c u = tableBody rows u := by
  have e : eqTab u = eqTabBody u := by unfold eqTab eqTabStep eqTabBody; rfl
  unfold Forest.tableAt tableBody
  rw [hτ, e]

theorem ok_of_bind {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The records of the calls in a head layout that the verifier returns (upstream
`OnBytes.Road.cl_of_layoutH`). -/
theorem cl_of_layoutH {h : Head.Shape} {tauFC : Array UInt64} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) : ∃ fs : Forest.Shape,
      L.cl = (Head.lookups h tauFC (Head.tauFEOf h.famF h.digSh h.tabS)
        L.calls.toList).mapIdx fun q c => { c with iota := fs.iota.getD q 0 } := by
  unfold Head.layout at hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨L0, -, hy⟩ := ok_of_bind hy
  obtain ⟨calls, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨fs, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨kb, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨pub, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  obtain ⟨-, -, hy⟩ := ok_of_bind hy
  cases hy
  exact ⟨fs, rfl⟩

/-- The record of call q of a head layout, from the call's line. -/
theorem cl_getElem? {h : Head.Shape} {tauFC : Array UInt64} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) {q : ℕ} {c : Call} (hc : L.cl[q]? = some c) :
    ∃ cd, L.calls[q]? = some cd ∧ ∃ i, c = { (Head.lookups h tauFC
      (Head.tauFEOf h.famF h.digSh h.tabS) [cd]).getD 0 default with iota := i } := by
  obtain ⟨fs, e⟩ := cl_of_layoutH hy
  rw [e] at hc
  simp only [Array.getElem?_mapIdx, Option.map_eq_some_iff] at hc
  obtain ⟨c0, h0, rfl⟩ := hc
  unfold Head.lookups at h0
  simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at h0
  obtain ⟨cd, hcd, rfl⟩ := h0
  refine ⟨cd, by simpa using hcd, fs.iota.getD q 0, ?_⟩
  simp [Head.lookups]

/-- An FE call's record carries the head's FE table. -/
theorem cl_tau_FE {h : Head.Shape} {tauFC : Array UInt64} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) {q : ℕ} {c : Call} (hc : L.cl[q]? = some c)
    {cd : CallD} (hcq : L.calls[q]? = some cd) (hk : cd.kind = "FE") :
    c.tau = some (Head.tauFEOf h.famF h.digSh h.tabS) := by
  obtain ⟨cd', hcd', i, rfl⟩ := cl_getElem? hy hc
  rw [hcq] at hcd'
  cases hcd'
  simp [Head.lookups, hk]

/-- An FC call's record carries the table that the caller passed. -/
theorem cl_tau_FC {h : Head.Shape} {tauFC : Array UInt64} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) {q : ℕ} {c : Call} (hc : L.cl[q]? = some c)
    {cd : CallD} (hcq : L.calls[q]? = some cd) (hk : cd.kind = "FC") :
    c.tau = some tauFC := by
  obtain ⟨cd', hcd', i, rfl⟩ := cl_getElem? hy hc
  rw [hcq] at hcd'
  cases hcd'
  simp [Head.lookups, hk]

/-- The FE words at the stored files (F = 24, sh = 8, sT = 4, as upstream's `isLut_of_layout`). -/
def tauFEw : Array UInt64 := Head.tauFEOf 24 8 4

/-- **The circuit with the FE words computes the head lookup's FE table value.** -/
theorem tableAt_FE {h : Head.Shape} {tauFC : Array UInt64} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) (hF : h.famF = 24) (hs : h.digSh = 8) (hT : h.tabS = 4)
    {q : ℕ} {c : Call} (hc : L.cl[q]? = some c) {cd : CallD} (hcq : L.calls[q]? = some cd)
    (hk : cd.kind = "FE")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFEw.getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt c u) := by
  have hτ := cl_tau_FE hy hc hcq hk
  rw [hF, hs, hT] at hτ
  rw [tableAt_eq_body' c tauFEw hτ u]
  exact tableBody_of_spec 16 tauFEw u hu v hv o hsp

/-- **The circuit with the caller's FC words computes the head lookup's FC table value.** -/
theorem tableAt_FC {h : Head.Shape} {tauFC : Array UInt64} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L)
    {q : ℕ} {c : Call} (hc : L.cl[q]? = some c) {cd : CallD} (hcq : L.calls[q]? = some cd)
    (hk : cd.kind = "FC")
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hsp : (E3.TableAt 16 fun t => toF (tauFC.getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt c u) := by
  rw [tableAt_eq_body' c tauFC (cl_tau_FC hy hc hcq hk) u]
  exact tableBody_of_spec 16 tauFC u hu v hv o hsp

end FlashVerify.Tables.Head
