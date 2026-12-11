import FlashVerify.Lane.Prox.K12ShapeOkChecks
import OnBytes.Slice.BlkCsPlain
import OnBytes.Slice.BlkCsRows
import Johnson.Top.H0.K2Hands.RowsAt

/-! Independent G28 proofs for no-kept switch makers. The premises read
only the incoming envelope and public frame/place metadata, never rowL,
RowChecked, OpenOrd, or the switch's output guard. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Slice VerifiableInference.Desc

/-- All fields other than c are plan/frame dimensions or table membership. -/
structure SwitchEnvelope (S : Statement) (G : Group) (W : SwitchFrame) : Prop where
  place : Own.placeFits S G W.g .main (S.tableBits W.g .main) 0 = true
  table : W.tableBits = S.tableBits W.g .main
  cut : W.mainCut.bits ≤ W.code.logEll
  room : W.code.logEll + (W.rowBits - W.mainCut.bits) ≤ W.tableBits
  bound : W.tableBits ≤ 63

theorem switchEnvelope_lift {S : Statement} {G : Group} {W : SwitchFrame}
    (h : SwitchEnvelope S G W) {f : Form} (hf : Safe W.code.logEll f) :
    Safe (S.tableBits W.g .main)
      (switchLift f W.code.logEll W.mainCut W.rowBits W.tableBits) := by
  rw [← h.table]
  exact safe_switchLift hf _ _ _ h.cut h.room h.bound

/-- With no copies passed to the frame maker, its own arity guard forces
the list of kept places to be empty. No row or form check is involved. -/
theorem switchFrame_noKept {S : Statement} {old : SingleRows} {T : SwitchTarget}
    {g : Nat} {W : SwitchFrame} (h : switchFrame S old T g #[] = some W) :
    W.kept = [] := by
  unfold switchFrame at h
  obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nc, _, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard, Array.size_empty] at h
  split at h
  · rename_i hk
    have hn : (switchKept old).size = 0 := by
      simp only [beq_iff_eq] at hk
      omega
    dsimp only [bind, Option.bind, pure] at h
    cases h
    change (List.range (switchKept old).size).map _ = []
    rw [hn]
    rfl
  · cases h

/-- Public numerical premises before the frame maker. No challenge,
position, symbol, tensor count, or output-row check occurs here. -/
structure SwitchDimensions (S : Statement) (G : Group) (old : SingleRows)
    (T : SwitchTarget) (g : Nat) : Prop where
  place : Own.placeFits S G g .main (S.tableBits g .main) 0 = true
  table : S.tableBits g .main =
    switchRowBits T .main + (S.codes.base.getD T.shape.code default).logEll
  cut : T.main.bits ≤ (S.codes.base.getD old.code default).logEll
  room : (S.codes.base.getD old.code default).logEll +
    (switchRowBits T .main - T.main.bits) ≤
      switchRowBits T .main + (S.codes.base.getD T.shape.code default).logEll
  bound : switchRowBits T .main + (S.codes.base.getD T.shape.code default).logEll ≤ 63
  power : (S.codes.base.getD old.code default).ell =
    2 ^ (S.codes.base.getD old.code default).logEll

theorem switchFrame_envelope {S : Statement} {G : Group} {old : SingleRows}
    {T : SwitchTarget} {g : Nat} {W : SwitchFrame}
    (hd : SwitchDimensions S G old T g)
    (hc : Safe (S.codes.base.getD old.code default).logEll old.c)
    (hW : switchFrame S old T g #[] = some W) :
    SwitchEnvelope S G W ∧ W.code.ell = 2 ^ W.code.logEll ∧ Safe W.code.logEll old.c := by
  unfold switchFrame at hW
  obtain ⟨c, hcode, hW⟩ := Option.bind_eq_some_iff.mp hW
  obtain ⟨z, _, hW⟩ := Option.bind_eq_some_iff.mp hW
  obtain ⟨nc, hnew, hW⟩ := Option.bind_eq_some_iff.mp hW
  have hcd : S.codes.base.getD old.code default = c := by
    rw [Array.getD_eq_getD_getElem?, hcode]; rfl
  have hncd : S.codes.base.getD T.shape.code default = nc := by
    rw [Array.getD_eq_getD_getElem?, hnew]; rfl
  simp only [guard] at hW
  split at hW
  · dsimp only [bind, Option.bind, pure] at hW
    cases hW
    rw [hcd] at hc
    refine ⟨⟨hd.place, ?_, ?_, ?_, ?_⟩, ?_, hc⟩
    · exact (hd.table.trans (by rw [hncd])).symm
    · simpa only [hcd] using hd.cut
    · simpa only [hcd, hncd] using hd.room
    · simpa only [hncd] using hd.bound
    · simpa only [hcd] using hd.power
  · cases hW

theorem g28_restE (S : Statement) (G : Group) (r : Row) (g : Nat) (part : Part)
    (ps : List SwitchPiece) (v : Array E) :
    g28 S G (switchAddRestE r g part ps v) = g28 S G r := by
  unfold g28
  rw [forms_restE]

theorem g28_restF (S : Statement) (G : Group) (r : Row) (g : Nat) (part : Part)
    (ps : List SwitchPiece) (v : Array F) :
    g28 S G (switchAddRestF r g part ps v) = g28 S G r := by
  unfold g28
  rw [forms_restF]

theorem switch_carried_g28 {S : Statement} {G : Group} {W : SwitchFrame}
    (h : SwitchEnvelope S G W) (old : SingleRows)
    (hc : Safe W.code.logEll old.c) (hk : old.kept = #[])
    (r : Row) (hr : Own.swCarried W old = some r) : g28 S G r = true := by
  unfold Own.swCarried at hr
  rw [hk] at hr
  dsimp only [Array.foldlM_empty, bind, Option.bind, pure] at hr
  cases hr
  change g28 S G ((List.range old.masks).foldl _ _) = true
  have he : ∀ (is : List Nat) (a : Row),
      g28 S G (is.foldl (fun r j => switchAddRestE r W.g W.restPart
        (switchPieces W.places (W.parts.maskAt.getD j 0) (old.d.getD j #[]).size)
          (old.d.getD j #[])) a) = g28 S G a := by
    intro is
    induction is with
    | nil => intro a; rfl
    | cons j is ih =>
      intro a
      rw [List.foldl_cons, ih, g28_restE]
  rw [he]
  simp [g28, Row.addForm, h.place, safe_fit (switchEnvelope_lift h hc)]

theorem switch_main_generator_g28 {S : Statement} {G : Group} {W : SwitchFrame}
    (h : SwitchEnvelope S G W) (x : Nat) (y : E)
    (hp : W.code.ell = 2 ^ W.code.logEll) : g28 S G (genMain W x y) = true := by
  have hb : W.code.logEll ≤ 63 := by have := h.room; have := h.bound; omega
  have hf : Safe W.code.logEll (Form.ofTensor (messageTensor W.code x)) := by
    refine ⟨formOk_plain_tensor ?_ rfl hb, ?_⟩
    · exact vars_messageTensor W.code x hp
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact OnBytes.Slice.ProxRun.inOrder_of_plain rfl
  change g28 S G (switchAddRestF _ _ _ _ _) = true
  rw [g28_restF]
  simp [g28, Row.addForm, h.place, safe_fit (switchEnvelope_lift h hf)]

/-- A mask generator has no form summands. This is true for either the
box or the piecewise representation, at arbitrary mask symbols. -/
theorem switch_mask_generator_g28 (S : Statement) (G : Group) (W : SwitchFrame)
    (x j : Nat) (y : E) : g28 S G (genMask W x j y) = true := by
  change g28 S G (switchAddRestF _ _ _ _ _) = true
  rw [g28_restF]
  split
  · simp [g28, Row.add]
  · rw [g28_restF]; simp [g28]

theorem switch_generators_g28 {S : Statement} {G : Group} {W : SwitchFrame}
    (h : SwitchEnvelope S G W) (old : SingleRows) (x : Nat) (sy : Nat → E)
    (hk : W.kept = []) (hm : old.masks = 2)
    (hp : W.code.ell = 2 ^ W.code.logEll) :
    ∀ r ∈ switchGenerators W old x sy, g28 S G r = true := by
  rw [switchGenerators_eq W old x sy hk hm]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact switch_main_generator_g28 h x _ hp
  · exact switch_mask_generator_g28 S G W x 0 _
  · exact switch_mask_generator_g28 S G W x 1 _

/-- Every G28 form guard for the ACTUAL ordered switch rows, independently
of the row-insertion guards. The frame premises contain only dimensions,
code power-of-two, and membership. The input c may omit any tensors. -/
theorem switchRows_g28_noKept (S : Statement) (G : Group) (old : SingleRows)
    (T : SwitchTarget) (g : Nat) (pos : Positions) (y : Array E) (rows : List Row)
    (hk : old.kept = #[]) (hm : old.masks = 2)
    (hframe : ∀ W, switchFrame S old T g #[] = some W →
      SwitchEnvelope S G W ∧ W.kept = [] ∧ W.code.ell = 2 ^ W.code.logEll ∧
        Safe W.code.logEll old.c)
    (hr : Own.swRows S old T g #[] pos y = some rows) :
    ∀ r ∈ rows, g28 S G r = true := by
  obtain ⟨W, carried, L⟩ := VerifiableInference.Desc.First.K2Hands.laid_of
    (show switchRows S old T g #[] pos y = some rows from hr)
  obtain ⟨hw, hwk, hp, hc⟩ := hframe W L.frame
  intro r hmem
  rw [L.rows, List.cons_append, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | hmem | hmem
  · exact switch_carried_g28 hw old hc hk _ L.claim
  · simp only [hwk, List.flatMap_nil, List.not_mem_nil] at hmem
  · obtain ⟨x, _, hr⟩ := List.mem_flatMap.mp hmem
    exact switch_generators_g28 hw old x _ hwk hm hp r hr

/-- Independent complete ordered G28 discharge from the maker, with its
frame obligations reduced to public dimensions before frame construction. -/
theorem switchRows_g28_of_dimensions (S : Statement) (G : Group) (old : SingleRows)
    (T : SwitchTarget) (g : Nat) (pos : Positions) (y : Array E) (rows : List Row)
    (hd : SwitchDimensions S G old T g)
    (hc : Safe (S.codes.base.getD old.code default).logEll old.c)
    (hk : old.kept = #[]) (hm : old.masks = 2)
    (hr : Own.swRows S old T g #[] pos y = some rows) :
    ∀ r ∈ rows, g28 S G r = true := by
  apply switchRows_g28_noKept S G old T g pos y rows hk hm _ hr
  intro W hW
  obtain ⟨he, hp, hc'⟩ := switchFrame_envelope hd hc hW
  exact ⟨he, switchFrame_noKept hW, hp, hc'⟩

end FlashVerify.Lane.Prox.K12Shape
