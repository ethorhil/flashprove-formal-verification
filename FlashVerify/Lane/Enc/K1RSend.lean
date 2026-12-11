import FlashVerify.Lane.Enc.K1REnsemble
import FlashVerify.Lane.Enc.K1ChunkSend
import FlashVerify.Lane.Enc.K1RRows

/-!
# K1-Cr: K1-1f's `Send.circuitRows` as the step's send gadget, and the end theorems

The step's send input with rows (`SendInR e1 12 nr`, `nr = cellsL ms`) feeds `Send.circuitRows plK1
ms` through K1-C's limb adapter (`ExtW`): drawn elements as limb words, answers as 4 `BetaC`, round
numbers and roots as the plan's constants, the row cells as they are (`adaptR`).

* `canonB`, `canonB_of`: a drawn element's limb words, when `Ok` and spelling the element, are its
  canonical limbs (`c.val % 2^32`, `c.val / 2^32`); `viewOf`: the cells a row binding reads.
* `BdK ms`: the rows are bound to the cut cells (`MsgsBound` at `viewOf`) and `Shaped`; unique
  (`bdK_unique`, from `msgs_unique`).
* `rowsDec p d sent ms`: K1's decision with rows: `sendP groundG p true d sent`, then the state
  after's `sampleRows` of each planned message.
* `tie_sendR`: `SendTieR` for `adaptR` at `rowsDec`, from `soundRowsS`, with the plan facts
  `PlanSend plK1 p d sent`, `d.roots = R0` and `ms = (todo.zip shapes).map (msgOf codes)`.
* `ensemble_soundnessRS`, `chunkSoundRRS`: the end theorems with `Send.circuitRows`.
-/

namespace FlashVerify.Lane.Enc.K1Chunk.Inst

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext)
open FlashVerify.Lane.Enc.Send (BetaC CntC SendPlan CellSpec MsgPlan cellsL RowsIn RowsSpec)
open OnBytes Desc.Plain

/-! ## Canonical limbs -/

/-- A field cell's canonical limb word. -/
def canonW (c : F P) : Word (F P) := ⟨((c.val % 2 ^ 32 : ℕ) : F P), ((c.val / 2 ^ 32 : ℕ) : F P)⟩

/-- An element's canonical limb words. -/
def canonB (y : Ext (F P)) : BetaC (F P) := ⟨canonW y.c0, canonW y.c1, canonW y.c2⟩

theorem canonW_of (c : F P) (w : Word (F P)) (hw : w.Ok) (h : u64OfF c = w.toU) : w = canonW c := by
  have hP := pGold
  have hc := ZMod.val_lt c
  obtain ⟨lo, hi⟩ := w
  obtain ⟨hl, hh⟩ := hw
  simp only at hl hh
  have e := congrArg UInt64.toNat h
  rw [show u64OfF c = UInt64.ofNat c.val from rfl, Word.toU, Word.value, UInt64.toNat_ofNat',
    UInt64.toNat_ofNat'] at e
  simp only at e
  simp only [canonW, Word.mk.injEq]
  constructor
  · rw [← ZMod.natCast_zmod_val lo]; congr 1; omega
  · rw [← ZMod.natCast_zmod_val hi]; congr 1; omega

theorem canonB_of (y : Ext (F P)) (b : BetaC (F P)) (hb : b.Ok) (h : extWordsOf y = b.toE.triple) :
    b = canonB y := by
  simp only [extWordsOf, Send.BetaC.toE, OnBytes.E.triple, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨b0, b1, b2⟩ := b
  obtain ⟨k0, k1, k2⟩ := hb
  simp only [canonB, Send.BetaC.mk.injEq]
  exact ⟨canonW_of _ _ k0 h0, canonW_of _ _ k1 h1, canonW_of _ _ k2 h2⟩

/-- The answer words as 4 answer elements. -/
def ansVals (an : Vector (Word (F P)) 12) : Vector (BetaC (F P)) 4 :=
  Vector.ofFn fun k : Fin 4 =>
    ⟨an[3 * k.val]'(by omega), an[3 * k.val + 1]'(by omega), an[3 * k.val + 2]'(by omega)⟩

/-- **The cells a row binding reads**, as `Send.RowsIn`: the drawn elements' canonical limbs, the
answers, the row cells (round numbers and roots 0: `MsgsBound` does not read them). -/
def viewOf {nr : ℕ} (y : SendInR e1 12 nr (F P)) : RowsIn plK1.sd plK1.need nr (F P) :=
  ⟨⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, (y.sd.map canonB : Vector (BetaC (F P)) 31), ansVals y.an, ⟨0, 0⟩⟩, y.rows⟩

/-- **The rows are bound to the cut cells** (`MsgsBound` at `viewOf`, seeds of 30 coordinates) and
are sample rows with no runs and no forms. -/
def BdK (ms : List MsgPlan) (y : SendInR e1 12 (cellsL ms) (F P)) (rs : RowsK) : Prop :=
  Send.MsgsBound plK1.bits (viewOf y) ms rs 0 0 ∧ Send.Shaped rs

theorem bdK_unique (ms : List MsgPlan) (y : SendInR e1 12 (cellsL ms) (F P)) (r r' : RowsK)
    (h : BdK ms y r) (h' : BdK ms y r') : r = r' :=
  Send.msgs_unique _ _ ms r r' 0 0 h.1 h'.1 h.2 h'.2

/-! ## `circuitRows` with a constant witness count

`Send.allA`'s witness count is a recursion on the slot list, so it is not definitionally constant in
the input; a circuit calling `circuitRows` on witnessed cells (the limb words) then fails
`elaborate_circuit`'s offset check. `allK` is `allA` with its count stated as a constant
(`allA_len`), `rowsK` is `circuitRows` on `allK` (same rows, same spec). -/

section RowsK
open FlashVerify.Lane.Enc.Send (rowA allA both bothElaborated rowAElaborated RowsOk slotsL)

theorem rowA_len (R : Send.RowPlan) (si off sd na nr : ℕ) (x y : Var (RowsIn sd na nr) (F P)) :
    (rowA R si off sd na nr).localLength x = (rowA R si off sd na nr).localLength y := rfl

theorem allA_len (sd na nr : ℕ) : ∀ (l : List Send.Slot) (x y : Var (RowsIn sd na nr) (F P)),
    (allA sd na nr l).1.localLength x = (allA sd na nr l).1.localLength y
  | [], _, _ => rfl
  | s :: l, x, y => by
    have h1 := rowA_len s.R s.seed s.off sd na nr x y
    have h2 := allA_len sd na nr l x y
    show (rowA s.R s.seed s.off sd na nr).localLength x + (allA sd na nr l).1.localLength x =
      (rowA s.R s.seed s.off sd na nr).localLength y + (allA sd na nr l).1.localLength y
    omega

theorem rowA_guar (R : Send.RowPlan) (si off sd na nr : ℕ) :
    (rowA R si off sd na nr).channelsWithGuarantees = [] := by
  first
    | rfl
    | simp [rowA, rowAElaborated, circuit_norm, Send.RowE, Send.EqExt.circuit]

theorem allA_guar (sd na nr : ℕ) : ∀ (l : List Send.Slot),
    (allA sd na nr l).1.channelsWithGuarantees = []
  | [] => rfl
  | s :: l => by
    have h1 := rowA_guar s.R s.seed s.off sd na nr
    have h2 := allA_guar sd na nr l
    first
      | (show (rowA s.R s.seed s.off sd na nr).channelsWithGuarantees ++
            (allA sd na nr l).1.channelsWithGuarantees = []
         rw [h1, h2]; rfl)
      | (show (rowA s.R s.seed s.off sd na nr).channelsWithGuarantees ++
            (allA sd na nr l).1.channelsWithGuarantees = []
         rw [h1, h2])
      | (simp only [allA, both, bothElaborated, circuit_norm]; simp [h1, h2])

/-- `allA` with a constant witness count. -/
def allK (sd na nr : ℕ) (l : List Send.Slot) : FormalAssertion (F P) (RowsIn sd na nr) :=
  { (allA sd na nr l).1 with
    elaborated := { (allA sd na nr l).1.elaborated with
      localLength := fun _ => (allA sd na nr l).1.localLength (varFromOffset (RowsIn sd na nr) 0)
      localLength_eq := fun x o => ((allA sd na nr l).1.elaborated.localLength_eq x o).trans
        (allA_len sd na nr l x _) } }

@[circuit_norm] theorem allK_req (sd na nr : ℕ) (l : List Send.Slot) :
    (allK sd na nr l).channelsWithRequirements = [] := (allA sd na nr l).2.2.2

theorem allK_guar (sd na nr : ℕ) (l : List Send.Slot) :
    (allK sd na nr l).channelsWithGuarantees = [] := allA_guar sd na nr l

def rowsMainK (Pl : SendPlan) (ms : List MsgPlan)
    (x : Var (RowsIn Pl.sd Pl.need (cellsL ms)) (F P)) : Circuit (F P) Unit := do
  Send.circuit Pl x.send
  allK Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0) x

instance rowsElaboratedK (Pl : SendPlan) (ms : List MsgPlan) :
    ElaboratedCircuit (F P) (RowsIn Pl.sd Pl.need (cellsL ms)) unit (rowsMainK Pl ms) := by
  elaborate_circuit

/-- **`Send.circuitRows` with a constant witness count** (same rows, spec `RowsSpec`). -/
def rowsK (Pl : SendPlan) (ms : List MsgPlan) :
    FormalAssertion (F P) (RowsIn Pl.sd Pl.need (cellsL ms)) where
  main := rowsMainK Pl ms
  Spec := RowsSpec Pl ms
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [rowsMainK]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [allK_req, (allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.2]
  soundness := by
    circuit_proof_start [rowsMainK]
    obtain ⟨h1, h2⟩ := h_holds
    have hA := h1 trivial
    have hB := ((allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.1 _).1
      (h2 ((allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.1 _))
    have hR := (allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.2
    first
      | exact ⟨hA, hB⟩
      | exact ⟨hA, hB, trivial⟩
      | exact ⟨hA, hB, Or.inl hR⟩
      | exact ⟨⟨hA, hB⟩, Or.inl hR⟩
      | (refine ⟨hA, hB, ?_⟩; simp [hR, allK_req])
      | (refine ⟨⟨hA, hB⟩, ?_⟩; simp [hR, allK_req])
  completeness := by
    circuit_proof_start [rowsMainK]
    exact ⟨⟨trivial, h_spec.1⟩, (allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.1 _,
      ((allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.1 _).2 h_spec.2⟩

end RowsK

/-! ## The adapter with rows -/

def adaptRMain (R0 : ℕ) (ms : List MsgPlan) (x : Var (SendInR e1 12 (cellsL ms)) (F P)) :
    Circuit (F P) Unit := do
  let ws ← Circuit.map x.sd ExtW
  rowsK plK1 ms ⟨⟨cntV, ws, ansV x.an,
    ⟨.const ((R0 : ℕ) : F P), .const ((R0 + 2 : ℕ) : F P)⟩⟩, x.rows⟩

instance adaptRElaborated (R0 : ℕ) (ms : List MsgPlan) :
    ElaboratedCircuit (F P) (SendInR e1 12 (cellsL ms)) unit (adaptRMain R0 ms) := by
  elaborate_circuit

/-- The send cells with rows `w` read the step's cells `x`: as `Rel`, and the row cells are the
step's. -/
def RelR' (R0 : ℕ) (ms : List MsgPlan) (x : SendInR e1 12 (cellsL ms) (F P))
    (w : RowsIn plK1.sd plK1.need (cellsL ms) (F P)) : Prop :=
  Rel R0 ⟨x.sd, x.an⟩ w.send ∧ w.rows = x.rows

set_option maxHeartbeats 8000000 in
theorem adaptRSoundness (R0 : ℕ) (ms : List MsgPlan) :
    GeneralFormalCircuit.Soundness (Input := SendInR e1 12 (cellsL ms)) (Output := unit) (F P)
    (adaptRMain R0 ms) (fun _ _ => True)
    (fun x _ _ => ∃ w, RowsSpec plK1 ms w ∧ RelR' R0 ms x w) := by
  circuit_proof_start [adaptRMain, rowsK, ExtW]
  obtain ⟨hw, hc⟩ := h_holds
  refine ⟨_, hc, ⟨fun k hk => ?_, fun k => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := hw k
    rw [← h_input.1, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
    simp only [← getElem_eval_vector, Vector.getElem_mapIdx] at hk ⊢
    simp only [circuit_norm, explicit_provable_type] at hk ⊢
    exact h1 hk
  · rw [← h_input.2.1]
    simp only [← getElem_eval_vector, ansV, Vector.getElem_ofFn]
    simp only [circuit_norm, explicit_provable_type, getElem_eval_vector]
  · simp [cntV, circuit_norm, explicit_provable_type]
  · simp [circuit_norm, explicit_provable_type]
  · rw [← h_input.2.2]

/-- The honest prover's cells: every reading of the step's cells passes `circuitRows`' spec. -/
def AdaptHonestR (R0 : ℕ) (ms : List MsgPlan) (x : SendInR e1 12 (cellsL ms) (F P)) : Prop :=
  ∀ w, (∀ k : Fin 31, (w.send.drawn[k.val]).Ok) → RelR' R0 ms x w → RowsSpec plK1 ms w

set_option maxHeartbeats 8000000 in
theorem adaptRCompleteness (R0 : ℕ) (ms : List MsgPlan) :
    GeneralFormalCircuit.Completeness (Input := SendInR e1 12 (cellsL ms)) (Output := unit) (F P)
    (adaptRMain R0 ms) (fun x _ _ => AdaptHonestR R0 ms x) (fun _ _ _ => True) := by
  circuit_proof_start [adaptRMain, rowsK, ExtW]
  have hw := h_env
  refine h_assumptions ⟨⟨_, _, _, _⟩, _⟩ (fun k => ?_) ⟨⟨fun k hk => ?_, fun k => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := (hw k).2.1
    simp only [← getElem_eval_vector, Vector.getElem_mapIdx]
    simp only [circuit_norm, explicit_provable_type]
    exact h1
  · have h1 := (hw k).1
    rw [← h_input.1, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
    simp only [← getElem_eval_vector, Vector.getElem_mapIdx] at hk ⊢
    simp only [circuit_norm, explicit_provable_type] at hk ⊢
    exact h1 hk
  · rw [← h_input.2.1]
    simp only [← getElem_eval_vector, ansV, Vector.getElem_ofFn]
    simp only [circuit_norm, explicit_provable_type, getElem_eval_vector]
  · simp [cntV, circuit_norm, explicit_provable_type]
  · simp [circuit_norm, explicit_provable_type]
  · rw [← h_input.2.2]

/-- **The adapter with rows: the step's cells through K1-1f's `Send.circuitRows plK1 ms`.** -/
def adaptR (R0 : ℕ) (ms : List MsgPlan) : GeneralFormalCircuit (F P) (SendInR e1 12 (cellsL ms)) unit where
  main := adaptRMain R0 ms
  elaborated := adaptRElaborated R0 ms
  Spec x _ _ := ∃ w, RowsSpec plK1 ms w ∧ RelR' R0 ms x w
  ProverAssumptions x _ _ := AdaptHonestR R0 ms x
  channelsWithRequirements := []
  soundness := adaptRSoundness R0 ms
  completeness := adaptRCompleteness R0 ms

theorem adaptR_guar (R0 : ℕ) (ms : List MsgPlan) (c : RawChannel (F P))
    (h : c ∈ (adaptR R0 ms).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [adaptR, adaptRElaborated, circuit_norm]
  intro h
  have hg := allA_guar plK1.sd 4 (cellsL ms) (Send.slotsL 30 ms 0)
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hg
  first
    | (rw [hg] at h; simp at h)
    | (simp only [hg] at h; simp at h)
    | exact absurd (hg ▸ h) (List.not_mem_nil)
    | (simp [rowsK, rowsElaboratedK, Send.circuit, ExtW, Limbs, circuit_norm, hg] at h)

theorem adaptR_req (R0 : ℕ) (ms : List MsgPlan) : (adaptR R0 ms).channelsWithRequirements = [] := rfl

/-! ## K1's decision with rows, from `circuitRows`' soundness -/

variable {L : Type}

/-- **K1's decision with rows**: upstream's `sendP` (own = true) on the arm state `d`, then the
state after's sample rows of each planned message. -/
def rowsDec (p : GPar) (d : DState L) (sent : Array OracleNotice) (ms : List MsgPlan) :
    Fmt.RoundView → Fmt.RoundView → Option RowsK :=
  fun r₁ r₂ => (sendP groundG p true d sent r₁ r₂).map fun out =>
    ms.map fun m => (m.o, ((out.2.2.2.2.st.oracles[m.o]?).map (·.sampleRows)).getD #[])

/-- **The adapter's soundness gives the step's decision tie with rows.** -/
theorem tie_sendR (R0 : ℕ) (hR0 : R0 < 2 ^ 48) (ms : List MsgPlan) (p : GPar) (d : DState L)
    (sent : Array OracleNotice) (pl : Send.PlanSend plK1 p d sent) (hroots : d.roots = R0)
    (hm : ms = ((Send.todoOf pl.ids pl.d₁.st).zip pl.shapes).map (Send.msgOf pl.d₁.st.codes)) :
    SendTieR e1 4 12 (cellsL ms) hE (adaptR R0 ms) (BdK ms) (rowsDec p d sent ms) := by
  rintro x o data ⟨w, hrs, ⟨hd, ha, hcnt, hrt⟩, hrw⟩ -
  have hok : ∀ k : Fin 31, (w.send.drawn[k.val]).Ok := fun k => hrs.1.2.1.1 k
  have hdr : ∀ k (hk : k < plK1.sd),
      (⟨[], ⟨x.sd.toList.map extWordsOf, [], [], none⟩⟩ : Fmt.RoundView).drawn.elems[k]? =
        some (w.send.drawn[k]).toE.triple := by
    intro k hk
    have := hd ⟨k, hk⟩ (hok ⟨k, hk⟩)
    show (x.sd.toList.map extWordsOf)[k]? = _
    rw [List.getElem?_eq_getElem (by simp only [List.length_map, Vector.length_toList]; exact hk),
      Option.some_inj, List.getElem_map, Vector.getElem_toList]
    exact this
  have han : ∀ k (hk : k < plK1.need),
      (⟨(ansOf 4 (x.an.toList.map Word.toU)).map .answer, noDrawn⟩ : Fmt.RoundView).vals[k]? =
        some (.answer (w.send.answers[k]).toE.triple) := by
    intro k hk
    have e := ha ⟨k, hk⟩
    have hk4 : k < 4 := hk
    show ((ansOf 4 (x.an.toList.map Word.toU)).map Fmt.ItemValue.answer)[k]? = _
    rw [List.getElem?_eq_getElem (by rw [List.length_map, length_ansOf]; exact hk4), Option.some_inj,
      List.getElem_map]
    congr 1
    simp only [ansOf, List.getElem_ofFn]
    simp only at e
    rw [e]
    simp only [Send.BetaC.toE, OnBytes.E.triple]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, Vector.length_toList]; omega),
      List.getD_eq_getElem _ _ (by simp only [List.length_map, Vector.length_toList]; omega),
      List.getD_eq_getElem _ _ (by simp only [List.length_map, Vector.length_toList]; omega)]
    simp only [List.getElem_map, Vector.getElem_toList]
  have hro : w.send.roots.r.val = d.roots := by
    rw [hrt]; show ((R0 : ℕ) : F P).val = d.roots; rw [hroots]; exact val_lit R0 hR0
  have ht : Send.Tie plK1 w.send d ⟨[], ⟨x.sd.toList.map extWordsOf, [], [], none⟩⟩
      ⟨(ansOf 4 (x.an.toList.map Word.toU)).map .answer, noDrawn⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdr, han, hro⟩ <;>
      (rw [hcnt]; simp [noDrawn, ansOf, val31, val4])
  obtain ⟨d₂, ⟨hs⟩, -, rs, hmb, hsh, hX⟩ := Send.soundRowsS plK1 ms w hrs p d sent _ _ pl ht hm
  have hsp := (Send.spec_iff _ _ _ _ _ _ _ _).1 ⟨hs⟩
  refine ⟨rs, ?_, ?_, hsh⟩
  · simp only [rowsDec]
    rw [hsp]
    exact congrArg some <| Send.map_rows_eq _ w (fun o => (d₂.st.oracles[o]?).map (·.sampleRows)) ms rs 0 0 hmb
      (fun m hm => by obtain ⟨X, h1, h2⟩ := hX m hm; simp [h1, h2])
  · refine Send.msgsBound_congr _ w (viewOf x) ?_ ?_ hrw ms rs 0 0 hmb
    · apply Vector.ext
      intro i hi
      have hi' : i < 31 := hi
      simp only [viewOf, Vector.getElem_map]
      exact canonB_of _ _ (hok ⟨i, hi'⟩) (hd ⟨i, hi'⟩ (hok ⟨i, hi'⟩))
    · apply Vector.ext
      intro i hi
      have hi' : i < 4 := hi
      simp only [viewOf, ansVals, Vector.getElem_ofFn]
      exact ha ⟨i, hi'⟩

/-! ## The ensemble with `Send.circuitRows` -/

variable (lab : ℕ) (hlab : lab < 2 ^ 48) (r0 : ℕ) (hr : r0 + 1 < 2 ^ 48) (R0 : ℕ) (hR0 : R0 < 2 ^ 48)
  (ms : List MsgPlan) [NeZero (ProvableType.size (K1CellsR 8 e1 12 (cellsL ms)))]
  (h2 : 2 ≤ ProvableType.size (K1CellsR 8 e1 12 (cellsL ms)))
  (hL : 8 * (ProvableType.size (K1CellsR 8 e1 12 (cellsL ms)) + 2) < 2 ^ 64)
  (p : GPar) (d : DState L) (sent : Array OracleNotice) (pl : Send.PlanSend plK1 p d sent)
  (hroots : d.roots = R0)
  (hm : ms = ((Send.todoOf pl.ids pl.d₁.st).zip pl.shapes).map (Send.msgOf pl.d₁.st.codes)) (nP nO : ℕ)
  (stepPad : Pilot.ChunkVm.StepIn (K1CellsR 8 e1 12 (cellsL ms)) (SHR 8 e1 e2 12 (cellsL ms)) (F P))
  (entryPad : Pilot.ChunkVm.EnIn (K1CellsR 8 e1 12 (cellsL ms)) (F P))
  (exitPad : Pilot.ChunkVm.ExIn (K1CellsR 8 e1 12 (cellsL ms)) unit (F P))

/-- **Ensemble soundness with K1-1f's `Send.circuitRows`**: each public tuple meets `ChunkSpecR` for
the K1 send part whose decision is `sendP groundG p true d sent` with the state after's new sample
rows, kept in the state and bound to the cut cells (`BdK`: `MsgsBound`, shaped). Plan facts:
`PlanSend`, `d.roots = R0`, `ms = (todo.zip shapes).map (msgOf codes)`. -/
theorem ensemble_soundnessRS (balance : Balance (F P)) :
    (ensembleR (cellsL ms) h2 hL lab hlab r0 hr (rowsDec p d sent ms) (adaptR R0 ms) (fun _ _ => trivial)
      (BdK ms) (bdK_unique ms) (tie_sendR R0 hR0 ms p d sent pl hroots hm) (adaptR_guar R0 ms)
      (adaptR_req R0 ms) nP nO stepPad entryPad exitPad balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (RR 8 e1 4 12 (cellsL ms) (BdK ms) (bdK_unique ms))
        (cuts1R lab r0 8 e1 e2 144 4 (rowsDec p d sent ms)) (sb1R 8 e1 12 (cellsL ms))
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) :=
  ensemble_soundnessR (cellsL ms) h2 hL lab hlab r0 hr _ _ _ _ _ _ _ _ nP nO stepPad entryPad exitPad balance

/-- **The K1 send part's `ChunkSoundR`** with `Send.circuitRows`. -/
theorem chunkSoundRRS (b : Balance (F P)) :
    Ledger.ChunkSoundR (RR 8 e1 4 12 (cellsL ms) (BdK ms) (bdK_unique ms))
      (fun _ => (ensembleR (cellsL ms) h2 hL lab hlab r0 hr (rowsDec p d sent ms) (adaptR R0 ms)
        (fun _ _ => trivial) (BdK ms) (bdK_unique ms) (tie_sendR R0 hR0 ms p d sent pl hroots hm)
        (adaptR_guar R0 ms) (adaptR_req R0 ms) nP nO stepPad entryPad exitPad b).ensemble)
      (cuts1R lab r0 8 e1 e2 144 4 (rowsDec p d sent ms)) (sb1R 8 e1 12 (cellsL ms)) (fun _ _ => True)
      (fun _ _ => True) :=
  chunkSoundRR (cellsL ms) h2 hL lab hlab r0 hr _ _ _ _ _ _ _ _ nP nO stepPad entryPad exitPad b

end FlashVerify.Lane.Enc.K1Chunk.Inst
