import FlashVerify.Lane.Enc.K1ChunkEnsemble
import FlashVerify.Lane.Enc.SendCircuit

/-!
# K1-C: K1-1e's `Send.circuit` as the step's send gadget (the adapter)

The step's send input (`K1Chunk.SendIn`: the seed round's drawn elements as field cells, the answer
words) feeds `Send.circuit Pl` (K1-1e, `Lane/Enc/SendCircuit.lean`), which reads the drawn elements
as limb words. The adapter:
* `Limbs`: a field cell `c` as a limb word `⟨lo, hi⟩` with `c = lo + 2^32 hi` and the **canonical
  check** `hi = 2^32 - 1 → lo = 0` (one inverse witness), so that with `lo, hi < 2^32`
  (`Send.circuit`'s range checks) the word is `c`'s value: `u64OfF c = toU` (`limbs_sound`);
* `ExtW`: an element's three coordinates;
* `adapt`: the 31 drawn elements through `ExtW`, the 12 answer words as 4 `BetaC`, the round numbers
  as the plan's constants (`0, 0, 0, 31, 4, 0, 0, 0`), the roots as constants `R0`, `R0 + 2`; then
  `Send.circuit plK1`.

`tie_send`: the adapter's soundness gives `SendTie` for `dec = sendDec` (`sendP groundG p true d
sent … ≠ none`), from `Send.sound` with `Send.PlanSend` and `d.roots = R0` (plan level). So the step's
decision comes from `Send.circuit`'s soundness. `ensemble_soundnessS` / `chunkSoundRS`: the K1 chunk
ensemble with this send gadget.
-/

namespace FlashVerify.Lane.Enc.K1Chunk.Inst

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext)
open FlashVerify.Lane.Enc.Send (BetaC CntC SendPlan CellSpec)
open OnBytes Desc.Plain

/-! ## A field cell as a canonical limb word -/

theorem pGold : (P : ℕ) = 2 ^ 64 - 2 ^ 32 + 1 := by
  rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num

/-- `2^32 - 1` and `2^32` as field constants. -/
abbrev kHi : F P := ((4294967295 : ℕ) : F P)
abbrev kB : F P := ((4294967296 : ℕ) : F P)

theorem limbs_sound (c lo hi t : F P) (h1 : c - (lo + hi * kB) = 0)
    (h2 : lo * ((hi - kHi) * t - 1) = 0) (hl : lo.val < 2 ^ 32) (hh : hi.val < 2 ^ 32) :
    c.val = lo.val + 2 ^ 32 * hi.val := by
  have hP := pGold
  have hv : lo.val + 2 ^ 32 * hi.val < P := by
    by_cases he : hi.val = 2 ^ 32 - 1
    · have hh' : hi = kHi := by
        apply ZMod.val_injective
        rw [he, ZMod.val_natCast_of_lt (by omega)]; norm_num
      rw [hh', sub_self, zero_mul, zero_sub, mul_neg, mul_one, neg_eq_zero] at h2
      rw [h2, ZMod.val_zero, he]; omega
    · omega
  have hc : c = ((lo.val + 2 ^ 32 * hi.val : ℕ) : F P) := by
    rw [sub_eq_zero.mp h1]; push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  rw [hc, ZMod.val_natCast_of_lt hv]

theorem limbs_complete (c lo hi t : F P) (hlo : lo = ((c.val % 2 ^ 32 : ℕ) : F P))
    (hhi : hi = ((c.val / 2 ^ 32 : ℕ) : F P)) (ht : t = (hi - kHi)⁻¹) :
    (c - (lo + hi * kB) = 0 ∧ lo * ((hi - kHi) * t - 1) = 0) ∧
      (lo.val < 2 ^ 32 ∧ hi.val < 2 ^ 32) ∧ c.val = lo.val + 2 ^ 32 * hi.val := by
  have hP := pGold
  have hc := ZMod.val_lt c
  have hm : c.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hd : c.val / 2 ^ 32 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have vlo : lo.val = c.val % 2 ^ 32 := by rw [hlo]; exact ZMod.val_natCast_of_lt (by omega)
  have vhi : hi.val = c.val / 2 ^ 32 := by rw [hhi]; exact ZMod.val_natCast_of_lt (by omega)
  have e1 : c - (lo + hi * kB) = 0 := by
    have : (lo + hi * kB : F P) = ((c.val % 2 ^ 32 + c.val / 2 ^ 32 * 4294967296 : ℕ) : F P) := by
      rw [hlo, hhi]; push_cast; ring
    rw [this, show (4294967296 : ℕ) = 2 ^ 32 from rfl, Nat.mod_add_div' c.val (2 ^ 32),
      ZMod.natCast_zmod_val, sub_self]
  have e2 : lo * ((hi - kHi) * t - 1) = 0 := by
    rw [ht]
    by_cases he : hi - kHi = 0
    · have hh : hi = kHi := sub_eq_zero.mp he
      have hv : c.val / 2 ^ 32 = 2 ^ 32 - 1 := by
        rw [← vhi, hh, ZMod.val_natCast_of_lt (by omega)]; norm_num
      have hl : c.val % 2 ^ 32 = 0 := by
        have := Nat.div_add_mod c.val (2 ^ 32)
        omega
      rw [hlo, hl, Nat.cast_zero, zero_mul]
    · rw [mul_inv_cancel₀ he, sub_self, mul_zero]
  refine ⟨⟨e1, e2⟩, ⟨by rw [vlo]; exact hm, by rw [vhi]; exact hd⟩, ?_⟩
  exact limbs_sound c lo hi t e1 e2 (by rw [vlo]; exact hm) (by rw [vhi]; exact hd)

def limbsMain (c : Expression (F P)) : Circuit (F P) (Var Word (F P)) := do
  let lo : Expression (F P) ← witness ((c.val % (2 ^ 32 : ℕ)).toField : field (Witgen.FExpr (F P)))
  let hi : Expression (F P) ← witness ((c.val / (2 ^ 32 : ℕ)).toField : field (Witgen.FExpr (F P)))
  let t : Expression (F P) ← witness
    (Witgen.FExpr.inv (.expr (hi - Expression.const kHi)) : field (Witgen.FExpr (F P)))
  assertZero (c - (lo + hi * Expression.const kB))
  assertZero (lo * ((hi - Expression.const kHi) * t - 1))
  return ⟨lo, hi⟩

instance limbsElaborated : ElaboratedCircuit (F P) field Word limbsMain := by
  elaborate_circuit

/-- What a word must mean: its value is the cell's (given limbs below `2^32`). -/
def LimbOK (c : F P) (w : Word (F P)) : Prop :=
  w.lo.val < 2 ^ 32 → w.hi.val < 2 ^ 32 → c.val = w.lo.val + 2 ^ 32 * w.hi.val

/-- The honest word: limbs below `2^32`, meaning the cell. -/
def LimbProver (c : F P) (w : Word (F P)) : Prop :=
  (w.lo.val < 2 ^ 32 ∧ w.hi.val < 2 ^ 32) ∧ LimbOK c w

theorem limbsSoundness : GeneralFormalCircuit.Soundness (Input := field) (Output := Word) (F P)
    limbsMain (fun _ _ => True) (fun c w _ => LimbOK c w) := by
  circuit_proof_start [limbsMain]
  obtain ⟨h1, h2⟩ := h_holds
  intro hl hh
  exact limbs_sound _ _ _ _ h1 h2 hl hh

theorem limbsCompleteness : GeneralFormalCircuit.Completeness (Input := field) (Output := Word) (F P)
    limbsMain (fun _ _ _ => True) (fun c w _ => LimbProver c w) := by
  circuit_proof_start [limbsMain]
  obtain ⟨e1, e2, e3⟩ := h_env
  have hP := pGold
  have hc := ZMod.val_lt input
  have m64 : input.val % 2 ^ 64 = input.val := Nat.mod_eq_of_lt (by omega)
  have m32 : (2 ^ 32 : ℕ) % 2 ^ 64 = 2 ^ 32 := by norm_num
  simp only [m64, m32] at e1 e2
  obtain ⟨hc1, hok, hv⟩ := limbs_complete input _ _ _ e1 e2 e3
  exact ⟨hc1, ⟨hok, fun _ _ => hv⟩⟩

/-- **A field cell as its canonical limb word** (3 witnesses, 2 constraints; the limbs' range
checks are the caller's). -/
def Limbs : GeneralFormalCircuit (F P) field Word where
  main := limbsMain
  elaborated := limbsElaborated
  Spec c w _ := LimbOK c w
  ProverSpec c w _ := LimbProver c w
  soundness := limbsSoundness
  completeness := limbsCompleteness

def extWMain (y : Var Ext (F P)) : Circuit (F P) (Var BetaC (F P)) := do
  let a ← Limbs y.c0
  let b ← Limbs y.c1
  let c ← Limbs y.c2
  return ⟨a, b, c⟩

instance extWElaborated : ElaboratedCircuit (F P) Ext BetaC extWMain := by
  elaborate_circuit

/-- The words of an element mean it. -/
def ExtOK (y : Ext (F P)) (b : BetaC (F P)) : Prop :=
  b.Ok → extWordsOf y = b.toE.triple

theorem extOK_of (y : Ext (F P)) (b : BetaC (F P)) (h0 : LimbOK y.c0 b.c0) (h1 : LimbOK y.c1 b.c1)
    (h2 : LimbOK y.c2 b.c2) : ExtOK y b := by
  rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩
  simp only [extWordsOf, u64OfF, Send.BetaC.toE, OnBytes.E.triple, Word.toU, Word.value]
  rw [h0 a0 a1, h1 b0 b1, h2 c0 c1]

/-- The honest words of an element. -/
def ExtProver (y : Ext (F P)) (b : BetaC (F P)) : Prop := b.Ok ∧ ExtOK y b

theorem extWSoundness : GeneralFormalCircuit.Soundness (Input := Ext) (Output := BetaC) (F P)
    extWMain (fun _ _ => True) (fun y b _ => ExtOK y b) := by
  circuit_proof_start [extWMain, Limbs]
  obtain ⟨h0, h1, h2⟩ := h_holds
  exact extOK_of _ _ h0 h1 h2

theorem extWCompleteness : GeneralFormalCircuit.Completeness (Input := Ext) (Output := BetaC) (F P)
    extWMain (fun _ _ _ => True) (fun y b _ => ExtProver y b) := by
  circuit_proof_start [extWMain, Limbs]
  obtain ⟨u0, u1, u2⟩ := h_env
  exact ⟨⟨u0.2.1, u1.2.1, u2.2.1⟩, extOK_of _ _ u0.1 u1.1 u2.1⟩

/-- **An element as three canonical limb words.** -/
def ExtW : GeneralFormalCircuit (F P) Ext BetaC where
  main := extWMain
  elaborated := extWElaborated
  Spec y b _ := ExtOK y b
  ProverSpec y b _ := ExtProver y b
  soundness := extWSoundness
  completeness := extWCompleteness

/-! ## The adapter -/

/-- The plan's numbers at `proof:c1:l0:p1`: own, a 30-coordinate seed point, one seed, 4 answers,
2 trees. -/
abbrev plK1 : SendPlan := ⟨true, 30, 1, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num,
  by norm_num⟩

theorem plK1_sd : plK1.sd = e1.drawE := rfl

/-- The round numbers as constants: `r₁` has no values, positions or trits and 31 elements; `r₂`
has 4 values and draws nothing. -/
def cntV : Var CntC (F P) :=
  ⟨0, 0, 0, .const ((31 : ℕ) : F P), .const ((4 : ℕ) : F P), 0, 0, 0⟩

def ansV (an : Var (ProvableVector Word 12) (F P)) : Var (ProvableVector BetaC 4) (F P) :=
  Vector.ofFn fun k : Fin 4 =>
    ⟨an[3 * k.val]'(by have := k.isLt; omega), an[3 * k.val + 1]'(by have := k.isLt; omega),
      an[3 * k.val + 2]'(by have := k.isLt; omega)⟩

def adaptMain (R0 : ℕ) (x : Var (SendIn e1 12) (F P)) : Circuit (F P) Unit := do
  let ws ← Circuit.map x.sd ExtW
  Send.circuit plK1 ⟨cntV, ws, ansV x.an,
    ⟨.const ((R0 : ℕ) : F P), .const ((R0 + 2 : ℕ) : F P)⟩⟩

instance adaptElaborated (R0 : ℕ) : ElaboratedCircuit (F P) (SendIn e1 12) unit (adaptMain R0) := by
  elaborate_circuit

/-- The send cells `w` read the step's cells `x`: drawn words mean the drawn elements, the answers
are the answer words, the round numbers and roots are the constants. -/
def Rel (R0 : ℕ) (x : SendIn e1 12 (F P)) (w : Send.SendIn plK1.sd plK1.need (F P)) : Prop :=
  (∀ k : Fin 31, (w.drawn[k.val]).Ok → extWordsOf (x.sd[k.val]) = (w.drawn[k.val]).toE.triple) ∧
  (∀ k : Fin 4, w.answers[k.val] = ⟨x.an[3 * k.val]'(by omega), x.an[3 * k.val + 1]'(by omega),
    x.an[3 * k.val + 2]'(by omega)⟩) ∧
  w.cnt = ⟨0, 0, 0, ((31 : ℕ) : F P), ((4 : ℕ) : F P), 0, 0, 0⟩ ∧
  w.roots = ⟨((R0 : ℕ) : F P), ((R0 + 2 : ℕ) : F P)⟩

set_option maxHeartbeats 8000000 in
theorem adaptSoundness (R0 : ℕ) :
    GeneralFormalCircuit.Soundness (Input := SendIn e1 12) (Output := unit) (F P)
    (adaptMain R0) (fun _ _ => True)
    (fun x _ _ => ∃ w, CellSpec plK1 w ∧ Rel R0 x w) := by
  circuit_proof_start [adaptMain, Send.circuit, ExtW]
  obtain ⟨hw, hc⟩ := h_holds
  refine ⟨_, hc, fun k hk => ?_, fun k => ?_, ?_, ?_⟩
  · have h1 := hw k
    rw [← h_input.1, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
    simp only [← getElem_eval_vector, Vector.getElem_mapIdx] at hk ⊢
    simp only [circuit_norm, explicit_provable_type] at hk ⊢
    exact h1 hk
  · rw [← h_input.2]
    simp only [← getElem_eval_vector, ansV, Vector.getElem_ofFn]
    simp only [circuit_norm, explicit_provable_type, getElem_eval_vector]
  · simp [cntV, circuit_norm, explicit_provable_type]
  · simp [circuit_norm, explicit_provable_type]

/-- The honest prover's send cells: every reading of the step's cells passes `Send.circuit`'s spec
(true at the honest prover's cells: `Send.complete`). -/
def AdaptHonest (R0 : ℕ) (x : SendIn e1 12 (F P)) : Prop :=
  ∀ w, (∀ k : Fin 31, (w.drawn[k.val]).Ok) → Rel R0 x w → CellSpec plK1 w

set_option maxHeartbeats 8000000 in
theorem adaptCompleteness (R0 : ℕ) :
    GeneralFormalCircuit.Completeness (Input := SendIn e1 12) (Output := unit) (F P)
    (adaptMain R0) (fun x _ _ => AdaptHonest R0 x) (fun _ _ _ => True) := by
  circuit_proof_start [adaptMain, Send.circuit, ExtW]
  have hw := h_env
  refine h_assumptions ⟨_, _, _, _⟩ (fun k => ?_) ⟨fun k hk => ?_, fun k => ?_, ?_, ?_⟩
  · have h1 := (hw k).2.1
    simp only [← getElem_eval_vector, Vector.getElem_mapIdx]
    simp only [circuit_norm, explicit_provable_type]
    exact h1
  · have h1 := (hw k).1
    rw [← h_input.1, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
    simp only [← getElem_eval_vector, Vector.getElem_mapIdx] at hk ⊢
    simp only [circuit_norm, explicit_provable_type] at hk ⊢
    exact h1 hk
  · rw [← h_input.2]
    simp only [← getElem_eval_vector, ansV, Vector.getElem_ofFn]
    simp only [circuit_norm, explicit_provable_type, getElem_eval_vector]
  · simp [cntV, circuit_norm, explicit_provable_type]
  · simp [circuit_norm, explicit_provable_type]

/-- **The adapter: the step's send input through K1-1e's `Send.circuit plK1`.** -/
def adapt (R0 : ℕ) : GeneralFormalCircuit (F P) (SendIn e1 12) unit where
  main := adaptMain R0
  elaborated := adaptElaborated R0
  Spec x _ _ := ∃ w, CellSpec plK1 w ∧ Rel R0 x w
  ProverAssumptions x _ _ := AdaptHonest R0 x
  channelsWithRequirements := []
  soundness := adaptSoundness R0
  completeness := adaptCompleteness R0

theorem adapt_guar (R0 : ℕ) (c : RawChannel (F P)) (h : c ∈ (adapt R0).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [adapt, adaptElaborated, circuit_norm]
  try (intro h; simp [Send.circuit, ExtW, Limbs, circuit_norm] at h)

theorem adapt_req (R0 : ℕ) : (adapt R0).channelsWithRequirements = [] := rfl

/-! ## The send decision from `Send.circuit`'s soundness -/

variable {L : Type}

/-- **K1's send decision**: upstream's `sendP` (own = true) on the arm state `d`. -/
def sendDec (p : GPar) (d : DState L) (sent : Array OracleNotice) :
    Fmt.RoundView → Fmt.RoundView → Bool :=
  fun r₁ r₂ => (sendP groundG p true d sent r₁ r₂).isSome

theorem val_lit (y : ℕ) (hy : y < 2 ^ 48) : ((y : ℕ) : F P).val = y := natCast_val y hy

theorem val31 : ZMod.val (31 : F P) = 31 := by have h := val_lit 31 (by norm_num); simpa using h
theorem val4 : ZMod.val (4 : F P) = 4 := by have h := val_lit 4 (by norm_num); simpa using h

/-- **The adapter's soundness gives the step's decision tie**: with the plan-level facts of the
sending (`Send.PlanSend`) and the arm state's roots counter `R0`, `Send.sound` gives `sendP = some`. -/
theorem tie_send (R0 : ℕ) (hR0 : R0 < 2 ^ 48) (p : GPar) (d : DState L) (sent : Array OracleNotice)
    (pl : Send.PlanSend plK1 p d sent) (hroots : d.roots = R0) :
    SendTie e1 4 12 hE (adapt R0) (sendDec p d sent) := by
  rintro x o data ⟨w, hcs, hd, ha, hcnt, hrt⟩ -
  have hok : ∀ k : Fin 31, (w.drawn[k.val]).Ok := fun k => hcs.2.1.1 k
  have hdr : ∀ k (hk : k < plK1.sd),
      (⟨[], ⟨x.sd.toList.map extWordsOf, [], [], none⟩⟩ : Fmt.RoundView).drawn.elems[k]? =
        some (w.drawn[k]).toE.triple := by
    intro k hk
    have := hd ⟨k, hk⟩ (hok ⟨k, hk⟩)
    show (x.sd.toList.map extWordsOf)[k]? = _
    rw [List.getElem?_eq_getElem (by simp only [List.length_map, Vector.length_toList]; exact hk),
      Option.some_inj, List.getElem_map, Vector.getElem_toList]
    exact this
  have han : ∀ k (hk : k < plK1.need),
      (⟨(ansOf 4 (x.an.toList.map Word.toU)).map .answer, noDrawn⟩ : Fmt.RoundView).vals[k]? =
        some (.answer (w.answers[k]).toE.triple) := by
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
  have hro : w.roots.r.val = d.roots := by
    rw [hrt]; show ((R0 : ℕ) : F P).val = d.roots; rw [hroots]; exact val_lit R0 hR0
  have ht : Send.Tie plK1 w d ⟨[], ⟨x.sd.toList.map extWordsOf, [], [], none⟩⟩
      ⟨(ansOf 4 (x.an.toList.map Word.toU)).map .answer, noDrawn⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdr, han, hro⟩ <;>
      (rw [hcnt]; simp [noDrawn, ansOf, val31, val4])
  obtain ⟨d₂, ⟨hs⟩, -⟩ := Send.sound plK1 w hcs p d sent _ _ pl ht
  have := (Send.spec_iff _ _ _ _ _ _ _ _).1 ⟨hs⟩
  simp [sendDec, this]

/-! ## The ensemble with `Send.circuit` -/

variable (lab : ℕ) (hlab : lab < 2 ^ 48) (r0 : ℕ) (hr : r0 + 1 < 2 ^ 48) (R0 : ℕ) (hR0 : R0 < 2 ^ 48)
  (p : GPar) (d : DState L) (sent : Array OracleNotice) (pl : Send.PlanSend plK1 p d sent)
  (hroots : d.roots = R0) (nP nO : ℕ)
  (stepPad : Pilot.ChunkVm.StepIn (K1Cells 8 e1 12) (SH 8 e1 e2 12) (F P))
  (entryPad : Pilot.ChunkVm.EnIn (K1Cells 8 e1 12) (F P))
  (exitPad : Pilot.ChunkVm.ExIn (K1Cells 8 e1 12) unit (F P))

/-- **Ensemble soundness with K1-1e's send circuit**: each public tuple meets `ChunkSpecR` for the
K1 send part whose decision is `sendP groundG p true d sent` (plan facts `PlanSend`, `d.roots = R0`). -/
theorem ensemble_soundnessS (balance : Balance (F P)) :
    (ensemble lab hlab r0 hr (sendDec p d sent) (adapt R0) (fun _ _ => trivial)
      (tie_send R0 hR0 p d sent pl hroots) (adapt_guar R0) (adapt_req R0) nP nO stepPad entryPad
      exitPad balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (R1 8 e1 4 12).toR (cuts1 lab r0 8 e1 e2 144 4 (sendDec p d sent)) (sb1 8 e1 4 12)
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) :=
  ensemble_soundness lab hlab r0 hr _ _ _ _ _ _ nP nO stepPad entryPad exitPad balance

/-- **The K1 send part's `ChunkSoundR`** with `Send.circuit`. -/
theorem chunkSoundRS (b : Balance (F P)) :
    Ledger.ChunkSoundR (R1 8 e1 4 12).toR
      (fun _ => (ensemble lab hlab r0 hr (sendDec p d sent) (adapt R0) (fun _ _ => trivial)
        (tie_send R0 hR0 p d sent pl hroots) (adapt_guar R0) (adapt_req R0) nP nO stepPad entryPad
        exitPad b).ensemble)
      (cuts1 lab r0 8 e1 e2 144 4 (sendDec p d sent)) (sb1 8 e1 4 12) (fun _ _ => True)
      (fun _ _ => True) :=
  chunkSoundR lab hlab r0 hr _ _ _ _ _ _ nP nO stepPad entryPad exitPad b

end FlashVerify.Lane.Enc.K1Chunk.Inst
