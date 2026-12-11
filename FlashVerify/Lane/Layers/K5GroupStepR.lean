import FlashVerify.Lane.Layers.K5GroupGad
import FlashVerify.Pilot.ChunkVmEx

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the round family (PSC round, PSC Y) as a step circuit

`rStep k fx mom isY`: one round that sends `k` elements and draws one (`r`):
* the gated round fact (`roundChannel (3k) e false kd w K`, counter `r0 + k - 1`, the carried chain
  value), `en` boolean, the closed-block count below `2^32`;
* the elements (`ElemsW k`), the round gadget `Round.PscRound k fx` with the constant moment
  cells `mom` (plain `d`: `2, 1, …, 1`, fixed 1; Y: `1, 0, …, 0`, fixed 0);
* the gated log update: the values `r` and the new claim (10 cells, one block);
* out: next chain value, new claim, β (`r` for Y), the rest carried, the new digest, count + 1.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Pilot
open Air.Flat

/-- The hint cells of a round with `k` sent elements: words, nonce, next chain value, draws, the log
update's claimed result. -/
structure RH (nw : ℕ) (e : Fmt.Entry) (F : Type) where
  msg : Vector (Word F) nw
  nonce : Word F
  nx : Vector (Word F) 4
  d : DrawnCells e false F
  lo : LogAppend.Out F
deriving ProvableStruct

/-- A step row's input. -/
abbrev SA (H : TypeMap) := ChunkVmM.StepA GCut H 2

def zeros10 : Vector (Expression (F P)) 10 := Vector.replicate 10 0

def zeros10F : Vector (F P) 10 := Vector.replicate 10 0

/-- Constant element cells. -/
def constV {k : ℕ} (m : Vector (Ext (F P)) k) : Var (ProvableVector Ext k) (F P) :=
  m.map fun x => ⟨.const x.c0, .const x.c1, .const x.c2⟩

theorem eval_constV {k : ℕ} (env : Environment (F P)) (m : Vector (Ext (F P)) k) :
    (eval env (constV m) : Vector (Ext (F P)) k) = m := by
  rw [eval_vector]
  apply Vector.ext
  intro i hi
  simp [constV, circuit_norm, explicit_provable_type]

variable (lab r0 : ℕ) (e : Fmt.Entry) (kd : Fmt.Kind) (w K : ℕ) (k fx : ℕ) [NeZero k] (hfx : fx ≤ k)
  (mom : Vector (Ext (F P)) (k + 1)) (isY : Bool) (hE : 0 < e.drawE)

/-- The drawn element (the first). -/
def r1 {F : Type} (d : DrawnCells e false F) : Ext F := d.elems[0]'hE

def rMain (a : Var (SA (RH (3 * k) e)) (F P)) : Circuit (F P) (Var GCut (F P)) := do
  assertZero (a.en * (a.en - 1))
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel (3 * k) e false kd w K).pullIf a.en
    ⟨Expression.const (lab : F P), K5C.rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  let vs ← ElemsW.circuit k a.h.msg
  let c ← Round.PscRound k fx hfx ⟨a.x.claim, vs, constV mom, r1 e hE a.h.d⟩
  (LogTable.logChannel 0 (2 * 5)).pullIf a.en
    ⟨a.x.dig, zeros10, HA.evHV #v[r1 e hE a.h.d, c], a.h.lo.dig, a.h.lo.tl⟩
  return ⟨a.h.nx, c, (if isY then r1 e hE a.h.d else a.x.beta), a.x.tp, a.x.vw, a.h.lo.dig,
    a.x.cnt + 1⟩

set_option maxHeartbeats 4000000 in
instance rElaborated : ElaboratedCircuit (F P) (SA (RH (3 * k) e)) GCut
    (rMain lab r0 e kd w K k fx hfx mom isY hE) := by
  elaborate_circuit

/-- **The round step's spec.** -/
def RSpec (a : SA (RH (3 * k) e) (F P)) (o : GCut (F P)) : Prop :=
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * k) e false (F P)) ∧
    LogAppend.Spec 0 ⟨a.x.dig, zeros10F, HA.evH #v[r1 e hE a.h.d, o.claim]⟩ a.h.lo) ∧
  a.x.cnt.val < 2 ^ 32 ∧
  (∃ vs : Vector (Ext (F P)) k, ElemsW.Spec k a.h.msg vs ∧
    Round.roundSpec k fx ⟨a.x.claim, vs, mom, r1 e hE a.h.d⟩ o.claim) ∧
  o.rho = a.h.nx ∧ o.beta = (if isY then r1 e hE a.h.d else a.x.beta) ∧ o.tp = a.x.tp ∧
  o.vw = a.x.vw ∧ o.dig = a.h.lo.dig ∧ o.cnt = a.x.cnt + 1

set_option maxHeartbeats 8000000 in
theorem rSoundness : GeneralFormalCircuit.Soundness (Input := SA (RH (3 * k) e)) (Output := GCut) (F P)
    (rMain lab r0 e kd w K k fx hfx mom isY hE) (fun _ _ => True)
    (fun a o _ => RSpec lab r0 e kd w K k fx mom isY hE a o) := by
  circuit_proof_start [rMain, roundChannel, ElemsW.circuit, Round.PscRound, LogTable.logChannel,
    Gadgets.ToBits.rangeCheck, K5C.rOf, r1]
  obtain ⟨hb, hcnt, hR, hel, hrs, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hd0 : ProvableStruct.eval env (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem]
    first
      | rw [h_input.2.2.2.1.2.2.1.1]
      | simp only [h_input]
      | (obtain ⟨-, -, -, ⟨-, -, -, ⟨he, -⟩, -⟩, -⟩ := h_input; rw [he])
  refine ⟨⟨fun he => ⟨hR he, ?_⟩, hcnt, ⟨_, hel, ?_⟩, rfl, ?_, rfl, rfl, rfl, rfl⟩, hen⟩
  · have hl := hlog he
    rw [HA.eval_evHV] at hl
    convert hl using 3
    · apply Vector.ext
      intro i hi
      simp [zeros10, zeros10F, circuit_norm]
    · apply Vector.ext
      intro i hi
      rcases i with _ | _ | i
      · simp [r1, hd0]
      · simp
      · omega
  · rw [eval_constV] at hrs
    rw [hd0] at hrs
    exact hrs
  · cases isY
    · simp only [Bool.false_eq_true, if_false]
      obtain ⟨-, -, ⟨-, -, ⟨b0, b1, b2⟩, -⟩, -⟩ := h_input
      simp only [circuit_norm, explicit_provable_type, b0, b1, b2]
    · simp only [if_true]
      exact hd0


/-- The honest prover's row: `en` boolean, the count small, canonical words, and on an enabled
row the round fact and the true log update (for the elements and claim the gadgets compute). -/
def RHonest (a : SA (RH (3 * k) e) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.cnt.val < 2 ^ 32 ∧ ElemsW.Honest k a.h.msg ∧
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * k) e false (F P)) ∧
    ∀ (vs : Vector (Ext (F P)) k) (c : Ext (F P)), ElemsW.Spec k a.h.msg vs →
      Round.roundSpec k fx ⟨a.x.claim, vs, mom, r1 e hE a.h.d⟩ c →
      LogAppend.Spec 0 ⟨a.x.dig, zeros10F, HA.evH #v[r1 e hE a.h.d, c]⟩ a.h.lo)

set_option maxHeartbeats 8000000 in
theorem rCompleteness : GeneralFormalCircuit.Completeness (Input := SA (RH (3 * k) e)) (Output := GCut)
    (F P) (rMain lab r0 e kd w K k fx hfx mom isY hE)
    (fun a _ _ => RHonest lab r0 e kd w K k fx mom hE a) (fun _ _ _ => True) := by
  circuit_proof_start [rMain, roundChannel, ElemsW.circuit, Round.PscRound, LogTable.logChannel,
    Gadgets.ToBits.rangeCheck, K5C.rOf, r1]
  obtain ⟨hen, hcnt, hho, hrest⟩ := h_assumptions
  obtain ⟨hes, hrs⟩ := h_env
  have hd0 : ProvableStruct.eval env.toEnvironment (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem]
    obtain ⟨-, -, -, ⟨-, -, -, ⟨he, -⟩, -⟩, -⟩ := h_input
    rw [he]
  refine ⟨?_, hcnt, fun he => (hrest he).1, hho, fun he => ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · rw [eval_constV, hd0] at hrs
    have hl := (hrest he).2 _ _ (hes hho) hrs
    rw [HA.eval_evHV]
    convert hl using 3
    · apply Vector.ext
      intro i hi
      simp [zeros10, zeros10F, circuit_norm]
    · apply Vector.ext
      intro i hi
      rcases i with _ | _ | i
      · simp [r1, hd0]
      · simp
      · omega

/-- **The round family's step** as a general circuit. -/
def rStep : GeneralFormalCircuit (F P) (SA (RH (3 * k) e)) GCut where
  main := rMain lab r0 e kd w K k fx hfx mom isY hE
  elaborated := rElaborated lab r0 e kd w K k fx hfx mom isY hE
  Spec a o _ := RSpec lab r0 e kd w K k fx mom isY hE a o
  ProverAssumptions a _ _ := RHonest lab r0 e kd w K k fx mom hE a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, rMain]
    intro _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, ElemsW.circuit, Round.PscRound, circuit_norm]
  soundness := rSoundness lab r0 e kd w K k fx hfx mom isY hE
  completeness := rCompleteness lab r0 e kd w K k fx hfx mom isY hE

end FlashVerify.Lane.Layers.K5G
