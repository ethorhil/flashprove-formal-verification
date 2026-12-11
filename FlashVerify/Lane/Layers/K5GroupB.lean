import FlashVerify.Lane.Layers.K5GroupV
import FlashVerify.Lane.Layers.HA.Begin

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the begin family (PSC epsilon: codes `a`, `e`, `f`, `h`, `i`)

`bStep L ts tset`: the gated round fact, `L + 1` elements, the first `L` written with factor 1 at the
counter (HA-1 G1), `mu` the last, `eps` drawn, the target `T` (an element of the round or the
carried target), the begin `mu + eps · T` (HA-1 G4 `Begin`), one gated log update (writes, `eps`,
`T`, pads); `tset`: an element becomes the carried target. `bDuty`.

**Capped log update (9 Nov):** the update (`bL L` cells: 140 for `a`, 160 for `f`, …) is absorbed as
`m + 1 = bL L / 10` pulls of the one-block table `log:0:10` (`HA.PullN`), chained through `m`
intermediate digests carried as hint cells (`VH.mid`), instead of one pull of `log:0:(bL L)`. Same
spec (`BSpec`'s log clause unchanged).
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW)
open FlashVerify.Pilot.K3Tie (W runW)
open FlashVerify.Round (tw)
open Air.Flat

attribute [local irreducible] planG

/-- The first `L` of `L + 1` (cells or values). -/
def firstL {α : Type} {L : ℕ} (v : Vector α (L + 1)) : Vector α L := Vector.ofFn fun i => v[i.val]

/-- Element `j` (or 0 past the end). -/
def elemAt {L : ℕ} (v : Vector (Var Ext (F P)) (L + 1)) (j : ℕ) : Var Ext (F P) :=
  if h : j < L + 1 then v[j] else ⟨0, 0, 0⟩

def elemAtF {L : ℕ} (v : Vector (Ext (F P)) (L + 1)) (j : ℕ) : Ext (F P) :=
  if h : j < L + 1 then v[j] else ⟨0, 0, 0⟩

/-- The target cell. -/
def tOf {L : ℕ} (ts : TSrc) (v : Vector (Var Ext (F P)) (L + 1)) (tp : Var Ext (F P)) : Var Ext (F P) :=
  match ts with
  | .sent j => elemAt v j
  | .carried => tp

def tOfF {L : ℕ} (ts : TSrc) (v : Vector (Ext (F P)) (L + 1)) (tp : Ext (F P)) : Ext (F P) :=
  match ts with
  | .sent j => elemAtF v j
  | .carried => tp

/-- The new carried target cell. -/
def tsOf {L : ℕ} (tset : Option ℕ) (v : Vector (Var Ext (F P)) (L + 1)) (tp : Var Ext (F P)) :
    Var Ext (F P) :=
  match tset with
  | some j => elemAt v j
  | none => tp

def tsOfF {L : ℕ} (tset : Option ℕ) (v : Vector (Ext (F P)) (L + 1)) (tp : Ext (F P)) : Ext (F P) :=
  match tset with
  | some j => elemAtF v j
  | none => tp

theorem eval_elemAt {L : ℕ} (env : Environment (F P)) (v : Vector (Var Ext (F P)) (L + 1)) (j : ℕ) :
    ProvableStruct.eval env (elemAt v j) = elemAtF (eval env (v : Var (ProvableVector Ext (L + 1)) (F P))) j := by
  unfold elemAt elemAtF
  split
  · rw [K5C.ps_eval_getElem]
  · simp [circuit_norm, explicit_provable_type]

theorem eval_firstL {L : ℕ} (env : Environment (F P)) (v : Vector (Var Ext (F P)) (L + 1)) :
    (firstL v).map (ProvableStruct.eval env) = firstL (eval env (v : Var (ProvableVector Ext (L + 1)) (F P))) := by
  apply Vector.ext
  intro i hi
  simp only [firstL, Vector.getElem_map, Vector.getElem_ofFn]
  rw [K5C.ps_eval_getElem]

/-- The constant cell 1. -/
def oneV : Var Ext (F P) := ⟨1, 0, 0⟩

/-- The begin round's log cells. -/
def bL (L : ℕ) : ℕ := L * 8 + 2 * 5 + padLen (8 * L + 10)

variable (lab r0 : ℕ) (e : Fmt.Entry) (kd : Fmt.Kind) (w K : ℕ) (L : ℕ) (ts : TSrc) (tset : Option ℕ)
  (hE : 0 < e.drawE) (m : ℕ) (hq : (m + 1) * 10 = bL L)

def bMain (a : Var (SA (VH (3 * (L + 1)) e m)) (F P)) : Circuit (F P) (Var GCut (F P)) := do
  assertZero (a.en * (a.en - 1))
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel (3 * (L + 1)) e false kd w K).pullIf a.en
    ⟨Expression.const (lab : F P), K5C.rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  let vs ← ElemsW.circuit (L + 1) a.h.msg
  let c ← HA.Begin ⟨vs[L], r1 e hE a.h.d, tOf ts vs a.x.tp⟩
  HA.PullN hq (by norm_num) ⟨a.en, a.x.dig, HA.evV (wcV a.aux[0] (firstL vs) oneV) ++
      HA.evHV #v[r1 e hE a.h.d, tOf ts vs a.x.tp] ++ padV (8 * L + 10), a.h.mid, a.h.lo⟩
  return ⟨a.h.nx, c, a.x.beta, tsOf tset vs a.x.tp, a.x.vw, a.h.lo.dig,
    a.x.cnt + Expression.const ((bL L / 10 : ℕ) : F P)⟩

set_option maxHeartbeats 4000000 in
instance bElaborated : ElaboratedCircuit (F P) (SA (VH (3 * (L + 1)) e m)) GCut
    (bMain lab r0 e kd w K L ts tset hE m hq) := by
  elaborate_circuit

/-- **The begin step's spec.** -/
def BSpec (a : SA (VH (3 * (L + 1)) e m) (F P)) (o : GCut (F P)) : Prop :=
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * (L + 1)) e false (F P))) ∧
  a.x.cnt.val < 2 ^ 32 ∧
  (∃ vs : Vector (Ext (F P)) (L + 1), ElemsW.Spec (L + 1) a.h.msg vs ∧
    (a.en = 1 → LogAppend.Spec 0
      ⟨a.x.dig, zeros10F, (HA.evF (wcF a.aux[0] (firstL vs) ⟨1, 0, 0⟩) ++
        HA.evH #v[r1 e hE a.h.d, tOfF ts vs a.x.tp] ++ padF (8 * L + 10) : Vector (F P) (bL L))⟩ a.h.lo) ∧
    toE o.claim = toE vs[L] + toE (r1 e hE a.h.d) * toE (tOfF ts vs a.x.tp) ∧
    o.tp = tsOfF tset vs a.x.tp) ∧
  o.rho = a.h.nx ∧ o.beta = a.x.beta ∧ o.vw = a.x.vw ∧ o.dig = a.h.lo.dig ∧
  o.cnt = a.x.cnt + ((bL L / 10 : ℕ) : F P)

theorem eval_mapFinRange_get {n : ℕ} [NeZero n] (env : Environment (F P)) (f : Fin n → Var Ext (F P))
    (i : ℕ) (h : i < n) :
    (eval env (Vector.mapFinRange n f : Var (ProvableVector Ext n) (F P)))[i] = ProvableStruct.eval env (f ⟨i, h⟩) := by
  rw [eval_vector]
  simp [Vector.getElem_mapFinRange, ProvableStruct.eval_eq_eval]

theorem map_v2 {α β : Type} (f : α → β) (u v : α) : (#v[u, v] : Vector α 2).map f = #v[f u, f v] := by
  apply Vector.toList_inj.mp
  simp

theorem eval_tOf {L : ℕ} (env : Environment (F P)) (ts : TSrc) (v : Vector (Var Ext (F P)) (L + 1))
    (tp : Var Ext (F P)) :
    ProvableStruct.eval env (tOf ts v tp) =
      tOfF ts (eval env (v : Var (ProvableVector Ext (L + 1)) (F P))) (ProvableStruct.eval env tp) := by
  cases ts
  · exact eval_elemAt env v _
  · rfl

theorem eval_tsOf {L : ℕ} (env : Environment (F P)) (tset : Option ℕ) (v : Vector (Var Ext (F P)) (L + 1))
    (tp : Var Ext (F P)) :
    ProvableStruct.eval env (tsOf tset v tp) =
      tsOfF tset (eval env (v : Var (ProvableVector Ext (L + 1)) (F P))) (ProvableStruct.eval env tp) := by
  cases tset
  · rfl
  · exact eval_elemAt env v _

set_option maxHeartbeats 8000000 in
theorem bSoundness : GeneralFormalCircuit.Soundness (Input := SA (VH (3 * (L + 1)) e m)) (Output := GCut) (F P)
    (bMain lab r0 e kd w K L ts tset hE m hq) (fun _ _ => True)
    (fun a o _ => BSpec lab r0 e kd w K L ts tset hE m a o) := by
  circuit_proof_start [bMain, roundChannel, ElemsW.circuit, HA.PullN,
    Gadgets.ToBits.rangeCheck, K5C.rOf, HA.Begin, E3.MAdd, E3.maddSpec]
  obtain ⟨hb, hcnt, hR, hel, hmadd, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨-, -, ⟨-, -, -, ⟨t0, t1, t2⟩, -, -, -⟩, ⟨-, -, -, ⟨hel0, -⟩, -⟩, haux⟩ := h_input
  have hd0 : ProvableStruct.eval env (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem, hel0]
  have htp : ProvableStruct.eval env (⟨input_var_x_tp_c0, input_var_x_tp_c1, input_var_x_tp_c2⟩ :
      Ext (Expression (F P))) = ⟨input_x_tp_c0, input_x_tp_c1, input_x_tp_c2⟩ := by
    simp only [circuit_norm, explicit_provable_type, t0, t1, t2]
  have ha : Expression.eval env input_var_aux[0] = input_aux[0] := by
    rw [← haux]; simp [circuit_norm]
  have hone : ProvableStruct.eval env oneV = (⟨1, 0, 0⟩ : Ext (F P)) := by
    simp [oneV, circuit_norm, explicit_provable_type]
  refine ⟨⟨hR, hcnt, ⟨_, hel, fun he => ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩, hen⟩
  · have hl := hlog.2 he
    rw [Vector.map_append, Vector.map_append, HA.eval_evV, eval_wcV, eval_padV, HA.eval_evHV,
      eval_firstL, ha, hone, map_v2, eval_tOf, htp] at hl
    simp only [r1, hd0] at hl ⊢
    exact hl
  · rw [hmadd]
    simp only [eval_tOf, htp, r1, hd0]
    rw [eval_mapFinRange_get]
    simp only [circuit_norm, explicit_provable_type]
  · rw [eval_tsOf, htp]


/-- The honest prover's row: on an enabled row the round fact; the capped update's pieces are true
(the `mid` are the digests after each block). -/
def BHonest (a : SA (VH (3 * (L + 1)) e m) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.cnt.val < 2 ^ 32 ∧ ElemsW.Honest (L + 1) a.h.msg ∧
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * (L + 1)) e false (F P))) ∧
  ∀ vs : Vector (Ext (F P)) (L + 1), ElemsW.Spec (L + 1) a.h.msg vs → HA.NHonest hq
    (⟨a.en, a.x.dig, (HA.evF (wcF a.aux[0] (firstL vs) ⟨1, 0, 0⟩) ++
        HA.evH #v[r1 e hE a.h.d, tOfF ts vs a.x.tp] ++ padF (8 * L + 10) : Vector (F P) (bL L)),
      a.h.mid, a.h.lo⟩ : HA.NIn m (bL L) (F P))

set_option maxHeartbeats 8000000 in
theorem bCompleteness : GeneralFormalCircuit.Completeness (Input := SA (VH (3 * (L + 1)) e m)) (Output := GCut)
    (F P) (bMain lab r0 e kd w K L ts tset hE m hq)
    (fun a _ _ => BHonest lab r0 e kd w K L ts hE m hq a) (fun _ _ _ => True) := by
  circuit_proof_start [bMain, roundChannel, ElemsW.circuit, HA.PullN,
    Gadgets.ToBits.rangeCheck, K5C.rOf, HA.Begin, E3.MAdd, E3.maddSpec]
  obtain ⟨hen, hcnt, hho, hR, hlog⟩ := h_assumptions
  obtain ⟨-, -, ⟨-, -, -, ⟨t0, t1, t2⟩, -, -, -⟩, ⟨-, -, -, ⟨hel0, -⟩, -⟩, haux⟩ := h_input
  have hd0 : ProvableStruct.eval env.toEnvironment (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem, hel0]
  have htp : ProvableStruct.eval env.toEnvironment (⟨input_var_x_tp_c0, input_var_x_tp_c1,
      input_var_x_tp_c2⟩ : Ext (Expression (F P))) = ⟨input_x_tp_c0, input_x_tp_c1, input_x_tp_c2⟩ := by
    simp only [circuit_norm, explicit_provable_type, t0, t1, t2]
  have ha : Expression.eval env.toEnvironment input_var_aux[0] = input_aux[0] := by
    rw [← haux]; simp [circuit_norm]
  have hone : ProvableStruct.eval env.toEnvironment oneV = (⟨1, 0, 0⟩ : Ext (F P)) := by
    simp [oneV, circuit_norm, explicit_provable_type]
  refine ⟨?_, hcnt, hR, hho, ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · have hl := hlog _ (h_env.1 hho)
    rw [Vector.map_append, Vector.map_append, HA.eval_evV, eval_wcV, eval_padV, HA.eval_evHV,
      eval_firstL, ha, hone, map_v2, eval_tOf, htp]
    simp only [r1, hd0] at hl ⊢
    exact hl

/-- **The begin step** as a general circuit. -/
def bStep : GeneralFormalCircuit (F P) (SA (VH (3 * (L + 1)) e m)) GCut where
  main := bMain lab r0 e kd w K L ts tset hE m hq
  elaborated := bElaborated lab r0 e kd w K L ts tset hE m hq
  Spec a o _ := BSpec lab r0 e kd w K L ts tset hE m a o
  ProverAssumptions a _ _ := BHonest lab r0 e kd w K L ts hE m hq a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, bMain]
    intro _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, ElemsW.circuit, HA.Begin, E3.MAdd, HA.PullN, circuit_norm]
  soundness := bSoundness lab r0 e kd w K L ts tset hE m hq
  completeness := bCompleteness lab r0 e kd w K L ts tset hE m hq

end FlashVerify.Lane.Layers.K5G
