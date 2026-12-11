import FlashVerify.Lane.Layers.K5GroupB
import FlashVerify.Lane.Layers.HA.Powers
import FlashVerify.Lane.Layers.HA.FormValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the batch and point families (BAT-sigma: codes `g`, `q`, `k`; ZERO: code `j`)

* `gStep tk` (no message): `x` drawn; the carried target becomes 0 (`tk = .zero`) or, over the
  carried 20 end values, `Σ x^b vw_b` (`tk = .vw`, the key sum's target: HA-1 G6 `Powers 18` on
  hint cells, G3 `FormValue 20`); logs `x` and the target.
* `kStep`: 20 elements (atIndex's maxima) written with factor 1, `x` drawn, the target
  `Σ x^b maxima_b` (G6 + G3); logs the writes, `x`, the target.
* `jStep`: 30 drawn coordinates logged.

**Capped log updates (9 Nov):** `k`'s update (170 cells) and `j`'s (`e.drawE · 5`, 150 cells) are
absorbed as one pull per block of the one-block table `log:0:10` (`HA.PullN`), chained through
intermediate digests carried as hint cells (`KH.mid`, `VH.mid`). Same specs (`KSpec`, `JSpec`).
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Pilot
open Air.Flat

/-- Batch hint cells: the round's (no) words, nonce, next chain value, draws, log result, and the
batch members from `x²` on. -/
structure GH (nw : ℕ) (e : Fmt.Entry) (F : Type) where
  msg : Vector (Word F) nw
  nonce : Word F
  nx : Vector (Word F) 4
  d : DrawnCells e false F
  lo : LogAppend.Out F
  m : Vector (Ext F) 18
deriving ProvableStruct

/-- The `k` step's hint cells: `GH`'s, then the `q` intermediate digests of its capped log update. -/
structure KH (nw : ℕ) (e : Fmt.Entry) (q : ℕ) (F : Type) where
  msg : Vector (Word F) nw
  nonce : Word F
  nx : Vector (Word F) 4
  d : DrawnCells e false F
  lo : LogAppend.Out F
  m : Vector (Ext F) 18
  mid : Vector (HA.Dig F) q
deriving ProvableStruct

/-- The terms `(member b, value b)`. -/
def termsV (ps : Vector (Var Ext (F P)) 20) (vs : Vector (Var Ext (F P)) 20) : Vector (Var HA.Term (F P)) 20 :=
  Vector.ofFn fun b => ⟨ps[b], vs[b]⟩

def termsF (ps : Vector (Ext (F P)) 20) (vs : Vector (Ext (F P)) 20) : Vector (HA.Term (F P)) 20 :=
  Vector.ofFn fun b => ⟨ps[b], vs[b]⟩

def zeroE3 : Var Ext (F P) := ⟨0, 0, 0⟩

instance : NeZero (20 : ℕ) := ⟨by decide⟩

/-! ## Machine-side ties -/

open FlashVerify.Round (tw tw_add tw_mul tw_zero tw_one)
open VerifiableInference.Desc.Part.MaskedSum (powersFrom)
open VerifiableInference.Desc.First.Att.P (batched)

theorem tw_foldl (look : ℕ → E) : ∀ (l : List (ℕ × E)) (c : E),
    tw (l.foldl (fun v x => addE v (mulE x.2 (look x.1))) c) =
      tw c + (l.map fun x => tw x.2 * tw (look x.1)).sum
  | [], c => by simp
  | x :: l, c => by
    rw [List.foldl_cons, tw_foldl look l, tw_add, tw_mul, List.map_cons, List.sum_cons]
    ring

theorem canon_foldl (look : ℕ → E) : ∀ (l : List (ℕ × E)) (c : E), l ≠ [] →
    canonE (l.foldl (fun v x => addE v (mulE x.2 (look x.1))) c)
  | [], _, h => absurd rfl h
  | [x], c, _ => K3Cells.canonE_addE _ _
  | x :: y :: l, c, _ => by
    rw [List.foldl_cons]
    exact canon_foldl look (y :: l) _ (List.cons_ne_nil _ _)

/-- **The batched target in the field**: `Σ_b x^b · look (first + step b + off)`. -/
theorem tw_pubT_batched (n : ℕ) (x : E) (first step off : ℕ) (look : ℕ → E) :
    tw (pubT (batched n (pw x n) first step off) look) =
      ((List.range n).map fun b => tw x ^ b * tw (look (first + (step * b + off)))).sum := by
  unfold pubT
  rw [← Array.foldl_toList, tw_foldl, HA.batched_slots, HA.batched_const, zero_add, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [Function.comp_apply, tw_mul, tw_one, one_mul]
  congr 1
  have hb' : b < n := List.mem_range.mp hb
  rw [show (pw x n).getD b zeroE = (powersFrom x n oneE).getD b zeroE by simp [pw]]
  rw [HA.tw_powersFrom x n b oneE hb', tw_one, one_mul]

theorem canon_pubT_batched (n : ℕ) (hn : 0 < n) (x : E) (first step off : ℕ) (look : ℕ → E) :
    canonE (pubT (batched n (pw x n) first step off) look) := by
  unfold pubT
  rw [← Array.foldl_toList]
  apply canon_foldl
  rw [HA.batched_slots]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.range_succ]


variable (lab r0 : ℕ) (e : Fmt.Entry) (kd : Fmt.Kind) (w K : ℕ) (hE : 0 < e.drawE)

/-! ## `g`, `q` -/

def gMain (useVW : Bool) (a : Var (SA (GH 0 e)) (F P)) : Circuit (F P) (Var GCut (F P)) := do
  assertZero (a.en * (a.en - 1))
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel 0 e false kd w K).pullIf a.en
    ⟨Expression.const (lab : F P), K5C.rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  let ps ← HA.Powers 18 ⟨a.h.d.elems[0]'hE, a.h.m⟩
  let t ← HA.FormValue 20 ⟨zeroE3, termsV ps a.x.vw⟩
  let tp := if useVW then t else zeroE3
  (LogTable.logChannel 0 (2 * 5)).pullIf a.en
    ⟨a.x.dig, zeros10, HA.evHV #v[a.h.d.elems[0]'hE, tp], a.h.lo.dig, a.h.lo.tl⟩
  return ⟨a.h.nx, a.x.claim, a.x.beta, tp, a.x.vw, a.h.lo.dig, a.x.cnt + 1⟩

set_option maxHeartbeats 4000000 in
instance gElaborated (useVW : Bool) : ElaboratedCircuit (F P) (SA (GH 0 e)) GCut
    (gMain lab r0 e kd w K hE useVW) := by
  elaborate_circuit

/-- **The batch step's spec** (`g`: target 0; `q`: the key target over the carried values). -/
def GSpec (useVW : Bool) (a : SA (GH 0 e) (F P)) (o : GCut (F P)) : Prop :=
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg 0 e false (F P)) ∧
    LogAppend.Spec 0 ⟨a.x.dig, zeros10F, HA.evH #v[a.h.d.elems[0]'hE, o.tp]⟩ a.h.lo) ∧
  a.x.cnt.val < 2 ^ 32 ∧
  (useVW = true → ∃ ps : Vector (Ext (F P)) 20, HA.powersSpec 18 (a.h.d.elems[0]'hE) ps ∧
    HA.formSpec 20 ⟨⟨0, 0, 0⟩, termsF ps a.x.vw⟩ o.tp) ∧
  (useVW = false → o.tp = ⟨0, 0, 0⟩) ∧
  o.rho = a.h.nx ∧ o.claim = a.x.claim ∧ o.beta = a.x.beta ∧ o.vw = a.x.vw ∧ o.dig = a.h.lo.dig ∧
  o.cnt = a.x.cnt + 1

theorem eval_termsV (env : Environment (F P)) (ps vs : Vector (Var Ext (F P)) 20) :
    (eval env (termsV ps vs : Var (ProvableVector HA.Term 20) (F P)) : Vector (HA.Term (F P)) 20) =
      termsF (eval env (ps : Var (ProvableVector Ext 20) (F P))) (eval env (vs : Var (ProvableVector Ext 20) (F P))) := by
  rw [eval_vector]
  apply Vector.ext
  intro b hb
  simp only [termsV, termsF, Vector.getElem_map, Vector.getElem_ofFn]
  simp only [Fin.getElem_fin]
  rw [ProvableStruct.eval_eq_eval, HA.eval_term, K5C.ps_eval_getElem, K5C.ps_eval_getElem]

set_option maxHeartbeats 8000000 in
theorem gSoundness (useVW : Bool) : GeneralFormalCircuit.Soundness (Input := SA (GH 0 e)) (Output := GCut) (F P)
    (gMain lab r0 e kd w K hE useVW) (fun _ _ => True) (fun a o _ => GSpec lab r0 e kd w K hE useVW a o) := by
  circuit_proof_start [gMain, roundChannel, LogTable.logChannel, Gadgets.ToBits.rangeCheck, K5C.rOf,
    HA.Powers, HA.FormValue]
  obtain ⟨hb, hcnt, hR, hpow, hform, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hd0 : ProvableStruct.eval env (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem]
    obtain ⟨-, -, -, ⟨-, -, -, ⟨he, -⟩, -⟩, -⟩ := h_input
    rw [he]
  have hvw0 : eval env input_var_x_vw = input_x_vw := by
    obtain ⟨-, -, ⟨-, -, -, -, h, -, -⟩, -, -⟩ := h_input
    exact h
  rw [hd0] at hpow
  rw [eval_termsV, hvw0] at hform
  refine ⟨⟨fun he => ⟨hR he, ?_⟩, hcnt, fun hu => ⟨_, hpow, ?_⟩, fun hu => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, hen⟩
  · have hl := hlog he
    rw [HA.eval_evHV] at hl
    convert hl using 3
    · apply Vector.ext
      intro i hi
      simp [zeros10, zeros10F, circuit_norm]
    · apply Vector.ext
      intro i hi
      rcases i with _ | _ | i
      · simp [hd0]
      · cases useVW <;> simp
      · omega
  · subst hu
    simp only [if_true]
    convert hform using 2
    simp [zeroE3, circuit_norm, explicit_provable_type]
  · subst hu
    simp [zeroE3, circuit_norm, explicit_provable_type]


/-! ## `k` -/

def kMain (a : Var (SA (KH (3 * 20) e 16)) (F P)) : Circuit (F P) (Var GCut (F P)) := do
  assertZero (a.en * (a.en - 1))
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel (3 * 20) e false kd w K).pullIf a.en
    ⟨Expression.const (lab : F P), K5C.rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  let vs ← ElemsW.circuit 20 a.h.msg
  let ps ← HA.Powers 18 ⟨a.h.d.elems[0]'hE, a.h.m⟩
  let t ← HA.FormValue 20 ⟨zeroE3, termsV ps vs⟩
  HA.PullN (B := 10) (m := 16) (L := 20 * 8 + 2 * 5) (by norm_num) (by norm_num)
    ⟨a.en, a.x.dig, HA.evV (wcV a.aux[0] vs oneV) ++ HA.evHV #v[a.h.d.elems[0]'hE, t], a.h.mid, a.h.lo⟩
  return ⟨a.h.nx, a.x.claim, a.x.beta, t, a.x.vw, a.h.lo.dig, a.x.cnt + 17⟩

set_option maxHeartbeats 4000000 in
instance kElaborated : ElaboratedCircuit (F P) (SA (KH (3 * 20) e 16)) GCut (kMain lab r0 e kd w K hE) := by
  elaborate_circuit

/-- **The `k` step's spec.** -/
def KSpec (a : SA (KH (3 * 20) e 16) (F P)) (o : GCut (F P)) : Prop :=
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * 20) e false (F P))) ∧
  a.x.cnt.val < 2 ^ 32 ∧
  (∃ (vs : Vector (Ext (F P)) 20) (ps : Vector (Ext (F P)) 20), ElemsW.Spec 20 a.h.msg vs ∧
    HA.powersSpec 18 (a.h.d.elems[0]'hE) ps ∧ HA.formSpec 20 ⟨⟨0, 0, 0⟩, termsF ps vs⟩ o.tp ∧
    (a.en = 1 → LogAppend.Spec 0 ⟨a.x.dig, zeros10F, (HA.evF (wcF a.aux[0] vs ⟨1, 0, 0⟩) ++
      HA.evH #v[a.h.d.elems[0]'hE, o.tp] : Vector (F P) (20 * 8 + 2 * 5))⟩ a.h.lo)) ∧
  o.rho = a.h.nx ∧ o.claim = a.x.claim ∧ o.beta = a.x.beta ∧ o.vw = a.x.vw ∧ o.dig = a.h.lo.dig ∧
  o.cnt = a.x.cnt + 17

set_option maxHeartbeats 20000000 in
theorem kSoundness : GeneralFormalCircuit.Soundness (Input := SA (KH (3 * 20) e 16)) (Output := GCut) (F P)
    (kMain lab r0 e kd w K hE) (fun _ _ => True) (fun a o _ => KSpec lab r0 e kd w K hE a o) := by
  circuit_proof_start [kMain, roundChannel, ElemsW.circuit, HA.PullN,
    Gadgets.ToBits.rangeCheck, K5C.rOf, HA.Powers, HA.FormValue]
  obtain ⟨hb, hcnt, hR, hel, hpow, hform, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨-, -, -, ⟨-, -, -, ⟨hel0, -⟩, -⟩, haux⟩ := h_input
  have hd0 : ProvableStruct.eval env (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem, hel0]
  have ha : Expression.eval env input_var_aux[0] = input_aux[0] := by
    rw [← haux]; simp [circuit_norm]
  have hone : ProvableStruct.eval env oneV = (⟨1, 0, 0⟩ : Ext (F P)) := by
    simp [oneV, circuit_norm, explicit_provable_type]
  rw [hd0] at hpow
  rw [eval_termsV] at hform
  refine ⟨⟨hR, hcnt, ⟨_, _, hel, hpow, ?_, fun he => ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, hen⟩
  · convert hform using 2 <;> simp [zeroE3, circuit_norm, explicit_provable_type]
  · have hl := hlog.2 he
    rw [Vector.map_append, HA.eval_evV, eval_wcV, ← HA.eval_vs, ha, hone] at hl
    rw [HA.eval_evHV] at hl
    convert hl using 4
    simp [map_v2, hd0, circuit_norm, explicit_provable_type]

/-! ## `j` -/

section JStep

variable (q : ℕ) (hq : (q + 1) * 10 = e.drawE * 5)

def jMain (a : Var (SA (VH 0 e q)) (F P)) : Circuit (F P) (Var GCut (F P)) := do
  assertZero (a.en * (a.en - 1))
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel 0 e false kd w K).pullIf a.en
    ⟨Expression.const (lab : F P), K5C.rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  HA.PullN hq (by norm_num) ⟨a.en, a.x.dig, HA.evHV a.h.d.elems, a.h.mid, a.h.lo⟩
  return ⟨a.h.nx, a.x.claim, a.x.beta, a.x.tp, a.x.vw, a.h.lo.dig,
    a.x.cnt + Expression.const ((e.drawE * 5 / 10 : ℕ) : F P)⟩

set_option maxHeartbeats 4000000 in
instance jElaborated : ElaboratedCircuit (F P) (SA (VH 0 e q)) GCut (jMain lab r0 e kd w K q hq) := by
  elaborate_circuit

/-- **The point step's spec.** -/
def JSpec (a : SA (VH 0 e q) (F P)) (o : GCut (F P)) : Prop :=
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg 0 e false (F P)) ∧
    LogAppend.Spec 0 ⟨a.x.dig, zeros10F, HA.evH a.h.d.elems⟩ a.h.lo) ∧
  a.x.cnt.val < 2 ^ 32 ∧
  o.rho = a.h.nx ∧ o.claim = a.x.claim ∧ o.beta = a.x.beta ∧ o.tp = a.x.tp ∧ o.vw = a.x.vw ∧
  o.dig = a.h.lo.dig ∧ o.cnt = a.x.cnt + ((e.drawE * 5 / 10 : ℕ) : F P)

set_option maxHeartbeats 8000000 in
theorem jSoundness : GeneralFormalCircuit.Soundness (Input := SA (VH 0 e q)) (Output := GCut) (F P)
    (jMain lab r0 e kd w K q hq) (fun _ _ => True) (fun a o _ => JSpec lab r0 e kd w K q a o) := by
  circuit_proof_start [jMain, roundChannel, HA.PullN, Gadgets.ToBits.rangeCheck, K5C.rOf]
  obtain ⟨hb, hcnt, hR, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨-, -, -, ⟨-, -, -, ⟨hel0, -⟩, -⟩, -⟩ := h_input
  refine ⟨⟨fun he => ⟨hR he, ?_⟩, hcnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hen⟩
  have hl := hlog.2 he
  rw [HA.eval_evHV, ← HA.eval_vs, hel0] at hl
  exact hl


def JHonest (a : SA (VH 0 e q) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.cnt.val < 2 ^ 32 ∧
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg 0 e false (F P))) ∧
  HA.NHonest hq (⟨a.en, a.x.dig, HA.evH a.h.d.elems, a.h.mid, a.h.lo⟩ : HA.NIn q (e.drawE * 5) (F P))

set_option maxHeartbeats 8000000 in
theorem jCompleteness : GeneralFormalCircuit.Completeness (Input := SA (VH 0 e q)) (Output := GCut) (F P)
    (jMain lab r0 e kd w K q hq) (fun a _ _ => JHonest lab r0 e kd w K q hq a) (fun _ _ _ => True) := by
  circuit_proof_start [jMain, roundChannel, HA.PullN, Gadgets.ToBits.rangeCheck, K5C.rOf]
  obtain ⟨hen, hcnt, hR, hlog⟩ := h_assumptions
  obtain ⟨-, -, -, ⟨-, -, -, ⟨hel0, -⟩, -⟩, -⟩ := h_input
  refine ⟨?_, hcnt, hR, ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · rw [HA.eval_evHV, ← HA.eval_vs, hel0]
    exact hlog

/-- **The point step** as a general circuit. -/
def jStep : GeneralFormalCircuit (F P) (SA (VH 0 e q)) GCut where
  main := jMain lab r0 e kd w K q hq
  elaborated := jElaborated lab r0 e kd w K q hq
  Spec a o _ := JSpec lab r0 e kd w K q a o
  ProverAssumptions a _ _ := JHonest lab r0 e kd w K q hq a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, jMain]
    intro _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, HA.PullN, circuit_norm]
  soundness := jSoundness lab r0 e kd w K q hq
  completeness := jCompleteness lab r0 e kd w K q hq

end JStep

/-! ## Completeness and the step circuits -/

def GHonest (useVW : Bool) (a : SA (GH 0 e) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.cnt.val < 2 ^ 32 ∧ HA.hintsOk 18 ⟨a.h.d.elems[0]'hE, a.h.m⟩ ∧
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg 0 e false (F P)) ∧
    ∀ (ps : Vector (Ext (F P)) 20) (t : Ext (F P)), HA.powersSpec 18 (a.h.d.elems[0]'hE) ps →
      HA.formSpec 20 ⟨⟨0, 0, 0⟩, termsF ps a.x.vw⟩ t →
      LogAppend.Spec 0 ⟨a.x.dig, zeros10F, HA.evH #v[a.h.d.elems[0]'hE, if useVW then t else ⟨0, 0, 0⟩]⟩
        a.h.lo)

set_option maxHeartbeats 8000000 in
theorem gCompleteness (useVW : Bool) : GeneralFormalCircuit.Completeness (Input := SA (GH 0 e))
    (Output := GCut) (F P) (gMain lab r0 e kd w K hE useVW)
    (fun a _ _ => GHonest lab r0 e kd w K hE useVW a) (fun _ _ _ => True) := by
  circuit_proof_start [gMain, roundChannel, LogTable.logChannel, Gadgets.ToBits.rangeCheck, K5C.rOf,
    HA.Powers, HA.FormValue]
  obtain ⟨hen, hcnt, hho, hrest⟩ := h_assumptions
  obtain ⟨-, -, ⟨-, -, -, -, hvw0, -, -⟩, ⟨-, -, -, ⟨hel0, -⟩, -, hm0⟩, -⟩ := h_input
  have hd0 : ProvableStruct.eval env.toEnvironment (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem, hel0]
  have hho' : HA.hintsOk 18 ⟨ProvableStruct.eval env.toEnvironment (input_var_h_d_elems[0]'hE),
      input_h_m⟩ := by
    rw [hd0]; exact hho
  obtain ⟨hpw, hfm⟩ := h_env
  refine ⟨?_, hcnt, fun he => (hrest he).1, hho', fun he => ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · have hps := hpw hho'
    rw [hd0] at hps
    have hz : ProvableStruct.eval env.toEnvironment zeroE3 = (⟨0, 0, 0⟩ : Ext (F P)) := by
      simp [zeroE3, circuit_norm, explicit_provable_type]
    rw [eval_termsV, hvw0, hz] at hfm
    have hl := (hrest he).2 _ _ hps hfm
    rw [HA.eval_evHV]
    convert hl using 3
    · apply Vector.ext
      intro i hi
      simp [zeros10, zeros10F, circuit_norm]
    · apply Vector.ext
      intro i hi
      rcases i with _ | _ | i
      · simp [hd0]
      · cases useVW <;> simp [zeroE3, circuit_norm, explicit_provable_type]
      · omega

/-- **The batch step without a message** as a general circuit. -/
def gStep (useVW : Bool) : GeneralFormalCircuit (F P) (SA (GH 0 e)) GCut where
  main := gMain lab r0 e kd w K hE useVW
  elaborated := gElaborated lab r0 e kd w K hE useVW
  Spec a o _ := GSpec lab r0 e kd w K hE useVW a o
  ProverAssumptions a _ _ := GHonest lab r0 e kd w K hE useVW a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, gMain]
    intro _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, HA.Powers, HA.FormValue, circuit_norm]
  soundness := gSoundness lab r0 e kd w K hE useVW
  completeness := gCompleteness lab r0 e kd w K hE useVW

def KHonest (a : SA (KH (3 * 20) e 16) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.cnt.val < 2 ^ 32 ∧ ElemsW.Honest 20 a.h.msg ∧
  HA.hintsOk 18 ⟨a.h.d.elems[0]'hE, a.h.m⟩ ∧
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * 20) e false (F P))) ∧
  ∀ (vs ps : Vector (Ext (F P)) 20) (t : Ext (F P)), ElemsW.Spec 20 a.h.msg vs →
    HA.powersSpec 18 (a.h.d.elems[0]'hE) ps → HA.formSpec 20 ⟨⟨0, 0, 0⟩, termsF ps vs⟩ t →
    HA.NHonest (m := 16) (L := 20 * 8 + 2 * 5) (B := 10) (by norm_num)
      (⟨a.en, a.x.dig, (HA.evF (wcF a.aux[0] vs ⟨1, 0, 0⟩) ++
        HA.evH #v[a.h.d.elems[0]'hE, t] : Vector (F P) (20 * 8 + 2 * 5)), a.h.mid, a.h.lo⟩ :
        HA.NIn 16 (20 * 8 + 2 * 5) (F P))

set_option maxHeartbeats 40000000 in
theorem kCompleteness : GeneralFormalCircuit.Completeness (Input := SA (KH (3 * 20) e 16))
    (Output := GCut) (F P) (kMain lab r0 e kd w K hE)
    (fun a _ _ => KHonest lab r0 e kd w K hE a) (fun _ _ _ => True) := by
  circuit_proof_start [kMain, roundChannel, ElemsW.circuit, HA.PullN,
    Gadgets.ToBits.rangeCheck, K5C.rOf, HA.Powers, HA.FormValue]
  obtain ⟨hen, hcnt, hho, hhk, hR, hlog⟩ := h_assumptions
  obtain ⟨-, -, -, ⟨-, -, -, ⟨hel0, -⟩, -, hm0⟩, haux⟩ := h_input
  have hd0 : ProvableStruct.eval env.toEnvironment (input_var_h_d_elems[0]'hE) = input_h_d_elems[0]'hE := by
    rw [K5C.ps_eval_getElem, hel0]
  have hhk' : HA.hintsOk 18 ⟨ProvableStruct.eval env.toEnvironment (input_var_h_d_elems[0]'hE),
      input_h_m⟩ := by
    rw [hd0]; exact hhk
  have ha : Expression.eval env.toEnvironment input_var_aux[0] = input_aux[0] := by
    rw [← haux]; simp [circuit_norm]
  have hone : ProvableStruct.eval env.toEnvironment oneV = (⟨1, 0, 0⟩ : Ext (F P)) := by
    simp [oneV, circuit_norm, explicit_provable_type]
  obtain ⟨hes, hpw, hfm, -⟩ := h_env
  refine ⟨?_, hcnt, hR, hho, hhk', ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · have hps := hpw hhk'
    rw [hd0] at hps
    have hz : ProvableStruct.eval env.toEnvironment zeroE3 = (⟨0, 0, 0⟩ : Ext (F P)) := by
      simp [zeroE3, circuit_norm, explicit_provable_type]
    rw [eval_termsV, hz] at hfm
    have hl := hlog _ _ _ (hes hho) hps hfm
    rw [Vector.map_append, HA.eval_evV, eval_wcV, ← HA.eval_vs, ha, hone]
    rw [HA.eval_evHV]
    convert hl using 4
    simp [map_v2, hd0, circuit_norm, explicit_provable_type]

/-- **The `k` step** as a general circuit. -/
def kStep : GeneralFormalCircuit (F P) (SA (KH (3 * 20) e 16)) GCut where
  main := kMain lab r0 e kd w K hE
  elaborated := kElaborated lab r0 e kd w K hE
  Spec a o _ := KSpec lab r0 e kd w K hE a o
  ProverAssumptions a _ _ := KHonest lab r0 e kd w K hE a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, kMain]
    intro _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, ElemsW.circuit, HA.Powers, HA.FormValue, HA.PullN, circuit_norm]
  soundness := kSoundness lab r0 e kd w K hE
  completeness := kCompleteness lab r0 e kd w K hE

end FlashVerify.Lane.Layers.K5G
