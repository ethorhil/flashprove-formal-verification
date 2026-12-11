import FlashVerify.Lane.Layers.K5GroupW
import FlashVerify.Lane.Layers.HA.PullN

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the values family (PSC values: codes `d` with 40 values kept, `p` with 204)

`vStep n keep m`: the gated round fact (no draw), `n` elements, one gated log update (the `n` writes
`(slot + own + i, v_i, β)`, then the pads), the odd 20 elements carried when `keep`. `vDuty`.

**Capped log update (9 Nov):** the update (`vL n` cells: 320 for `d`, 1,650 for `p`) is absorbed as
`m + 1 = vL n / 10` pulls of the one-block table `log:0:10` (`HA.PullN`), chained through `m`
intermediate digests carried as hint cells (`VH.mid`), instead of one pull of `log:0:(vL n)`. Same
spec (`VSpec` unchanged); the tables `log:0:320` and `log:0:1650` are gone from the ensemble.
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

/-- The odd 20 of `n` element cells. -/
def oddV {n : ℕ} (vs : Vector (Var Ext (F P)) n) : Vector (Var Ext (F P)) 20 :=
  Vector.ofFn fun b => if h : 2 * b.val + 1 < n then vs[2 * b.val + 1] else ⟨0, 0, 0⟩

def oddF {n : ℕ} (vs : Vector (Ext (F P)) n) : Vector (Ext (F P)) 20 :=
  Vector.ofFn fun b => if h : 2 * b.val + 1 < n then vs[2 * b.val + 1] else ⟨0, 0, 0⟩

theorem eval_oddV {n : ℕ} (env : Environment (F P)) (vs : Vector (Var Ext (F P)) n) :
    (eval env (oddV vs : Var (ProvableVector Ext 20) (F P)) : Vector (Ext (F P)) 20) =
      oddF (eval env (vs : Var (ProvableVector Ext n) (F P))) := by
  rw [eval_vector]
  apply Vector.ext
  intro b hb
  simp only [oddV, oddF, Vector.getElem_map, Vector.getElem_ofFn]
  split
  · first | rw [getElem_eval_vector] | rw [K5C.ps_eval_getElem] | exact getElem_eval_vector env vs _ _
  · simp [circuit_norm, explicit_provable_type]

theorem oddF_eq {n : ℕ} (hn : 40 ≤ n) (vs : Vector (Ext (F P)) n) :
    (oddF vs).toList.map eOfExt = oddOf (vs.toList.map eOfExt) := by
  apply List.ext_getElem (by simp [oddOf])
  intro b h1 h2
  simp only [List.length_map, Vector.length_toList] at h1
  simp only [oddF, oddOf, List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn,
    List.getElem_range, dif_pos (show 2 * b + 1 < n by omega)]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem eval_zeros10 (env : Environment (F P)) : zeros10.map (Expression.eval env) = zeros10F := by
  apply Vector.ext
  intro i hi
  simp [zeros10, zeros10F, circuit_norm]

theorem padLen_le (c : ℕ) : padLen c ≤ 30 := by
  unfold padLen padsOf
  split <;> simp

/-- The values round's log cells. -/
def vL (n : ℕ) : ℕ := n * 8 + padLen (8 * n)

/-- A values round's hint cells: `RH`'s, then the `m` intermediate digests of its capped log update. -/
structure VH (nw : ℕ) (e : Fmt.Entry) (m : ℕ) (F : Type) where
  msg : Vector (Word F) nw
  nonce : Word F
  nx : Vector (Word F) 4
  d : DrawnCells e false F
  lo : LogAppend.Out F
  mid : Vector (HA.Dig F) m
deriving ProvableStruct

section VStep

variable (lab r0 : ℕ) (e : Fmt.Entry) (kd : Fmt.Kind) (w K : ℕ) (n : ℕ) [NeZero n] (keep : Bool) (m : ℕ)
  (hq : (m + 1) * 10 = vL n)

def vMain (a : Var (SA (VH (3 * n) e m)) (F P)) : Circuit (F P) (Var GCut (F P)) := do
  assertZero (a.en * (a.en - 1))
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel (3 * n) e false kd w K).pullIf a.en
    ⟨Expression.const (lab : F P), K5C.rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  let vs ← ElemsW.circuit n a.h.msg
  HA.PullN hq (by norm_num) ⟨a.en, a.x.dig, HA.evV (wcV (a.aux[0] + a.aux[1]) vs a.x.beta) ++ padV (8 * n),
    a.h.mid, a.h.lo⟩
  return ⟨a.h.nx, a.x.claim, a.x.beta, a.x.tp, (if keep then oddV vs else a.x.vw), a.h.lo.dig,
    a.x.cnt + Expression.const ((vL n / 10 : ℕ) : F P)⟩

set_option maxHeartbeats 4000000 in
instance vElaborated : ElaboratedCircuit (F P) (SA (VH (3 * n) e m)) GCut
    (vMain lab r0 e kd w K n keep m hq) := by
  elaborate_circuit

/-- **The values step's spec.** -/
def VSpec (a : SA (VH (3 * n) e m) (F P)) (o : GCut (F P)) : Prop :=
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * n) e false (F P))) ∧
  a.x.cnt.val < 2 ^ 32 ∧
  (∃ vs : Vector (Ext (F P)) n, ElemsW.Spec n a.h.msg vs ∧
    (a.en = 1 → LogAppend.Spec 0
      ⟨a.x.dig, zeros10F, (HA.evF (wcF (a.aux[0] + a.aux[1]) vs a.x.beta) ++ padF (8 * n) : Vector (F P) (vL n))⟩ a.h.lo) ∧
    o.vw = (if keep then oddF vs else a.x.vw)) ∧
  o.rho = a.h.nx ∧ o.claim = a.x.claim ∧ o.beta = a.x.beta ∧ o.tp = a.x.tp ∧ o.dig = a.h.lo.dig ∧
  o.cnt = a.x.cnt + ((vL n / 10 : ℕ) : F P)

set_option maxHeartbeats 8000000 in
theorem vSoundness : GeneralFormalCircuit.Soundness (Input := SA (VH (3 * n) e m)) (Output := GCut) (F P)
    (vMain lab r0 e kd w K n keep m hq) (fun _ _ => True)
    (fun a o _ => VSpec lab r0 e kd w K n keep m a o) := by
  circuit_proof_start [vMain, roundChannel, ElemsW.circuit, HA.PullN,
    Gadgets.ToBits.rangeCheck, K5C.rOf]
  obtain ⟨hb, hcnt, hR, hel, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨-, -, ⟨-, -, ⟨b0, b1, b2⟩, -, hvw0, -⟩, -, haux⟩ := h_input
  refine ⟨⟨hR, hcnt, ⟨_, hel, fun he => ?_, ?_⟩, rfl, rfl, ?_, rfl, rfl, rfl⟩, hen⟩
  · have hl := hlog.2 he
    have ha : Expression.eval env (input_var_aux[0] + input_var_aux[1]) = input_aux[0] + input_aux[1] := by
      rw [← haux]; simp [circuit_norm]
    have hb' : ProvableStruct.eval env (⟨input_var_x_beta_c0, input_var_x_beta_c1, input_var_x_beta_c2⟩ :
        Ext (Expression (F P))) = ⟨input_x_beta_c0, input_x_beta_c1, input_x_beta_c2⟩ := by
      simp only [circuit_norm, explicit_provable_type, b0, b1, b2]
    rw [Vector.map_append, HA.eval_evV, eval_wcV, eval_padV, ← HA.eval_vs, ha, hb'] at hl
    exact hl
  · cases keep
    · simp only [Bool.false_eq_true, if_false]
      exact hvw0
    · simp only [if_true]
      exact eval_oddV env _
  · simp only [circuit_norm, explicit_provable_type, b0, b1, b2]

/-- The honest prover's row: on an enabled row the round fact; the capped update's pieces are true
(the `mid` are the digests after each block). -/
def VHonest (a : SA (VH (3 * n) e m) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.cnt.val < 2 ^ 32 ∧ ElemsW.Honest n a.h.msg ∧
  (a.en = 1 →
    RoundOK kd w K (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩ :
      RoundMsg (3 * n) e false (F P))) ∧
  ∀ vs : Vector (Ext (F P)) n, ElemsW.Spec n a.h.msg vs → HA.NHonest hq
    (⟨a.en, a.x.dig, (HA.evF (wcF (a.aux[0] + a.aux[1]) vs a.x.beta) ++ padF (8 * n) : Vector (F P) (vL n)),
      a.h.mid, a.h.lo⟩ : HA.NIn m (vL n) (F P))

set_option maxHeartbeats 8000000 in
theorem vCompleteness : GeneralFormalCircuit.Completeness (Input := SA (VH (3 * n) e m)) (Output := GCut)
    (F P) (vMain lab r0 e kd w K n keep m hq)
    (fun a _ _ => VHonest lab r0 e kd w K n m hq a) (fun _ _ _ => True) := by
  circuit_proof_start [vMain, roundChannel, ElemsW.circuit, HA.PullN,
    Gadgets.ToBits.rangeCheck, K5C.rOf]
  obtain ⟨hen, hcnt, hho, hR, hlog⟩ := h_assumptions
  obtain ⟨-, -, ⟨-, -, ⟨b0, b1, b2⟩, -⟩, -, haux⟩ := h_input
  refine ⟨?_, hcnt, hR, hho, ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · have hl := hlog _ (h_env.1 hho)
    have ha : Expression.eval env.toEnvironment (input_var_aux[0] + input_var_aux[1]) =
        input_aux[0] + input_aux[1] := by
      rw [← haux]; simp [circuit_norm]
    have hb' : ProvableStruct.eval env.toEnvironment (⟨input_var_x_beta_c0, input_var_x_beta_c1,
        input_var_x_beta_c2⟩ : Ext (Expression (F P))) = ⟨input_x_beta_c0, input_x_beta_c1, input_x_beta_c2⟩ := by
      simp only [circuit_norm, explicit_provable_type, b0, b1, b2]
    rw [Vector.map_append, HA.eval_evV, eval_wcV, eval_padV, ← HA.eval_vs, ha, hb']
    exact hl

/-- **The values step** as a general circuit. -/
def vStep : GeneralFormalCircuit (F P) (SA (VH (3 * n) e m)) GCut where
  main := vMain lab r0 e kd w K n keep m hq
  elaborated := vElaborated lab r0 e kd w K n keep m hq
  Spec a o _ := VSpec lab r0 e kd w K n keep m a o
  ProverAssumptions a _ _ := VHonest lab r0 e kd w K n m hq a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, vMain]
    intro _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, ElemsW.circuit, HA.PullN, circuit_norm]
  soundness := vSoundness lab r0 e kd w K n keep m hq
  completeness := vCompleteness lab r0 e kd w K n keep m hq


end VStep

theorem vL_lt (n : ℕ) (h : n ≤ 300) : vL n / 10 < 2 ^ 32 := by
  have := padLen_le (8 * n)
  unfold vL
  omega

/-- **The values family's duty.** -/
theorem vDuty (lab r0 wk n0 : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (s : Fin NC) [NeZero (opC s).sent]
    (keep : Bool) (m : ℕ) (hE0 : (entC s).drawE = 0) (hop : opC s = .val (opC s).sent keep)
    (hkeep : keep = true → 40 ≤ (opC s).sent) (hn : (opC s).sent ≤ 300)
    (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P) :
    ∀ (a : SA (VH (3 * (opC s).sent) (entC s) m) (F P)) (o : GCut (F P)),
      VSpec lab r0 (entC s) (kindC s) (workC wk s) (KbC s) (opC s).sent keep m a o →
      a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ 162 →
      ChunkVmM.tableAt 0 (planG n0) s (0 + (a.k.val - 1)) a.aux → ∀ σ, R5G.Rel a.x σ →
      (∃ σ', R5G.Rel o σ' ∧ (Q5G lab r0 wk n0).Segment (a.k.val - 1) a.k.val σ σ') ∨
        HashCollision := by
  intro a o hs hen hk1 hkn hat σ hσ
  obtain ⟨-, ae, hget, haux⟩ := hat
  rw [Nat.zero_add, Nat.sub_zero] at hget
  obtain ⟨hR0, hcnt, ⟨vs, hel, hlog0, hvw⟩, hrho, hcl, hbeta, htp, hdig, hco⟩ := hs
  have hR := hR0 hen
  have hlog := hlog0 hen
  obtain ⟨cr, cc, cb, ct, cv, csm⟩ := core_eq hσ
  have hch := chain_of_round (wk := wk) hlab s a.k hk1 (by omega) a.x.rho a.h.msg a.h.nonce
    a.h.nx a.h.d hR
  rw [← cr] at hch
  have hsent := elems_eq hel
  have hdr : a.h.d.elems.toList.map eOfExt = [] := by
    have h0 : a.h.d.elems.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hE0])
    rw [h0]
    rfl
  have hAe : ae[0] + ae[1] + 300 < P := hA _ (List.mem_of_getElem? hget)
  have ha0 : a.aux[0] = ((ae[0] : ℕ) : F P) := by rw [haux]; simp [ChunkVmM.auxOf]
  have ha1 : a.aux[1] = ((ae[1] : ℕ) : F P) := by rw [haux]; simp [ChunkVmM.auxOf]
  have hslot : a.aux[0] + a.aux[1] = (((ae[0] + ae[1] : ℕ)) : F P) := by
    rw [ha0, ha1]; push_cast; ring
  set A := (runW (ae[0] + ae[1]) (vs.toList.map eOfExt) σ.h.beta).map evOfW with hA'
  set h' : HS := ⟨σ.h.claim, σ.h.beta, σ.h.tp, (if keep then oddOf (vs.toList.map eOfExt) else σ.h.vw), σ.h.ev ++ A ++ padEv (8 * (opC s).sent)⟩ with hh'
  have hh : hstep (opC s) ae[0] ae[1] σ.h (K3S.elems3 (a.h.msg.toList.map Word.toU))
      (a.h.d.elems.toList.map eOfExt) = some h' := by
    rw [hsent, hdr]
    have key : ∀ op, op = Op.val (opC s).sent keep → hstep op ae[0] ae[1] σ.h
        (vs.toList.map eOfExt) [] = some h' := by
      intro op hop'
      subst hop'
      unfold hstep
      rw [if_pos (by simp [Op.sent])]
    exact key _ hop
  refine Or.inl ⟨⟨wordsBA (a.h.nx.toList.map Word.toU), h'⟩, ?_, ?_⟩
  · refine rel_step (L := vL (opC s).sent) (es := A ++ padEv (8 * (opC s).sent)) hσ
      (by show σ.h.ev ++ A ++ _ = _; rw [List.append_assoc]) ?_ ?_ ?_
      (by rw [hdig]; rw [hslot] at hlog; exact hlog) ?_ ?_
    · show (HA.evF (wcF (((ae[0] + ae[1] : ℕ)) : F P) vs a.x.beta) ++ padF (8 * (opC s).sent)).toList = _
      rw [Vector.toList_append, wcF_enc _ vs a.x.beta σ.h.beta (by rw [cb]; exact (K3Cells.tw_eOfExt _).symm),
        padF_toList, padC, List.flatMap_append, List.map_append]
    · intro m hm
      rw [List.flatMap_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact runW_small _ _ _ (by simp; omega)
          (fun v hv => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv; exact K3Cells.canonE_eOfExt _)
          (by rw [cb]; exact K3Cells.canonE_eOfExt _) m hm
      · exact pad_small _ m hm
    · have h := cells_mod (8 * (opC s).sent)
      rw [show 8 * (opC s).sent + padLen (8 * (opC s).sent) = vL (opC s).sent by unfold vL; ring] at h
      exact h
    · rw [hco]
      exact cnt_add hcnt _ (vL_lt _ hn)
    · simp only [coreOf, hrho, hcl, hbeta, htp, hvw, hh', cc, cb, ct]
      cases keep
      · simp [cv]
      · simp only [if_true]
        rw [oddF_eq (hkeep rfl)]
  · have := seg_of (w := (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat)) hget
      (by simp [nWC]) (elemsW_lt hel) hch hh
    rwa [Nat.sub_add_cancel hk1] at this

end FlashVerify.Lane.Layers.K5G
