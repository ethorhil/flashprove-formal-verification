import FlashVerify.Lane.Lookup.K3LayDraw
import FlashVerify.Lane.Layers.K5GroupStepR

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A step 2 (cont.): the K3-lay SEND rows (S8 and the other message rounds)

Ruling 211 (1): the K3-lay rows check nothing beyond the chain; they LOG what each round sent and
drew, and the record chunk replays the log (ruling 211 (2), sizing note §7, §8). `K3LayDraw.dStep`
is that row for a round that sends nothing. This file is the row for a round that **sends `k ≥ 1`
elements** (`3 k` message words) and draws `d`: S8 (open), and later the Sum/Level rounds, whose
arithmetic the tie concludes from the views (ruling 211 (1)), not from the rows.

* `sStep lab k sh q hq`: `dStep` plus the elements of the message (`K5G.ElemsW`, K5's round row: each
  element's three words canonical, the cells their value); the log update is the sent elements, then
  the drawn ones, as heard values (`HA.evHV`), then the pads, in one capped update (`HA.PullN`).
* **`sDuty`**: MS-1's `PosDuty` at `K3LaySeq.Q3L` for a code with op `send k drawE` and a shape of
  `3 k` message words.

**What the row refuses that the verifier might not:** a sent word `≥ P` (`ElemW`'s canonicality).
That only shrinks what the circuit accepts, so it is sound for "circuit accepts ⇒ verifier accepts";
the honest prover's words are field elements, canonical.

**First caller (ruling 216): `K3LayKindF.sendFam`** (cites `sStep`, `sDuty`, `sStep_names`), which is itself PROVED,
NOT WIRED: `K3LayKindF.kind3F` has no caller yet; the first caller will be the K3-lay ensemble at a K3 place (sizing
note §4 step 4, then `k3DutyLloc`); not written.
-/

namespace FlashVerify.Lane.Lookup.K3LayC

open OnBytes (E zeroE)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev)
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Lane.Lookup.K3Chunk (Shape TS)
open FlashVerify.Lane.Lookup.K3Lloc (roundStepV)
open FlashVerify.Lane.Lookup.K3ChunkView (itemsOf)
open FlashVerify.Lane.Layers.K5G (padEv padLen cells_mod padV padF eval_padV padF_toList padC
  pad_small chals_small cnt_add elems_eq)
open Air.Flat

/-! ## 1. The row -/

/-- A send row's own cells (`nw = 3 k` at use): message words, nonce, next chain value, draws, the capped log
update's result and its `q` intermediate digests. -/
structure SH (nw : ℕ) (e : Fmt.Entry) (q : ℕ) (F : Type) where
  msg : Vector (Word F) nw
  nonce : Word F
  next : Vector (Word F) 4
  drawn : DrawnCells e false F
  lo : LogAppend.Out F
  mid : Vector (Layers.HA.Dig F) q
deriving ProvableStruct

/-- The log cells of a round sending `k` and drawing `d`: `5 (k + d)` heard-value cells, pads. -/
def sL (k d : ℕ) : ℕ := (k + d) * 5 + padLen (5 * (k + d))

theorem sL_mod (k d : ℕ) : sL k d % 10 = 0 := by
  have h := cells_mod (5 * (k + d))
  rw [show 5 * (k + d) + padLen (5 * (k + d)) = sL k d by unfold sL; ring] at h
  exact h

theorem sL_lt (k d : ℕ) (h : k + d ≤ 1000) : sL k d / 10 < 2 ^ 32 := by
  have := Layers.K5G.padLen_le (5 * (k + d))
  unfold sL
  omega

section SStep

variable (lab : ℕ) (k : ℕ) [NeZero k] (sh : Shape) (q : ℕ) (hq : (q + 1) * 10 = sL k sh.e.drawE)

/-- **A send row**: as `dMain`, with the message's elements (`ElemsW`) logged before the draws. -/
def sMain (a : Var (SA (SH (3 * k) sh.e q)) (F P)) : Circuit (F P) (Var L3Cut (F P)) := do
  assertZero (a.en * (a.en - 1))
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr (a.x.rc + 1)) : field (Witgen.FExpr (F P)))
  assertZero ((a.x.rc + 1) * z - 1)
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel (3 * k) sh.e false sh.kd 0 sh.K).pullIf a.en
    ⟨Expression.const (lab : F P), a.x.rc, a.x.rho, a.h.msg, a.h.nonce, a.h.next, a.h.drawn⟩
  let xs0 ← Layers.K5G.ElemsW.circuit k a.h.msg
  let xs : Vector (E3.Ext (Expression (F P))) k := xs0
  Layers.HA.PullN hq (by norm_num)
    ⟨a.en, a.x.dig, Layers.HA.evHV (xs ++ a.h.drawn.elems) ++ padV (5 * (k + sh.e.drawE)), a.h.mid, a.h.lo⟩
  return ⟨a.h.next, a.x.rc + 1, a.x.claim, a.x.beta, a.x.form, a.h.lo.dig,
    a.x.cnt + Expression.const ((sL k sh.e.drawE / 10 : ℕ) : F P)⟩

set_option maxHeartbeats 4000000 in
instance sElaborated : ElaboratedCircuit (F P) (SA (SH (3 * k) sh.e q)) L3Cut (sMain lab k sh q hq) := by
  elaborate_circuit

/-- The round fact of an enabled send row (at the carried counter). -/
def RoundAtS (a : SA (SH (3 * k) sh.e q) (F P)) : Prop :=
  RoundOK sh.kd 0 sh.K (⟨(lab : F P), a.x.rc, a.x.rho, a.h.msg, a.h.nonce, a.h.next, a.h.drawn⟩ :
    RoundMsg (3 * k) sh.e false (F P))

/-- **The send row's spec.** -/
def SSpec (a : SA (SH (3 * k) sh.e q) (F P)) (o : L3Cut (F P)) : Prop :=
  (∃ vs : Vector (Ext (F P)) k, Layers.K5G.ElemsW.Spec k a.h.msg vs ∧
    (a.en = 1 → RoundAtS lab k sh q a ∧
      LogAppend.Spec 0 ⟨a.x.dig, Vector.replicate 10 0,
        (Layers.HA.evH (vs ++ a.h.drawn.elems) ++ padF (5 * (k + sh.e.drawE)) :
          Vector (F P) (sL k sh.e.drawE))⟩ a.h.lo)) ∧
  a.x.rc + 1 ≠ 0 ∧ a.x.cnt.val < 2 ^ 32 ∧
  o = ⟨a.h.next, a.x.rc + 1, a.x.claim, a.x.beta, a.x.form, a.h.lo.dig,
    a.x.cnt + ((sL k sh.e.drawE / 10 : ℕ) : F P)⟩

set_option maxHeartbeats 8000000 in
theorem sSoundness : GeneralFormalCircuit.Soundness (Input := SA (SH (3 * k) sh.e q)) (Output := L3Cut) (F P)
    (sMain lab k sh q hq) (fun _ _ => True) (fun a o _ => SSpec lab k sh q a o) := by
  circuit_proof_start [sMain, roundChannel, Layers.K5G.ElemsW.circuit, Layers.HA.PullN, Gadgets.ToBits.rangeCheck,
    RoundAtS]
  obtain ⟨hb, hz, hcnt, hR, hel, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := (mul_eq_zero.mp hb).imp id sub_eq_zero.mp
  have hrc : input_x_rc + 1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_sub] at hz
    exact one_ne_zero (neg_eq_zero.mp hz)
  obtain ⟨-, -, -, ⟨-, -, -, ⟨hel0, -⟩, -⟩, -⟩ := h_input
  refine ⟨⟨⟨_, hel, fun he => ⟨hR he, ?_⟩⟩, hrc, hcnt, rfl⟩, hen⟩
  have hl := hlog.2 he
  rw [Vector.map_append, Layers.HA.eval_evHV, eval_padV, Vector.map_append, ← Layers.HA.eval_vs,
    ← Layers.HA.eval_vs, hel0] at hl
  exact hl

/-- The honest prover's row. -/
def SHonest (a : SA (SH (3 * k) sh.e q) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.rc + 1 ≠ 0 ∧ a.x.cnt.val < 2 ^ 32 ∧ Layers.K5G.ElemsW.Honest k a.h.msg ∧
  (a.en = 1 → RoundAtS lab k sh q a) ∧
  ∀ vs : Vector (Ext (F P)) k, Layers.K5G.ElemsW.Spec k a.h.msg vs →
    Layers.HA.NHonest hq (⟨a.en, a.x.dig,
      (Layers.HA.evH (vs ++ a.h.drawn.elems) ++ padF (5 * (k + sh.e.drawE)) :
        Vector (F P) (sL k sh.e.drawE)),
      a.h.mid, a.h.lo⟩ : Layers.HA.NIn q (sL k sh.e.drawE) (F P))

set_option maxHeartbeats 8000000 in
theorem sCompleteness : GeneralFormalCircuit.Completeness (Input := SA (SH (3 * k) sh.e q)) (Output := L3Cut)
    (F P) (sMain lab k sh q hq) (fun a _ _ => SHonest lab k sh q hq a) (fun _ _ _ => True) := by
  circuit_proof_start [sMain, roundChannel, Layers.K5G.ElemsW.circuit, Layers.HA.PullN, Gadgets.ToBits.rangeCheck,
    RoundAtS]
  obtain ⟨hen, hrc, hcnt, hho, hR, hlog⟩ := h_assumptions
  obtain ⟨-, -, ⟨-, hxrc, -⟩, ⟨hmsg, -, -, ⟨hel0, -⟩, -⟩, -⟩ := h_input
  obtain ⟨hw, -, hes, -⟩ := h_env
  refine ⟨?_, ?_, hcnt, hR, hho, ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · have h0 := hw 0
    try simp only [circuit_norm] at h0
    try simp only [Nat.add_zero, Fin.val_zero] at h0
    try rw [hxrc] at h0
    try simp only [Nat.zero_mod, Nat.add_zero] at h0
    clear hes hlog hR hho hen hcnt
    first
      | rw [h0, mul_inv_cancel₀ hrc, sub_self]
      | simp only [h0, mul_inv_cancel₀ hrc, sub_self]
      | (simp only [circuit_norm] at h0 ⊢; rw [h0, mul_inv_cancel₀ hrc, sub_self])
      | (simp only [circuit_norm, hxrc] at h0 ⊢; simp only [h0, mul_inv_cancel₀ hrc, sub_self])
      | (try simp only [circuit_norm] at h0 ⊢)
  · -- `ElemsW`'s argument is `eval env {…}.h.msg`; `hmsg` gives it as `input_h_msg`
    have hm : ∀ m : Vector (Word (F P)) (3 * k), m = input_h_msg → Layers.K5G.ElemsW.Honest k m := by
      rintro m rfl; exact hho
    have hs := (hes (hm _ (by
      first
        | exact hmsg
        | (show _ = _; convert hmsg using 2 <;> first | rfl | (funext _; rfl) | simp [circuit_norm])
        | (show _ = _; convert hmsg using 1 <;> first | rfl | (funext _; rfl) | simp [circuit_norm])
        | (simp only [circuit_norm, explicit_provable_type] at hmsg ⊢; exact hmsg)
        | (rw [← hmsg]; simp only [circuit_norm, explicit_provable_type])
        | (rw [← hmsg]; congr 1)
        | simpa [circuit_norm, explicit_provable_type, eval_vector] using hmsg))).1 trivial
    have hl := hlog _ (by
      first
        | exact hmsg ▸ hs
        | exact hs
        | (rw [← hmsg]; exact hs)
        | (simp only [hmsg] at hs; exact hs)
        | (simp only [circuit_norm, explicit_provable_type, hmsg] at hs ⊢; exact hs))
    rw [Vector.map_append, Layers.HA.eval_evHV, eval_padV, Vector.map_append, ← Layers.HA.eval_vs,
      ← Layers.HA.eval_vs, hel0]
    exact hl

/-- **The send row** as a general circuit. -/
def sStep : GeneralFormalCircuit (F P) (SA (SH (3 * k) sh.e q)) L3Cut where
  main := sMain lab k sh q hq
  elaborated := sElaborated lab k sh q hq
  Spec a o _ := SSpec lab k sh q a o
  ProverAssumptions a _ _ := SHonest lab k sh q hq a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, sMain]
    intro _ _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h.1).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, Layers.HA.PullN, Layers.K5G.ElemsW.circuit, circuit_norm]
  soundness := sSoundness lab k sh q hq
  completeness := sCompleteness lab k sh q hq

end SStep

/-! ## 2. The view of a send round -/

/-- A view's sent elements are upstream's `elems3` of the words (a local copy of
`K5GroupHear.scalars_itemsOf`, over `K3ChunkView.itemsOf`). -/
theorem scalars_items : ∀ l : List UInt64,
    VerifiableInference.Desc.Part.MaskedSum.scalars (itemsOf l) = some (K3S.elems3 l)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: l => by
    have e1 : itemsOf (a :: b :: c :: l) = .e (a, b, c) :: itemsOf l := rfl
    rw [e1, VerifiableInference.Desc.Part.MaskedSum.scalars, scalars_items l]
    rfl

/-- `roundStepV` reads the shape's word count only in its length test. -/
theorem roundStepV_shape (lab k : ℕ) (sh : Shape) (hn : sh.n = 3 * k) :
    roundStepV lab sh = roundStepV lab ⟨3 * k, sh.e, sh.kd, sh.K⟩ := by
  obtain ⟨n, e, kd, K⟩ := sh
  simp only at hn
  subst hn
  rfl

/-- **The sent words are below `P`** (ruling 297): `ElemsW`'s spec gives each word `.toU.toNat < P`
(`K5C.ElemW.Spec`'s first conjunct), so the words the round's view hashes are field words. -/
theorem elemsW_words_lt {k : ℕ} {msg : Vector (Word (F P)) (3 * k)} {vs : Vector (Ext (F P)) k}
    (h : Layers.K5G.ElemsW.Spec k msg vs) : ∀ x ∈ msg.toList.map wordOf, x.toNat < P := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hjk : j < 3 * k := by simpa using hj
  obtain ⟨q, r, hr3, rfl⟩ : ∃ q r, r < 3 ∧ j = 3 * q + r :=
    ⟨j / 3, j % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 3).symm⟩
  have hq : q < k := by omega
  have e := ((h ⟨q, hq⟩).1 ⟨r, hr3⟩).2
  simp only [wordOf, Vector.getElem_toList]
  interval_cases r <;>
    first
      | simpa [Layers.K5G.tri, Fin.getElem_fin] using e
      | (simp only [Layers.K5G.tri, Vector.getElem_mk, Fin.getElem_fin] at e; simpa using e)

/-! ## 3. The duty -/

/-- **The send family's duty** (MS-1's `PosDuty`, progress `linP cuts i 1`): at every row whose plan
check gives code `s` there, where `s`'s op is `send k drawE` and its shape sends `3 k` words. -/
theorem sDuty (lab : ℕ) (hlab : lab < P) {m : ℕ} (codes : Fin m → Code)
    (plan : List (ChunkVmM.PlanE m 2)) {N : ℕ} (cuts : Cuts (Q3L lab codes plan) N) (i : Fin N)
    (n off : ℕ) (hoff : cuts.pos i.val = off) (s : Fin m) (k : ℕ) [NeZero k]
    (hop : (codes s).op = .send k (codes s).sh.e.drawE) (hn : (codes s).sh.n = 3 * k)
    (hd : k + (codes s).sh.e.drawE ≤ 1000)
    (q : ℕ) (hq : (q + 1) * 10 = sL k (codes s).sh.e.drawE)
    (At : ℕ → Vector (F P) 2 → Prop) (hAt : ∀ p aux, At p aux → ∃ a, plan[p]? = some (s, a)) :
    ChunkVmM.PosDuty (Q3L lab codes plan) R3L.Rel At off (ChunkVmM.linP cuts i 1) n
      (sStep lab k (codes s).sh q hq) := by
  intro a o _ hs hen hk1 _ hat σ hσ
  obtain ⟨⟨vs, hvs, hR0⟩, hne, hcnt, ho⟩ := hs
  obtain ⟨hR, hlog⟩ := hR0 hen
  obtain ⟨cts, ccl, cb, cf, -⟩ := core_eq hσ
  obtain ⟨ae, hpl⟩ := hAt _ _ hat
  have hv0 := roundStepV_of (sh := ⟨3 * k, (codes s).sh.e, (codes s).sh.kd, (codes s).sh.K⟩) hlab hne hR
  rw [← roundStepV_shape lab k (codes s).sh hn, ← cts] at hv0
  set d := (codes s).sh.e.drawE with hdd
  set xs := vs.toList.map eOfExt with hxs
  set ds := a.h.drawn.elems.toList.map eOfExt with hds
  have hl : (drawnOf a.h.drawn).elems.length = d := by simp [drawnOf, hdd]
  have hsc : VerifiableInference.Desc.Part.MaskedSum.scalars (itemsOf (a.h.msg.toList.map wordOf)) =
      some xs := by
    rw [scalars_items]
    exact congrArg some (elems_eq hvs)
  have hxl : xs.length = k := by simp [hxs]
  set h' : HS3 := { σ.h with ev := σ.h.ev ++ (xs ++ ds).map Ev.chal ++ padEv (5 * (k + d)) } with hh'
  have hh : hstep3 (codes s).op ae[0] ae[1] σ.h
      ⟨itemsOf (a.h.msg.toList.map wordOf), drawnOf a.h.drawn⟩ = some h' := by
    rw [hop, hstep3_send _ _ _ _ _ _ xs hsc hxl hl]
    simp only [drawn_elems, hh', hds]
  refine Or.inl ⟨⟨⟨wordsBA (a.h.next.toList.map wordOf), (a.x.rc + 1).val⟩, h'⟩, ?_, ?_⟩
  · subst ho
    refine rel_step (L := sL k d) (es := (xs ++ ds).map Ev.chal ++ padEv (5 * (k + d))) hσ
      (by simp only [hh', List.append_assoc]) ?_ ?_ (sL_mod k d) hlog ?_ ?_
    · show (Layers.HA.evH (vs ++ a.h.drawn.elems) ++ padF (5 * (k + (codes s).sh.e.drawE))).toList = _
      rw [Vector.toList_append, Layers.HA.evH_enc _ (xs ++ ds) (by
          rw [Vector.toList_append, hxs, hds, ← List.map_append, List.forall₂_map_right_iff]
          exact List.forall₂_same.mpr (fun z _ => (K3Cells.tw_eOfExt z).symm)),
        padF_toList, padC, List.flatMap_append, List.map_append]
      try simp only [List.map_append, List.flatMap_append, List.append_assoc]
      try rfl
    · intro j hj
      rw [List.flatMap_append, List.mem_append] at hj
      rcases hj with hj | hj
      · exact chals_small (fun y hy => by
          rcases List.mem_append.mp hy with hy | hy <;>
            obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy <;> exact K3Cells.canonE_eOfExt _) j hj
      · exact pad_small _ j hj
    · exact cnt_add hcnt _ (sL_lt k d hd)
    · show _ = (⟨_, σ.h.claim, σ.h.beta, σ.h.form⟩ : Core3)
      rw [ccl, cb, cf]
      rfl
  · have e1 : ChunkVmM.linP cuts i 1 (a.k.val - 1) = off + (a.k.val - 1) := by
      simp [ChunkVmM.linP, hoff]
    have e2 : ChunkVmM.linP cuts i 1 a.k.val = off + (a.k.val - 1) + 1 := by
      simp only [ChunkVmM.linP, hoff, Nat.mul_one]
      omega
    rw [e1, e2]
    exact seg_of lab codes plan hpl hv0 hh (by rw [hop]; exact (Op.wordsOK_send _ _ _).mpr (elemsW_words_lt hvs))

end FlashVerify.Lane.Lookup.K3LayC
