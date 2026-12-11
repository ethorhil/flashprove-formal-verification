import FlashVerify.Lane.Lookup.K3LaySeq
import FlashVerify.Lane.Layers.K5GroupV

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A step 2: the K3-lay draw rows (S1 theta, S2 alpha, S5 rho, S9 r5)

One step family for every draw stage of the course, built from existing gadgets only (ruling 160):
K3-C's round row (`K3Chunk.stepMain`: `en` boolean, the counter's inverse, the round fact pulled
gated by `en`) plus K5's point row's log update (`K5G.jMain`: the drawn elements as heard values,
`HA.evHV`, then K5's row pads, `K5G.padV`, one capped update `HA.PullN`).

* `dStep lab sh q hq`: the row; `DSpec`: on an enabled row the round fact and the log update; the
  counter does not wrap; the count is small; the output cells.
* **`dDuty`**: its spec gives MS-1's `PosDuty` at `K3LaySeq.Q3L`, at every row whose plan check says
  the plan gives a draw code there: every state the input cells represent goes by one position to a
  state the output cells represent.

**What the duty uses from the round fact.** Unlike `K3Chunk.stepDuty`, which discards `RoundOK`'s
draws conjunct, this duty **uses** it: the logged heard values are the view's draws
(`drawnOf drawn = Fmt.drawRound …`), so the log the cut carries is a function of the views
`roundStepV` derives — the property row A's tie theorem (step 3) needs.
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
  pad_small chals_small cnt_add)
open Air.Flat

/-! ## 1. The row -/

/-- A draw row's own cells: K3-C's round cells, then the capped log update's result and its `q`
intermediate digests. -/
structure DH (n : ℕ) (e : Fmt.Entry) (q : ℕ) (F : Type) where
  msg : Vector (Word F) n
  nonce : Word F
  next : Vector (Word F) 4
  drawn : DrawnCells e false F
  lo : LogAppend.Out F
  mid : Vector (Layers.HA.Dig F) q
deriving ProvableStruct

/-- A K3-lay step row: MS-1's `StepA` over the 27 cut cells, `q = 2` plan constants. -/
abbrev SA (H : TypeMap) := ChunkVmM.StepA L3Cut H 2

/-- The log cells of a draw of `d` elements: `5 d` heard-value cells and the pads. -/
def dL (d : ℕ) : ℕ := d * 5 + padLen (5 * d)

theorem dL_mod (d : ℕ) : dL d % 10 = 0 := by
  have h := cells_mod (5 * d)
  rw [show 5 * d + padLen (5 * d) = dL d by unfold dL; ring] at h
  exact h

theorem dL_lt (d : ℕ) (h : d ≤ 1000) : dL d / 10 < 2 ^ 32 := by
  have := Layers.K5G.padLen_le (5 * d)
  unfold dL
  omega

section DStep

variable (lab : ℕ) (sh : Shape) (q : ℕ) (hq : (q + 1) * 10 = dL sh.e.drawE)

/-- **A draw row**: `en` boolean; the counter's inverse (`rc + 1` does not wrap); the log count
below `2 ^ 32`; the round fact pulled when `en = 1`; the drawn elements logged as heard values, then pads,
in one capped update; the next chain value, counter and log handle out; claim, β, form kept. -/
def dMain (a : Var (SA (DH sh.n sh.e q)) (F P)) : Circuit (F P) (Var L3Cut (F P)) := do
  assertZero (a.en * (a.en - 1))
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr (a.x.rc + 1)) : field (Witgen.FExpr (F P)))
  assertZero ((a.x.rc + 1) * z - 1)
  Gadgets.ToBits.rangeCheck 32 ChunkVmEx.p32 a.x.cnt
  (roundChannel sh.n sh.e false sh.kd 0 sh.K).pullIf a.en
    ⟨Expression.const (lab : F P), a.x.rc, a.x.rho, a.h.msg, a.h.nonce, a.h.next, a.h.drawn⟩
  Layers.HA.PullN hq (by norm_num)
    ⟨a.en, a.x.dig, Layers.HA.evHV a.h.drawn.elems ++ padV (5 * sh.e.drawE), a.h.mid, a.h.lo⟩
  return ⟨a.h.next, a.x.rc + 1, a.x.claim, a.x.beta, a.x.form, a.h.lo.dig,
    a.x.cnt + Expression.const ((dL sh.e.drawE / 10 : ℕ) : F P)⟩

set_option maxHeartbeats 4000000 in
instance dElaborated : ElaboratedCircuit (F P) (SA (DH sh.n sh.e q)) L3Cut (dMain lab sh q hq) := by
  elaborate_circuit

/-- The round fact of an enabled draw row (at the carried counter, as K3-C). -/
def RoundAt3 (a : SA (DH sh.n sh.e q) (F P)) : Prop :=
  RoundOK sh.kd 0 sh.K (⟨(lab : F P), a.x.rc, a.x.rho, a.h.msg, a.h.nonce, a.h.next, a.h.drawn⟩ :
    RoundMsg sh.n sh.e false (F P))

/-- **The draw row's spec.** -/
def DSpec (a : SA (DH sh.n sh.e q) (F P)) (o : L3Cut (F P)) : Prop :=
  (a.en = 1 → RoundAt3 lab sh q a ∧
    LogAppend.Spec 0 ⟨a.x.dig, Vector.replicate 10 0,
      (Layers.HA.evH a.h.drawn.elems ++ padF (5 * sh.e.drawE) : Vector (F P) (dL sh.e.drawE))⟩ a.h.lo) ∧
  a.x.rc + 1 ≠ 0 ∧ a.x.cnt.val < 2 ^ 32 ∧
  o = ⟨a.h.next, a.x.rc + 1, a.x.claim, a.x.beta, a.x.form, a.h.lo.dig,
    a.x.cnt + ((dL sh.e.drawE / 10 : ℕ) : F P)⟩

set_option maxHeartbeats 8000000 in
theorem dSoundness : GeneralFormalCircuit.Soundness (Input := SA (DH sh.n sh.e q)) (Output := L3Cut) (F P)
    (dMain lab sh q hq) (fun _ _ => True) (fun a o _ => DSpec lab sh q a o) := by
  circuit_proof_start [dMain, roundChannel, Layers.HA.PullN, Gadgets.ToBits.rangeCheck, RoundAt3]
  obtain ⟨hb, hz, hcnt, hR, hlog⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := (mul_eq_zero.mp hb).imp id sub_eq_zero.mp
  have hrc : input_x_rc + 1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_sub] at hz
    exact one_ne_zero (neg_eq_zero.mp hz)
  obtain ⟨-, -, -, ⟨-, -, -, ⟨hel0, -⟩, -⟩, -⟩ := h_input
  refine ⟨⟨fun he => ⟨hR he, ?_⟩, hrc, hcnt, rfl⟩, hen⟩
  have hl := hlog.2 he
  rw [Vector.map_append, Layers.HA.eval_evHV, eval_padV, ← Layers.HA.eval_vs, hel0] at hl
  exact hl

/-- The honest prover's row. -/
def DHonest (a : SA (DH sh.n sh.e q) (F P)) : Prop :=
  (a.en = 0 ∨ a.en = 1) ∧ a.x.rc + 1 ≠ 0 ∧ a.x.cnt.val < 2 ^ 32 ∧
  (a.en = 1 → RoundAt3 lab sh q a) ∧
  Layers.HA.NHonest hq (⟨a.en, a.x.dig,
    (Layers.HA.evH a.h.drawn.elems ++ padF (5 * sh.e.drawE) : Vector (F P) (dL sh.e.drawE)),
    a.h.mid, a.h.lo⟩ : Layers.HA.NIn q (dL sh.e.drawE) (F P))

set_option maxHeartbeats 8000000 in
theorem dCompleteness : GeneralFormalCircuit.Completeness (Input := SA (DH sh.n sh.e q)) (Output := L3Cut)
    (F P) (dMain lab sh q hq) (fun a _ _ => DHonest lab sh q hq a) (fun _ _ _ => True) := by
  circuit_proof_start [dMain, roundChannel, Layers.HA.PullN, Gadgets.ToBits.rangeCheck, RoundAt3]
  obtain ⟨hen, hrc, hcnt, hR, hlog⟩ := h_assumptions
  obtain ⟨-, -, ⟨-, hxrc, -⟩, ⟨-, -, -, ⟨hel0, -⟩, -⟩, -⟩ := h_input
  refine ⟨?_, ?_, hcnt, hR, ?_⟩
  · rcases hen with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h))
  · -- `h_env` stays folded here (the `PullN` subcircuit); its first conjunct is the witness's
    obtain ⟨hw, -⟩ := h_env
    have h0 := hw 0
    try simp only [circuit_norm] at h0
    try simp only [Nat.add_zero, Fin.val_zero] at h0
    try rw [hxrc] at h0
    first
      | rw [h0, mul_inv_cancel₀ hrc, sub_self]
      | simp only [h0, mul_inv_cancel₀ hrc, sub_self]
      | simp_all [mul_inv_cancel₀ hrc]
  · rw [Vector.map_append, Layers.HA.eval_evHV, eval_padV, ← Layers.HA.eval_vs, hel0]
    exact hlog

/-- **The draw row** as a general circuit. -/
def dStep : GeneralFormalCircuit (F P) (SA (DH sh.n sh.e q)) L3Cut where
  main := dMain lab sh q hq
  elaborated := dElaborated lab sh q hq
  Spec a o _ := DSpec lab sh q a o
  ProverAssumptions a _ _ := DHonest lab sh q hq a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, dMain]
    intro _ _
    refine ⟨?_, fun _ h => (mul_eq_zero.mp h.1).imp id sub_eq_zero.mp⟩
    simp [Gadgets.ToBits.rangeCheck, Layers.HA.PullN, circuit_norm]
  soundness := dSoundness lab sh q hq
  completeness := dCompleteness lab sh q hq

end DStep

/-! ## 2. The round fact is the chain step keeping its view -/

/-- **A round fact at the carried counter is `roundStepV`'s step**, with the view's draws the row's
drawn cells (`RoundOK`'s second conjunct — kept here, not discarded). -/
theorem roundStepV_of {lab : ℕ} (hlab : lab < P) {sh : Shape} {rho : Vector (Word (F P)) 4}
    {rc : F P} {msg : Vector (Word (F P)) sh.n} {nonce : Word (F P)} {next : Vector (Word (F P)) 4}
    {drawn : DrawnCells sh.e false (F P)} (hne : rc + 1 ≠ 0)
    (h : RoundOK sh.kd 0 sh.K
      (⟨(lab : F P), rc, rho, msg, nonce, next, drawn⟩ : RoundMsg sh.n sh.e false (F P))) :
    roundStepV lab sh ⟨wordsBA (rho.toList.map wordOf), rc.val⟩ (msg.toList.map wordOf, (wordOf nonce).toNat) =
      some (⟨wordsBA (next.toList.map wordOf), (rc + 1).val⟩,
        ⟨itemsOf (msg.toList.map wordOf), drawnOf drawn⟩) := by
  obtain ⟨blocks, hq, hd⟩ := h
  dsimp only at hq hd
  have hlv : ((lab : ℕ) : F P).val = lab := ZMod.val_cast_of_lt hlab
  rw [hlv] at hq
  have hrc : (rc + 1).val = rc.val + 1 := by
    rw [ZMod.val_add, ZMod.val_one]
    apply Nat.mod_eq_of_lt
    by_contra hc
    have he : rc.val + 1 = P := by have := ZMod.val_lt rc; omega
    apply hne
    rw [← ZMod.natCast_zmod_val rc, show ((rc.val : ℕ) : F P) + 1 = ((rc.val + 1 : ℕ) : F P) by
      push_cast; rfl, he, ZMod.natCast_self]
  unfold roundStepV
  rw [if_pos (by simp)]
  simp only [hq, hrc, hd]

/-! ## 3. The duty -/

/-- The cell-built heard values are the view's draws. -/
theorem drawn_elems {e : Fmt.Entry} (d : DrawnCells e false (F P)) :
    (drawnOf d).elems.map E.ofTriple = d.elems.toList.map eOfExt := by
  show (d.elems.toList.map extWordsOf).map E.ofTriple = _
  rw [List.map_map]
  rfl

/-- **The draw family's duty** (MS-1's `PosDuty`, progress `linP cuts i 1`): at every row whose plan
check gives code `s` there (`hAt`), where `s` is a draw code drawing its entry's `drawE` elements. -/
theorem dDuty (lab : ℕ) (hlab : lab < P) {m : ℕ} (codes : Fin m → Code)
    (plan : List (ChunkVmM.PlanE m 2)) {N : ℕ} (cuts : Cuts (Q3L lab codes plan) N) (i : Fin N)
    (n off : ℕ) (hoff : cuts.pos i.val = off) (s : Fin m)
    (hop : (codes s).op = .draw (codes s).sh.e.drawE) (hd : (codes s).sh.e.drawE ≤ 1000)
    (q : ℕ) (hq : (q + 1) * 10 = dL (codes s).sh.e.drawE)
    (At : ℕ → Vector (F P) 2 → Prop) (hAt : ∀ p aux, At p aux → ∃ a, plan[p]? = some (s, a)) :
    ChunkVmM.PosDuty (Q3L lab codes plan) R3L.Rel At off (ChunkVmM.linP cuts i 1) n
      (dStep lab (codes s).sh q hq) := by
  intro a o _ hs hen hk1 _ hat σ hσ
  obtain ⟨hR0, hne, hcnt, ho⟩ := hs
  obtain ⟨hR, hlog⟩ := hR0 hen
  obtain ⟨cts, ccl, cb, cf, -⟩ := core_eq hσ
  obtain ⟨ae, hpl⟩ := hAt _ _ hat
  have hv := roundStepV_of hlab hne hR
  rw [← cts] at hv
  set d := (codes s).sh.e.drawE with hdd
  set ds := a.h.drawn.elems.toList.map eOfExt with hds
  have hl : (drawnOf a.h.drawn).elems.length = d := by simp [drawnOf, hdd]
  set h' : HS3 := { σ.h with ev := σ.h.ev ++ ds.map Ev.chal ++ padEv (5 * d) } with hh'
  have hh : hstep3 (codes s).op ae[0] ae[1] σ.h
      ⟨itemsOf (a.h.msg.toList.map wordOf), drawnOf a.h.drawn⟩ = some h' := by
    rw [hop, hstep3_draw _ _ _ _ _ hl]
    simp only [drawn_elems, hh', hds]
  refine Or.inl ⟨⟨⟨wordsBA (a.h.next.toList.map wordOf), (a.x.rc + 1).val⟩, h'⟩, ?_, ?_⟩
  · subst ho
    refine rel_step (L := dL d) (es := ds.map Ev.chal ++ padEv (5 * d)) hσ
      (by simp only [hh', List.append_assoc]) ?_ ?_ (dL_mod d) hlog ?_ ?_
    · show (Layers.HA.evH a.h.drawn.elems ++ padF (5 * (codes s).sh.e.drawE)).toList = _
      rw [Vector.toList_append, Layers.HA.evH_enc _ ds (by
          rw [hds, List.forall₂_map_right_iff]
          exact List.forall₂_same.mpr (fun z _ => (K3Cells.tw_eOfExt z).symm)),
        padF_toList, padC, List.flatMap_append, List.map_append]
    · intro k hk
      rw [List.flatMap_append, List.mem_append] at hk
      rcases hk with hk | hk
      · exact chals_small (fun y hy => by
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
          exact K3Cells.canonE_eOfExt _) k hk
      · exact pad_small _ k hk
    · exact cnt_add hcnt _ (dL_lt d hd)
    · show _ = (⟨_, σ.h.claim, σ.h.beta, σ.h.form⟩ : Core3)
      rw [ccl, cb, cf]
      rfl
  · have e1 : ChunkVmM.linP cuts i 1 (a.k.val - 1) = off + (a.k.val - 1) := by
      simp [ChunkVmM.linP, hoff]
    have e2 : ChunkVmM.linP cuts i 1 a.k.val = off + (a.k.val - 1) + 1 := by
      simp only [ChunkVmM.linP, hoff, Nat.mul_one]
      omega
    rw [e1, e2]
    exact seg_of lab codes plan hpl hv hh (by rw [hop]; rfl)

end FlashVerify.Lane.Lookup.K3LayC
