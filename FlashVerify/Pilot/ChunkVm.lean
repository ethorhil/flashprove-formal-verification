import FlashVerify.Contract.Compose
import Clean.Air.Vm

/-!
# Many-row chunk tables (step 4 groundwork G2)

A chunk of many steps of one kind, one table row per step. The rows are chained on one channel,
`chain`: CLean's VM tables (`Clean/Air/Vm.lean`), since a channel that the same table pulls and
pushes is never "ordered" and so never fits CLean's ordinary ensemble soundness.

Message `(k, d, x)`. Its guarantee reads the chunk's public cells `c` from the prover data
(`ProverData.getPublicInput`), so the state messages carry no digest cells:
* `k = 0`, begin: `d = c.digIn`. The verifier pushes `(0, digIn, 0)`.
* `1 ≤ k ≤ n + 1`, the carried cells `x` after `k - 1` steps: `Reach (k - 1) x`, every state behind
  `digIn` reaches, by the sequence's segment of `(k - 1) · w` positions, a state that `x`
  represents (`RC`), or a collision; and chunk 0's start clause.
* `k = n + 2`, end: `ChunkSpecR … ⟨c.pub, c.digIn, d⟩`. The verifier pulls `(n + 2, digOut, 0)`,
  so its guarantee is the chunk's spec.

Three row kinds, each `pullIf en` then `pushIf en` (the VM shape):
* entry: pulls `(0, d0, 0)`, pushes `(1, 0, x0)`, with the user's entry circuit (`EntryOK`: the
  input digest's cut cells, as carried cells);
* step (the many rows): pulls `(k, 0, x)`, pushes `(k + 1, 0, x')`, with the user's step circuit
  (`StepOK`: one step of `w` positions) and `k ∉ {0, n + 1, n + 2}`;
* exit: pulls `(n + 1, 0, x)`, pushes `(n + 2, d, 0)`, with the user's exit circuit (`ExitOK`: the
  carried cells as cut cells, behind `d`).

This file: the guarantee and the three transitions (`reach_entry`, `reach_step`, `spec_exit`).
-/

namespace FlashVerify.Pilot.ChunkVm

open FlashVerify.Contract

/-- A chain message: a counter, a digest (begin and end only), carried cells (states only). -/
structure Msg (C : TypeMap) (F : Type) where
  k : F
  d : Digest32 F
  x : C F
deriving ProvableStruct

section Spec

variable {nP nO : ℕ} {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
  {C : TypeMap} (RC : C (F P) → Q.σ → Prop) (w n : ℕ)

/-- Chunk 0's start clause of `ChunkSpecR`. -/
def StartOK (pub : PubIn nP nO (F P)) (din : Digest32 (F P)) : Prop :=
  i.val = 0 → (∃ (x : R.Cells (F P)) (s : Q.σ),
      digestOf din = stateHash (sb.enc x) ∧ Start pub x ∧ R.Rel x s) ∨ HashCollision

/-- **The carried cells `x` after `j` steps**: every state behind the input digest reaches, by the
segment of `j · w` positions from the chunk's first cut, a state `x` represents, or a collision. -/
def Reach (c : ChunkPub nP nO (F P)) (j : ℕ) (x : C (F P)) : Prop :=
  StartOK R sb Start i c.pub c.digIn ∧
  ∀ (x0 : R.Cells (F P)) (s0 : Q.σ), digestOf c.digIn = stateHash (sb.enc x0) → R.Rel x0 s0 →
    (∃ s, RC x s ∧ Q.Segment (cuts.pos i.val) (cuts.pos i.val + j * w) s0 s) ∨ HashCollision

/-- **The chain guarantee** at the chunk's public cells `c`. -/
def Guar (c : ChunkPub nP nO (F P)) (m : Msg C (F P)) : Prop :=
  if m.k.val = 0 then m.d = c.digIn
  else if m.k.val ≤ n + 1 then Reach R cuts sb Start i RC w c (m.k.val - 1) m.x
  else if m.k.val = n + 2 then ChunkSpecR R cuts sb Start Finish i ⟨c.pub, c.digIn, m.d⟩
  else False

/-- **The entry circuit's duty**: carried cells `x0` representing every state behind the digest
`din` (or a collision), and chunk 0's start clause. -/
def EntryOK (pub : PubIn nP nO (F P)) (din : Digest32 (F P)) (x0 : C (F P)) : Prop :=
  (∀ (y : R.Cells (F P)) (s : Q.σ), digestOf din = stateHash (sb.enc y) → R.Rel y s →
    RC x0 s ∨ HashCollision) ∧
  StartOK R sb Start i pub din

/-- **The step circuit's duty**: step `k` (`1 ≤ k ≤ n`) carries every state `x` represents by the
segment of `w` positions to one `x'` represents, or a collision. -/
def StepOK (k : ℕ) (x x' : C (F P)) : Prop :=
  1 ≤ k → k ≤ n → ∀ s, RC x s →
    (∃ s', RC x' s' ∧ Q.Segment (cuts.pos i.val + (k - 1) * w) (cuts.pos i.val + k * w) s s') ∨
      HashCollision

/-- **The exit circuit's duty**: cut cells behind the digest `dout` representing every state `x`
represents (and, at the last chunk, passing `Finish`), or a collision. -/
def ExitOK (pub : PubIn nP nO (F P)) (x : C (F P)) (dout : Digest32 (F P)) : Prop :=
  ∀ s, RC x s → (∃ y : R.Cells (F P), digestOf dout = stateHash (sb.enc y) ∧ R.Rel y s ∧
    (i.val + 1 = N → Finish pub y)) ∨ HashCollision

theorem reach_entry (c : ChunkPub nP nO (F P)) (x0 : C (F P))
    (h : EntryOK R sb Start i RC c.pub c.digIn x0) : Reach R cuts sb Start i RC w c 0 x0 := by
  refine ⟨h.2, fun y s hy hs => ?_⟩
  rcases h.1 y s hy hs with hr | hc
  · exact Or.inl ⟨s, hr, by rw [Nat.zero_mul, Nat.add_zero]; exact Q.segment_refl _ _⟩
  · exact Or.inr hc

theorem reach_step (c : ChunkPub nP nO (F P)) (k : ℕ) (x x' : C (F P)) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hr : Reach R cuts sb Start i RC w c (k - 1) x) (hs : StepOK cuts i RC w n k x x') :
    Reach R cuts sb Start i RC w c k x' := by
  refine ⟨hr.1, fun y s0 hy hs0 => ?_⟩
  rcases hr.2 y s0 hy hs0 with ⟨s, hxs, hseg⟩ | hc
  · rcases hs hk1 hkn s hxs with ⟨s', hxs', hseg'⟩ | hc
    · exact Or.inl ⟨s', hxs', Q.segment_trans (by omega) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _) hseg hseg'⟩
    · exact Or.inr hc
  · exact Or.inr hc

theorem spec_exit (c : ChunkPub nP nO (F P)) (x : C (F P)) (dout : Digest32 (F P))
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    (hr : Reach R cuts sb Start i RC w c n x) (he : ExitOK R sb Finish i RC c.pub x dout) :
    ChunkSpecR R cuts sb Start Finish i ⟨c.pub, c.digIn, dout⟩ := by
  refine ⟨hr.1, fun y s0 hy hs0 => ?_⟩
  rcases hr.2 y s0 hy hs0 with ⟨s, hxs, hseg⟩ | hc
  · rcases he s hxs with ⟨y', hd, hrel, hfin⟩ | hc
    · exact Or.inl ⟨y', s, hd, hrel, by rw [hlen]; exact hseg, hfin⟩
    · exact Or.inr hc
  · exact Or.inr hc

/-! ### The guarantee at each kind of message -/

variable {R cuts sb Start Finish i RC w n}

theorem guar_begin (c : ChunkPub nP nO (F P)) (d : Digest32 (F P)) (x : C (F P)) :
    Guar R cuts sb Start Finish i RC w n c ⟨0, d, x⟩ ↔ d = c.digIn := by
  simp [Guar]

theorem guar_state (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (j : ℕ) (hj : j ≤ n) (d : Digest32 (F P))
    (x : C (F P)) :
    Guar R cuts sb Start Finish i RC w n c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔
      Reach R cuts sb Start i RC w c j x := by
  have hv : (((j + 1 : ℕ) : F P)).val = j + 1 := ZMod.val_cast_of_lt (by omega)
  simp only [Guar, hv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
    show j + 1 ≤ n + 1 by omega, if_true]

theorem guar_end (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (d : Digest32 (F P)) (x : C (F P)) :
    Guar R cuts sb Start Finish i RC w n c ⟨((n + 2 : ℕ) : F P), d, x⟩ ↔
      ChunkSpecR R cuts sb Start Finish i ⟨c.pub, c.digIn, d⟩ := by
  have hv : (((n + 2 : ℕ) : F P)).val = n + 2 := ZMod.val_cast_of_lt hP
  simp only [Guar, hv, show n + 2 ≠ 0 by omega, show ¬ n + 2 ≤ n + 1 by omega, if_false, if_true]

/-- A message the guarantee does not reject has `k ≤ n + 2`. -/
theorem le_of_guar {c : ChunkPub nP nO (F P)} {m : Msg C (F P)}
    (h : Guar R cuts sb Start Finish i RC w n c m) : m.k.val ≤ n + 2 := by
  unfold Guar at h
  split_ifs at h with h0 h1 h2 <;> omega

end Spec

/-! ## The chain channel and the step row -/

section Rows

open Air.Flat

variable (nP nO : ℕ) {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
  {C : TypeMap} [ProvableType C] (RC : C (F P) → Q.σ → Prop) (w n : ℕ) (name : String)

/-- **The chain channel** of one chunk kind (`name` unique in the ensemble). -/
def chain : Channel (F P) (Msg C) where
  name := name
  Guarantees m data := Guar R cuts sb Start Finish i RC w n (data.getPublicInput (ChunkPub nP nO)) m

/-- A step circuit's input: the step's counter, the carried cells, the step's own hint cells. -/
structure KX (C H : TypeMap) (F : Type) where
  k : F
  x : C F
  h : H F
deriving ProvableStruct

/-- A step row: enable bit, counter, carried cells, hint cells. -/
structure StepIn (C H : TypeMap) (F : Type) where
  en : F
  k : F
  x : C F
  h : H F
deriving ProvableStruct

/-- The digest field of a state message: constant zero, so a step row spends no cells on it. -/
def zeroD : Digest32 (Expression (F P)) := Vector.replicate 32 0

@[simp] theorem eval_zeroD (env : Environment (F P)) :
    Vector.map (Expression.eval env) zeroD = Vector.replicate 32 0 := by
  simp [zeroD, circuit_norm]

variable {H : TypeMap} [ProvableType H] (step : GeneralFormalCircuit (F P) (KX C H) C)

/-- **The step row**: pull the state after `k - 1` steps, check `k ∉ {0, n + 1, n + 2}` (inverse
witnesses), run the step, push the state after `k` steps. Padding rows have `en = 0`. -/
def stepMain (r : Var (StepIn C H) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (chain nP nO R cuts sb Start Finish i RC w n name).pullIf r.en ⟨r.k, zeroD, r.x⟩
  let a ← witness (.ite (r.k =? 0) 0 r.k⁻¹)
  assertZero (r.en * (r.k * a - 1))
  let b ← witness (.ite ((r.k - ((n + 1 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 1 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 1 : ℕ) : F P)) * b - 1))
  let c ← witness (.ite ((r.k - ((n + 2 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 2 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 2 : ℕ) : F P)) * c - 1))
  let x' ← step ⟨r.k, r.x, r.h⟩
  (chain nP nO R cuts sb Start Finish i RC w n name).pushIf r.en ⟨r.k + 1, zeroD, x'⟩

instance stepElaborated : ElaboratedCircuit (F P) (StepIn C H) unit
    (stepMain nP nO R cuts sb Start Finish i RC w n name step) := by
  elaborate_circuit

theorem stepSoundness (hP : n + 2 < P) (hA : ∀ a d, step.Assumptions a d)
    (hS : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o) :
    GeneralFormalCircuit.Soundness (Input := StepIn C H) (Output := unit) (F P)
      (stepMain nP nO R cuts sb Start Finish i RC w n name step)
      (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, chain]
  obtain ⟨hb, hg, h0, h1, h2, hst⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨hen, Or.inr (hA _ _), fun hne => ?_⟩
  have he1 : input_en = 1 := hen.resolve_left hne
  rw [he1, one_mul] at h0 h1 h2
  have G := hg he1
  have hle := le_of_guar G
  simp only at hle
  have hv0 : input_k.val ≠ 0 := fun h => by
    rw [(ZMod.val_eq_zero _).mp h, zero_mul, zero_sub] at h0; simp at h0
  have hcast : ∀ m : ℕ, input_k.val = m → input_k = ((m : ℕ) : F P) := fun m h => by
    rw [← h, ZMod.natCast_zmod_val]
  have hv1 : input_k.val ≠ n + 1 := fun h => by
    rw [hcast _ h, sub_self, zero_mul, zero_sub] at h1; simp at h1
  have hv2 : input_k.val ≠ n + 2 := fun h => by
    rw [hcast _ h, sub_self, zero_mul, zero_sub] at h2; simp at h2
  obtain ⟨j, hj⟩ : ∃ j, input_k.val = j + 1 := ⟨input_k.val - 1, by omega⟩
  have hjn : j < n := by omega
  have hs := hS _ _ _ (hst (hA _ _))
  simp only [hj] at hs
  rw [hcast _ hj] at G ⊢
  rw [guar_state hP _ j (by omega)] at G
  rw [show ((j + 1 : ℕ) : F P) + 1 = ((j + 1 + 1 : ℕ) : F P) by push_cast; ring,
    guar_state hP _ (j + 1) (by omega)]
  exact reach_step R cuts sb Start i RC w n _ (j + 1) _ _ (by omega) (by omega)
    (by rw [Nat.add_sub_cancel]; exact G) hs

/-- What an honest step row needs: the step's own prover assumptions, and either padding or a
pulled state that is a real one (`1 ≤ k ≤ n`, its guarantee). -/
def StepHonest (r : StepIn C H (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  step.ProverAssumptions ⟨r.k, r.x, r.h⟩ data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ 1 ≤ r.k.val ∧ r.k.val ≤ n ∧
    Guar R cuts sb Start Finish i RC w n (data.getPublicInput (ChunkPub nP nO)) ⟨r.k, Vector.replicate 32 0, r.x⟩))

theorem stepCompleteness (hP : n + 2 < P) :
    GeneralFormalCircuit.Completeness (Input := StepIn C H) (Output := unit) (F P)
      (stepMain nP nO R cuts sb Start Finish i RC w n name step)
      (StepHonest nP nO R cuts sb Start Finish i RC w n step) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, chain, StepHonest]
  obtain ⟨hpa, hcase⟩ := h_assumptions
  obtain ⟨e0, e1, e2, -⟩ := h_env
  rw [eval_zeroD]
  rcases hcase with h0 | ⟨h1, hk1, hkn, hG⟩
  · subst h0
    simp [hpa]
  · subst h1
    have hk0 : input_k ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hk1; omega
    have hne : ∀ m : ℕ, n < m → m < P → input_k - ((m : ℕ) : F P) ≠ 0 := fun m hm hmP h => by
      rw [sub_eq_zero] at h
      rw [h, ZMod.val_cast_of_lt hmP] at hkn
      omega
    have hk1' := hne (n + 1) (by omega) (by omega)
    have hk2' := hne (n + 2) (by omega) hP
    refine ⟨by ring, fun _ => hG, ?_, ?_, ?_, hpa⟩
    · rw [e0, if_neg hk0, mul_inv_cancel₀ hk0]; ring
    · rw [e1, if_neg hk1', mul_inv_cancel₀ hk1']; ring
    · rw [e2, if_neg hk2', mul_inv_cancel₀ hk2']; ring

/-- **The step row** as a VM table circuit: its only interactions on `chain` are its pull and its
push (`hname`: the step circuit uses no channel named `name`). -/
def stepRow (hP : n + 2 < P) (hA : ∀ a d, step.Assumptions a d)
    (hS : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (StepIn C H) unit where
  name := name ++ ":step"
  main := stepMain nP nO R cuts sb Start Finish i RC w n name step
  elaborated := stepElaborated nP nO R cuts sb Start Finish i RC w n name step
  exposedChannels r i₀ :=
    expose (chain nP nO R cuts sb Start Finish i RC w n name)
      [pulledIf r.en ⟨r.k, zeroD, r.x⟩,
        pushedIf r.en ⟨r.k + 1, zeroD, step.output ⟨r.k, r.x, r.h⟩ (i₀ + 1 + 1 + 1)⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, stepMain, chain]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hname _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions := StepHonest nP nO R cuts sb Start Finish i RC w n step
  channelsWithRequirements := (chain nP nO R cuts sb Start Finish i RC w n name).toRaw :: step.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, stepMain, chain]
  soundness := stepSoundness nP nO R cuts sb Start Finish i RC w n name step hP hA hS
  completeness := stepCompleteness nP nO R cuts sb Start Finish i RC w n name step hP

/-! ### The entry row -/

/-- The carried-cells field of a begin or end message: constant zero. -/
def zeroC : C (Expression (F P)) := fromElements (Vector.replicate (size C) 0)

/-- The entry circuit's output: the input digest's cells and the first carried cells. -/
structure EOut (C : TypeMap) (F : Type) where
  d : Digest32 F
  x : C F
deriving ProvableStruct

/-- An entry or exit row: enable bit, carried cells (exit only), hint cells. -/
structure EnIn (H : TypeMap) (F : Type) where
  en : F
  h : H F
deriving ProvableStruct

omit [ProvableType C] in
theorem eval_eout [ProvableType C] (env : Environment (F P)) (od : Digest32 (Expression (F P)))
    (ox : C (Expression (F P))) :
    ProvableStruct.eval env (⟨od, ox⟩ : EOut C (Expression (F P))) =
      ⟨Vector.map (Expression.eval env) od, eval env ox⟩ := by
  simp only [circuit_norm]

variable {HE : TypeMap} [ProvableType HE] (entry : GeneralFormalCircuit (F P) HE (EOut C))

/-- **The entry row**: the entry circuit's digest is the begin message's (so the chunk's `digIn`),
and its carried cells start the chain. -/
def entryMain (r : Var (EnIn HE) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  let o ← entry r.h
  (chain nP nO R cuts sb Start Finish i RC w n name).pullIf r.en ⟨0, o.d, zeroC⟩
  (chain nP nO R cuts sb Start Finish i RC w n name).pushIf r.en ⟨1, zeroD, o.x⟩

instance entryElaborated : ElaboratedCircuit (F P) (EnIn HE) unit
    (entryMain nP nO R cuts sb Start Finish i RC w n name entry) := by
  elaborate_circuit

theorem entrySoundness (hP : n + 2 < P) (hA : ∀ a d, entry.Assumptions a d)
    (hE : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x) :
    GeneralFormalCircuit.Soundness (Input := EnIn HE) (Output := unit) (F P)
      (entryMain nP nO R cuts sb Start Finish i RC w n name entry)
      (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [entryMain, chain]
  obtain ⟨hb, hsp, hg⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨Or.inr (hA _ _), hen, fun hne => ?_⟩
  have G := hg (hen.resolve_left hne)
  rw [guar_begin] at G
  generalize entry.output input_var_h i₀ = ov at *
  obtain ⟨od, ox⟩ := ov
  simp only [eval_eout] at hsp G ⊢
  have hEo := hE _ _ _ (hsp (hA _ _))
  rw [G] at hEo
  rw [show (1 : F P) = ((0 + 1 : ℕ) : F P) by simp, guar_state hP _ 0 (Nat.zero_le _)]
  exact reach_entry R cuts sb Start i RC w _ _ hEo

/-- What an honest entry row needs: the entry circuit's prover assumptions, and either padding or
an entry digest (as its prover spec gives it) equal to the chunk's `digIn`. -/
def EntryHonest (r : EnIn HE (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  entry.ProverAssumptions r.h data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ ∀ o, entry.ProverSpec r.h o hint →
    o.d = (data.getPublicInput (ChunkPub nP nO)).digIn))

theorem entryCompleteness :
    GeneralFormalCircuit.Completeness (Input := EnIn HE) (Output := unit) (F P)
      (entryMain nP nO R cuts sb Start Finish i RC w n name entry)
      (EntryHonest nP nO entry) (fun _ _ _ => True) := by
  circuit_proof_start [entryMain, chain, EntryHonest]
  obtain ⟨hpa, hcase⟩ := h_assumptions
  have hps := (h_env hpa).2
  generalize entry.output input_var_h i₀ = ov at *
  obtain ⟨od, ox⟩ := ov
  simp only [eval_eout] at hps ⊢
  rcases hcase with h0 | ⟨h1, hd⟩
  · subst h0
    simp [hpa]
  · subst h1
    refine ⟨by ring, hpa, fun _ => ?_⟩
    rw [guar_begin]
    exact hd _ hps

/-- **The entry row** as a VM table circuit. -/
def entryRow (hP : n + 2 < P) (hA : ∀ a d, entry.Assumptions a d)
    (hE : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (EnIn HE) unit where
  name := name ++ ":entry"
  main := entryMain nP nO R cuts sb Start Finish i RC w n name entry
  elaborated := entryElaborated nP nO R cuts sb Start Finish i RC w n name entry
  exposedChannels r i₀ :=
    expose (chain nP nO R cuts sb Start Finish i RC w n name)
      [pulledIf r.en ⟨0, (entry.output r.h i₀).d, zeroC⟩, pushedIf r.en ⟨1, zeroD, (entry.output r.h i₀).x⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, entryMain, chain]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hname _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions := EntryHonest nP nO entry
  channelsWithRequirements := (chain nP nO R cuts sb Start Finish i RC w n name).toRaw :: entry.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, entryMain, chain]
  soundness := entrySoundness nP nO R cuts sb Start Finish i RC w n name entry hP hA hE
  completeness := entryCompleteness nP nO R cuts sb Start Finish i RC w n name entry

/-! ### The exit row -/

/-- The exit circuit's input: the last carried cells and the exit's hint cells. -/
structure XH (C H : TypeMap) (F : Type) where
  x : C F
  h : H F
deriving ProvableStruct

/-- An exit row: enable bit, the last carried cells, hint cells. -/
structure ExIn (C H : TypeMap) (F : Type) where
  en : F
  x : C F
  h : H F
deriving ProvableStruct

variable {HX : TypeMap} [ProvableType HX] (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32)

/-- **The exit row**: pull the state after `n` steps, the exit circuit's digest of it, push the end
message with that digest (the verifier pulls it at `digOut`). -/
def exitMain (r : Var (ExIn C HX) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (chain nP nO R cuts sb Start Finish i RC w n name).pullIf r.en ⟨((n + 1 : ℕ) : F P), zeroD, r.x⟩
  let d ← exit ⟨r.x, r.h⟩
  (chain nP nO R cuts sb Start Finish i RC w n name).pushIf r.en ⟨((n + 2 : ℕ) : F P), d, zeroC⟩

instance exitElaborated : ElaboratedCircuit (F P) (ExIn C HX) unit
    (exitMain nP nO R cuts sb Start Finish i RC w n name exit) := by
  elaborate_circuit

theorem exitSoundness (hP : n + 2 < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    (hA : ∀ a d, exit.Assumptions a d)
    (hX : ∀ a o d, exit.Spec a o d → ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o) :
    GeneralFormalCircuit.Soundness (Input := ExIn C HX) (Output := unit) (F P)
      (exitMain nP nO R cuts sb Start Finish i RC w n name exit)
      (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [exitMain, chain]
  obtain ⟨hb, hg, hsp⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨hen, Or.inr (hA _ _), fun hne => ?_⟩
  have G := hg (hen.resolve_left hne)
  rw [guar_state hP _ n le_rfl] at G
  rw [guar_end hP]
  exact spec_exit R cuts sb Start Finish i RC w n _ _ _ hlen G (hX _ _ _ (hsp (hA _ _)))

/-- What an honest exit row needs: the exit circuit's prover assumptions, and either padding or a
pulled state that is the real one after `n` steps. -/
def ExitHonest (r : ExIn C HX (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  exit.ProverAssumptions ⟨r.x, r.h⟩ data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ Guar R cuts sb Start Finish i RC w n (data.getPublicInput (ChunkPub nP nO))
    ⟨((n + 1 : ℕ) : F P), Vector.replicate 32 0, r.x⟩))

theorem exitCompleteness :
    GeneralFormalCircuit.Completeness (Input := ExIn C HX) (Output := unit) (F P)
      (exitMain nP nO R cuts sb Start Finish i RC w n name exit)
      (ExitHonest nP nO R cuts sb Start Finish i RC w n exit) (fun _ _ _ => True) := by
  circuit_proof_start [exitMain, chain, ExitHonest]
  obtain ⟨hpa, hcase⟩ := h_assumptions
  rw [eval_zeroD]
  rcases hcase with h0 | ⟨h1, hG⟩
  · subst h0
    simp [hpa]
  · subst h1
    exact ⟨by ring, fun _ => hG, hpa⟩

/-- **The exit row** as a VM table circuit. -/
def exitRow (hP : n + 2 < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    (hA : ∀ a d, exit.Assumptions a d)
    (hX : ∀ a o d, exit.Spec a o d → ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (ExIn C HX) unit where
  name := name ++ ":exit"
  main := exitMain nP nO R cuts sb Start Finish i RC w n name exit
  elaborated := exitElaborated nP nO R cuts sb Start Finish i RC w n name exit
  exposedChannels r i₀ :=
    expose (chain nP nO R cuts sb Start Finish i RC w n name)
      [pulledIf r.en ⟨((n + 1 : ℕ) : F P), zeroD, r.x⟩,
        pushedIf r.en ⟨((n + 2 : ℕ) : F P), exit.output ⟨r.x, r.h⟩ i₀, zeroC⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, exitMain, chain]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hname _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions := ExitHonest nP nO R cuts sb Start Finish i RC w n exit
  channelsWithRequirements := (chain nP nO R cuts sb Start Finish i RC w n name).toRaw :: exit.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, exitMain, chain]
  soundness := exitSoundness nP nO R cuts sb Start Finish i RC w n name exit hP hlen hA hX
  completeness := exitCompleteness nP nO R cuts sb Start Finish i RC w n name exit

/-! ## The verifier -/

/-- **The chunk's verifier**: push the begin message at `digIn`, pull the end message at `digOut`. -/
def verifier (hP : n + 2 < P) : Verifier.Program (F P) (ChunkPub nP nO) where
  main c := do
    Verifier.pull (chain nP nO R cuts sb Start Finish i RC w n name) ⟨((n + 2 : ℕ) : F P), c.digOut, zeroC⟩
    Verifier.push (chain nP nO R cuts sb Start Finish i RC w n name) ⟨0, c.digIn, zeroC⟩
  Spec c _ := ChunkSpecR R cuts sb Start Finish i c
  soundness data h := by
    simp only [circuit_norm, chain] at h
    rw [guar_end hP] at h
    rw [← ProverData.getPublicInput_eq_eval]
    convert h using 2
    rw [ProverData.getPublicInput_eq_eval]
    simp only [circuit_norm]

/-! ## The components and the VM -/

open Air.Flat.WitnessGeneration (Cell)

/-- The prover's cells of a message's carried cells. -/
def cellsOf (x : C (Expression (F P))) : C (Cell (F P)) := x

/-- **The entry component**: one row for the verifier's begin message (`k = 0`). -/
def entryComp (row : GeneralFormalCircuit (F P) (EnIn HE) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → HE (Cell (F P))) (pad : EnIn HE (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chain nP nO R cuts sb Start Finish i RC w n name
    guard m := m.k =? 0
    input m := pure ⟨1, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

/-- **The step component**: one row per state message after `k - 1 < n` steps. -/
def stepComp (row : GeneralFormalCircuit (F P) (StepIn C H) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → H (Cell (F P))) (pad : StepIn C H (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chain nP nO R cuts sb Start Finish i RC w n name
    guard m := .and (.not (m.k =? 0)) (.and (.not (m.k =? ((n + 1 : ℕ) : F P)))
      (.not (m.k =? ((n + 2 : ℕ) : F P))))
    input m := pure ⟨1, m.k, cellsOf m.x, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

/-- **The exit component**: one row for the state after `n` steps. -/
def exitComp (row : GeneralFormalCircuit (F P) (ExIn C HX) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → HX (Cell (F P))) (pad : ExIn C HX (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chain nP nO R cuts sb Start Finish i RC w n name
    guard m := m.k =? ((n + 1 : ℕ) : F P)
    input m := pure ⟨1, cellsOf m.x, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

end Rows

/-- A sub-circuit's interactions are on its declared channels: so it uses no channel named `name`
when none of its declared ones is. -/
theorem name_ok {I O : TypeMap} [ProvableType I] [ProvableType O] (c : GeneralFormalCircuit (F P) I O)
    (name : String) (h : ∀ ch ∈ c.channelsWithGuarantees ++ c.channelsWithRequirements, ch.name ≠ name) :
    ∀ off a, ∀ ia ∈ FlatOperation.interactions (c.toSubcircuit off a).ops.toFlat, ia.channel.name ≠ name := by
  intro off a ia hia
  have hl := (c.toSubcircuit_channelsLawful (n := off) (input_var := a)).2.2
  have hm : ia.channel ∈ FlatOperation.channels (c.toSubcircuit off a).ops.toFlat :=
    List.mem_map.mpr ⟨ia, hia, rfl⟩
  exact h _ (by simpa [GeneralFormalCircuit.toSubcircuit] using hl hm)

/-! ## A chunk kind: everything a lane supplies -/

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- **A many-row chunk kind** (what a lane fills in): the three circuits, their duties, and the
witness-generation hints and padding rows. -/
structure Kind (nP nO : ℕ) {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (C : TypeMap) [ProvableType C] (RC : C (F P) → Q.σ → Prop) (w n : ℕ) (name : String) where
  H : TypeMap
  HE : TypeMap
  HX : TypeMap
  [iH : ProvableType H]
  [iHE : ProvableType HE]
  [iHX : ProvableType HX]
  step : GeneralFormalCircuit (F P) (KX C H) C
  entry : GeneralFormalCircuit (F P) HE (EOut C)
  exit : GeneralFormalCircuit (F P) (XH C HX) Digest32
  hP : n + 2 < P
  hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w
  stepA : ∀ a d, step.Assumptions a d
  stepS : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o
  stepN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name
  entryA : ∀ a d, entry.Assumptions a d
  entryS : ∀ a o d, entry.Spec a o d →
    EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x
  entryN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name
  exitA : ∀ a d, exit.Assumptions a d
  exitS : ∀ a o d, exit.Spec a o d →
    ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o
  exitN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name
  stepHint : Var (Msg C) (F P) → H (Cell (F P))
  entryHint : Var (Msg C) (F P) → HE (Cell (F P))
  exitHint : Var (Msg C) (F P) → HX (Cell (F P))
  stepPad : StepIn C H (F P)
  entryPad : EnIn HE (F P)
  exitPad : ExIn C HX (F P)

namespace Kind

variable {nP nO : ℕ} {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} {R : StateRelR Q.σ E} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {w n : ℕ} {name : String}
  (K : Kind nP nO R cuts sb Start Finish i C RC w n name)

attribute [instance] Kind.iH Kind.iHE Kind.iHX

def entryC : Component (F P) :=
  entryComp nP nO R cuts sb Start Finish i RC w n name
    (entryRow nP nO R cuts sb Start Finish i RC w n name K.entry K.hP K.entryA K.entryS K.entryN)
    (fun _ _ => trivial) K.entryHint K.entryPad

def stepC : Component (F P) :=
  stepComp nP nO R cuts sb Start Finish i RC w n name
    (stepRow nP nO R cuts sb Start Finish i RC w n name K.step K.hP K.stepA K.stepS K.stepN)
    (fun _ _ => trivial) K.stepHint K.stepPad

def exitC : Component (F P) :=
  exitComp nP nO R cuts sb Start Finish i RC w n name
    (exitRow nP nO R cuts sb Start Finish i RC w n name K.exit K.hP K.hlen K.exitA K.exitS K.exitN)
    (fun _ _ => trivial) K.exitHint K.exitPad

/-- **The chunk kind's VM**: the chain channel, the three tables, the verifier. -/
def vm : VmTables (F P) (ChunkPub nP nO) where
  channel := chain nP nO R cuts sb Start Finish i RC w n name
  tables := [K.entryC, K.stepC, K.exitC]
  unique_names := by
    simp [entryC, stepC, exitC, entryComp, stepComp, exitComp, entryRow, stepRow, exitRow]
  verifier := verifier nP nO R cuts sb Start Finish i RC w n name K.hP
  tables_channel := by
    simp [circuit_norm, entryC, stepC, exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
      exitRow, entryMain, stepMain, exitMain, sub_eq_zero]
    exact fun _ h _ _ _ => h
  verifier_channel := by
    simp [circuit_norm, verifier]
  verifier_requirements data := by
    simp only [circuit_norm, verifier, chain]
    rw [guar_begin, ProverData.getPublicInput_eq_eval]
    simp only [circuit_norm]

/-- **Soundness of a many-row chunk ensemble.** For any sound VM ensemble whose verifier is the
kind's (in practice `base.addVm K.vm …` over a base ensemble of hash chips, round facts, log
table, …) and whose components carry no assumptions: `Compose.ChunkSpecR` at every balance check —
the ledger's `ChunkSoundR` entry for chunk `i`. -/
theorem soundness {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = K.vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i) :=
  (ens.toFormal (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i)
    (fun _ _ _ => hA) (fun witness _ hs => by
      simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hs
      rw [show ens.ensemble.verifier = K.vm.verifier from hv] at hs
      exact hs)).soundness

end Kind

end FlashVerify.Pilot.ChunkVm
