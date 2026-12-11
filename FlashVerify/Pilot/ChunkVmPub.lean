import FlashVerify.Pilot.ChunkVmStd

/-!
# G2's chunk chain with a public view on the end message (shared; from Head K7-1b, lead 8ef3aea)

`Pilot.ChunkVm`'s end message is `(n + 2, digOut, 0)`, and its guarantee (`ChunkSpecR … Finish`)
cannot depend on the public cells beyond what a row can prove: a table circuit cannot read the public
input (CLean: only the verifier's variables are public), and a VM's verifier talks to the tables only
through its one pull and one push on the chain. So a `Finish` that reads `pub` (K7: the reply is
the public last output token) cannot be met by `ChunkVm`'s exit row.

This file is `ChunkVm` with one change, at the end message:
* the exit circuit outputs a digest **and** carried cells `z` (`EOut C`); the exit row pushes
  `(n + 2, d, z)`;
* the verifier pulls `(n + 2, digOut, pv c)`, where `pv` builds carried cells from the public cells;
* the end guarantee is `ChunkSpecR` with the finish `fun _ y => FinZ m.x y`: the end cut cells meet
  `FinZ` against the message's cells.
Balance makes `z = pv c`; `hpv` (`FinZ (pv c) y → Finish c.pub y`) turns the verifier's guarantee into
`ChunkSpecR … Finish`. Begin and state messages, the entry and step rows and their duties are
`ChunkVm`'s (`StartOK`, `Reach`, `EntryOK`, `StepOK` are reused; the rows are restated on the new
channel, proofs unchanged).

`Std.kind`: entry is `ChunkVm.Std.entry` (the cut-digest gadget); the exit is the gadget plus a view
`view` of the last cut cells (`z = view x`), with `FinZ (view x) x` at the last chunk (`hfin`).
-/

namespace FlashVerify.Pilot.ChunkVmPub

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVm (Msg StartOK Reach EntryOK StepOK reach_entry reach_step KX StepIn
  zeroD eval_zeroD zeroC EOut EnIn eval_eout XH ExIn name_ok cellsOf)

/-- `ChunkSpecR` is monotone in `Finish`. -/
theorem chunkSpecR_mono {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start F1 F2 : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {c : ChunkPub nP nO (F P)} (hF : ∀ y, F1 c.pub y → F2 c.pub y)
    (h : ChunkSpecR R cuts sb Start F1 i c) : ChunkSpecR R cuts sb Start F2 i c := by
  refine ⟨h.1, fun x s hx hs => ?_⟩
  rcases h.2 x s hx hs with ⟨x', s', h1, h2, h3, h4⟩ | hc
  · exact Or.inl ⟨x', s', h1, h2, h3, fun hl => hF _ (h4 hl)⟩
  · exact Or.inr hc

section Spec

variable {nP nO : ℕ} {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop) {C : TypeMap}
  (FinZ : C (F P) → R.Cells (F P) → Prop) (i : Fin N) (RC : C (F P) → Q.σ → Prop) (w n : ℕ)

/-- **The chain guarantee** at the chunk's public cells `c`; at the end, the finish reads the
message's carried cells. -/
def Guar (c : ChunkPub nP nO (F P)) (m : Msg C (F P)) : Prop :=
  if m.k.val = 0 then m.d = c.digIn
  else if m.k.val ≤ n + 1 then Reach R cuts sb Start i RC w c (m.k.val - 1) m.x
  else if m.k.val = n + 2 then
    ChunkSpecR R cuts sb Start (fun _ y => FinZ m.x y) i ⟨c.pub, c.digIn, m.d⟩
  else False

/-- **The exit circuit's duty**: cut cells behind the digest `dout` representing every state `x`
represents (and, at the last chunk, meeting `FinZ` against the output cells `z`), or a collision. -/
def ExitOK (x : C (F P)) (dout : Digest32 (F P)) (z : C (F P)) : Prop :=
  ∀ s, RC x s → (∃ y : R.Cells (F P), digestOf dout = stateHash (sb.enc y) ∧ R.Rel y s ∧
    (i.val + 1 = N → FinZ z y)) ∨ HashCollision

theorem spec_exit (c : ChunkPub nP nO (F P)) (x : C (F P)) (dout : Digest32 (F P)) (z : C (F P))
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    (hr : Reach R cuts sb Start i RC w c n x) (he : ExitOK R sb FinZ i RC x dout z) :
    ChunkSpecR R cuts sb Start (fun _ y => FinZ z y) i ⟨c.pub, c.digIn, dout⟩ := by
  refine ⟨hr.1, fun y s0 hy hs0 => ?_⟩
  rcases hr.2 y s0 hy hs0 with ⟨s, hxs, hseg⟩ | hc
  · rcases he s hxs with ⟨y', hd, hrel, hfin⟩ | hc
    · exact Or.inl ⟨y', s, hd, hrel, by rw [hlen]; exact hseg, hfin⟩
    · exact Or.inr hc
  · exact Or.inr hc

variable {R cuts sb Start FinZ i RC w n}

theorem guar_begin (c : ChunkPub nP nO (F P)) (d : Digest32 (F P)) (x : C (F P)) :
    Guar R cuts sb Start FinZ i RC w n c ⟨0, d, x⟩ ↔ d = c.digIn := by
  simp [Guar]

theorem guar_state (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (j : ℕ) (hj : j ≤ n) (d : Digest32 (F P))
    (x : C (F P)) :
    Guar R cuts sb Start FinZ i RC w n c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔
      Reach R cuts sb Start i RC w c j x := by
  have hv : (((j + 1 : ℕ) : F P)).val = j + 1 := ZMod.val_cast_of_lt (by omega)
  simp only [Guar, hv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
    show j + 1 ≤ n + 1 by omega, if_true]

theorem guar_end (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (d : Digest32 (F P)) (x : C (F P)) :
    Guar R cuts sb Start FinZ i RC w n c ⟨((n + 2 : ℕ) : F P), d, x⟩ ↔
      ChunkSpecR R cuts sb Start (fun _ y => FinZ x y) i ⟨c.pub, c.digIn, d⟩ := by
  have hv : (((n + 2 : ℕ) : F P)).val = n + 2 := ZMod.val_cast_of_lt hP
  simp only [Guar, hv, show n + 2 ≠ 0 by omega, show ¬ n + 2 ≤ n + 1 by omega, if_false, if_true]

/-- A message the guarantee does not reject has `k ≤ n + 2`. -/
theorem le_of_guar {c : ChunkPub nP nO (F P)} {m : Msg C (F P)}
    (h : Guar R cuts sb Start FinZ i RC w n c m) : m.k.val ≤ n + 2 := by
  unfold Guar at h
  split_ifs at h with h0 h1 h2 <;> omega

end Spec

/-! ## The chain channel and the rows -/

section Rows

open Air.Flat

variable (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop) {C : TypeMap}
  [ProvableType C] (FinZ : C (F P) → R.Cells (F P) → Prop) (i : Fin N) (RC : C (F P) → Q.σ → Prop)
  (w n : ℕ) (name : String)

/-- **The chain channel** of one chunk kind (`name` unique in the ensemble). -/
def chain : Channel (F P) (Msg C) where
  name := name
  Guarantees m data := Guar R cuts sb Start FinZ i RC w n (data.getPublicInput (ChunkPub nP nO)) m

/-! ### The step row (as `ChunkVm.stepRow`) -/

variable {H : TypeMap} [ProvableType H] (step : GeneralFormalCircuit (F P) (KX C H) C)

def stepMain (r : Var (StepIn C H) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (chain nP nO R cuts sb Start FinZ i RC w n name).pullIf r.en ⟨r.k, zeroD, r.x⟩
  let a ← witness (.ite (r.k =? 0) 0 r.k⁻¹)
  assertZero (r.en * (r.k * a - 1))
  let b ← witness (.ite ((r.k - ((n + 1 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 1 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 1 : ℕ) : F P)) * b - 1))
  let c ← witness (.ite ((r.k - ((n + 2 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 2 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 2 : ℕ) : F P)) * c - 1))
  let x' ← step ⟨r.k, r.x, r.h⟩
  (chain nP nO R cuts sb Start FinZ i RC w n name).pushIf r.en ⟨r.k + 1, zeroD, x'⟩

instance stepElaborated : ElaboratedCircuit (F P) (StepIn C H) unit
    (stepMain nP nO R cuts sb Start FinZ i RC w n name step) := by
  elaborate_circuit

theorem stepSoundness (hP : n + 2 < P) (hA : ∀ a d, step.Assumptions a d)
    (hS : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o) :
    GeneralFormalCircuit.Soundness (Input := StepIn C H) (Output := unit) (F P)
      (stepMain nP nO R cuts sb Start FinZ i RC w n name step)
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

def StepHonest (r : StepIn C H (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  step.ProverAssumptions ⟨r.k, r.x, r.h⟩ data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ 1 ≤ r.k.val ∧ r.k.val ≤ n ∧
    Guar R cuts sb Start FinZ i RC w n (data.getPublicInput (ChunkPub nP nO))
      ⟨r.k, Vector.replicate 32 0, r.x⟩))

theorem stepCompleteness (hP : n + 2 < P) :
    GeneralFormalCircuit.Completeness (Input := StepIn C H) (Output := unit) (F P)
      (stepMain nP nO R cuts sb Start FinZ i RC w n name step)
      (StepHonest nP nO R cuts sb Start FinZ i RC w n step) (fun _ _ _ => True) := by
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

def stepRow (hP : n + 2 < P) (hA : ∀ a d, step.Assumptions a d)
    (hS : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (StepIn C H) unit where
  name := name ++ ":step"
  main := stepMain nP nO R cuts sb Start FinZ i RC w n name step
  elaborated := stepElaborated nP nO R cuts sb Start FinZ i RC w n name step
  exposedChannels r i₀ :=
    expose (chain nP nO R cuts sb Start FinZ i RC w n name)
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
  ProverAssumptions := StepHonest nP nO R cuts sb Start FinZ i RC w n step
  channelsWithRequirements :=
    (chain nP nO R cuts sb Start FinZ i RC w n name).toRaw :: step.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, stepMain, chain]
  soundness := stepSoundness nP nO R cuts sb Start FinZ i RC w n name step hP hA hS
  completeness := stepCompleteness nP nO R cuts sb Start FinZ i RC w n name step hP

/-! ### The entry row (as `ChunkVm.entryRow`) -/

variable {HE : TypeMap} [ProvableType HE] (entry : GeneralFormalCircuit (F P) HE (EOut C))

def entryMain (r : Var (EnIn HE) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  let o ← entry r.h
  (chain nP nO R cuts sb Start FinZ i RC w n name).pullIf r.en ⟨0, o.d, zeroC⟩
  (chain nP nO R cuts sb Start FinZ i RC w n name).pushIf r.en ⟨1, zeroD, o.x⟩

instance entryElaborated : ElaboratedCircuit (F P) (EnIn HE) unit
    (entryMain nP nO R cuts sb Start FinZ i RC w n name entry) := by
  elaborate_circuit

theorem entrySoundness (hP : n + 2 < P) (hA : ∀ a d, entry.Assumptions a d)
    (hE : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x) :
    GeneralFormalCircuit.Soundness (Input := EnIn HE) (Output := unit) (F P)
      (entryMain nP nO R cuts sb Start FinZ i RC w n name entry)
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

def EntryHonest (r : EnIn HE (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  entry.ProverAssumptions r.h data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ ∀ o, entry.ProverSpec r.h o hint →
    o.d = (data.getPublicInput (ChunkPub nP nO)).digIn))

theorem entryCompleteness :
    GeneralFormalCircuit.Completeness (Input := EnIn HE) (Output := unit) (F P)
      (entryMain nP nO R cuts sb Start FinZ i RC w n name entry)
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

def entryRow (hP : n + 2 < P) (hA : ∀ a d, entry.Assumptions a d)
    (hE : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (EnIn HE) unit where
  name := name ++ ":entry"
  main := entryMain nP nO R cuts sb Start FinZ i RC w n name entry
  elaborated := entryElaborated nP nO R cuts sb Start FinZ i RC w n name entry
  exposedChannels r i₀ :=
    expose (chain nP nO R cuts sb Start FinZ i RC w n name)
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
  channelsWithRequirements :=
    (chain nP nO R cuts sb Start FinZ i RC w n name).toRaw :: entry.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, entryMain, chain]
  soundness := entrySoundness nP nO R cuts sb Start FinZ i RC w n name entry hP hA hE
  completeness := entryCompleteness nP nO R cuts sb Start FinZ i RC w n name entry

/-! ### The exit row: the end message carries the exit circuit's cells -/

variable {HX : TypeMap} [ProvableType HX] (exit : GeneralFormalCircuit (F P) (XH C HX) (EOut C))

/-- **The exit row**: pull the state after `n` steps, the exit circuit's digest and cells of it,
push the end message with both (the verifier pulls it at `digOut` and its public view). -/
def exitMain (r : Var (ExIn C HX) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (chain nP nO R cuts sb Start FinZ i RC w n name).pullIf r.en ⟨((n + 1 : ℕ) : F P), zeroD, r.x⟩
  let o ← exit ⟨r.x, r.h⟩
  (chain nP nO R cuts sb Start FinZ i RC w n name).pushIf r.en ⟨((n + 2 : ℕ) : F P), o.d, o.x⟩

instance exitElaborated : ElaboratedCircuit (F P) (ExIn C HX) unit
    (exitMain nP nO R cuts sb Start FinZ i RC w n name exit) := by
  elaborate_circuit

theorem exitSoundness (hP : n + 2 < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    (hA : ∀ a d, exit.Assumptions a d)
    (hX : ∀ a o d, exit.Spec a o d → ExitOK R sb FinZ i RC a.x o.d o.x) :
    GeneralFormalCircuit.Soundness (Input := ExIn C HX) (Output := unit) (F P)
      (exitMain nP nO R cuts sb Start FinZ i RC w n name exit)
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
  generalize exit.output _ i₀ = ov at *
  obtain ⟨od, ox⟩ := ov
  simp only [eval_eout] at hsp ⊢
  rw [guar_end hP]
  exact spec_exit R cuts sb Start FinZ i RC w n _ _ _ _ hlen G (hX _ _ _ (hsp (hA _ _)))

def ExitHonest (r : ExIn C HX (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  exit.ProverAssumptions ⟨r.x, r.h⟩ data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ Guar R cuts sb Start FinZ i RC w n (data.getPublicInput (ChunkPub nP nO))
    ⟨((n + 1 : ℕ) : F P), Vector.replicate 32 0, r.x⟩))

theorem exitCompleteness :
    GeneralFormalCircuit.Completeness (Input := ExIn C HX) (Output := unit) (F P)
      (exitMain nP nO R cuts sb Start FinZ i RC w n name exit)
      (ExitHonest nP nO R cuts sb Start FinZ i RC w n exit) (fun _ _ _ => True) := by
  circuit_proof_start [exitMain, chain, ExitHonest]
  obtain ⟨hpa, hcase⟩ := h_assumptions
  rw [eval_zeroD]
  rcases hcase with h0 | ⟨h1, hG⟩
  · subst h0
    simp [hpa]
  · subst h1
    exact ⟨by ring, fun _ => hG, hpa⟩

def exitRow (hP : n + 2 < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    (hA : ∀ a d, exit.Assumptions a d)
    (hX : ∀ a o d, exit.Spec a o d → ExitOK R sb FinZ i RC a.x o.d o.x)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (ExIn C HX) unit where
  name := name ++ ":exit"
  main := exitMain nP nO R cuts sb Start FinZ i RC w n name exit
  elaborated := exitElaborated nP nO R cuts sb Start FinZ i RC w n name exit
  exposedChannels r i₀ :=
    expose (chain nP nO R cuts sb Start FinZ i RC w n name)
      [pulledIf r.en ⟨((n + 1 : ℕ) : F P), zeroD, r.x⟩,
        pushedIf r.en ⟨((n + 2 : ℕ) : F P), (exit.output ⟨r.x, r.h⟩ i₀).d,
          (exit.output ⟨r.x, r.h⟩ i₀).x⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, exitMain, chain]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hname _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions := ExitHonest nP nO R cuts sb Start FinZ i RC w n exit
  channelsWithRequirements :=
    (chain nP nO R cuts sb Start FinZ i RC w n name).toRaw :: exit.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, exitMain, chain]
  soundness := exitSoundness nP nO R cuts sb Start FinZ i RC w n name exit hP hlen hA hX
  completeness := exitCompleteness nP nO R cuts sb Start FinZ i RC w n name exit

/-! ## The verifier: the end message's cells are the public view `pv` -/

variable (Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
  (pv : Var (ChunkPub nP nO) (F P) → Var C (F P))

theorem verifier_aux (data : ProverData (F P)) (c : Var (ChunkPub nP nO) (F P))
    (hc : (eval data.publicEnvironment c : ChunkPub nP nO (F P)) = data.getPublicInput (ChunkPub nP nO))
    (hF : ∀ y, FinZ (eval data.publicEnvironment (pv c)) y →
      Finish (eval data.publicEnvironment c : ChunkPub nP nO (F P)).pub y)
    (D : Digest32 (F P)) (hD : D = (data.getPublicInput (ChunkPub nP nO)).digOut)
    (h : ChunkSpecR R cuts sb Start (fun _ y => FinZ (eval data.publicEnvironment (pv c)) y) i
      ⟨(data.getPublicInput (ChunkPub nP nO)).pub, (data.getPublicInput (ChunkPub nP nO)).digIn, D⟩) :
    ChunkSpecR R cuts sb Start Finish i (data.getPublicInput (ChunkPub nP nO)) := by
  subst hD
  rw [hc] at hF
  exact chunkSpecR_mono hF h

/-- **The chunk's verifier**: push the begin message at `digIn`, pull the end message at `digOut`
and the public view `pv`. -/
def verifier (hP : n + 2 < P)
    (hpv : ∀ (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (y : R.Cells (F P)),
      FinZ (eval env (pv c)) y → Finish (eval env c : ChunkPub nP nO (F P)).pub y) :
    Verifier.Program (F P) (ChunkPub nP nO) where
  main c := do
    Verifier.pull (chain nP nO R cuts sb Start FinZ i RC w n name)
      ⟨((n + 2 : ℕ) : F P), c.digOut, pv c⟩
    Verifier.push (chain nP nO R cuts sb Start FinZ i RC w n name) ⟨0, c.digIn, zeroC⟩
  Spec c _ := ChunkSpecR R cuts sb Start Finish i c
  soundness data h := by
    simp only [circuit_norm, chain] at h
    rw [guar_end hP] at h
    rw [← ProverData.getPublicInput_eq_eval]
    exact verifier_aux nP nO R cuts sb Start FinZ i Finish pv data _
      (by rw [ProverData.getPublicInput_eq_eval]; simp only [circuit_norm])
      (hpv data.publicEnvironment _) _
      (by rw [ProverData.getPublicInput_eq_eval]; simp only [circuit_norm]) h

/-! ## The components -/

open Air.Flat.WitnessGeneration (Cell)

def entryComp (row : GeneralFormalCircuit (F P) (EnIn HE) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → HE (Cell (F P))) (pad : EnIn HE (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chain nP nO R cuts sb Start FinZ i RC w n name
    guard m := m.k =? 0
    input m := pure ⟨1, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

def stepComp (row : GeneralFormalCircuit (F P) (StepIn C H) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → H (Cell (F P))) (pad : StepIn C H (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chain nP nO R cuts sb Start FinZ i RC w n name
    guard m := .and (.not (m.k =? 0)) (.and (.not (m.k =? ((n + 1 : ℕ) : F P)))
      (.not (m.k =? ((n + 2 : ℕ) : F P))))
    input m := pure ⟨1, m.k, cellsOf m.x, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

def exitComp (row : GeneralFormalCircuit (F P) (ExIn C HX) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → HX (Cell (F P))) (pad : ExIn C HX (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chain nP nO R cuts sb Start FinZ i RC w n name
    guard m := m.k =? ((n + 1 : ℕ) : F P)
    input m := pure ⟨1, cellsOf m.x, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

end Rows

/-! ## A chunk kind -/

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- **A many-row chunk kind with a public view** (`ChunkVm.Kind`, plus `FinZ`, `pv`, `hpv`; the exit
outputs a digest and cells). -/
structure Kind (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (C : TypeMap) [ProvableType C] (RC : C (F P) → Q.σ → Prop)
    (FinZ : C (F P) → R.Cells (F P) → Prop) (w n : ℕ) (name : String) where
  H : TypeMap
  HE : TypeMap
  HX : TypeMap
  [iH : ProvableType H]
  [iHE : ProvableType HE]
  [iHX : ProvableType HX]
  step : GeneralFormalCircuit (F P) (KX C H) C
  entry : GeneralFormalCircuit (F P) HE (EOut C)
  exit : GeneralFormalCircuit (F P) (XH C HX) (EOut C)
  pv : Var (ChunkPub nP nO) (F P) → Var C (F P)
  hpv : ∀ (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (y : R.Cells (F P)),
    FinZ (eval env (pv c)) y → Finish (eval env c : ChunkPub nP nO (F P)).pub y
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
  exitS : ∀ a o d, exit.Spec a o d → ExitOK R sb FinZ i RC a.x o.d o.x
  exitN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name
  stepHint : Var (Msg C) (F P) → H (Cell (F P))
  entryHint : Var (Msg C) (F P) → HE (Cell (F P))
  exitHint : Var (Msg C) (F P) → HX (Cell (F P))
  stepPad : StepIn C H (F P)
  entryPad : EnIn HE (F P)
  exitPad : ExIn C HX (F P)

namespace Kind

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {FinZ : C (F P) → R.Cells (F P) → Prop}
  {w n : ℕ} {name : String}
  (K : Kind nP nO R cuts sb Start Finish i C RC FinZ w n name)

attribute [instance] Kind.iH Kind.iHE Kind.iHX

def entryC : Component (F P) :=
  entryComp nP nO R cuts sb Start FinZ i RC w n name
    (entryRow nP nO R cuts sb Start FinZ i RC w n name K.entry K.hP K.entryA K.entryS K.entryN)
    (fun _ _ => trivial) K.entryHint K.entryPad

def stepC : Component (F P) :=
  stepComp nP nO R cuts sb Start FinZ i RC w n name
    (stepRow nP nO R cuts sb Start FinZ i RC w n name K.step K.hP K.stepA K.stepS K.stepN)
    (fun _ _ => trivial) K.stepHint K.stepPad

def exitC : Component (F P) :=
  exitComp nP nO R cuts sb Start FinZ i RC w n name
    (exitRow nP nO R cuts sb Start FinZ i RC w n name K.exit K.hP K.hlen K.exitA K.exitS K.exitN)
    (fun _ _ => trivial) K.exitHint K.exitPad

/-- **The chunk kind's VM**: the chain channel, the three tables, the verifier. -/
def vm : VmTables (F P) (ChunkPub nP nO) where
  channel := chain nP nO R cuts sb Start FinZ i RC w n name
  tables := [K.entryC, K.stepC, K.exitC]
  unique_names := by
    simp [entryC, stepC, exitC, entryComp, stepComp, exitComp, entryRow, stepRow, exitRow]
  verifier := verifier nP nO R cuts sb Start FinZ i RC w n name Finish K.pv K.hP K.hpv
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

/-- **Soundness of a many-row chunk ensemble with a public view** (as `ChunkVm.Kind.soundness`):
`ChunkSpecR … Finish` at every balance check. -/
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

/-! ## The standard kind: cut-digest entry, cut-digest exit plus a view -/

namespace Std

variable {Q : SeqSpec} (R : StateRelR Q.σ) {H : CutHashI} (G : FlashVerify.Pilot.CutDigest.Gadget H R.Cells)
  (view : Var R.Cells (F P) → Var R.Cells (F P)) (viewV : R.Cells (F P) → R.Cells (F P))

def exitMain (x : Var (XH R.Cells unit) (F P)) : Circuit (F P) (Var (EOut R.Cells) (F P)) := do
  let d ← G.circuit x.x
  return ⟨d, view x.x⟩

instance exitElaborated : ElaboratedCircuit (F P) (XH R.Cells unit) (EOut R.Cells)
    (exitMain R G view) := by
  elaborate_circuit

/-- **The exit**: the digest of the last carried cells, and their view. -/
def exit
    (hview : ∀ (env : Environment (F P)) (x : Var R.Cells (F P)), eval env (view x) = viewV (eval env x)) :
    GeneralFormalCircuit (F P) (XH R.Cells unit) (EOut R.Cells) where
  main := exitMain R G view
  elaborated := exitElaborated R G view
  Spec a o data := G.circuit.Spec a.x o.d data ∧ o.x = viewV a.x
  ProverAssumptions a data hint := G.circuit.ProverAssumptions a.x data hint
  ProverSpec a o hint := G.circuit.ProverSpec a.x o.d hint ∧ o.x = viewV a.x
  channelsWithRequirements := G.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [exitMain]
    refine ⟨⟨h_holds (G.assume _ _), ?_⟩, Or.inr (G.assume _ _)⟩
    rw [hview]
    simp_all
  completeness := by
    circuit_proof_start [exitMain]
    refine ⟨h_assumptions, (h_env h_assumptions).2, ?_⟩
    rw [hview]
    simp_all

variable {N L : ℕ} (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
  (hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (FlashVerify.Pilot.CutDigest.rel R.Cells) y)
  (hH : H.hash = stateHash) {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
  (FinZ : R.Cells (F P) → R.Cells (F P) → Prop) (i : Fin N)

include hsb hH in
theorem exitOK
    (hview : ∀ (env : Environment (F P)) (x : Var R.Cells (F P)), eval env (view x) = viewV (eval env x))
    (hfin : i.val + 1 = N → ∀ x, FinZ (viewV x) x) :
    ∀ a o d, (exit R G view viewV hview).Spec a o d → ExitOK R sb FinZ i R.Rel a.x o.d o.x :=
  fun a _ _ h _ hs => Or.inl ⟨a.x, FlashVerify.Pilot.ChunkVm.Std.digest_eq R G sb hsb hH _ _ _ h.1,
    hs, fun hl => by rw [h.2]; exact hfin hl _⟩

/-- **The standard kind with a public view.** As `ChunkVm.Std.kind`, plus the exit's view
(`view`, `viewV`, `hview`, `hfin`) and the verifier's public view (`pv`, `hpv`). -/
def kind
    (hview : ∀ (env : Environment (F P)) (x : Var R.Cells (F P)), eval env (view x) = viewV (eval env x))
    (hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (FlashVerify.Pilot.CutDigest.rel R.Cells) y)
    (hH : H.hash = stateHash)
    (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R.Rel x s)
    (hfin : i.val + 1 = N → ∀ x, FinZ (viewV x) x)
    (pv : Var (ChunkPub nP nO) (F P) → Var R.Cells (F P))
    (hpv : ∀ (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (y : R.Cells (F P)),
      FinZ (eval env (pv c)) y → Finish (eval env c : ChunkPub nP nO (F P)).pub y)
    (w n : ℕ) (name : String) (hP : n + 2 < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    {HS : TypeMap} [ProvableType HS] (step : GeneralFormalCircuit (F P) (KX R.Cells HS) R.Cells)
    (stepA : ∀ a d, step.Assumptions a d)
    (stepS : ∀ a o d, step.Spec a o d → StepOK cuts i R.Rel w n a.k.val a.x o)
    (stepN : ∀ ch ∈ step.channelsWithGuarantees ++ step.channelsWithRequirements, ch.name ≠ name)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg R.Cells) (F P) → HS (Cell (F P)))
    (entryHint : Var (Msg R.Cells) (F P) → R.Cells (Cell (F P)))
    (stepPad : StepIn R.Cells HS (F P)) (entryPad : EnIn R.Cells (F P))
    (exitPad : ExIn R.Cells unit (F P)) :
    Kind nP nO R cuts sb Start Finish i R.Cells R.Rel FinZ w n name where
  H := HS
  HE := R.Cells
  HX := unit
  step := step
  entry := FlashVerify.Pilot.ChunkVm.Std.entry R G
  exit := exit R G view viewV hview
  pv := pv
  hpv := hpv
  hP := hP
  hlen := hlen
  stepA := stepA
  stepS := stepS
  stepN := name_ok step name stepN
  entryA _ _ := trivial
  entryS := FlashVerify.Pilot.ChunkVm.Std.entryOK R G sb hsb hH Start i hstart
  entryN := name_ok (FlashVerify.Pilot.ChunkVm.Std.entry R G) name (by
    simpa [FlashVerify.Pilot.ChunkVm.Std.entry, FlashVerify.Pilot.ChunkVm.Std.entryMain,
      circuit_norm] using hG)
  exitA _ _ := trivial
  exitS := exitOK R G view viewV sb hsb hH FinZ i hview hfin
  exitN := name_ok (exit R G view viewV hview) name (by simpa [exit, exitMain, circuit_norm] using hG)
  stepHint := stepHint
  entryHint := entryHint
  exitHint _ := ()
  stepPad := stepPad
  entryPad := entryPad
  exitPad := exitPad

end Std

end FlashVerify.Pilot.ChunkVmPub
