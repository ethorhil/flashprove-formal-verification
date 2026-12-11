import FlashVerify.Lane.Layers.K5GroupT
import FlashVerify.Pilot.RoundFactD

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the channels each family's step uses (for the ensemble)

Each step's guarantees are its round channel, its log channel and `bytes` (the words' range
checks); it has no requirements.
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext)
open FlashVerify.Pilot
open Air.Flat

theorem madd_nil : (E3.MAdd : FormalCircuit (F P) E3.Triple E3.Ext).elaborated.channelsWithGuarantees = [] :=
  rfl

variable (lab r0 : ℕ) (e : Fmt.Entry) (kd : Fmt.Kind) (w K : ℕ)

theorem rStep_guar (k fx : ℕ) [NeZero k] (hfx : fx ≤ k) (mom : Vector (Ext (F P)) (k + 1)) (isY : Bool)
    (hE : 0 < e.drawE) (c : RawChannel (F P))
    (h : c ∈ (rStep lab r0 e kd w K k fx hfx mom isY hE).channelsWithGuarantees) :
    c = (roundChannel (3 * k) e false kd w K).toRaw ∨ c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨
      c = bytes.channel.toRaw := by
  revert h
  simp only [rStep, rElaborated, ElemsW.circuit, ElemsW.elaborated, K5C.ElemW.circuit,
    K5C.ElemW.elaborated, Round.PscRound, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem vStep_guar (n : ℕ) [NeZero n] (keep : Bool) (m : ℕ) (hq : (m + 1) * 10 = vL n)
    (c : RawChannel (F P)) (h : c ∈ (vStep lab r0 e kd w K n keep m hq).channelsWithGuarantees) :
    c = (roundChannel (3 * n) e false kd w K).toRaw ∨ c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨
      c = bytes.channel.toRaw := by
  revert h
  simp only [vStep, vElaborated, ElemsW.circuit, ElemsW.elaborated, K5C.ElemW.circuit,
    K5C.ElemW.elaborated, HA.PullN, HA.elaborated, HA.main, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem bStep_guar (L : ℕ) (ts : TSrc) (tset : Option ℕ) (hE : 0 < e.drawE) (m : ℕ)
    (hq : (m + 1) * 10 = bL L) (c : RawChannel (F P))
    (h : c ∈ (bStep lab r0 e kd w K L ts tset hE m hq).channelsWithGuarantees) :
    c = (roundChannel (3 * (L + 1)) e false kd w K).toRaw ∨ c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨
      c = bytes.channel.toRaw := by
  revert h
  simp only [bStep, bElaborated, ElemsW.circuit, ElemsW.elaborated, K5C.ElemW.circuit,
    K5C.ElemW.elaborated, HA.Begin, HA.PullN, HA.elaborated, HA.main, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil, List.mem_flatten, List.mem_ofFn, madd_nil] at h
  aesop (config := { terminal := false })
  all_goals first
    | exact absurd h (List.not_mem_nil _)
    | cases h
    | (exfalso; revert h; simp [E3.MAdd, E3.maddElaborated, circuit_norm])
    | (exfalso; revert h; decide)

theorem gStep_guar (hE : 0 < e.drawE) (useVW : Bool) (c : RawChannel (F P))
    (h : c ∈ (gStep lab r0 e kd w K hE useVW).channelsWithGuarantees) :
    c = (roundChannel 0 e false kd w K).toRaw ∨ c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨
      c = bytes.channel.toRaw := by
  revert h
  simp only [gStep, gElaborated, HA.Powers, HA.FormValue, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem kStep_guar (hE : 0 < e.drawE) (c : RawChannel (F P))
    (h : c ∈ (kStep lab r0 e kd w K hE).channelsWithGuarantees) :
    c = (roundChannel (3 * 20) e false kd w K).toRaw ∨
      c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨ c = bytes.channel.toRaw := by
  revert h
  simp only [kStep, kElaborated, ElemsW.circuit, ElemsW.elaborated, K5C.ElemW.circuit,
    K5C.ElemW.elaborated, HA.Powers, HA.FormValue, HA.PullN, HA.elaborated, HA.main, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem jStep_guar (q : ℕ) (hq : (q + 1) * 10 = e.drawE * 5) (c : RawChannel (F P))
    (h : c ∈ (jStep lab r0 e kd w K q hq).channelsWithGuarantees) :
    c = (roundChannel 0 e false kd w K).toRaw ∨ c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨
      c = bytes.channel.toRaw := by
  revert h
  simp only [jStep, jElaborated, HA.PullN, HA.elaborated, HA.main, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

/-- The round-fact row's guarantees: only the chips (`bytes`, `xor64`, `blake2b_f`). -/
theorem rf_guar (n : ℕ) (kind : Fmt.Kind) (hn : 8 * n + 32 < 2 ^ 64) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32))
    (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) (hp : e.poss = 0) (ht : e.trits = 0)
    (hs : kind ≠ .seeds) (hd : kind ≠ .sealed) (hle : e.drawNZ ≤ e.drawE) (hK : 3 * e.drawE ≤ 4 * K)
    (c : RawChannel (F P))
    (h : c ∈ (RoundFactD.row n lab kind w K e hn hw hlab hk hp ht hs hd hle hK).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- The log table's guarantees: only the chips. -/
theorem lt_guar (L : ℕ) (ht : 0 < 10) (hb : 10 ≤ 0 + L) (c : RawChannel (F P))
    (h : c ∈ (LogTable.row 0 L ht hb).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [LogTable.row, LogTable.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

end FlashVerify.Lane.Layers.K5G
