import FlashVerify.Lane.Layers.K4LayerStep
import FlashVerify.Lane.Layers.K4ChunkEnsemble
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Pilot.ChipBase
import FlashVerify.Compose.StateBytes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-C (whole layer step): the multi-shape kind (MS-1) over the stored plan

* `RL` (the cut cells mean the chain value), `cutsL` (one chunk over the whole layer step),
  `sbL`, `gadL` (BLAKE2b cut digest of the 8 cut cells).
* `stepF s`: shape `s`'s step (`coinStep` for the "coin-zero" shape, else `plainStep`).
* **`kind`**: `MKind` with 21 shapes, no plan constants, `PlanCheck.table` on the stored plan
  (`planE`), progress one position per row, ends `Ends.progStd`; every shape's duty is
  `plainDuty`/`coinDuty` (from `seg_core`).
-/

namespace FlashVerify.Lane.Layers.K4L

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Msg EnIn ExIn name_ok)
open FlashVerify.Pilot.ChunkVmM
open OnBytes.Desc.First.K4 (Rd)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## 1. Cut cells, cuts, digest -/

/-- The cut cells mean the chain value. -/
def R0 : StateRel ByteArray where
  Cells := LC
  abs := rhoOf

abbrev RL : StateRelR ByteArray := R0.toR

variable (lab r0 : ℕ) (ds : List Rd)

/-- One chunk over the whole layer step. -/
def cutsL : Cuts (lq lab r0 49 ds) 1 where
  pos i := ds.length * i
  zero := by simp
  last := by simp [lq]
  mono _ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

def sbL : StateBytes LC (8 * ProvableType.size LC) := (Compose.stateBytesFor R0).toStateBytes

theorem hsbL : ∀ y, sbL.enc y = Ledger.stateBytesCanon (CutDigest.rel RL.Cells) y := fun _ => rfl

theorem lc_size : ProvableType.size LC = 8 := rfl

theorem lc_ne : ProvableType.size LC ≠ 0 := by rw [lc_size]; omega
theorem lc_2 : 2 ≤ ProvableType.size LC := by rw [lc_size]; omega
theorem lc_L : 8 * (ProvableType.size LC + 2) < 2 ^ 64 := by rw [lc_size]; norm_num

/-- The cut digest (BLAKE2b, today's hash). -/
def gadL : CutDigest.Gadget stateHashI LC := @CutDigest.blake2b LC _ ⟨lc_ne⟩ lc_2 lc_L

theorem gChansL {ch : RawChannel (F P)} (h : ch ∈ gadL.circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadL, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- The chain's name. -/
def chainL : String := "chain:k4l"

theorem gadL_names : ∀ ch ∈ gadL.circuit.channelsWithGuarantees ++
    gadL.circuit.channelsWithRequirements, ch.name ≠ chainL := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChansL h with rfl | rfl | rfl <;>
      simp [chainL, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-! ## 2. The shapes' steps -/

theorem coin_pos (s : Fin mS) (h : (shapeF s).coin = true) : 0 < (shapeF s).drawn := by
  rw [coin_drawn s h]; omega

/-- **Shape `s`'s step.** -/
def stepF (s : Fin mS) : GeneralFormalCircuit (F P) (SA (tagF s) (shapeF s)) LC :=
  if h : (shapeF s).coin = true then coinStep lab r0 (tagF s) (shapeF s) (coin_pos s h)
  else plainStep lab r0 (tagF s) (shapeF s)

theorem stepF_duty (hs : shapesFrom 49 0 ds = planF.map shapeF) (hlab : lab < 2 ^ 48)
    (hr : r0 + 171 < P) (s : Fin mS) :
    PosDuty (lq lab r0 49 ds) (fun x rho => rho = rhoOf x) (tableAt 0 planE s) 0 (fun j => j) 170
      (stepF lab r0 s) := by
  unfold stepF
  split
  · rename_i h
    exact coinDuty ds hs hlab hr s (coin_pos s h) (coin_drawn s h)
  · rename_i h
    exact plainDuty ds hs hlab hr s (by simpa using h)

/-- A step's channels: its round channel (and none else). -/
theorem stepF_guar (s : Fin mS) (ch : RawChannel (F P)) (h : ch ∈ (stepF lab r0 s).channelsWithGuarantees) :
    ch = (chS (tagF s) (shapeF s)).toRaw := by
  unfold stepF at h
  split at h
  · simp only [coinStep, coinElab, coinMain, FlashVerify.Transcript.Draws.NonZero, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp [circuit_norm] at h
    exact h
  · simp only [plainStep, plainElab, plainMain, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp [circuit_norm] at h
    exact h

theorem stepF_req (s : Fin mS) : (stepF lab r0 s).channelsWithRequirements = [] := by
  unfold stepF
  split <;> rfl

theorem round_name (s : Fin mS) : (chS (tagF s) (shapeF s)).toRaw.name =
    "round:" ++ ((shapeF s).nm ++ "#" ++ tagF s) := rfl

theorem stepF_names (s : Fin mS) : ∀ ch ∈ (stepF lab r0 s).channelsWithGuarantees ++
    (stepF lab r0 s).channelsWithRequirements, ch.name ≠ chainL := fun ch hch => by
  rw [stepF_req, List.append_nil] at hch
  rw [stepF_guar lab r0 s ch hch, round_name]
  exact K4C.round_ne_of _ _ (K4C.hd_ne _ 'c' (by decide) rfl)

/-! ## 3. Hints and padding -/

abbrev hW (s : Fin mS) : ℕ := ProvableType.size (HS (tagF s) (shapeF s))

/-- Shape `s`'s hint cells at row `k`: row `k` of the hint table `k4l:<tag>`. -/
def stepHintF (s : Fin mS) (msg : Var (Msg LC) (F P)) : HS (tagF s) (shapeF s) (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet ("k4l:" ++ tagF s) (hW s) (.val (.expr msg.k)) j))

/-- The entry row's hint: the chunk's first cut cells (hint table `k4lin`, one row). -/
def entryHintL (_ : Var (Msg LC) (F P)) : LC (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k4lin" (ProvableType.size LC) (.const 0) j))

/-- A padding row's draws: all elements 1 (so the coin shape's non-zero test holds). -/
def padD (e : Fmt.Entry) : DrawnCells e false (F P) :=
  ⟨Vector.replicate _ ⟨1, 0, 0⟩, Vector.replicate _ 0, Vector.replicate _ 0,
    Vector.replicate _ (ProvableType.fromElements (Vector.replicate _ 0))⟩

def zeroW : Word (F P) := ⟨0, 0⟩

/-- Shape `s`'s padding row (`en = 0`). -/
def stepPadF (s : Fin mS) : StepA LC (HS (tagF s) (shapeF s)) 0 (F P) :=
  ⟨0, 0, ⟨Vector.replicate 4 zeroW⟩,
    ⟨Vector.replicate _ zeroW, zeroW, Vector.replicate 4 zeroW, padD _⟩, #v[]⟩

theorem tabL_guar (s : Fin mS) (ch : RawChannel (F P))
    (h : ch ∈ (tableCirc "k4l:plan" 0 planE s).channelsWithGuarantees) :
    ch = (planL "k4l:plan" planE).channel.toRaw := by
  simp only [tableCirc, tableElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h
  exact h

/-! ## 4. The kind -/

theorem hP170 : 170 + 2 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num

/-- **K4's layer-step kind** (MS-1 `MKind`, 21 shapes, no plan constants): one chunk over the
170 rounds, one round per row, the plan table `k4l:plan` (`planE`), ends `Ends.progStd` with the
BLAKE2b cut digest of the chain value. `hs`: the table's shapes are the plan's (`stored_shapes`). -/
def kind (nP nO : ℕ) (hs : shapesFrom 49 0 ds = planF.map shapeF) (hlab : lab < 2 ^ 48)
    (hr : r0 + 171 < P) (hlen : ds.length = 170) :
    MKind nP nO RL (cutsL lab r0 ds) sbL (fun _ _ => True) (fun _ _ => True) 0 LC RL.Rel
      (fun j => j) 170 chainL mS 0 where
  ends := Ends.progStd (nP := nP) (nO := nO) (cuts := cutsL lab r0 ds) (sb := sbL)
    (Start := fun _ _ => True) (Finish := fun _ _ => True) (i := 0) RL gadL hsbL rfl
    (fun _ _ x => ⟨rhoOf x, trivial, rfl⟩) (fun _ _ _ => trivial)
    (fun j => j) 170 chainL hP170 (by simp [cutsL]) (by simp [cutsL, hlen]) gadL_names entryHintL
    (⟨0, ⟨Vector.replicate 4 zeroW⟩⟩ : EnIn LC (F P)) (⟨0, ⟨Vector.replicate 4 zeroW⟩, ()⟩ : ExIn LC unit (F P))
  mono j _ := by simp [cutsL]
  check := PlanCheck.table "k4l:plan" 0 planE (by rw [planE_length, show P = 18446744069414584321 from Code.pGold_eq]; norm_num)
    (by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num)
  off := 0
  hP := hP170
  hpos := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num
  H s := HS (tagF s) (shapeF s)
  tag := tagF
  hnames := by
    show (((chainL ++ ":entry") :: List.ofFn fun s => chainL ++ ":step:" ++ tagF s) ++
      [chainL ++ ":exit"]).Nodup
    decide +kernel
  step := stepF lab r0
  stepA s _ _ := by unfold stepF; split <;> trivial
  stepS s := by
    have := stepF_duty lab r0 ds hs hlab hr s
    exact this
  stepN s := name_ok _ chainL (stepF_names lab r0 s)
  checkN s := name_ok _ chainL fun ch hch => by
    rcases List.mem_append.mp hch with h | h
    · rw [tabL_guar s ch h]
      simp [planL, Lookup.channel, Channel.toRaw, chainL]
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
  stepHint := stepHintF
  stepPad := stepPadF

end FlashVerify.Lane.Layers.K4L
