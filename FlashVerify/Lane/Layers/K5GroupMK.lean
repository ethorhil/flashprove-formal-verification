import FlashVerify.Lane.Layers.K5GroupKind
import FlashVerify.Lane.Layers.K5GroupGuar
import FlashVerify.Lane.Layers.K5GroupHear
import FlashVerify.Pilot.ChunkVmEx

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the group step's `MKind`

The group is chunk 1 of two (`cutsG`: chunk 0 is empty), so the chunk has no start test; one row
per round (`ρ j = j`), 162 rows, chain `k5g`, the plan table `k5g:plan` on `planG n0`, BLAKE2b cut
digests (`gadG`), `Ends.progStd`.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Msg EnIn ExIn name_ok)
open FlashVerify.Pilot.ChunkVmM
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable (lab r0 wk n0 : ℕ)

/-- The cuts: an empty chunk 0, the group's 162 rounds as chunk 1. -/
def cutsG : Cuts (Q5G lab r0 wk n0) 2 where
  pos i := if i ≤ 1 then 0 else 162
  zero := rfl
  last := rfl
  mono i hi := by
    interval_cases i <;> simp

/-- The cells' byte form (the canonical one). -/
def gRel : StateRel Core := ⟨GCut, coreOf⟩

def sbG : StateBytes GCut (8 * ProvableType.size GCut) := (Compose.stateBytesFor gRel).toStateBytes

theorem hsbG : ∀ y, sbG.enc y = Ledger.stateBytesCanon (CutDigest.rel R5G.Cells) y := fun _ => rfl

theorem gNeZ : NeZero (ProvableType.size GCut) := ⟨by rw [gCut_size]; norm_num⟩

/-- The cut-digest gadget (today's hash). -/
def gadG : CutDigest.Gadget stateHashI GCut :=
  @CutDigest.blake2b GCut _ gNeZ (by rw [gCut_size]; norm_num) (by rw [gCut_size]; norm_num)

theorem gadG_chans {ch : RawChannel (F P)} (h : ch ∈ gadG.circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadG, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem gadG_names : ∀ ch ∈ gadG.circuit.channelsWithGuarantees ++ gadG.circuit.channelsWithRequirements,
    ch.name ≠ "k5g" := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gadG_chans h with rfl | rfl | rfl <;>
      simp [bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-- The entry's hint cells: the chunk's first cut cells (hint table `k5gin`, one row). -/
def entryHintG (_ : Var (Msg GCut) (F P)) : GCut (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k5gin" (ProvableType.size GCut) (.const 0) j))

/-- A step row's hint cells: row `k` of the code's hint table `k5g:<tag>`. -/
def stepHintG (s : Fin NC) (msg : Var (Msg GCut) (F P)) : HK s (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet ("k5g:" ++ tagC s) (ProvableType.size (HK s)) (.val (.expr msg.k)) j))

/-- A padding row (all zero). -/
def stepPadG (s : Fin NC) : StepA GCut (HK s) 2 (F P) := ProvableType.fromElements (Vector.replicate _ 0)

theorem name_round (t : String) : ("round:" ++ t) ≠ "k5g" := by
  intro h
  have h2 := congrArg (fun s => s.toList.take 1) h
  simp at h2

theorem name_logL (L : ℕ) : (LogTable.logChannel 0 L).toRaw.name ≠ "k5g" := by
  intro h
  have h2 := congrArg (fun s => s.toList.take 2) h
  simp [LogTable.logChannel, Channel.toRaw] at h2

/-- The code's round channel. -/
abbrev rndCh (s : Fin NC) : RawChannel (F P) :=
  (roundChannel (nWC s) (entC s) false (kindC s) (workC wk s) (KbC s)).toRaw

/-- The code's log channel, in its family's form. -/
def logChK : Fin NC → RawChannel (F P)
  | ⟨0, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨1, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨2, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨3, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨4, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨5, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨6, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨7, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨8, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨9, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨10, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨11, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨12, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨13, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨14, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨15, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨16, _⟩ => (LogTable.logChannel 0 (2 * 5)).toRaw
  | ⟨_ + 17, h⟩ => absurd h (by simp only [NC]; omega)

/-- The code's log length. -/
def LCv : Fin NC → ℕ := ![10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

theorem logChK_eq (s : Fin NC) : logChK s = (LogTable.logChannel 0 (LCv s)).toRaw := by
  match s with
  | ⟨0, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨1, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨2, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨3, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨4, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨5, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨6, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨7, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨8, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨9, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨10, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨11, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨12, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨13, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨14, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨15, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨16, _⟩ => exact congrArg (fun L => (LogTable.logChannel 0 L).toRaw) (show 2 * 5 = 10 by decide)
  | ⟨_ + 17, h⟩ => exact absurd h (by simp only [NC]; omega)

/-- **Each code's step uses its round channel, its log channel and `bytes`.** -/
theorem stepK_guar (s : Fin NC) (c : RawChannel (F P))
    (h : c ∈ (stepK lab r0 wk s).channelsWithGuarantees) :
    c = rndCh wk s ∨ c = logChK s ∨ c = bytes.channel.toRaw := by
  match s with
  | ⟨0, _⟩ => exact bStep_guar lab r0 _ _ _ _ _ _ _ _ _ _ c h
  | ⟨1, _⟩ => exact rStep_guar lab r0 (entC 1) (kindC 1) (workC wk 1) (KbC 1) (opC 1).sent 1 _ _ _ _ c h
  | ⟨2, _⟩ => exact rStep_guar lab r0 (entC 2) (kindC 2) (workC wk 2) (KbC 2) (opC 2).sent 0 _ _ _ _ c h
  | ⟨3, _⟩ => exact vStep_guar lab r0 (entC 3) (kindC 3) (workC wk 3) (KbC 3) (opC 3).sent true 31 (by decide) c h
  | ⟨4, _⟩ => exact bStep_guar lab r0 _ _ _ _ _ _ _ _ _ _ c h
  | ⟨5, _⟩ => exact bStep_guar lab r0 _ _ _ _ _ _ _ _ _ _ c h
  | ⟨6, _⟩ => exact gStep_guar lab r0 (entC 6) (kindC 6) (workC wk 6) (KbC 6) _ false c h
  | ⟨7, _⟩ => exact bStep_guar lab r0 _ _ _ _ _ _ _ _ _ _ c h
  | ⟨8, _⟩ => exact bStep_guar lab r0 _ _ _ _ _ _ _ _ _ _ c h
  | ⟨9, _⟩ => exact jStep_guar lab r0 (entC 9) (kindC 9) (workC wk 9) (KbC 9) 14 (by decide) c h
  | ⟨10, _⟩ => exact kStep_guar lab r0 (entC 10) (kindC 10) (workC wk 10) (KbC 10) _ c h
  | ⟨11, _⟩ => exact rStep_guar lab r0 (entC 11) (kindC 11) (workC wk 11) (KbC 11) (opC 11).sent 1 _ _ _ _ c h
  | ⟨12, _⟩ => exact rStep_guar lab r0 (entC 12) (kindC 12) (workC wk 12) (KbC 12) (opC 12).sent 1 _ _ _ _ c h
  | ⟨13, _⟩ => exact rStep_guar lab r0 (entC 13) (kindC 13) (workC wk 13) (KbC 13) (opC 13).sent 1 _ _ _ _ c h
  | ⟨14, _⟩ => exact rStep_guar lab r0 (entC 14) (kindC 14) (workC wk 14) (KbC 14) (opC 14).sent 0 _ _ _ _ c h
  | ⟨15, _⟩ => exact vStep_guar lab r0 (entC 15) (kindC 15) (workC wk 15) (KbC 15) (opC 15).sent false 164 (by decide) c h
  | ⟨16, _⟩ => exact gStep_guar lab r0 (entC 16) (kindC 16) (workC wk 16) (KbC 16) _ true c h
  | ⟨_ + 17, h⟩ => exact absurd h (by simp only [NC]; omega)

theorem stepK_req (s : Fin NC) : (stepK lab r0 wk s).channelsWithRequirements = [] := by
  match s with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨_ + 17, h⟩ => exact absurd h (by simp only [NC]; omega)

theorem stepK_names (s : Fin NC) :
    ∀ ch ∈ (stepK lab r0 wk s).channelsWithGuarantees ++ (stepK lab r0 wk s).channelsWithRequirements,
      ch.name ≠ "k5g" := by
  intro ch hch
  rw [stepK_req, List.append_nil] at hch
  rcases stepK_guar lab r0 wk s ch hch with rfl | rfl | rfl
  · exact name_round _
  · rw [logChK_eq]; exact name_logL _
  · simp [bytes, Channel.toRaw, Lookup.channel]

theorem planL_ch (n0 : ℕ) (s : Fin NC) (ch : RawChannel (F P))
    (h : ch ∈ (tableCirc "k5g:plan" 0 (planG n0) s).channelsWithGuarantees) :
    ch = (planL "k5g:plan" (planG n0)).channel.toRaw := by
  simp only [tableCirc, tableElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h
  exact h

theorem pBig : 162 + 2 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num

theorem pBig2 : 0 + 162 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num

variable (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P)

/-- The entry and exit padding rows (all zero). -/
def padEn : EnIn GCut (F P) := ProvableType.fromElements (Vector.replicate (ProvableType.size (EnIn GCut)) 0)

def padEx : ExIn GCut unit (F P) :=
  ProvableType.fromElements (Vector.replicate (ProvableType.size (ExIn GCut unit)) 0)

theorem h0G : (fun j : ℕ => j) 0 = (cutsG lab r0 wk n0).pos (⟨1, by decide⟩ : Fin 2).val := rfl

theorem hnG : (fun j : ℕ => j) 162 = (cutsG lab r0 wk n0).pos ((⟨1, by decide⟩ : Fin 2).val + 1) := rfl

theorem start_vac (nP nO : ℕ) : (⟨1, by decide⟩ : Fin 2).val = 0 →
    ∀ (pub : PubIn nP nO (F P)) (x : R5G.Cells (F P)), ∃ s, True ∧ R5G.Rel x s :=
  fun h => absurd h (by decide)

/-- The ends: chain `k5g`, BLAKE2b cut digests, no start test (chunk 1), no finish test. -/
def endsG (nP nO : ℕ) : Ends nP nO R5G (cutsG lab r0 wk n0) sbG (fun _ _ => True) (fun _ _ => True)
    ⟨1, by decide⟩ GCut R5G.Rel (fun j => j) 162 "k5g" :=
  Ends.progStd R5G gadG hsbG rfl (start_vac nP nO) (fun _ _ _ => trivial)
    (fun j => j) 162 "k5g" pBig (h0G lab r0 wk n0) (hnG lab r0 wk n0) gadG_names entryHintG
    padEn padEx

/-- **The K5 group step's multi-shape kind.** -/
def kindG (nP nO : ℕ) : MKind nP nO R5G (cutsG lab r0 wk n0) sbG (fun _ _ => True) (fun _ _ => True)
    ⟨1, by decide⟩ GCut R5G.Rel (fun j => j) 162 "k5g" NC 2 where
  ends := endsG lab r0 wk n0 nP nO
  mono j _ := by simp [cutsG]
  check := PlanCheck.table "k5g:plan" 0 (planG n0) (by rw [planG_length]; exact pBig2)
    (lt_trans (by norm_num) pBig)
  off := 0
  hP := pBig
  hpos := lt_trans (by norm_num) pBig
  H := HK
  tag := tagC
  hnames := by
    have e : (List.ofFn fun s : Fin NC => "k5g" ++ ":step:" ++ tagC s) = ["k5g:step:a", "k5g:step:b",
        "k5g:step:c", "k5g:step:d", "k5g:step:e", "k5g:step:f", "k5g:step:g", "k5g:step:h", "k5g:step:i",
        "k5g:step:j", "k5g:step:k", "k5g:step:l", "k5g:step:m", "k5g:step:n", "k5g:step:o", "k5g:step:p",
        "k5g:step:q"] := by decide
    simp only [endsG, Ends.progStd, Ends.prog, entryCompG, entryRowR, exitCompG, exitRowR, e]
    decide
  step := stepK lab r0 wk
  stepA s _ _ := by
    match s with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
    | ⟨2, _⟩ => trivial
    | ⟨3, _⟩ => trivial
    | ⟨4, _⟩ => trivial
    | ⟨5, _⟩ => trivial
    | ⟨6, _⟩ => trivial
    | ⟨7, _⟩ => trivial
    | ⟨8, _⟩ => trivial
    | ⟨9, _⟩ => trivial
    | ⟨10, _⟩ => trivial
    | ⟨11, _⟩ => trivial
    | ⟨12, _⟩ => trivial
    | ⟨13, _⟩ => trivial
    | ⟨14, _⟩ => trivial
    | ⟨15, _⟩ => trivial
    | ⟨16, _⟩ => trivial
    | ⟨_ + 17, h⟩ => exact absurd h (by simp only [NC]; omega)
  stepS := stepS lab r0 wk n0 hlab hr hA
  stepN s := name_ok _ "k5g" (stepK_names lab r0 wk s)
  checkN s := name_ok _ "k5g" fun ch hch => by
    rcases List.mem_append.mp hch with h | h
    · rw [planL_ch n0 s ch h]
      simp [planL, Lookup.channel, Channel.toRaw]
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
  stepHint := stepHintG
  stepPad := stepPadG

end FlashVerify.Lane.Layers.K5G
