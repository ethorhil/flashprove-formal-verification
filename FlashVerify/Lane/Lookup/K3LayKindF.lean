import FlashVerify.Lane.Lookup.K3LayKind
import FlashVerify.Lane.Lookup.K3LaySend

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A: the K3-lay kind with a family PER CODE (draw or send)

`K3LayKind.kind3` takes draw codes only (`hdraw`). Under ruling 211 every K3-lay row is chain +
log, and two row families exist: `K3LayDraw.dStep` (sends nothing) and `K3LaySend.sStep` (sends
`k ≥ 1` elements). This file packages a row family as a `Fam` (hint type, step, assumptions, duty,
channel names, hints, padding) with the two constructors `drawFam` and `sendFam`, and builds
**`kind3F`**, the MS-1 `MKind` over `Q3L` that takes one `Fam` per code. `kind3` is left as it is.

**First caller (ruling 216): none yet — PROVED, NOT WIRED.** The first caller will be the K3-lay
ensemble at a K3 place (the `ens` of row A, sizing note §4 step 4: per-place codes and plan, then
`k3DutyLloc`); not written.
-/

namespace FlashVerify.Lane.Lookup.K3LayC

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Msg EnIn ExIn name_ok)
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Narrow (Word)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## 1. The send row's channels -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem sStep_guar (lab k : ℕ) [NeZero k] (sh : K3Chunk.Shape) (q : ℕ) (hq : (q + 1) * 10 = sL k sh.e.drawE)
    (c : RawChannel (F P)) (h : c ∈ (sStep lab k sh q hq).channelsWithGuarantees) :
    c = (roundChannel (3 * k) sh.e false sh.kd 0 sh.K).toRaw ∨ c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨
      c = bytes.channel.toRaw := by
  revert h
  simp only [sStep, sElaborated, Layers.K5G.ElemsW.circuit, Layers.K5G.ElemsW.elaborated,
    Layers.K5C.ElemW.circuit, Layers.K5C.ElemW.elaborated, Layers.HA.PullN, Layers.HA.elaborated,
    Layers.HA.main, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil, List.mem_flatten, List.mem_ofFn] at h
  have _ : Nonempty (Fin (q + 1)) := ⟨0⟩
  have _ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩⟩
  have _ : Nonempty (Fin (3 * k)) := ⟨⟨0, by have := NeZero.ne k; omega⟩⟩
  aesop

theorem sStep_req (lab k : ℕ) [NeZero k] (sh : K3Chunk.Shape) (q : ℕ) (hq : (q + 1) * 10 = sL k sh.e.drawE) :
    (sStep lab k sh q hq).channelsWithRequirements = [] := rfl

theorem sStep_names (lab k : ℕ) [NeZero k] (sh : K3Chunk.Shape) (q : ℕ)
    (hq : (q + 1) * 10 = sL k sh.e.drawE) :
    ∀ ch ∈ (sStep lab k sh q hq).channelsWithGuarantees ++ (sStep lab k sh q hq).channelsWithRequirements,
      ch.name ≠ nm := by
  intro ch hch
  rw [sStep_req, List.append_nil] at hch
  rcases sStep_guar lab k sh q hq ch hch with rfl | rfl | rfl
  · exact name_round _
  · exact name_logL _
  · simp [nm, bytes, Channel.toRaw, Lookup.channel]

/-! ## 2. A row family per code -/

section Fam

variable (lab : ℕ) (hlab : lab < P) {m : ℕ} (codes : Fin m → Code) (plan : List (PlanE m 2))
  {N : ℕ} (cuts : Cuts (Q3L lab codes plan) N) (i : Fin N) (n off : ℕ) (hoff : cuts.pos i.val = off)

/-- **A row family for code `s`**: what `MKind` asks per code. -/
structure Fam (s : Fin m) where
  H : TypeMap
  [iH : ProvableType H]
  step : GeneralFormalCircuit (F P) (StepA L3Cut H 2) L3Cut
  stepA : ∀ a d, step.Assumptions a d
  duty : ∀ At : ℕ → Vector (F P) 2 → Prop, (∀ p aux, At p aux → ∃ a, plan[p]? = some (s, a)) →
    PosDuty (Q3L lab codes plan) R3L.Rel At off (linP cuts i 1) n step
  names : ∀ ch ∈ step.channelsWithGuarantees ++ step.channelsWithRequirements, ch.name ≠ nm
  hint : Var (Msg L3Cut) (F P) → H (Cell (F P))
  pad : StepA L3Cut H 2 (F P)

attribute [instance] Fam.iH

/-- The draw family at a draw code. -/
def drawFam (s : Fin m) (hop : (codes s).op = .draw (codes s).sh.e.drawE) (hd : (codes s).sh.e.drawE ≤ 1000)
    (q : ℕ) (hq : (q + 1) * 10 = dL (codes s).sh.e.drawE) : Fam lab codes plan cuts i n off s where
  H := DH (codes s).sh.n (codes s).sh.e q
  step := dStep lab (codes s).sh q hq
  stepA _ _ := trivial
  duty At hAt := dDuty lab hlab codes plan cuts i n off hoff s hop hd q hq At hAt
  names := dStep_names lab (codes s).sh q hq
  hint := stepHint3 (codes s).sh q
  pad := stepPad3 (codes s).sh q

/-- A send row's hint cells: row `k` of the code's hint table `k3l:<tag>`. -/
def sendHint3 (k : ℕ) (sh : K3Chunk.Shape) (q : ℕ) (msg : Var (Msg L3Cut) (F P)) :
    SH (3 * k) sh.e q (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet ("k3l:" ++ sh.e.name) (ProvableType.size (SH (3 * k) sh.e q)) (.val (.expr msg.k)) j))

/-- The send family at a send code. -/
def sendFam (s : Fin m) (k : ℕ) [NeZero k] (hop : (codes s).op = .send k (codes s).sh.e.drawE)
    (hn : (codes s).sh.n = 3 * k) (hd : k + (codes s).sh.e.drawE ≤ 1000)
    (q : ℕ) (hq : (q + 1) * 10 = sL k (codes s).sh.e.drawE) : Fam lab codes plan cuts i n off s where
  H := SH (3 * k) (codes s).sh.e q
  step := sStep lab k (codes s).sh q hq
  stepA _ _ := trivial
  duty At hAt := sDuty lab hlab codes plan cuts i n off hoff s k hop hn hd q hq At hAt
  names := sStep_names lab k (codes s).sh q hq
  hint := sendHint3 k (codes s).sh q
  pad := ProvableType.fromElements (Vector.replicate _ 0)

end Fam

/-! ## 3. The kind, one family per code -/

section Kind

variable {H : CutHashI} (G : CutDigest.Gadget H L3Cut) (hH : H.hash = stateHash)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ nm)
  (lab : ℕ) (hlab : lab < P) {m : ℕ} (hm : m < P) (codes : Fin m → Code)
  (plan : List (PlanE m 2))
  (hnames : ((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (codes s).sh.e.name) ++
    [nm ++ ":exit"]).Nodup)
  (nP nO : ℕ) {N : ℕ} (cuts : Cuts (Q3L lab codes plan) N) (i : Fin N)
  (Start : PubIn nP nO (F P) → L3Cut (F P) → Prop)
  (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R3L.Rel x s)
  (n off : ℕ) (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n)
  (hpos : off + n + 2 < P)
  (fam : ∀ s, Fam lab codes plan cuts i n off s)

/-- **The K3-lay kind with a family per code** (MS-1): as `kind3`, with code `s`'s row family
`fam s` (`drawFam` or `sendFam`). -/
def kind3F : MKind nP nO R3L cuts sb3 Start (fun _ _ => True) i L3Cut R3L.Rel (linP cuts i 1) n nm m 2 where
  ends := Ends.progStd (cuts := cuts) (i := i) R3L G hsb3 hH hstart (fun _ _ _ => trivial)
    (linP cuts i 1) n nm (by omega) (by simp [linP]) (by simp [linP, hlen, hoff]) hG entryHint3
    padEn3 padEx3
  mono := linP_mono cuts i n 1
  check := PlanCheck.table tnm off (planSlice plan off (off + n)) (hlo3 plan n off hpos) hm
  off := off
  hP := by omega
  hpos := by omega
  H s := (fam s).H
  tag s := (codes s).sh.e.name
  hnames := hnames
  step s := (fam s).step
  stepA s := (fam s).stepA
  stepS s := (fam s).duty _ fun _ _ h => by
      obtain ⟨-, -, a, h1, -⟩ := tableAt_slice (plan := plan) (lo := off) (hi := off + n) h
      exact ⟨a, h1⟩
  stepN s := name_ok _ nm (fam s).names
  checkN s := name_ok _ nm fun ch hch => by
    rcases List.mem_append.mp hch with h | h
    · rw [tab_guar off (planSlice plan off (off + n)) s ch h]
      exact (by decide : tnm ≠ nm)
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
  stepHint s := (fam s).hint
  stepPad s := (fam s).pad

end Kind

end FlashVerify.Lane.Lookup.K3LayC
