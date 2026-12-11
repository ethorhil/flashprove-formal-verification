import FlashVerify.Lane.Lookup.K3LayDraw
import FlashVerify.Lane.Lookup.K3Chunk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A step 1: the K3-lay chunk kind (MS-1 `MKind`) — draw codes so far

The multi-shape kind over `K3LaySeq.Q3L`, copied from `K3Chunk.kind` (ends `Ends.progStd` with a
cut-digest gadget, plan check `PlanCheck.table` on the chunk's slice, progress one round per row,
`linP cuts i 1`) and `K5G.kindG` (the 27 logged cut cells, `q = 2` plan constants).

**Scope.** Every code of this kind must be a **draw** code (`hdraw`): those are the only step family
built (`K3LayDraw.dStep`). The Sum, Level and Open families join when they exist (ruling 160); the
kind then takes a per-code family instead of `hdraw`. **The start clause is a parameter**
(`Start`, `hstart`): unlike K3-C's chain-only `tRel`, the logged relation `R3L` is not total, so
chunk 0's start cannot be `True`; the composition (`k3DutyLloc`) supplies it.
-/

namespace FlashVerify.Lane.Lookup.K3LayC

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Msg EnIn ExIn name_ok)
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Narrow (Word)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## 1. The cut's bytes and the BLAKE2b cut digest -/

/-- The cells' byte form (the canonical one). -/
def rel3 : StateRel Core3 := ⟨L3Cut, coreOf⟩

def sb3 : StateBytes L3Cut (8 * ProvableType.size L3Cut) := (Compose.stateBytesFor rel3).toStateBytes

theorem hsb3 : ∀ y, sb3.enc y = Ledger.stateBytesCanon (CutDigest.rel R3L.Cells) y := fun _ => rfl

/-- The cut digest at BLAKE2b (`stateHashI`); the kind takes any `CutDigest.Gadget H L3Cut`. -/
def gad3 : CutDigest.Gadget stateHashI L3Cut :=
  CutDigest.blake2b L3Cut (by rw [l3Cut_size]; norm_num) (by rw [l3Cut_size]; norm_num)

/-! ## 2. The draw row's channels -/

set_option synthInstance.maxHeartbeats 200000 in
theorem dStep_guar (lab : ℕ) (sh : K3Chunk.Shape) (q : ℕ) (hq : (q + 1) * 10 = dL sh.e.drawE)
    (c : RawChannel (F P)) (h : c ∈ (dStep lab sh q hq).channelsWithGuarantees) :
    c = (roundChannel sh.n sh.e false sh.kd 0 sh.K).toRaw ∨ c = (LogTable.logChannel 0 (2 * 5)).toRaw ∨
      c = bytes.channel.toRaw := by
  revert h
  simp only [dStep, dElaborated, Layers.HA.PullN, Layers.HA.elaborated, Layers.HA.main, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  have _ : Nonempty (Fin (q + 1)) := ⟨0⟩
  aesop

theorem dStep_req (lab : ℕ) (sh : K3Chunk.Shape) (q : ℕ) (hq : (q + 1) * 10 = dL sh.e.drawE) :
    (dStep lab sh q hq).channelsWithRequirements = [] := rfl

/-- The VM's chain name and its plan table's name. -/
abbrev nm : String := "k3l"
abbrev tnm : String := "k3l:plan"

theorem name_round (t : String) : ("round:" ++ t) ≠ nm := by
  intro h
  have h2 := congrArg (fun s => s.toList.take 1) h
  simp [nm] at h2

theorem name_logL (L : ℕ) : (LogTable.logChannel 0 L).toRaw.name ≠ nm := by
  intro h
  have h2 := congrArg (fun s => s.toList.take 2) h
  simp [nm, LogTable.logChannel, Channel.toRaw] at h2

theorem dStep_names (lab : ℕ) (sh : K3Chunk.Shape) (q : ℕ) (hq : (q + 1) * 10 = dL sh.e.drawE) :
    ∀ ch ∈ (dStep lab sh q hq).channelsWithGuarantees ++ (dStep lab sh q hq).channelsWithRequirements,
      ch.name ≠ nm := by
  intro ch hch
  rw [dStep_req, List.append_nil] at hch
  rcases dStep_guar lab sh q hq ch hch with rfl | rfl | rfl
  · exact name_round _
  · exact name_logL _
  · simp [nm, bytes, Channel.toRaw, Lookup.channel]

theorem tab_guar {m : ℕ} (lo : ℕ) (slice : List (PlanE m 2)) (s : Fin m) (ch : RawChannel (F P))
    (h : ch ∈ (tableCirc tnm lo slice s).channelsWithGuarantees) :
    ch = (planL tnm slice).channel.toRaw := by
  simp only [tableCirc, tableElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h
  exact h

/-! ## 3. Hints and padding -/

/-- The entry's hint cells: the chunk's first cut cells (hint table `k3lin`, one row). -/
def entryHint3 (_ : Var (Msg L3Cut) (F P)) : L3Cut (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k3lin" (ProvableType.size L3Cut) (.const 0) j))

/-- A draw row's hint cells: row `k` of the code's hint table `k3l:<tag>`. -/
def stepHint3 (sh : K3Chunk.Shape) (q : ℕ) (msg : Var (Msg L3Cut) (F P)) : DH sh.n sh.e q (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet ("k3l:" ++ sh.e.name) (ProvableType.size (DH sh.n sh.e q)) (.val (.expr msg.k)) j))

/-- A padding row (all zero). -/
def stepPad3 (sh : K3Chunk.Shape) (q : ℕ) : StepA L3Cut (DH sh.n sh.e q) 2 (F P) :=
  ProvableType.fromElements (Vector.replicate _ 0)

def padEn3 : EnIn L3Cut (F P) := ProvableType.fromElements (Vector.replicate (ProvableType.size (EnIn L3Cut)) 0)

def padEx3 : ExIn L3Cut unit (F P) :=
  ProvableType.fromElements (Vector.replicate (ProvableType.size (ExIn L3Cut unit)) 0)

/-! ## 4. The kind -/

section Kind

variable {H : CutHashI} (G : CutDigest.Gadget H L3Cut) (hH : H.hash = stateHash)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ nm)
  (lab : ℕ) (hlab : lab < P) {m : ℕ} (hm : m < P) (codes : Fin m → Code)
  (plan : List (PlanE m 2))
  (hdraw : ∀ s, (codes s).op = .draw (codes s).sh.e.drawE) (hd : ∀ s, (codes s).sh.e.drawE ≤ 1000)
  (qs : Fin m → ℕ) (hqs : ∀ s, (qs s + 1) * 10 = dL (codes s).sh.e.drawE)
  (hnames : ((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (codes s).sh.e.name) ++
    [nm ++ ":exit"]).Nodup)
  (nP nO : ℕ) {N : ℕ} (cuts : Cuts (Q3L lab codes plan) N) (i : Fin N)
  (Start : PubIn nP nO (F P) → L3Cut (F P) → Prop)
  (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R3L.Rel x s)
  (n off : ℕ) (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n)
  (hpos : off + n + 2 < P)

include hpos in
theorem hlo3 : off + (planSlice plan off (off + n)).length < P := by
  have := slice_length plan off (off + n)
  omega

/-- **The K3-lay kind** (MS-1), draw codes only: chunk `i` = rounds `off … off + n − 1`, one row
per round; the plan check reads the chunk's slice; the ends are `Ends.progStd` with the cut-digest
gadget `G`. -/
def kind3 : MKind nP nO R3L cuts sb3 Start (fun _ _ => True) i L3Cut R3L.Rel (linP cuts i 1) n nm m 2 where
  ends := Ends.progStd (cuts := cuts) (i := i) R3L G hsb3 hH hstart (fun _ _ _ => trivial)
    (linP cuts i 1) n nm (by omega) (by simp [linP]) (by simp [linP, hlen, hoff]) hG entryHint3
    padEn3 padEx3
  mono := linP_mono cuts i n 1
  check := PlanCheck.table tnm off (planSlice plan off (off + n)) (hlo3 plan n off hpos) hm
  off := off
  hP := by omega
  hpos := by omega
  H s := DH (codes s).sh.n (codes s).sh.e (qs s)
  tag s := (codes s).sh.e.name
  hnames := hnames
  step s := dStep lab (codes s).sh (qs s) (hqs s)
  stepA _ _ _ := trivial
  stepS s := dDuty lab hlab codes plan cuts i n off hoff s (hdraw s) (hd s) (qs s) (hqs s) _
    fun _ _ h => by
      obtain ⟨-, -, a, h1, -⟩ := tableAt_slice (plan := plan) (lo := off) (hi := off + n) h
      exact ⟨a, h1⟩
  stepN s := name_ok _ nm (dStep_names lab (codes s).sh (qs s) (hqs s))
  checkN s := name_ok _ nm fun ch hch => by
    rcases List.mem_append.mp hch with h | h
    · rw [tab_guar off (planSlice plan off (off + n)) s ch h]
      exact (by decide : tnm ≠ nm)
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
  stepHint s := stepHint3 (codes s).sh (qs s)
  stepPad s := stepPad3 (codes s).sh (qs s)

end Kind

end FlashVerify.Lane.Lookup.K3LayC
