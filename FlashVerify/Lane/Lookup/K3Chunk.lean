import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Pilot.ChipBase
import FlashVerify.Pilot.RoundFactD
import Clean.Air.Lookup

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, card K3-C: a K3 place as a multi-shape chunk kind on MS-1 (`Pilot.ChunkVmM`)

A K3 place is a run of rounds of a dozen shapes (key place `key:c1:l0:p2`: 9581 rounds, 12 shapes;
proof place `proof:c1:l0:p2`: 1046 rounds, 13 shapes). This file is the place's chunk kind over
**the place's chain**, generic in the shapes, the plan, the label and the cut-digest gadget:

* `placeQ lab shapes plan`: the place's rounds as a `SeqSpec`. The plan is MS-1's
  `List (PlanE m 0)`; position `p` runs `roundStep` at `shapes plan[p].1`: upstream's
  `Fmt.Chain.queryW` at `formatHash` on the chain value and counter, exactly `n` message words, the
  shape's kind and verifier blocks. State `TS`: the chain value and counter.
* `TCut`: 9 cells per cut (4 words, the counter), `R := tRel.toR`.
* `step lab sh`: one round of shape `sh`, on MS-1's row `StepA TCut (RH …) 0`: `en` boolean, the
  counter's inverse (`rc + 1` does not wrap), the round fact pulled **gated by `en`**
  (`roundChannel`, pushed by `Pilot.RoundFactD.row`), the next chain value and counter out.
  **`stepDuty`**: its spec gives MS-1's `PosDuty` at every position the plan gives its shape.
* `kind`: the `MKind` (ends `Ends.progStd` with the cut-digest gadget `G : CutDigest.Gadget H TCut`,
  the hash a parameter, PLAN decision 12; check `PlanCheck.table` on the chunk's plan slice;
  progress `linP cuts i 1`).
* `ens`: `ChipBase.base` + the plan slice + one round-fact table per shape (`addRs`, a list builder)
  + the VM; **`ensemble_soundness`**: `Compose.ChunkSpecR` for chunk `i` at every balance check.

Not carried (docs/lane-notes/K3-C.md): the place's sumcheck arithmetic (claim, `Psc.r`, `vp`, the heard
record, the claims check); this kind certifies the chain through the place, which all of them read.
-/

namespace FlashVerify.Lane.Lookup.K3Chunk

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Narrow (Word)
open FlashVerify.Transcript.Call (wordsBA)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- The field's size (`Contract.P`, Goldilocks). -/
theorem hPv : P = 2 ^ 64 - 2 ^ 32 + 1 := FlashVerify.Draw.P_eq

/-! ## 1. The place's rounds as a sequence -/

/-- A round's shape: message words, plan entry (draw counts; the name is the channel's), kind,
verifier blocks. K3's rounds have no work bits. -/
structure Shape where
  n : ℕ
  e : Fmt.Entry
  kd : Fmt.Kind
  K : ℕ

/-- **The chain inside a place**: its value and its counter. -/
structure TS where
  rho : ByteArray
  rc : ℕ

/-- One round on the chain: upstream's `queryW` with the shape's kind and blocks, exactly `sh.n`
message words. -/
def roundStep (lab : ℕ) (sh : Shape) (s : TS) (w : List UInt64 × ℕ) : Option TS :=
  if w.1.length = sh.n then
    match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.rc⟩ (wordsBA w.1) sh.kd 0 w.2 sh.K with
    | some (c, _) => some ⟨c.rho, c.round⟩
    | none => none
  else none

/-- **The place's rounds as a sequence**: position `p` runs `roundStep` at the plan's shape. -/
abbrev placeQ (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0)) : SeqSpec where
  σ := TS
  ω _ := List UInt64 × ℕ
  step p s w := match plan[p]? with
    | some e => roundStep lab (shapes e.1) s w
    | none => none
  len := plan.length
  inh _ := ⟨([], 0)⟩

/-- One position of the sequence is one step. -/
theorem segment_one (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0)) (a b : ℕ)
    (hab : b = a + 1) (s s' : TS) (w : List UInt64 × ℕ)
    (h : (placeQ lab shapes plan).step a s w = some s') :
    (placeQ lab shapes plan).Segment a b s s' := by
  subst hab
  refine ⟨fun _ => w, ?_⟩
  rw [Nat.add_sub_cancel_left]
  show ((placeQ lab shapes plan).step a s w).bind _ = _
  rw [h]
  rfl

/-! ## 2. The cut cells -/

/-- **The cells of a cut inside a place**: the chain value (4 words) and the counter: 9 cells. -/
structure TCut (F : Type) where
  rho : Vector (Word F) 4
  rc : F
deriving ProvableStruct

theorem tCut_size : ProvableType.size TCut = 9 := rfl

instance : NeZero (ProvableType.size TCut) := ⟨by rw [tCut_size]; norm_num⟩

def tRel : StateRel TS := ⟨TCut, fun x => ⟨wordsBA (x.rho.toList.map wordOf), x.rc.val⟩⟩

def R : StateRelR TS := tRel.toR

def sb : StateBytes TCut (8 * ProvableType.size TCut) := (Compose.stateBytesFor tRel).toStateBytes

theorem hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (CutDigest.rel TCut) y := fun _ => rfl

theorem hL : 8 * (ProvableType.size TCut + 2) < 2 ^ 64 := by rw [tCut_size]; norm_num

/-- The cut digest at BLAKE2b (`stateHashI`), through the gadget interface; the kind takes any
`CutDigest.Gadget H TCut`. -/
def gad : CutDigest.Gadget stateHashI TCut := CutDigest.blake2b TCut (by rw [tCut_size]; norm_num) hL

/-! ## 3. One round as a step circuit (MS-1's `StepA`, `q = 0`) -/

/-- A step row's own cells: the round's message words, nonce, next chain value, drawn cells. -/
structure RH (n : ℕ) (e : Fmt.Entry) (F : Type) where
  msg : Vector (Word F) n
  nonce : Word F
  next : Vector (Word F) 4
  drawn : DrawnCells e false F
deriving ProvableStruct

/-- The row of a shape: MS-1's `StepA` with the round cells as hints and no plan constants. -/
abbrev SA (sh : Shape) := StepA TCut (RH sh.n sh.e) 0

section Step

variable (lab : ℕ) (sh : Shape)

/-- The round message a step row pulls. -/
def roundMsgOf (a : Var (SA sh) (F P)) : Var (RoundMsg sh.n sh.e false) (F P) :=
  ⟨Expression.const (lab : F P), a.x.rc, a.x.rho, a.h.msg, a.h.nonce, a.h.next, a.h.drawn⟩

/-- **One round of shape `sh`**: `en` boolean (MS-1: a gated pull in a sub-circuit re-asserts it),
the counter's inverse, the round fact pulled when `en = 1`, the next value and counter out. -/
def stepMain (a : Var (SA sh) (F P)) : Circuit (F P) (Var TCut (F P)) := do
  assertZero (a.en * (a.en - 1))
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr (a.x.rc + 1)) : field (Witgen.FExpr (F P)))
  assertZero ((a.x.rc + 1) * z - 1)
  (roundChannel sh.n sh.e false sh.kd 0 sh.K).pullIf a.en (roundMsgOf lab sh a)
  return ⟨a.h.next, a.x.rc + 1⟩

instance stepElaborated : ElaboratedCircuit (F P) (SA sh) TCut (stepMain lab sh) := by
  elaborate_circuit

/-- The round fact of an enabled row. -/
def RoundAt (a : SA sh (F P)) : Prop :=
  RoundOK sh.kd 0 sh.K (⟨(lab : F P), a.x.rc, a.x.rho, a.h.msg, a.h.nonce, a.h.next, a.h.drawn⟩ :
    RoundMsg sh.n sh.e false (F P))

/-- The step's spec: on an enabled row the round fact; the counter does not wrap; the output. -/
def StepSpec (a : SA sh (F P)) (o : TCut (F P)) : Prop :=
  (a.en = 1 → RoundAt lab sh a) ∧ a.x.rc + 1 ≠ 0 ∧ o = ⟨a.h.next, a.x.rc + 1⟩

def step : GeneralFormalCircuit (F P) (SA sh) TCut where
  main := stepMain lab sh
  elaborated := stepElaborated lab sh
  Spec a o _ := StepSpec lab sh a o
  ProverAssumptions a _ _ := (a.en = 0 ∨ a.en = 1) ∧ a.x.rc + 1 ≠ 0 ∧ (a.en = 1 → RoundAt lab sh a)
  requirementsChannelsLawful := by
    intro input offset
    simp only [stepMain, circuit_norm, seval]
    intro env h
    exact (mul_eq_zero.mp h.1).imp id sub_eq_zero.mp
  soundness := by
    circuit_proof_start [stepMain, roundMsgOf, roundChannel, StepSpec, RoundAt]
    obtain ⟨hb, hz, hr⟩ := h_holds
    have hen : input_en = 0 ∨ input_en = 1 := (mul_eq_zero.mp hb).imp id sub_eq_zero.mp
    have hne : input_x_rc + 1 ≠ 0 := fun h0 => by
      rw [h0, zero_mul, zero_sub] at hz
      exact one_ne_zero (neg_eq_zero.mp hz)
    exact ⟨⟨hr, hne⟩, hen⟩
  completeness := by
    circuit_proof_start [stepMain, roundMsgOf, roundChannel, RoundAt]
    obtain ⟨hen, hne, hr⟩ := h_assumptions
    refine ⟨?_, ?_, hr⟩
    · rcases hen with h | h <;> rw [h] <;> ring
    · rw [h_env, mul_inv_cancel₀ hne, sub_self]

/-- The step's only channel is its round fact's. -/
theorem step_chans (name : String) (h : "round:" ++ sh.e.name ≠ name) :
    ∀ ch ∈ (step lab sh).channelsWithGuarantees ++ (step lab sh).channelsWithRequirements,
      ch.name ≠ name := by
  intro ch hch
  simp only [step, stepElaborated, circuit_norm] at hch
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hch
  try unfold ElaboratedCircuit.channelsWithGuarantees at hch
  try dsimp only at hch
  try simp [circuit_norm] at hch
  subst hch
  simpa [roundChannel, Channel.toRaw] using h

theorem step_req : (step lab sh).channelsWithRequirements = [] := rfl

/-- The step's guarantees: its round fact's channel. -/
theorem step_guar (ch : RawChannel (F P)) (h : ch ∈ (step lab sh).channelsWithGuarantees) :
    ch = (roundChannel sh.n sh.e false sh.kd 0 sh.K).toRaw := by
  simp only [step, stepElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h
  exact h

end Step

/-! ## 4. Its duty: one position of the place (MS-1's `PosDuty`) -/

/-- **The step's spec is one position of the place** (`PosDuty`, progress `linP cuts i 1`), at every
row whose plan check says the plan gives its shape there (`hAt`). -/
theorem stepDuty (lab : ℕ) (hlab : lab < P) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {N : ℕ} (cuts : Cuts (placeQ lab shapes plan) N) (i : Fin N) (n off : ℕ)
    (hoff : cuts.pos i.val = off) (s : Fin m) (At : ℕ → Vector (F P) 0 → Prop)
    (hAt : ∀ p aux, At p aux → ∃ a, plan[p]? = some (s, a)) :
    PosDuty (placeQ lab shapes plan) R.Rel At off (linP cuts i 1) n (step lab (shapes s)) := by
  rintro ⟨en, k, ⟨rho, rc⟩, ⟨msg, nonce, next, drawn⟩, aux⟩ o _ ⟨hr, hne, rfl⟩ hen hk1 _ hat s0 hs
  dsimp only at hr hne hen hk1 hat hs ⊢
  have hr' := hr hen
  simp only [RoundAt, RoundOK] at hr'
  obtain ⟨blocks, hq, -⟩ := hr'
  obtain ⟨a, hpl⟩ := hAt _ _ hat
  have hrc : (rc + 1).val = rc.val + 1 := by
    rw [ZMod.val_add, ZMod.val_one]
    apply Nat.mod_eq_of_lt
    by_contra hc
    have he : rc.val + 1 = P := by have := ZMod.val_lt rc; omega
    apply hne
    rw [← ZMod.natCast_zmod_val rc, show ((rc.val : ℕ) : F P) + 1 = ((rc.val + 1 : ℕ) : F P) by
      push_cast; rfl, he, ZMod.natCast_self]
  have hlv : ((lab : ℕ) : F P).val = lab := ZMod.val_cast_of_lt hlab
  rw [hlv] at hq
  change s0 = ⟨wordsBA (rho.toList.map wordOf), rc.val⟩ at hs
  subst hs
  refine Or.inl ⟨⟨wordsBA (next.toList.map wordOf), rc.val + 1⟩, ?_, ?_⟩
  · show _ = (⟨_, (rc + 1).val⟩ : TS)
    rw [hrc]
  · refine segment_one lab shapes plan _ _ (by simp only [linP]; omega) _ _
      (msg.toList.map wordOf, (wordOf nonce).toNat) ?_
    show (match plan[cuts.pos i.val + (k.val - 1) * 1]? with
      | some e => roundStep lab (shapes e.1) _ _
      | none => none) = _
    rw [hoff, Nat.mul_one, hpl]
    dsimp only [roundStep]
    rw [if_pos (by simp), hq]

/-! ## 5. The chunk kind -/

/-- The start and finish clauses: none (the place is inside the chain). -/
abbrev T3 (nP nO : ℕ) : PubIn nP nO (F P) → TCut (F P) → Prop := fun _ _ => True

/-- The VM's chain name and its plan table's name. -/
abbrev nm : String := "k3c"
abbrev tnm : String := "k3c:plan"

/-- The entry's hint cells: the chunk's first cut cells (hint table `k3in`, one row of 9). -/
def hcI (c : ℕ) : Cell (F P) := .witness (.hintGet "k3in" 9 (.const 0) ⟨c % 9, Nat.mod_lt _ (by norm_num)⟩)

def entryHint (_ : Var (Msg TCut) (F P)) : TCut (Cell (F P)) :=
  ⟨Vector.ofFn fun t => ⟨hcI (2 * t.val), hcI (2 * t.val + 1)⟩, hcI 8⟩

/-- Width of the step rows' hint table `k3r` for at most `mN` message words and `mD` drawn
elements per round: message `2 mN`, nonce 2, next 8, drawn `3 mD`. -/
def hW (mN mD : ℕ) : ℕ := 2 * mN + 10 + 3 * mD

theorem hW_pos (mN mD : ℕ) : 0 < hW mN mD := by unfold hW; omega

/-- A cell of `k3r`, row `k` = the chunk's step `k`. -/
def hcR (mN mD : ℕ) (row : Expression (F P)) (c : ℕ) : Cell (F P) :=
  .witness (.hintGet "k3r" (hW mN mD) (.val (.expr row)) ⟨c % hW mN mD, Nat.mod_lt _ (hW_pos mN mD)⟩)

def hWR (mN mD : ℕ) (row : Expression (F P)) (c : ℕ) : Word (Cell (F P)) :=
  ⟨hcR mN mD row c, hcR mN mD row (c + 1)⟩

/-- A step row's hint cells, from `k3r` (prover side only). -/
def stepHint (mN mD : ℕ) (sh : Shape) (m : Var (Msg TCut) (F P)) : RH sh.n sh.e (Cell (F P)) :=
  ⟨Vector.ofFn fun t => hWR mN mD m.k (2 * t.val), hWR mN mD m.k (2 * mN),
    Vector.ofFn fun t => hWR mN mD m.k (2 * mN + 2 + 2 * t.val),
    ⟨Vector.ofFn fun t => ⟨hcR mN mD m.k (2 * mN + 10 + 3 * t.val), hcR mN mD m.k (2 * mN + 11 + 3 * t.val),
        hcR mN mD m.k (2 * mN + 12 + 3 * t.val)⟩,
      Vector.ofFn fun _ => .witness (.const 0), Vector.ofFn fun _ => .witness (.const 0),
      Vector.ofFn fun t => absurd t.isLt (by simp [sealCount])⟩⟩

def padX : TCut (F P) := ⟨Vector.replicate 4 ⟨0, 0⟩, 0⟩

/-- A padding row's round cells: zeros (the round-fact pull is gated off, so no dummy round). -/
def zeroH (sh : Shape) : RH sh.n sh.e (F P) :=
  ⟨Vector.replicate _ ⟨0, 0⟩, ⟨0, 0⟩, Vector.replicate 4 ⟨0, 0⟩,
    ⟨Vector.replicate _ ⟨0, 0, 0⟩, Vector.replicate _ 0, Vector.replicate _ 0,
      Vector.ofFn fun t => absurd t.isLt (by simp [sealCount])⟩⟩

/-- The check's guarantees: its plan slice's channel. -/
theorem tab_guar {m : ℕ} (lo : ℕ) (slice : List (PlanE m 0)) (s : Fin m) (ch : RawChannel (F P))
    (h : ch ∈ (tableCirc tnm lo slice s).channelsWithGuarantees) :
    ch = (planL tnm slice).channel.toRaw := by
  simp only [tableCirc, tableElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h
  exact h

theorem tab_req {m : ℕ} (lo : ℕ) (slice : List (PlanE m 0)) (s : Fin m) :
    (tableCirc tnm lo slice s).channelsWithRequirements = [] := rfl

section Kind

variable {H : CutHashI} (G : CutDigest.Gadget H TCut) (hH : H.hash = stateHash)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ nm)
  (lab : ℕ) (hlab : lab < P) {m : ℕ} (hm : m < P) (shapes : Fin m → Shape) (plan : List (PlanE m 0))
  (hrn : ∀ s, "round:" ++ (shapes s).e.name ≠ nm)
  (hnames : ((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]).Nodup)
  (nP nO : ℕ) {N : ℕ} (cuts : Cuts (placeQ lab shapes plan) N) (i : Fin N) (n off : ℕ)
  (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n) (hpos : off + n + 2 < P)
  (mN mD : ℕ)

include hpos in
theorem hlo : off + (planSlice plan off (off + n)).length < P := by
  have := slice_length plan off (off + n)
  omega

/-- **The K3 place's multi-shape kind** (MS-1): chunk `i` = rounds `off … off + n - 1`, one row per
round (`linP cuts i 1`); the plan check reads the chunk's slice of the place's plan; the ends are
`Ends.progStd` with the cut-digest gadget `G` (the hash a parameter). -/
def kind : MKind nP nO R cuts sb (T3 nP nO) (T3 nP nO) i TCut R.Rel (linP cuts i 1) n nm m 0 where
  ends := Ends.progStd (cuts := cuts) (i := i) R G hsb hH (fun _ _ x => ⟨_, trivial, rfl⟩)
    (fun _ _ _ => trivial) (linP cuts i 1) n nm (by omega) (by simp [linP]) (by simp [linP, hlen, hoff]) hG entryHint
    ⟨0, padX⟩ ⟨0, padX, ()⟩
  mono := linP_mono cuts i n 1
  check := PlanCheck.table tnm off (planSlice plan off (off + n)) (hlo plan n off hpos) hm
  off := off
  hP := by omega
  hpos := by omega
  H s := RH (shapes s).n (shapes s).e
  tag s := (shapes s).e.name
  hnames := hnames
  step s := step lab (shapes s)
  stepA _ _ _ := trivial
  stepS s := stepDuty lab hlab shapes plan cuts i n off hoff s _ fun _ _ h => by
    obtain ⟨-, -, a, h1, -⟩ := tableAt_slice (plan := plan) (lo := off) (hi := off + n) h
    exact ⟨a, h1⟩
  stepN s := name_ok _ nm (step_chans lab (shapes s) nm (hrn s))
  checkN s := name_ok _ nm fun ch hch => by
    rcases List.mem_append.mp hch with h | h
    · rw [tab_guar off (planSlice plan off (off + n)) s ch h]
      exact (by decide : tnm ≠ nm)
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
  stepHint s := stepHint mN mD (shapes s)
  stepPad s := ⟨0, 0, padX, zeroH (shapes s), #v[]⟩

end Kind

/-! ## 6. The round-fact tables, as a list builder -/

/-- A shape the round-fact row (`Pilot.RoundFactD.row`, no work bits) can certify. -/
def Shape.Ok (sh : Shape) : Prop :=
  8 * sh.n + 32 < 2 ^ 64 ∧ sh.e.poss = 0 ∧ sh.e.trits = 0 ∧ sh.kd ≠ .seeds ∧ sh.kd ≠ .sealed ∧
    sh.e.drawNZ ≤ sh.e.drawE ∧ 3 * sh.e.drawE ≤ 4 * sh.K

instance (sh : Shape) : Decidable sh.Ok := by unfold Shape.Ok; infer_instance

/-- The round fact's channel of a shape, and its name. -/
abbrev rch (sh : Shape) : Channel (F P) (RoundMsg sh.n sh.e false) := roundChannel sh.n sh.e false sh.kd 0 sh.K

def rname (sh : Shape) : String := "round:" ++ sh.e.name

/-- **The round-fact row of a shape.** -/
def rrow (lab : ℕ) (hlab : lab < 2 ^ 48) (sh : Shape) (h : sh.Ok) :
    GeneralFormalCircuit (F P) (RoundFactD.RowIn sh.n) unit :=
  RoundFactD.row sh.n lab sh.kd 0 sh.K sh.e h.1 (Or.inl rfl) hlab (Or.inr rfl) h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

/-- A round row's cells, from the pulled round message. -/
def roundInputOf {n : ℕ} {e : Fmt.Entry} (m : Var (RoundMsg n e false) (F P)) :
    RoundFactD.RowIn n (Cell (F P)) :=
  ⟨Slice.cell m.r, m.rho.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    m.msg.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    ⟨Slice.cell m.nonce.lo, Slice.cell m.nonce.hi⟩, .multiplicity⟩

def rcomp (sh : Shape) (row : GeneralFormalCircuit (F P) (RoundFactD.RowIn sh.n) unit)
    (hrow : ∀ a d, row.Assumptions a d) : Component (F P) where
  circuit := row
  generation := .demand { trigger := .pull, channel := rch sh, input m := pure (roundInputOf m) }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

theorem rrow_guar (lab : ℕ) (hlab : lab < 2 ^ 48) (sh : Shape) (h : sh.Ok) (c : RawChannel (F P))
    (hc : c ∈ (rrow lab hlab sh h).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = Narrow.xChannel.toRaw ∨ c = Narrow.fChannel.toRaw := by
  revert hc
  simp only [rrow, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro hc
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hc
  try unfold ElaboratedCircuit.channelsWithGuarantees at hc
  try dsimp only at hc
  simp only [List.mem_flatten, List.mem_ofFn] at hc
  aesop

section Ens

variable {nP nO : ℕ} {balance : Balance (F P)}

/-- The hash chips have their channels finished. -/
def Chips (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) : Prop :=
  bytes.channel.toRaw ∈ ens.finished ∧ Narrow.xChannel.toRaw ∈ ens.finished ∧
    Narrow.fChannel.toRaw ∈ ens.finished

theorem Chips.mem {ens : SoundEnsemble (F P) (ChunkPub nP nO) balance} (h : Chips ens) {c : RawChannel (F P)}
    (hc : c = bytes.channel.toRaw ∨ c = Narrow.xChannel.toRaw ∨ c = Narrow.fChannel.toRaw) :
    c ∈ ens.finished := by
  rcases hc with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

/-- **A round-fact table on an ensemble**: its channel, its table, the channel finished. -/
def addR (lab : ℕ) (hlab : lab < 2 ^ 48) (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance)
    (hc : Chips ens) (sh : Shape) (hok : sh.Ok)
    (hfresh : rname sh ∉ ens.channels.map (·.name)) (hname : rname sh ∉ ens.tables.map (·.circuit.name)) :
    SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  (ens.addChannel (rch sh).toRaw hfresh).addTable (rcomp sh (rrow lab hlab sh hok) (fun _ _ => trivial))
    (fun c hc' => hc.mem (rrow_guar lab hlab sh hok c hc'))
    (fun c hc' => by
      have hc'' : c ∈ [(rch sh).toRaw] := hc'
      obtain rfl := List.mem_singleton.mp hc''
      refine ⟨List.mem_cons_self .., fun hf => hfresh ?_⟩
      exact List.mem_map.mpr ⟨_, ens.finished_subset hf, rfl⟩) hname
  |>.markFinished (rch sh).toRaw (List.mem_cons_self ..)

section AddR
variable (lab : ℕ) (hlab : lab < 2 ^ 48) (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance)
  (hc : Chips ens) (sh : Shape) (hok : sh.Ok) (hfresh : rname sh ∉ ens.channels.map (·.name))
  (hname : rname sh ∉ ens.tables.map (·.circuit.name))

theorem addR_finished : (addR lab hlab ens hc sh hok hfresh hname).finished = (rch sh).toRaw :: ens.finished := rfl
theorem addR_channels : (addR lab hlab ens hc sh hok hfresh hname).channels = (rch sh).toRaw :: ens.channels := rfl
theorem addR_tables : (addR lab hlab ens hc sh hok hfresh hname).tables =
    rcomp sh (rrow lab hlab sh hok) (fun _ _ => trivial) :: ens.tables := rfl
theorem addR_chips : Chips (addR lab hlab ens hc sh hok hfresh hname) :=
  ⟨List.mem_cons_of_mem _ hc.1, List.mem_cons_of_mem _ hc.2.1, List.mem_cons_of_mem _ hc.2.2⟩
end AddR

variable (lab : ℕ) (hlab : lab < 2 ^ 48) {m : ℕ} (shapes : Fin m → Shape) (hok : ∀ s, (shapes s).Ok)

/-- **The round-fact tables of a list of shapes** (MS-1 section 9.1's `addAux` for round facts):
one `addR` per shape, by recursion on the list. -/
def addRs : (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) → Chips ens → (ss : List (Fin m)) →
    (∀ s ∈ ss, rname (shapes s) ∉ ens.channels.map (·.name) ∧
      rname (shapes s) ∉ ens.tables.map (·.circuit.name)) →
    (ss.map fun s => rname (shapes s)).Nodup → SoundEnsemble (F P) (ChunkPub nP nO) balance
  | ens, _, [], _, _ => ens
  | ens, hc, s :: ss, hf, hnd =>
    addRs (addR lab hlab ens hc (shapes s) (hok s) (hf s (List.mem_cons_self ..)).1
        (hf s (List.mem_cons_self ..)).2)
      (addR_chips lab hlab ens hc (shapes s) (hok s) _ _) ss
      (fun s' hs' => by
        have hne : rname (shapes s') ≠ rname (shapes s) := fun h => (List.nodup_cons.mp hnd).1
          (List.mem_map.mpr ⟨s', hs', h⟩)
        refine ⟨?_, ?_⟩
        · rw [addR_channels, List.map_cons, List.mem_cons, not_or]
          exact ⟨hne, (hf s' (List.mem_cons_of_mem _ hs')).1⟩
        · rw [addR_tables, List.map_cons, List.mem_cons, not_or]
          exact ⟨hne, (hf s' (List.mem_cons_of_mem _ hs')).2⟩)
      (List.nodup_cons.mp hnd).2

theorem addRs_chips : ∀ (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) (hc : Chips ens) ss hf hnd,
    Chips (addRs lab hlab shapes hok ens hc ss hf hnd)
  | _, hc, [], _, _ => hc
  | _, _, _ :: ss, _, _ => by simp only [addRs]; exact addRs_chips _ _ ss _ _

theorem addRs_finished_sub : ∀ (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) (hc : Chips ens) ss hf hnd,
    ∀ c ∈ ens.finished, c ∈ (addRs lab hlab shapes hok ens hc ss hf hnd).finished
  | _, _, [], _, _, _, h => h
  | _, _, _ :: ss, _, _, _, h => by
    simp only [addRs]; exact addRs_finished_sub _ _ ss _ _ _ (List.mem_cons_of_mem _ h)

theorem addRs_finished : ∀ (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) (hc : Chips ens) ss hf hnd,
    ∀ s ∈ ss, (rch (shapes s)).toRaw ∈ (addRs lab hlab shapes hok ens hc ss hf hnd).finished
  | _, _, [], _, _, _, h => absurd h (List.not_mem_nil)
  | _, _, s :: ss, _, _, s', h => by
    simp only [addRs]
    rcases List.mem_cons.mp h with rfl | h
    · exact addRs_finished_sub lab hlab shapes hok _ _ ss _ _ _ (List.mem_cons_self ..)
    · exact addRs_finished _ _ ss _ _ s' h

theorem addRs_channels : ∀ (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) (hc : Chips ens) ss hf hnd,
    (addRs lab hlab shapes hok ens hc ss hf hnd).channels.map (·.name) =
      (ss.map fun s => rname (shapes s)).reverse ++ ens.channels.map (·.name)
  | _, _, [], _, _ => rfl
  | _, _, s :: ss, _, _ => by
    simp only [addRs]
    rw [addRs_channels _ _ ss _ _, addR_channels]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    try rfl

theorem addRs_tables : ∀ (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) (hc : Chips ens) ss hf hnd,
    (addRs lab hlab shapes hok ens hc ss hf hnd).tables.map (·.circuit.name) =
      (ss.map fun s => rname (shapes s)).reverse ++ ens.tables.map (·.circuit.name)
  | _, _, [], _, _ => rfl
  | _, _, s :: ss, _, _ => by
    simp only [addRs]
    rw [addRs_tables _ _ ss _ _, addR_tables]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    try rfl

theorem addRs_assum : ∀ (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) (hc : Chips ens) ss hf hnd,
    (∀ t ∈ ens.tables, ∀ input data, t.Assumptions input data) →
    ∀ t ∈ (addRs lab hlab shapes hok ens hc ss hf hnd).tables, ∀ input data, t.Assumptions input data
  | _, _, [], _, _, h => h
  | _, _, _ :: ss, _, _, h => by
    simp only [addRs]
    exact addRs_assum _ _ ss _ _ (fun t ht => by
      rw [addR_tables] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · intros; trivial
      · exact h t ht)

theorem addRs_finished_mem : ∀ (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance) (hc : Chips ens) ss hf hnd,
    ∀ c ∈ (addRs lab hlab shapes hok ens hc ss hf hnd).finished,
      c ∈ ens.finished ∨ ∃ s ∈ ss, c = (rch (shapes s)).toRaw
  | _, _, [], _, _, _, h => Or.inl h
  | _, _, s :: ss, _, _, c, h => by
    simp only [addRs] at h
    rcases addRs_finished_mem _ _ ss _ _ c h with h | ⟨s', hs', rfl⟩
    · rw [addR_finished] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨s, List.mem_cons_self .., rfl⟩
      · exact Or.inl h
    · exact Or.inr ⟨s', List.mem_cons_of_mem _ hs', rfl⟩

end Ens

/-! ## 7. The ensemble: chips, the plan slice, the round facts, the VM -/

section Ensemble

/-- The names of the base (plan slice and hash chips), tables and channels alike. -/
def baseNames : List String := [tnm, "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]

variable (nP nO : ℕ) (balance : Balance (F P)) {m : ℕ} (slice : List (PlanE m 0))

theorem base_tables : (ChipBase.base (ChunkPub nP nO) balance).tables =
    [Narrow.fComponent, Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] := rfl

/-- The hash chips and the chunk's plan slice. -/
def e0 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addLookup (planL tnm slice)
    (by
      rw [base_tables]
      simp [planL, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm]
      decide)
    (by simp [ChipBase.base_channels, planL, bytes, byteXor, Channel.toRaw, Lookup.channel, Narrow.xChannel,
      Narrow.fChannel, Narrow.gChannel]; decide)

theorem e0_finished : (e0 nP nO balance slice).finished =
    (planL tnm slice).channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl

theorem e0_chs : (e0 nP nO balance slice).channels.map (·.name) = baseNames := rfl

theorem e0_tbs : (e0 nP nO balance slice).tables.map (·.circuit.name) = baseNames := rfl

theorem e0_tables : (e0 nP nO balance slice).tables =
    [(planL tnm slice).component, Narrow.fComponent, Narrow.xComponent, Narrow.gComponent,
      byteXor.component, bytes.component] := rfl

theorem chips_e0 : Chips (e0 nP nO balance slice) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [e0_finished, ChipBase.base_finished] <;> simp

theorem e0_assum : ∀ t ∈ (e0 nP nO balance slice).tables, ∀ input data, t.Assumptions input data := by
  intro t ht
  rw [e0_tables] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> intros <;> trivial

variable (lab : ℕ) (hlab : lab < 2 ^ 48) (shapes : Fin m → Shape) (hok : ∀ s, (shapes s).Ok)
  (hR : ∀ s, rname (shapes s) ∉ nm :: baseNames)
  (hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange m).map fun s => rname (shapes s)).reverse ++ baseNames)).Nodup)

include hR in
theorem hRb (s : Fin m) : rname (shapes s) ∉ baseNames := fun h => hR s (List.mem_cons_of_mem _ h)

include hall in
theorem hrnd : ((List.finRange m).map fun s => rname (shapes s)).Nodup :=
  List.nodup_reverse.mp (List.nodup_append.mp (List.nodup_append.mp hall).2.1).1

include hall in
theorem hnm : ((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]).Nodup := (List.nodup_append.mp hall).1

/-- The base, the plan slice and one round-fact table per shape. -/
def eR : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addRs lab hlab shapes hok (e0 nP nO balance slice) (chips_e0 nP nO balance slice) (List.finRange m)
    (fun s _ => ⟨by rw [e0_chs]; exact hRb shapes hR s, by rw [e0_tbs]; exact hRb shapes hR s⟩)
    (hrnd shapes hall)

theorem eR_chs : (eR nP nO balance slice lab hlab shapes hok hR hall).channels.map (·.name) =
    ((List.finRange m).map fun s => rname (shapes s)).reverse ++ baseNames := by
  rw [eR, addRs_channels, e0_chs]

theorem eR_tbs : (eR nP nO balance slice lab hlab shapes hok hR hall).tables.map (·.circuit.name) =
    ((List.finRange m).map fun s => rname (shapes s)).reverse ++ baseNames := by
  rw [eR, addRs_tables, e0_tbs]

theorem eR_round (s : Fin m) : (rch (shapes s)).toRaw ∈ (eR nP nO balance slice lab hlab shapes hok hR hall).finished :=
  addRs_finished lab hlab shapes hok _ _ _ _ _ s (List.mem_finRange s)

theorem eR_plan : (planL tnm slice).channel.toRaw ∈ (eR nP nO balance slice lab hlab shapes hok hR hall).finished :=
  addRs_finished_sub lab hlab shapes hok _ _ _ _ _ _ (by rw [e0_finished]; exact List.mem_cons_self ..)

theorem eR_chips : Chips (eR nP nO balance slice lab hlab shapes hok hR hall) :=
  addRs_chips lab hlab shapes hok _ _ _ _ _

theorem eR_assum : ∀ t ∈ (eR nP nO balance slice lab hlab shapes hok hR hall).tables, ∀ input data,
    t.Assumptions input data :=
  addRs_assum lab hlab shapes hok _ _ _ _ _ (e0_assum nP nO balance slice)

/-- The chain's name is new. -/
theorem eR_fresh : nm ∉ (eR nP nO balance slice lab hlab shapes hok hR hall).channels.map (·.name) := by
  rw [eR_chs, List.mem_append, not_or]
  refine ⟨fun h => ?_, by decide⟩
  rw [List.mem_reverse, List.mem_map] at h
  obtain ⟨s, -, hs⟩ := h
  exact hR s (by rw [hs]; exact List.mem_cons_self ..)

end Ensemble

section Full

theorem std_entry_guar {Q : SeqSpec} (R : StateRelR Q.σ) {H : CutHashI} (G : CutDigest.Gadget H R.Cells)
    (ch : RawChannel (F P)) (h : ch ∈ (Std.entry R G).channelsWithGuarantees) :
    ch ∈ G.circuit.channelsWithGuarantees := by
  simpa [Std.entry, Std.entryMain, Std.entryElaborated, circuit_norm] using h

theorem std_exit_guar {Q : SeqSpec} (R : StateRelR Q.σ) {H : CutHashI} (G : CutDigest.Gadget H R.Cells)
    (ch : RawChannel (F P)) (h : ch ∈ (Std.exit R G).channelsWithGuarantees) :
    ch ∈ G.circuit.channelsWithGuarantees := by
  simpa [Std.exit, Std.exitMain, Std.exitElaborated, circuit_norm] using h

/-- The BLAKE2b cut digest's guarantees: only the `bytes`, `xor64` and `blake2b_f` channels. -/
theorem gChans {ch : RawChannel (F P)} (h : ch ∈ gad.circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw := by
  simp only [gad, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  rcases h with ⟨_, ⟨_, rfl⟩, hm⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
    subst hm
    exact Or.inl rfl
  · rcases h with rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | h
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | (subst h; exact Or.inl rfl)

theorem gN : ∀ ch ∈ gad.circuit.channelsWithGuarantees ++ gad.circuit.channelsWithRequirements, ch.name ≠ nm := by
  intro ch hch
  rcases List.mem_append.mp hch with h | h
  · rcases gChans h with rfl | rfl | rfl <;>
      simp [bytes, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel] <;> decide
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

variable (lab : ℕ) (hlab : lab < 2 ^ 48) {m : ℕ} (hm : m < P) (shapes : Fin m → Shape)
  (plan : List (PlanE m 0)) (hok : ∀ s, (shapes s).Ok)
  (hR : ∀ s, rname (shapes s) ∉ nm :: baseNames)
  (hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange m).map fun s => rname (shapes s)).reverse ++ baseNames)).Nodup)
  (nP nO : ℕ) {N : ℕ} (cuts : Cuts (placeQ lab shapes plan) N) (i : Fin N) (n off : ℕ)
  (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n) (hpos : off + n + 2 < P)
  (mN mD : ℕ) (balance : Balance (F P))

include hlab in
theorem hlabP : lab < P := lt_trans hlab (by rw [hPv]; norm_num)

include hR in
theorem hrn (s : Fin m) : "round:" ++ (shapes s).e.name ≠ nm := fun h =>
  hR s (by rw [rname, h]; exact List.mem_cons_self ..)

/-- **The kind at BLAKE2b.** -/
abbrev K := kind gad rfl gN lab (hlabP lab hlab) hm shapes plan (hrn shapes hR) (hnm shapes hall) nP nO cuts i n off
  hoff hlen hpos mN mD

/-- The VM tables' guarantees: the chain, the cut digest's, the plan slice's, the round facts'. -/
theorem tables_guar (t : Component (F P))
    (ht : t ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithGuarantees) :
    ch = (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw ∨
      ch ∈ gad.circuit.channelsWithGuarantees ∨
      ch = (planL tnm (planSlice plan off (off + n))).channel.toRaw ∨
      ∃ s, ch = (rch (shapes s)).toRaw := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · simp only [K, kind, Ends.progStd, Ends.prog, entryCompG, entryRowR, entryElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | exact Or.inl h
        | exact Or.inr (Or.inl (std_entry_guar (Q := placeQ lab shapes plan) K3Chunk.R gad ch h))
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_guar _ s ch h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (tab_guar off _ s ch h)))
    · exact Or.inr (Or.inr (Or.inr ⟨s, step_guar lab (shapes s) ch h⟩))
  · simp only [K, kind, Ends.progStd, Ends.prog, exitCompG, exitRowR, exitElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | exact Or.inl h
        | exact Or.inr (Or.inl (std_exit_guar (Q := placeQ lab shapes plan) K3Chunk.R gad ch h))

/-- The VM tables' requirements: only the chain. -/
theorem tables_req (t : Component (F P))
    (ht : t ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithRequirements) :
    ch = (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · have h' : ch ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw ::
        (ChunkVm.Std.entry (Q := placeQ lab shapes plan) K3Chunk.R gad).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_req _ s ch h with h | h | h
    · exact h
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
  · have h' : ch ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw ::
        (ChunkVm.Std.exit (Q := placeQ lab shapes plan) K3Chunk.R gad).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)

theorem ver_guar (ch : RawChannel (F P))
    (h : ch ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.verifier.channelsWithGuarantees) :
    ch = (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw := by
  simp [MKind.vm, vmL, K, kind, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

theorem ver_req (ch : RawChannel (F P))
    (h : ch ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.verifier.channelsWithRequirements) :
    ch = (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw := by
  simp [MKind.vm, vmL, K, kind, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

/-- The base under the VM. -/
abbrev E := eR nP nO balance (planSlice plan off (off + n)) lab hlab shapes hok hR hall

theorem notFin : (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw ∉
    (E lab hlab shapes plan hok hR hall nP nO n off balance).finished :=
  fun h => eR_fresh nP nO balance _ lab hlab shapes hok hR hall
    (List.mem_map.mpr ⟨_, (E lab hlab shapes plan hok hR hall nP nO n off balance).finished_subset h, rfl⟩)

/-- **The ensemble of chunk `i`**: chips, the plan slice, the round-fact tables, the VM. -/
def ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (E lab hlab shapes plan hok hR hall nP nO n off balance).addVm
    (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm
    (eR_fresh nP nO balance _ lab hlab shapes hok hR hall)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD ch hch]
        exact List.mem_cons_self ..
      · rcases tables_guar lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD t ht ch hch with
          h | h | h | ⟨s, h⟩
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ ((eR_chips nP nO balance _ lab hlab shapes hok hR hall).mem (gChans h))
        · rw [h]; exact List.mem_cons_of_mem _ (eR_plan nP nO balance _ lab hlab shapes hok hR hall)
        · rw [h]; exact List.mem_cons_of_mem _ (eR_round nP nO balance _ lab hlab shapes hok hR hall s))
    (by
      have key : ∀ ch, ch = (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw →
          ch ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.channel.toRaw ::
            (E lab hlab shapes plan hok hR hall nP nO n off balance).channels ∧
          ch ∉ (E lab hlab shapes plan hok hR hall nP nO n off balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin lab hlab hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance⟩
      exact ⟨fun ch hch => key ch (ver_req lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD ch hch),
        fun t ht ch hch => key ch (tables_req lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD t ht ch hch)⟩)
    (by
      rw [List.map_append, MKind.vm_tables, MKind.names_eq, eR_tbs]
      exact hall)

/-- **Ensemble soundness of the place chunk (MS-1)**: for any cut schedule of the place and its chunk
`i` (`n` rounds from position `off`), at every balance check the public tuple `(pub, digIn, digOut)`
meets `Compose.ChunkSpecR`: every chain state behind `digIn` reaches, by the place's rounds
`off … off + n − 1` (upstream's `queryW` at the plan's shapes), a state behind `digOut`, or BLAKE2b
collides. -/
theorem ensemble_soundness :
    (ens lab hlab hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance).ensemble.Soundness
      balance (fun _ _ => True) (ChunkSpecR R cuts sb (T3 nP nO) (T3 nP nO) i) :=
  (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).soundness
    (ens lab hlab hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance) rfl (by
      intro c hc
      have hc' : c ∈ (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm.tables ++
          (E lab hlab shapes plan hok hR hall nP nO n off balance).tables := hc
      rcases List.mem_append.mp hc' with h | h
      · exact (K lab hlab hm shapes plan hR hall nP nO cuts i n off hoff hlen hpos mN mD).vm_assumptions c h
      · exact eR_assum nP nO balance _ lab hlab shapes hok hR hall c h)

end Full

end FlashVerify.Lane.Lookup.K3Chunk
