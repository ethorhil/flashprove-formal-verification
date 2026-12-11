import FlashVerify.Pilot.ChunkVmStd
import Clean.Air.Lookup

/-!
# MS-1 spec (r2): multi-shape chunk kinds (a shape-indexed family of step tables plus a plan)

**Spec only** (docs/ms-1-spec.md). This file fixes the interface for the lead's Fable review. It
holds the structures a lane fills in, the generic pieces that are cheap to define, and the
statements of the generic theorems as `def … : Prop` (no `sorry`). `ChunkVm.lean` is not changed,
so `ChunkVm.Kind`, K7 and `ChunkVmEx` build exactly as before.

What a multi-shape kind is (`MKind`):
* **the ends** (`Ends`): the chain guarantee `G`, the entry and exit tables and the verifier, as an
  interface. `G` must be `ChunkVm.Reach` at the state messages (`hstate`); the end message is the
  variant's own. Two variants: `Ends.ofKind` (plain `ChunkVm`), and `ChunkVmPub` (lane/head
  34f0e1d, moving to `Pilot/ChunkVmPub.lean`): the verifier pulls `(n + 2, digOut, pv c)` and the
  finish is `FinZ m.x` (`PubGuar` mirrors its guarantee here, `pubGuar_state` proved). The cut
  digest stays a `CutHashI` parameter (`ChunkVm.Std` / `ChunkVmPub.Std`);
* `m` shapes, index `Fin m`. Shape `s` has its own hint cells `H s`, its own step circuit
  `step s : GeneralFormalCircuit (F P) (StepA C (H s) q) C` and its own table. Every shape shares
  the carried cells `C`. **The step sees the row's enable bit `en`**, so it can gate its own
  lookups, and padding rows need no valid dummy round; it also gets the position's `q` plan
  constants `aux` (HA-1: slot offset, form id, weight kind, sum index), as row cells;
* a **plan check** `PlanCheck m q`: a gated sub-circuit per shape on `(en, pos, aux)` that pins the
  row's constant cells, and the predicate `At s p aux` it certifies. `PlanCheck.free` is the
  trivial check. The planned check pulls from the chunk's **plan slice** table (`planL` over
  `plan[lo, hi)`, keyed globally: key `pos - lo`), shown by its `main` (`tableMain`);
* the generic step row `stepMainM` on the ends' chain: pull the state after `k - 1` steps,
  `k ∉ {0, n + 1, n + 2}`, the check at `pos = off + (k - 1) · w`, the shape's step, push;
* a lane proves per shape only **`PosDuty`**; `stepOK_of_posDuty` (proved) turns it into
  `ChunkVm.StepOK`.

Stated here: `PlanReadBackStmt`, `TableCheckStmt`, `SliceStmt`, `RowSoundStmt`, `RowCompleteStmt`,
`VmStmt`. Proved here: `stepOK_of_posDuty`, `posDuty_of_stepOK`, `pubGuar_state`,
`soundness_of_ends`, `MKind.soundness`, `Ends.ofKind`, `oneShape`, `ofKind`, `ofKind_*`.
-/

namespace FlashVerify.Lane.Layers.MS1

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## 1. The plan table (generic form of Lookup's K3-C `planL`) -/

/-- A plan row: a position and its code (shape index + 1; 0 past the end). -/
structure PlanRow (F : Type) where
  p : F
  c : F
deriving ProvableStruct

/-- The plan table's height: the plan's length, rounded up to a power of two. -/
def planHeight (len : ℕ) : UInt64 := (WitnessGeneration.nextPowerOfTwo len).toUInt64

def planRow {m : ℕ} (plan : List (Fin m)) (i : Witgen.U64Expr (F P)) : PlanRow (Witgen.FExpr (F P)) :=
  let codes := (plan.map fun s => ((s.val + 1 : ℕ) : F P)).toArray
  { p := i.toField, c := codes[i] }

/-- **The plan** as a fixed lookup table named `tname`: row `p` is `(p, plan[p] + 1)`, rows past the
end `(p, 0)`. One table per place (or per chunk slice, see the spec's cost notes). -/
def planL {m : ℕ} (tname : String) (plan : List (Fin m)) : Lookup (F P) PlanRow where
  name := tname
  height := planHeight plan.length
  row i := pure (planRow plan i)
  rowOf r := r.p.val
  Contains
  | { p, c } => ∃ i < planHeight plan.length, p = i.toNat ∧
      match plan[i.toNat]? with
      | some s => c = ((s.val + 1 : ℕ) : F P)
      | none => c = 0
  contains_iff value := by
    obtain ⟨p, c⟩ := value
    simp only [circuit_norm, planRow, PlanRow.mk.injEq, List.getElem?_map,
      Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
    cases plan[i.toNat]? <;> simp

/-- **Read-back (generic theorem, to prove; Lookup proved the `List ℕ` form, `plan_of_contains`)**:
a row `(p, s + 1)` in the table means `plan[p] = s`, when the plan is shorter than `P` and
`m < P`. -/
def PlanReadBackStmt (m : ℕ) : Prop :=
  ∀ (tname : String) (plan : List (Fin m)), plan.length < P → m < P →
    ∀ (p : ℕ) (s : Fin m), p < P →
      (planL tname plan).Contains ⟨((p : ℕ) : F P), ((s.val + 1 : ℕ) : F P)⟩ → plan[p]? = some s

/-! ## 2. The plan check: a gated sub-circuit per shape -/

/-- The plan check's input: the row's enable bit, the step's position and the row's `q` plan
constant cells (row cells, so the step reads them from its own input). -/
structure PosA (q : ℕ) (F : Type) where
  en : F
  pos : F
  aux : Vector F q
deriving ProvableStruct

/-- **A plan check for `m` shapes with `q` plan constants per position.** `circ s` runs on every
row of shape `s`'s table and outputs the position's `q` plan constants (HA-1's slot offset, form id,
weight kind, sum index, …: cells the plan lookup fixes); on an enabled row its spec certifies
`At s pos aux` ("the plan puts shape `s` at `pos`, with constants `aux`"). `route s pos` is the
witness generator's guard (which table answers the chain message at `pos`), prover side only. -/
structure PlanCheck (m q : ℕ) where
  At : Fin m → ℕ → Vector (F P) q → Prop
  circ : Fin m → GeneralFormalCircuit (F P) (PosA q) unit
  assume : ∀ s a d, (circ s).Assumptions a d
  sound : ∀ s a o d, (circ s).Spec a o d → a.en = 1 → At s a.pos.val a.aux
  route : Fin m → Expression (F P) → Witgen.BExpr (F P)
  auxCells : Expression (F P) → Vector (Cell (F P)) q

def noMain (_ : Var (PosA 0) (F P)) : Circuit (F P) Unit := pure ()

instance noElaborated : ElaboratedCircuit (F P) (PosA 0) unit noMain := by
  elaborate_circuit

/-- The empty check: no constraints, no interactions, no constants. -/
def noCheck : GeneralFormalCircuit (F P) (PosA 0) unit where
  main := noMain
  elaborated := noElaborated
  Spec _ _ _ := True
  soundness := by
    circuit_proof_start [noMain]
  completeness := by
    circuit_proof_start [noMain]

/-- **The free check** (one-shape kinds, or shapes legal at every position): `At` is `True`. -/
def PlanCheck.free (m : ℕ) : PlanCheck m 0 where
  At _ _ _ := True
  circ _ := noCheck
  assume _ _ _ := trivial
  sound _ _ _ _ _ _ := trivial
  route _ _ := .true
  auxCells _ := #v[]

/-- **The planned check's main** (`q = 0` shown; with `q` constants it pulls `(key, s + 1, aux)`
from a `2 + q`-column table, `aux` being the row's cells): a pull from the chunk's plan-slice table
`planL tname slice` (`slice = plan[lo, hi)`) of `(pos - lo, s + 1)`, gated by `en`. The key is the
global position less the slice's start, a linear expression; the MS-1 implementation wraps it as
`PlanCheck.table tname lo slice`, with `At := tableAt lo slice`. -/
def tableMain {m : ℕ} (tname : String) (lo : ℕ) (slice : List (Fin m)) (s : Fin m)
    (a : Var (PosA 0) (F P)) : Circuit (F P) Unit :=
  (planL tname slice).channel.pullIf a.en
    ⟨a.pos - Expression.const ((lo : ℕ) : F P), Expression.const ((s.val + 1 : ℕ) : F P)⟩

/-- The planned check's `At`, globally keyed: position `p` is in the slice and the slice gives `s`. -/
def tableAt {m : ℕ} (lo : ℕ) (slice : List (Fin m)) (s : Fin m) (p : ℕ) (_ : Vector (F P) 0) : Prop :=
  lo ≤ p ∧ slice[p - lo]? = some s

/-- **The chunk's slice of the place's plan**: positions `[lo, hi)`. -/
def planSlice {m : ℕ} (plan : List (Fin m)) (lo hi : ℕ) : List (Fin m) := (plan.drop lo).take (hi - lo)

/-- **Slice read-back (generic, to prove; two `List` lemmas)**: inside the slice, the slice gives
the place's plan. -/
def SliceStmt (m : ℕ) : Prop :=
  ∀ (plan : List (Fin m)) (lo hi p : ℕ), lo ≤ p → p < hi →
    (planSlice plan lo hi)[p - lo]? = plan[p]?

/-- **The planned check exists (generic, to build)**: a `PlanCheck` whose circuits are
`tableMain`, whose `At` is `tableAt lo slice`. Soundness: `PlanReadBackStmt` on the key
`pos - lo` (below `P` since `lo ≤ pos < P`). -/
def TableCheckStmt (m : ℕ) : Prop :=
  ∀ (tname : String) (lo : ℕ) (slice : List (Fin m)), slice.length < P → m < P →
    ∃ pc : PlanCheck m 0, pc.At = tableAt lo slice ∧ ∀ s, (pc.circ s).main = tableMain tname lo slice s

/-! ## 3. The step's input and the per-shape duty -/

/-- **A shape's row, and its step's input**: enable bit, counter, carried cells, the shape's hint
cells, and the position's `q` plan constants (row cells; the plan check pins them). -/
structure StepA (C H : TypeMap) (q : ℕ) (F : Type) where
  en : F
  k : F
  x : C F
  h : H F
  aux : Vector F q
deriving ProvableStruct

section Duty

variable (Q : SeqSpec) {C : TypeMap} [ProvableType C] (RC : C (F P) → Q.σ → Prop) {q : ℕ}
  (At : ℕ → Vector (F P) q → Prop) (off w n : ℕ) {H : TypeMap} [ProvableType H]

/-- **What a lane proves for each shape** (position form): on an enabled row, step `k`
(`1 ≤ k ≤ n`) sits at position `pos = off + (k - 1) · w`; where `At pos aux` holds (the plan gives
this shape, with these constants), the step carries every state `x` represents by `Q.Segment pos (pos + w)` to one the output
represents, or a collision. -/
def PosDuty (step : GeneralFormalCircuit (F P) (StepA C H q) C) : Prop :=
  ∀ a o d, step.Spec a o d → a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ n →
    At (off + (a.k.val - 1) * w) a.aux → ∀ s, RC a.x s →
      (∃ s', RC o s' ∧ Q.Segment (off + (a.k.val - 1) * w) (off + (a.k.val - 1) * w + w) s s') ∨
        HashCollision

theorem pos_succ (k : ℕ) (hk : 1 ≤ k) : off + (k - 1) * w + w = off + k * w := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

variable {Q RC At off w n}
variable {N : ℕ} (cuts : Cuts Q N) (i : Fin N)

/-- **Generic (proved)**: the position duty gives `ChunkVm.StepOK` at chunk `i` starting at `off`,
on an enabled row whose position the check certified. -/
theorem stepOK_of_posDuty (hoff : cuts.pos i.val = off) {step : GeneralFormalCircuit (F P) (StepA C H q) C}
    (hd : PosDuty Q RC At off w n step) (a : StepA C H q (F P)) (o : C (F P)) (d : ProverData (F P))
    (hs : step.Spec a o d) (hen : a.en = 1) (hat : At (off + (a.k.val - 1) * w) a.aux) :
    StepOK cuts i RC w n a.k.val a.x o := by
  unfold StepOK
  intro hk1 hkn s hx
  rw [hoff]
  rcases hd a o d hs hen hk1 hkn hat s hx with ⟨s', h1, h2⟩ | hc
  · exact Or.inl ⟨s', h1, by rw [← pos_succ off w _ hk1]; exact h2⟩
  · exact Or.inr hc

/-- **Generic (proved)**: conversely a `StepOK` duty for every row (the one-shape `Kind`'s) is a
position duty for any `At`, at `off = cuts.pos i`. -/
theorem posDuty_of_stepOK (hoff : cuts.pos i.val = off) {step : GeneralFormalCircuit (F P) (StepA C H q) C}
    (h : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o) :
    PosDuty Q RC At off w n step := by
  intro a o d hs _ hk1 hkn _ s hx
  have h' := h a o d hs hk1 hkn s hx
  rw [hoff] at h'
  rcases h' with ⟨s', h1, h2⟩ | hc
  · exact Or.inl ⟨s', h1, by rw [pos_succ off w _ hk1]; exact h2⟩
  · exact Or.inr hc

end Duty

/-! ## 4. The ends: chain guarantee, entry, exit, verifier (plain or public-view) -/

section EndsSec

variable {nP nO : ℕ} {C : TypeMap} [ProvableType C]

/-- The chain channel of a chain guarantee `G` (as `ChunkVm.chain` and `ChunkVmPub.chain`). -/
def chainOf (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop) (name : String) : Channel (F P) (Msg C) where
  name := name
  Guarantees m data := G (data.getPublicInput (ChunkPub nP nO)) m

/-- What `VmTables.tables_channel` asks of one table on channel `ch` (Lookup's `ChainOK`). -/
def ChainOK (ch : Channel (F P) (Msg C)) (t : Component (F P)) : Prop :=
  ∃ enabled : Expression (F P), ∃ pull push : Var (Msg C) (F P),
    ⟨ch, [(ch.pulledIf enabled pull).toRaw, (ch.pushedIf enabled push).toRaw]⟩ ∈
      t.circuit.exposedChannels t.rowInputVar t.rowOffset ∧
    ∀ env, ConstraintsHold.Shallow env t.rowOperations →
      Expression.eval env enabled = 0 ∨ Expression.eval env enabled = 1

end EndsSec

/-- **The ends of a chunk kind** (an interface): the chain guarantee `G`, which is `Reach` at every
state message (`hstate`; the begin and end messages are the variant's), the entry and exit tables
on its chain, and the verifier, whose spec is `ChunkSpecR … Finish`. Mixed shapes do not touch
them. `Ends.ofKind` (plain `ChunkVm`); `Ends.ofPubKind` (`ChunkVmPub`, built once
`Pilot/ChunkVmPub.lean` is on main: `G := ChunkVmPub.Guar … FinZ …`, `hstate` by its `guar_state`,
the rest from `K.vm`, the same lines as `ofKind`). -/
structure Ends (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (C : TypeMap) [ProvableType C] (RC : C (F P) → Q.σ → Prop) (w n : ℕ) (name : String) where
  G : ChunkPub nP nO (F P) → Msg C (F P) → Prop
  hstate : ∀ (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P)) (x : C (F P)), j ≤ n →
    (G c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔ Reach R cuts sb Start i RC w c j x)
  entryC : Component (F P)
  exitC : Component (F P)
  entryOK : ChainOK (chainOf G name) entryC
  exitOK : ChainOK (chainOf G name) exitC
  verifier : Verifier.Program (F P) (ChunkPub nP nO)
  verSpec : ∀ c d, verifier.Spec c d → ChunkSpecR R cuts sb Start Finish i c
  verChan : ∃ m1 m2, verifier.circuitOperations.interactionsWith (chainOf G name).toRaw =
    [((chainOf G name).pulled m1).toRaw, ((chainOf G name).pushed m2).toRaw]
  verReq : ∀ data : ProverData (F P),
    _root_.Operations.ChannelRequirements (chainOf G name).toRaw data.publicEnvironment
      verifier.circuitOperations

/-- **The plain `ChunkVm.Kind`'s ends** (K7 before K7-1b, `ChunkVmEx`). -/
def Ends.ofKind {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {w n : ℕ} {name : String}
    (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    Ends nP nO R cuts sb Start Finish i C RC w n name where
  G := Guar R cuts sb Start Finish i RC w n
  hstate c j d x hj := guar_state K.hP c j hj d x
  entryC := K.entryC
  exitC := K.exitC
  entryOK := by
    have hK := K.vm.tables_channel
    simp only [Kind.vm, List.forall_cons, List.Forall] at hK
    exact hK.1
  exitOK := by
    have hK := K.vm.tables_channel
    simp only [Kind.vm, List.forall_cons, List.Forall] at hK
    exact hK.2.2
  verifier := K.vm.verifier
  verSpec _ _ h := h
  verChan := K.vm.verifier_channel
  verReq := K.vm.verifier_requirements

section PubSec

variable {nP nO : ℕ} {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop) {C : TypeMap}
  (FinZ : C (F P) → R.Cells (F P) → Prop) (i : Fin N) (RC : C (F P) → Q.σ → Prop) (w n : ℕ)

/-- **The public-view chain guarantee** (mirror of `Lane.Head.ChunkVmPub.Guar` at 34f0e1d, until
`Pilot/ChunkVmPub.lean` lands; then this is replaced by the import): as `ChunkVm.Guar`, except
that the end message's finish is `FinZ m.x` (the verifier pulls `(n + 2, digOut, pv c)`). -/
def PubGuar (c : ChunkPub nP nO (F P)) (m : Msg C (F P)) : Prop :=
  if m.k.val = 0 then m.d = c.digIn
  else if m.k.val ≤ n + 1 then Reach R cuts sb Start i RC w c (m.k.val - 1) m.x
  else if m.k.val = n + 2 then
    ChunkSpecR R cuts sb Start (fun _ y => FinZ m.x y) i ⟨c.pub, c.digIn, m.d⟩
  else False

variable {R cuts sb Start FinZ i RC w n}

/-- The public-view guarantee is `Reach` at the state messages, so it can carry the shape rows
(`Ends.hstate`). -/
theorem pubGuar_state (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P))
    (x : C (F P)) (hj : j ≤ n) :
    PubGuar R cuts sb Start FinZ i RC w n c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔
      Reach R cuts sb Start i RC w c j x := by
  have hv : (((j + 1 : ℕ) : F P)).val = j + 1 := ZMod.val_cast_of_lt (by omega)
  simp only [PubGuar, hv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
    show j + 1 ≤ n + 1 by omega, if_true]

end PubSec

/-! ## 5. The multi-shape kind: what a lane fills in -/

/-- **A multi-shape chunk kind** with `m` shapes. -/
structure MKind (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (C : TypeMap) [ProvableType C] (RC : C (F P) → Q.σ → Prop) (w n : ℕ) (name : String) (m q : ℕ) where
  /-- the chain guarantee, entry, exit, verifier (plain or public-view) -/
  ends : Ends nP nO R cuts sb Start Finish i C RC w n name
  /-- the plan check (`PlanCheck.free`, or the plan table) -/
  check : PlanCheck m q
  /-- the chunk's first position, as a constant of the circuit -/
  off : ℕ
  hoff : cuts.pos i.val = off
  hP : n + 2 < P
  hpos : off + n * w < P
  hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w
  /-- per shape: hint cells, table-name tag, step circuit, duty, channel freshness, hints, padding -/
  H : Fin m → TypeMap
  [iH : ∀ s, ProvableType (H s)]
  tag : Fin m → String
  hnames : (ends.entryC.circuit.name :: (List.ofFn fun s => name ++ ":step:" ++ tag s) ++
    [ends.exitC.circuit.name]).Nodup
  step : (s : Fin m) → GeneralFormalCircuit (F P) (StepA C (H s) q) C
  stepA : ∀ s a d, (step s).Assumptions a d
  stepS : ∀ s, PosDuty Q RC (check.At s) off w n (step s)
  stepN : ∀ s off' a, ∀ ia ∈ FlatOperation.interactions ((step s).toSubcircuit off' a).ops.toFlat,
    ia.channel.name ≠ name
  checkN : ∀ s off' a,
    ∀ ia ∈ FlatOperation.interactions ((check.circ s).toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name
  stepHint : (s : Fin m) → Var (Msg C) (F P) → H s (Cell (F P))
  stepPad : (s : Fin m) → StepA C (H s) q (F P)

attribute [instance] MKind.iH

/-! ## 6. The generic step row -/

section Rows

variable {nP nO : ℕ} {C : TypeMap} [ProvableType C] (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop)
  (w n : ℕ) (name : String) (off : ℕ) {H : TypeMap} [ProvableType H] {q : ℕ}
  (check : GeneralFormalCircuit (F P) (PosA q) unit) (step : GeneralFormalCircuit (F P) (StepA C H q) C)

/-- The position of step `k`: `off + (k - 1) · w` (a linear expression, no cells). -/
def posOf (k : Expression (F P)) : Expression (F P) :=
  Expression.const ((off : ℕ) : F P) + (k - 1) * Expression.const ((w : ℕ) : F P)

/-- **The step row of one shape**, on the ends' chain `chainOf G name`: `ChunkVm.stepMain` plus the
plan check, and the step sees the whole row (so `en` and the plan constants). -/
def stepMainM (r : Var (StepA C H q) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (chainOf G name).pullIf r.en ⟨r.k, zeroD, r.x⟩
  let a ← witness (.ite (r.k =? 0) 0 r.k⁻¹)
  assertZero (r.en * (r.k * a - 1))
  let b ← witness (.ite ((r.k - ((n + 1 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 1 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 1 : ℕ) : F P)) * b - 1))
  let c ← witness (.ite ((r.k - ((n + 2 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 2 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 2 : ℕ) : F P)) * c - 1))
  let _u ← check ⟨r.en, posOf w off r.k, r.aux⟩
  let x' ← step r
  (chainOf G name).pushIf r.en ⟨r.k + 1, zeroD, x'⟩

instance stepElaboratedM : ElaboratedCircuit (F P) (StepA C H q) unit
    (stepMainM G w n name off check step) := by
  elaborate_circuit

section Stmt

variable {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
  (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N) (RC : C (F P) → Q.σ → Prop)

/-- **Row soundness (generic theorem, to prove; the proof is `ChunkVm.stepSoundness` with
`hstate` for `guar_state`, plus `stepOK_of_posDuty`)**: for any chain guarantee that is `Reach` at
the state messages, given the check's and the step's soundness facts, the row is sound with trivial
spec (its pushed state meets `G`). -/
def RowSoundStmt : Prop :=
  ∀ (_ : n + 2 < P) (_ : cuts.pos i.val = off) (_ : off + n * w < P)
    (_ : ∀ (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P)) (x : C (F P)), j ≤ n →
      (G c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔ Reach R cuts sb Start i RC w c j x))
    (At : ℕ → Vector (F P) q → Prop)
    (_ : ∀ a d, check.Assumptions a d) (_ : ∀ a o d, check.Spec a o d → a.en = 1 → At a.pos.val a.aux)
    (_ : ∀ a d, step.Assumptions a d) (_ : PosDuty Q RC At off w n step),
    GeneralFormalCircuit.Soundness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G w n name off check step) (fun _ _ => True) (fun _ _ _ => True)

/-- What an honest row of one shape needs: the check's and the step's prover assumptions, and
padding (`en = 0`; anything that meets the step's own ungated constraints) or a real state
(`1 ≤ k ≤ n`, its guarantee). -/
def StepHonestM (r : StepA C H q (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  check.ProverAssumptions ⟨r.en, ((off : ℕ) : F P) + (r.k - 1) * ((w : ℕ) : F P), r.aux⟩ data hint ∧
  step.ProverAssumptions r data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ 1 ≤ r.k.val ∧ r.k.val ≤ n ∧
    G (data.getPublicInput (ChunkPub nP nO)) ⟨r.k, Vector.replicate 32 0, r.x⟩))

/-- **Row completeness (generic theorem, to prove)**: as `ChunkVm.stepCompleteness`. -/
def RowCompleteStmt : Prop :=
  n + 2 < P →
    GeneralFormalCircuit.Completeness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G w n name off check step)
      (StepHonestM G w n off check step) (fun _ _ _ => True)

end Stmt

end Rows

/-! ## 7. The VM and its soundness -/

section VM

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {w n : ℕ} {name : String} {m q : ℕ}

/-- **The VM (generic construction, to build)**: chain `chainOf K.ends.G name`, tables
`[ends.entryC] ++ List.ofFn (shape s's step table) ++ [ends.exitC]` (names as in `hnames`), the
verifier `ends.verifier`. Each step table is `stepMainM` (sound by `RowSoundStmt`) with a demand
component whose guard adds `K.check.route s (posOf m.k)`; `tables_channel` holds for every row of
this form (one lemma, Lookup's `stepCompJ_ok`) and for the ends by `entryOK`/`exitOK`. -/
def VmStmt (K : MKind nP nO R cuts sb Start Finish i C RC w n name m q) : Prop :=
  ∃ vm : VmTables (F P) (ChunkPub nP nO),
    vm.channel.name = name ∧
    vm.tables.map (·.circuit.name) = K.ends.entryC.circuit.name ::
      (List.ofFn fun s => name ++ ":step:" ++ K.tag s) ++ [K.ends.exitC.circuit.name] ∧
    vm.verifier = K.ends.verifier

/-- **Ensemble soundness (generic, proved)**: any sound VM ensemble whose verifier is the ends'
verifier, with assumption-free components, gives `ChunkSpecR` for chunk `i`. It needs no fact about
the tables: all of the shapes' soundness is in building the VM (`VmStmt`, `RowSoundStmt`). As
`ChunkVm.Kind.soundness`, for both variants. -/
theorem soundness_of_ends (E : Ends nP nO R cuts sb Start Finish i C RC w n name)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = E.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i) :=
  (ens.toFormal (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i)
    (fun _ _ _ => hA) (fun witness _ hs => by
      simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hs
      rw [show ens.ensemble.verifier = E.verifier from hv] at hs
      exact E.verSpec _ _ hs)).soundness

/-- `MKind.soundness`: the same, at the kind's ends. -/
theorem MKind.soundness (K : MKind nP nO R cuts sb Start Finish i C RC w n name m q)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = K.ends.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i) :=
  soundness_of_ends K.ends ens hv hA

end VM

/-! ## 8. The one-shape embedding -/

section Embed

variable {C H : TypeMap} [ProvableType C] [ProvableType H] {q : ℕ}

def liftMain (step : GeneralFormalCircuit (F P) (KX C H) C) (r : Var (StepA C H q) (F P)) :
    Circuit (F P) (Var C (F P)) :=
  step ⟨r.k, r.x, r.h⟩

instance liftElaborated (step : GeneralFormalCircuit (F P) (KX C H) C) :
    ElaboratedCircuit (F P) (StepA C H q) C (liftMain (q := q) step) := by
  elaborate_circuit

/-- **A one-shape step, lifted**: the `Kind`'s step on `(k, x, h)`, ignoring `en` and `aux`. -/
def liftKX (step : GeneralFormalCircuit (F P) (KX C H) C) : GeneralFormalCircuit (F P) (StepA C H q) C where
  main := liftMain step
  elaborated := liftElaborated step
  Assumptions r d := step.Assumptions ⟨r.k, r.x, r.h⟩ d
  Spec r o d := step.Spec ⟨r.k, r.x, r.h⟩ o d
  ProverAssumptions r d hint := step.ProverAssumptions ⟨r.k, r.x, r.h⟩ d hint
  ProverSpec r o hint := step.ProverSpec ⟨r.k, r.x, r.h⟩ o hint
  channelsWithRequirements := step.channelsWithRequirements
  soundness := by
    circuit_proof_start [liftMain]
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩
  completeness := by
    circuit_proof_start [liftMain]
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {RC : C (F P) → Q.σ → Prop} {w n : ℕ} {name : String}

/-- **A one-shape kind on any ends** (`m = 1`, the free check, `off = cuts.pos i`): the ends (plain
or public-view), the old `KX` step lifted, its `StepOK` duty. `ofKind` is this at
`Ends.ofKind K`; `ofPubKind` (K7 after K7-1b, K1, the front) is this at `Ends.ofPubKind K`, the
same one line. `hpos`: positions below `P` (trivial for one-shape kinds); `hN`: the lifted step's
channel freshness (a `simp` from the kind's `stepN`, a hypothesis in the spec); `hnames`: the three
table names differ (`by simp` at a concrete kind). -/
def oneShape (E : Ends nP nO R cuts sb Start Finish i C RC w n name)
    (step : GeneralFormalCircuit (F P) (KX C H) C) (hP : n + 2 < P)
    (hpos : cuts.pos i.val + n * w < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    (stepA : ∀ a d, step.Assumptions a d)
    (stepS : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o)
    (hN : ∀ off' a,
      ∀ ia ∈ FlatOperation.interactions ((liftKX (q := 0) step).toSubcircuit off' a).ops.toFlat,
        ia.channel.name ≠ name)
    (hnames : (E.entryC.circuit.name :: (List.ofFn fun _ : Fin 1 => name ++ ":step:" ++ "") ++
      [E.exitC.circuit.name]).Nodup)
    (stepHint : Var (Msg C) (F P) → H (Cell (F P))) (stepPad : StepIn C H (F P)) :
    MKind nP nO R cuts sb Start Finish i C RC w n name 1 0 where
  ends := E
  check := PlanCheck.free 1
  off := cuts.pos i.val
  hoff := rfl
  hP := hP
  hpos := hpos
  hlen := hlen
  H _ := H
  tag _ := ""
  hnames := hnames
  step _ := liftKX step
  stepA _ a d := stepA ⟨a.k, a.x, a.h⟩ d
  stepS _ := posDuty_of_stepOK cuts i rfl fun a o d hs => stepS ⟨a.k, a.x, a.h⟩ o d hs
  stepN _ := hN
  checkN _ := name_ok noCheck name (by
    intro ch hch
    simp only [noCheck, noElaborated, circuit_norm] at hch
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hch
    try unfold ElaboratedCircuit.channelsWithGuarantees at hch
    try dsimp only at hch
    try simp [circuit_norm] at hch)
  stepHint _ := stepHint
  stepPad _ := ⟨stepPad.en, stepPad.k, stepPad.x, stepPad.h, #v[]⟩

/-- **The plain one-shape `Kind` as an `MKind`.** -/
def ofKind (K : Kind nP nO R cuts sb Start Finish i C RC w n name)
    (hpos : cuts.pos i.val + n * w < P)
    (hN : ∀ off' a,
      ∀ ia ∈ FlatOperation.interactions ((liftKX (q := 0) K.step).toSubcircuit off' a).ops.toFlat,
        ia.channel.name ≠ name)
    (hnames : ((Ends.ofKind K).entryC.circuit.name ::
      (List.ofFn fun _ : Fin 1 => name ++ ":step:" ++ "") ++ [(Ends.ofKind K).exitC.circuit.name]).Nodup) :
    MKind nP nO R cuts sb Start Finish i C RC w n name 1 0 :=
  oneShape (Ends.ofKind K) K.step K.hP hpos K.hlen K.stepA K.stepS hN hnames K.stepHint K.stepPad

/-- The embedding keeps the step: shape 0's step is the `Kind`'s, on `(k, x, h)`. -/
theorem ofKind_step (K : Kind nP nO R cuts sb Start Finish i C RC w n name) (hpos hN hnames) :
    ((ofKind K hpos hN hnames).step 0).Spec = fun r o d => K.step.Spec ⟨r.k, r.x, r.h⟩ o d := rfl

/-- The embedding keeps the verifier, so `MKind.soundness` at `ofKind K` is `Kind.soundness`. -/
theorem ofKind_verifier (K : Kind nP nO R cuts sb Start Finish i C RC w n name) (hpos hN hnames) :
    (ofKind K hpos hN hnames).ends.verifier = K.vm.verifier := rfl

/-- The embedding's chain is the `Kind`'s chain. -/
theorem ofKind_chain (K : Kind nP nO R cuts sb Start Finish i C RC w n name) (hpos hN hnames) :
    chainOf (ofKind K hpos hN hnames).ends.G name = chain nP nO R cuts sb Start Finish i RC w n name :=
  rfl

end Embed

/-! ## 9. The chunk cap with mixed shapes (schedule facts, decidable on the stored plan) -/

/-- The cost (compressions) of positions `[a, b)` of a plan, shape `s` costing `cost s`. -/
def planCost {m : ℕ} (cost : Fin m → ℕ) (plan : List (Fin m)) (a b : ℕ) : ℕ :=
  (((plan.drop a).take (b - a)).map cost).sum

/-- Rows of shape `s` in positions `[a, b)`: the height of shape `s`'s table before padding. -/
def planCount {m : ℕ} (plan : List (Fin m)) (s : Fin m) (a b : ℕ) : ℕ :=
  ((plan.drop a).take (b - a)).count s

/-- **A chunk fits the cap** (CS-0: `cap` a parameter, never a literal in a theorem): its
positions' costs plus its two cut digests and its blobs (`ends`) are at most `cap`. Checked by
`decide` on the stored plan and the census costs, never by unrolling. -/
def ChunkFits {m : ℕ} {Q : SeqSpec} {N : ℕ} (cuts : Cuts Q N) (i : Fin N) (cost : Fin m → ℕ)
    (plan : List (Fin m)) (ends cap : ℕ) : Prop :=
  planCost cost plan (cuts.pos i.val) (cuts.pos (i.val + 1)) + ends ≤ cap

instance {m : ℕ} {Q : SeqSpec} {N : ℕ} (cuts : Cuts Q N) (i : Fin N) (cost : Fin m → ℕ)
    (plan : List (Fin m)) (ends cap : ℕ) : Decidable (ChunkFits cuts i cost plan ends cap) := by
  unfold ChunkFits
  infer_instance

/-- `planCost` by `decide` on a stored plan with per-shape costs (a toy: shapes cost 3 and 5). -/
example : planCost (fun s : Fin 2 => [3, 5].getD s.val 0) [0, 1, 1, 0] 1 4 = 13 := by decide

end FlashVerify.Lane.Layers.MS1
