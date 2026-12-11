import FlashVerify.Arm.Step

/-!
# The arm's step with the per-proof context in the STATE (`armStepR`; BCtx split, ruling 134)

`Arm.BCtx` (`Arm/Step.lean`) bundles what the arm's step reads beside the block: the vertex
configuration `cfg` and the leaf salt length `saltB` (fixed by the configuration and the plan), but
also this chain's run value `run`, the `statement` and the `taken` trees (the sender's run value
and root). Those three are **per proof**: the run value is made from 32 random bytes of the proof
file (or, for the shared chain, the binding tree's root), the statement holds per-commitment items
(chain 1) or two per-proof seals (chain 3), and a taken tree's root is a prover commitment.

Every `SeqSpec` (and every duty, mid frame and chunk-local sequence) is bound before `∀ pub` in
`JoinB.mainStatementB_ofList` (`Contract/LaneBnd.lean`). So **a per-proof field may not be a Lean
argument of a sequence's step**: it must live in the state, set once by the chunk that reads it.
That is this file's split (design of record: `docs/lane-notes/export-cut-bctx-split.md` on
`export-cut-353`, ruling 118; trace, ruling 123):

* **`BCfg`** (static): `cfg`, `saltB`. Each field is an INSTANTIATION OBLIGATION (configuration
  R4.9, plan R4.3); it may be a family parameter only if instantiated from public data.
* **`RunCtx`** (per proof, carried in the state): `run`, `statement`, `taken` as a finite list of
  senders `(chain, Sent)` (a cut cell can hash a list, not a function), and `decl`, the chain's
  declared data that the step never reads (chain 1: the declared coins `declC`, ruling 158: a
  per-proof value that must not be a cut parameter either). It is made at the chain's
  START, together with the carry's first value (`startChainW`, upstream `lean/Fmt/Rules4.lean:248-263`),
  so it is a plain `RunCtx`, never `Option`. Chain 3 has TWO senders: chain 1's trees and the shared
  chain's Omega tree.
* **`BCtx.of K R`** reassembles today's `BCtx`, so `slotPlan`, `slotOK`, `opensOK`, `armStepB` and
  their lemmas are reused unchanged.
* **`armStepR K lab ft bs k ((s, c), R) w`** := `armStepB (BCtx.of K R) … (s, c) w`, keeping `R`.
  `armStepR_eq_some` takes it apart; `armStepR_ctx`: the step never changes the context.

**`Arm/Step.lean` is deliberately untouched** (ruling 134, R1): its `BCtx` still carries the unsound
static shape, and every consumer that puts a `BCtx` into a sequence's step migrates to this file
(register row "Arm/Step.lean's BCtx still carries the unsound static shape"). Using `armStepB` with
`X := BCtx.of K R` for an `R` read from the state is sound; using it with a fixed `X` inside a
`SeqSpec` is not.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm

open FlashVerify.Contract (ChainCarry BlockWit)
open VerifiableInference.Desc (Block)

/-! ## 1. The static and the per-proof context -/

/-- **The static context of a chain**: fixed by the configuration (`cfg`, R4.9) and the chain
plan (`saltB`, R4.3). Each field is an instantiation obligation. -/
structure BCfg where
  /-- the chain's vertex configuration (the file's `cfg`, 32 bytes) -/
  cfg : ByteArray
  /-- the bytes of a leaf's salt in an opened tree: the chain plan's `salt` -/
  saltB : ℕ

/-- **A sender of taken trees**: its run value (the leaf start of its trees, R7.4) and its sent
roots, indexed by tree number. -/
structure Sent where
  /-- the sender's run value -/
  run : ByteArray
  /-- the sender's roots, indexed by tree number -/
  roots : List ByteArray

/-- Tree `j` of a sender as `BCtx.taken` gives it: (leaf start, root). -/
def Sent.taken (t : Sent) (j : ℕ) : Option (ByteArray × ByteArray) :=
  t.roots[j]?.map fun r => (t.run, r)

theorem Sent.taken_eq_some (t : Sent) (j : ℕ) (a r : ByteArray) :
    t.taken j = some (a, r) ↔ t.roots[j]? = some r ∧ a = t.run := by
  unfold Sent.taken
  cases t.roots[j]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- **The per-proof context of a chain**, carried in the state and set once at the chain's start:
the run value, the statement bytes and the senders of its taken trees. Never a family
parameter. -/
structure RunCtx where
  /-- this chain's run value: the leaf start of its own trees (R7.4) -/
  run : ByteArray
  /-- the statement whose items hold the stored trees' roots -/
  statement : ByteArray
  /-- the senders of taken trees: `(chain number, sender)` -/
  taken : List (ℕ × Sent)
  /-- the chain's declared data, never read by the step: for proof chain 1 the encoded declared
  coins `declC` (ruling 158), which every chain-1 cut pins (`ArmCut.claimRelD`) and every drawn coin
  is later checked against; empty for the other chains -/
  decl : ByteArray

/-- The taken-tree lookup in `BCtx.taken`'s form: sender `ch`'s tree `j`. -/
def RunCtx.takenFn (R : RunCtx) (ch j : ℕ) : Option (ByteArray × ByteArray) :=
  (R.taken.lookup ch).bind fun t => t.taken j

theorem RunCtx.takenFn_eq_some (R : RunCtx) (ch j : ℕ) (a r : ByteArray) :
    R.takenFn ch j = some (a, r) ↔ ∃ t, R.taken.lookup ch = some t ∧ t.taken j = some (a, r) := by
  unfold RunCtx.takenFn
  cases R.taken.lookup ch with
  | none => simp
  | some t => simp

/-- **Today's `BCtx`, assembled** from the static part and the state's context. -/
def BCtx.of (K : BCfg) (R : RunCtx) : BCtx :=
  ⟨K.cfg, R.run, R.statement, R.takenFn, K.saltB⟩

@[simp] theorem BCtx.of_cfg (K : BCfg) (R : RunCtx) : (BCtx.of K R).cfg = K.cfg := rfl
@[simp] theorem BCtx.of_run (K : BCfg) (R : RunCtx) : (BCtx.of K R).run = R.run := rfl
@[simp] theorem BCtx.of_statement (K : BCfg) (R : RunCtx) :
    (BCtx.of K R).statement = R.statement := rfl
@[simp] theorem BCtx.of_taken (K : BCfg) (R : RunCtx) : (BCtx.of K R).taken = R.takenFn := rfl
@[simp] theorem BCtx.of_saltB (K : BCfg) (R : RunCtx) : (BCtx.of K R).saltB = K.saltB := rfl

/-! ## 2. The step with the context in the state -/

/-- **The arm's step at block `k`, context in the state**: `armStepB` at `BCtx.of K R`, where `R`
is the state's context; the context is kept. -/
def armStepR {S Cl : Type} (K : BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) (k : ℕ)
    (x : (S × ChainCarry) × RunCtx) (w : BlockWit) : Option ((S × ChainCarry) × RunCtx) :=
  (armStepB (BCtx.of K x.2) lab ft bs k x.1 w).map fun y => (y, x.2)

/-- **The step taken apart**: the context is kept, and the rest is `armStepB` at `BCtx.of K R`. -/
theorem armStepR_eq_some {S Cl : Type} (K : BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) (k : ℕ)
    (x x' : S × ChainCarry) (R R' : RunCtx) (w : BlockWit) :
    armStepR K lab ft bs k (x, R) w = some (x', R') ↔
      R' = R ∧ armStepB (BCtx.of K R) lab ft bs k x w = some x' := by
  show (armStepB (BCtx.of K R) lab ft bs k x w).map (fun y => (y, R)) = some (x', R') ↔ _
  cases armStepB (BCtx.of K R) lab ft bs k x w with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- **The step never changes the context.** -/
theorem armStepR_ctx {S Cl : Type} (K : BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) (k : ℕ)
    (x y : (S × ChainCarry) × RunCtx) (w : BlockWit) (h : armStepR K lab ft bs k x w = some y) :
    y.2 = x.2 := by
  obtain ⟨x₁, R⟩ := x
  obtain ⟨y₁, R'⟩ := y
  exact ((armStepR_eq_some K lab ft bs k x₁ y₁ R R' w).1 h).1

end FlashVerify.Arm
