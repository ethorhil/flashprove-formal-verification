import FlashVerify.Contract.Repr
import Johnson.Desc.Block

/-!
# Step 4.1 contract, part 3: the state relation (docs/contract.md section 3)

How the circuit's carried state means FlashProve's block state, and how a block of the circuit is
tied to one `Block.step` of upstream's fold (`Johnson/Desc/Block.lean`). Three devices:

1. `SeqSpec`: a *carried sequence* — a value `σ` carried from position to position, a witness
   `ω k` consumed at each step, a step function. `Completes k x xEnd` says: from `x` at position
   `k`, some witnesses carry the sequence to `xEnd` at its end. This one notion is used at three
   granularities: the arm (one position per block of a chain's flat list, with the chain carry),
   a block cut into chunks (one position per chunk, e.g. one sumcheck round of a K3 place), and a
   claim phase (one position per claim run). It is what the sequence channels of
   `Contract.Chunking` carry; `completes_step` is every sequence row's soundness, at the value level.
2. `StateRel S`: cells that mean an upstream state `S` (an abstraction function, not a relation:
   the cells determine the state; cells that only help the circuit may stand beside them).
3. `BlockGadget`: what a block-kind proof delivers for one upstream `Block S Cl`: a circuit whose
   spec implies `Block.step` succeeds at the abstracted state, on the round views and columns the
   gadget's cells mean. Frames: `step_lift` (a block typed at a part of the record changes only
   that part), `step_roundless` (a frame block is the record's change).

What a block is upstream (the scope correction, docs/step4-plan.md section 4): `Block.step` =
`roundsFit` ∧ the columns match in key, position and width ∧ `decide`; claims and after-checks
run inside the batching block and the "behind the batching" frame block of a link
(`Link.blocksInOrder`); `chainAt` demands nothing left over; `runCore` adds the plan test, the
instance test, `viewWordsBelowPrime` for the three views, `start₃` and `fin`. All of these appear
below: as positions of the arm sequence, or as its start and end tests (`ArmEnds`), and
`run_of_folds` shows they are all of `FileDescription.run`.
-/

namespace FlashVerify.Contract

open VerifiableInference.Desc

/-! ## 1. Carried sequences -/

/-- A carried sequence: positions `0 … len`; at position `k` the carried value `x : σ`; the step
at `k` consumes a witness `w : ω k` and gives the next value, or refuses. -/
structure SeqSpec where
  σ : Type
  ω : ℕ → Type
  step : (k : ℕ) → σ → ω k → Option σ
  len : ℕ
  /-- every witness type has a member (so that "nothing left to do" has a witness) -/
  inh : ∀ j, Nonempty (ω j)

namespace SeqSpec

variable (Q : SeqSpec)

/-- Run `n` steps from position `k`, taking the witnesses from `ws`. -/
def runFrom (ws : ∀ j, Q.ω j) : ℕ → ℕ → Q.σ → Option Q.σ
  | _, 0, x => some x
  | k, n + 1, x => (Q.step k x (ws k)).bind (runFrom ws (k + 1) n)

/-- **The guarantee of a sequence channel's message `(k, x, xEnd)`:** from `x` at position `k`,
some witnesses carry the sequence to `xEnd` at `len`. -/
def Completes (k : ℕ) (x xEnd : Q.σ) : Prop :=
  ∃ ws : ∀ j, Q.ω j, Q.runFrom ws k (Q.len - k) x = some xEnd

/-- The whole run: from the start value through all `len` positions. -/
def Runs (x0 xEnd : Q.σ) : Prop := Q.Completes 0 x0 xEnd

theorem runFrom_congr (ws ws' : ∀ j, Q.ω j) :
    ∀ (k n : ℕ) (x : Q.σ), (∀ j, k ≤ j → j < k + n → ws j = ws' j) →
      runFrom Q ws k n x = runFrom Q ws' k n x
  | _, 0, _, _ => rfl
  | k, n + 1, x, h => by
    have hk : ws k = ws' k := h k (le_refl k) (by omega)
    show (Q.step k x (ws k)).bind (runFrom Q ws (k + 1) n) =
      (Q.step k x (ws' k)).bind (runFrom Q ws' (k + 1) n)
    rw [hk]
    cases Q.step k x (ws' k) with
    | none => rfl
    | some y => exact runFrom_congr ws ws' (k + 1) n y fun j h1 h2 => h j (by omega) (by omega)

/-- At the end nothing is left to do. -/
theorem completes_end (x : Q.σ) : Q.Completes Q.len x x :=
  ⟨fun j => Classical.choice (Q.inh j), by rw [Nat.sub_self]; rfl⟩

/-- **The row rule at the value level.** A step at `k` that reaches `x'`, and a completion from
`x'` at `k + 1`, give a completion from `x` at `k`. Every sequence-channel row's soundness is this
lemma applied to the row's gadget spec (`Contract.Chunking`). -/
theorem completes_step {k : ℕ} {x x' xEnd : Q.σ} {w : Q.ω k} (hk : k < Q.len)
    (hs : Q.step k x w = some x') (h : Q.Completes (k + 1) x' xEnd) : Q.Completes k x xEnd := by
  obtain ⟨ws, hws⟩ := h
  refine ⟨Function.update ws k w, ?_⟩
  have hn : Q.len - k = (Q.len - (k + 1)) + 1 := by omega
  rw [hn]
  show (Q.step k x (Function.update ws k w k)).bind
      (runFrom Q (Function.update ws k w) (k + 1) (Q.len - (k + 1))) = some xEnd
  rw [Function.update_self, hs]
  show runFrom Q (Function.update ws k w) (k + 1) (Q.len - (k + 1)) x' = some xEnd
  rw [runFrom_congr Q (Function.update ws k w) ws (k + 1) _ x'
    fun j h1 _ => Function.update_of_ne (by omega) _ _]
  exact hws

end SeqSpec

/-! ## 2. Cells that mean an upstream state -/

/-- Circuit cells that mean an upstream state `S`: a `TypeMap` of cells and an abstraction
function. The cells may hold more than `S` (hints, precomputed claims, inverses); `abs` forgets
them. One `StateRel` per chain state (`F.S₁`, `F.S₂`, `F.S₃`) and one per chunked block's internal
state. -/
structure StateRel (S : Type) where
  Cells : TypeMap
  [inst : ProvableType Cells]
  abs : Cells (F P) → S

attribute [instance] StateRel.inst

/-! ## 3. One block of the fold -/

/-- **What a block-kind proof delivers** for upstream's block `b` at the chain whose first own tree
has number `firstTree`: a circuit on the block's input cells (the carried state, the block's rounds
as the decision sees them, the opened columns it is owed; layout free) whose output cells are the
next carried state, with a spec that implies upstream's `Block.step` succeeds and gives exactly the
abstracted output state. `roundsOf` and `colsOf` are the meaning functions of the input cells
(`colsOf` lists the present columns only). The step's column count is all the columns handed, so
that `chainAt`'s "nothing left over" is settled chain-wide by the views' construction
(`Compose.chainAt_of_steps`, 4.3). -/
structure BlockGadget {S Cl : Type} (R : StateRel S) (firstTree : ℕ) (b : Block S Cl) where
  In : TypeMap
  [instIn : ProvableType In]
  stateIn : In (F P) → R.Cells (F P)
  roundsOf : In (F P) → List Fmt.RoundView
  colsOf : In (F P) → List OpenedColumn
  circuit : FormalCircuit (F P) In R.Cells
  sound : ∀ (i : In (F P)) (s' : R.Cells (F P)), circuit.Spec i s' →
    b.step firstTree (R.abs (stateIn i)) (roundsOf i) (colsOf i) = .ok (R.abs s', (colsOf i).length)

attribute [instance] BlockGadget.instIn

/-- A block as one step of its chain's sequence, at the block state alone: the witness is the
block's round views and columns as upstream data (`ArmSeq` below adds the chain carry). -/
def blockStep {S Cl : Type} (firstTree : ℕ) (b : Block S Cl) (s : S)
    (w : List Fmt.RoundView × List OpenedColumn) : Option S :=
  match b.step firstTree s w.1 w.2 with
  | .ok (s', k) => if k = w.2.length then some s' else none
  | .error _ => none

/-- **Frame rule.** A block typed at a part of the record (`Block.lift get set b`) changes only
that part: its step at `t` is the inner block's step at `get t`, laid back by `set`. So a gadget for
the lifted block is a gadget for the inner block on the part's cells, with the other cells copied. -/
theorem step_lift {S T Cl : Type} (get : T → S) (set : T → S → T) (b : Block S Cl)
    (firstTree : ℕ) (t : T) (rs : List Fmt.RoundView) (cols : List OpenedColumn) :
    (Block.lift get set b).step firstTree t rs cols =
      (b.step firstTree (get t) rs cols).map fun p => (set t p.1, p.2) := by
  unfold Block.step Block.lift need
  cases roundsFit b.rounds rs
  · rfl
  · try dsimp only
    cases hc : ((cols.take ((groupsOf firstTree b.rounds (rs.map (·.drawn))).flatMap id).length).map
        (fun c => (c.1, c.2.1, c.2.2.length)) ==
          (groupsOf firstTree b.rounds (rs.map (·.drawn))).flatMap id)
    · rfl
    · try dsimp only
      cases b.decide (get t) (rs.map noDigest) _ <;> rfl

/-- **Roundless frame blocks** (a link's `laid`, `behind the batching`, `cleared`; a chain's
end): no round, no column; the step is the record's change. -/
theorem step_roundless {S Cl : Type} (name : String) (chain : ℕ) (link : Option ℕ) (piece : ℕ)
    (f : S → Except String S) (firstTree : ℕ) (s : S) (cols : List OpenedColumn) :
    (roundlessBlock (Cl := Cl) name chain link piece f).step firstTree s [] cols =
      (f s).map fun s' => (s', 0) := by
  unfold Block.step roundlessBlock need
  try dsimp only
  cases f s <;> rfl

/-! ## 4. Claim runs and after-checks

Inside a link, the batching block's `decide` is handed `claimsInBy L.each L.hear L.order`
(`Link.blocksInOrder`): the claim runs of the hear blocks, in the link's order, each a function of
the record. The frame block behind the batching runs `L.tests` and `afterIn L.hear L.orderAfter`.
Both are deterministic in the record, so their sequences have no witness (`ω := Unit`). A lane that
cuts a long claim phase into rows uses `claimSeq`; a short one computes it inside the batching
gadget. -/

/-- One claim run as a step: `claimsInStep` on (claims so far, record). -/
def claimStep {S Cl : Type} (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (k : ℕ) (x : List Cl × S) :
    Option (List Cl × S) :=
  match order[k]? with
  | none => none
  | some o => (claimsInStep each bs x o).toOption

/-- The claim phase of a link as a carried sequence. -/
def claimSeq {S Cl : Type} (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) : SeqSpec where
  σ := List Cl × S
  ω := fun _ => Unit
  step := fun k x _ => claimStep each bs order k x
  len := order.length
  inh := fun _ => ⟨()⟩

/-- One run behind the batching as a step (`afterIn`, one name of the order). -/
def afterStep {S Cl : Type} (bs : List (Block S Cl)) (order : List (ℕ × String)) (k : ℕ) (s : S) :
    Option S :=
  match order[k]? with
  | none => none
  | some o =>
    match (bs[o.1]?).bind fun b => b.after.lookup o.2 with
    | none => none
    | some run => (run s).toOption

/-- The runs behind the batching as a carried sequence. -/
def afterSeq {S Cl : Type} (bs : List (Block S Cl)) (order : List (ℕ × String)) : SeqSpec where
  σ := S
  ω := fun _ => Unit
  step := fun k s _ => afterStep bs order k s
  len := order.length
  inh := fun _ => ⟨()⟩

/-! ## 5. The chain carry and the arm as a sequence

Beside the block state, a chain carries what the compiled verifier threads through
`verifyBSX`/`chainBX` (OnBytes/TypedOracleCompiler/Compile/Batch/LessWire.lean): the chain value
between rounds, the number of rounds done, the roots sent so far, and whether every work test so
far passed. The step at a block replays the block's rounds through the Fiat-Shamir chain (our
`Transcript` gadgets, tied to `chainBX` by `Transcript.TieExec.exec_draws_of_circuit`), builds the
round views from the items and the draws, checks the opened columns against the roots (Merkle
forests, `Merkle.NodeLaw.Exec`), and runs `Block.step`. The exact step function is 4.3's
definition (`Ledger.ArmIsFold`); the contract fixes its interface: the carry, the per-block
witness, the start and end tests. -/

/-- What a chain carries between blocks, beside the block state. -/
structure ChainCarry where
  /-- the chain value between rounds (`Fmt.Chain.rho`) -/
  rho : ByteArray
  /-- rounds done -/
  round : ℕ
  /-- the roots this chain has sent, in the order of sending -/
  roots : List ByteArray
  /-- every proof-of-work test so far passed -/
  work : Bool

/-- One opened leaf as the parsed proof carries it (`OnBytes/Maker/Carrier.lean`, `Row`). -/
structure OpenedLeaf where
  tree : ℕ
  pos : ℕ
  column : List UInt64
  salt : ByteArray
  path : List ByteArray

/-- The witness one block consumes: for each of its rounds the message's items (roots included)
and the nonce, and the leaves its rounds open. -/
structure BlockWit where
  rounds : List (List Fmt.ItemValue × ℕ)
  leaves : List OpenedLeaf

/-- The arm of one chain as a carried sequence over the chain's flat list of blocks. `armStep` is
4.3's definition from upstream's `chainBX`, the forest check and `Block.step`
(`Ledger.ArmIsFold`). -/
def ArmSeq {S Cl : Type} (bs : List (Block S Cl))
    (armStep : ℕ → S × ChainCarry → BlockWit → Option (S × ChainCarry)) : SeqSpec where
  σ := S × ChainCarry
  ω := fun _ => BlockWit
  step := armStep
  len := bs.length
  inh := fun _ => ⟨⟨[], []⟩⟩

/-- **`runCore`'s start and end tests**, which no block owns (Johnson/Desc/Block.lean:736): the
plan test (a public-file fact), the instance test, every word of the three views below the prime,
the third chain's start from the two earlier ends, and the last test. -/
structure ArmEnds {Xi : Type} (F : FileDescription Xi) (x : Xi) (e₁ : F.S₁) (e₂ : F.S₂)
    (s₃ e₃ : F.S₃) (v₁ v₂ v₃ : Fmt.View) : Prop where
  plan : F.planWord = none
  okStart : F.okStart x = true
  words₁ : viewWordsBelowPrime v₁ = true
  words₂ : viewWordsBelowPrime v₂ = true
  words₃ : viewWordsBelowPrime v₃ = true
  start₃ : F.start₃ (F.pub x) e₁ e₂ = .ok s₃
  fin : F.fin x e₁ e₂ e₃ = true

/-- **The decision as the three chains' folds plus the start and end tests**: the form of
`FileDescription.runEnd` that the arm sequences establish (the first chain's view gets its sealing
round back, as `runCore` does). -/
def DecisionAsFolds {Xi : Type} (F : FileDescription Xi) (x : Xi) (v₁ v₂ v₃ : Fmt.View) : Prop :=
  ∃ (e₁ : F.S₁) (e₂ : F.S₂) (s₃ e₃ : F.S₃),
    chainAt "the first chain" 0 F.first.blocksInOrder (F.start₁ (F.pub x))
      (withEmptySealRound v₁) = .ok e₁ ∧
    chainAt "the shared chain" 0 F.shared.blocksInOrder (F.start₂ (F.pub x)) v₂ = .ok e₂ ∧
    chainAt "the second chain" F.lastChainFirstTreeNumber F.second.blocksInOrder s₃ v₃ = .ok e₃ ∧
    ArmEnds F x e₁ e₂ s₃ e₃ v₁ v₂ v₃

/-- **The folds give the decision** (by unfolding `runCore`). -/
theorem run_of_folds {Xi : Type} (F : FileDescription Xi) (x : Xi) (v₁ v₂ v₃ : Fmt.View)
    (h : DecisionAsFolds F x v₁ v₂ v₃) : F.run x v₁ v₂ v₃ = true := by
  obtain ⟨e₁, e₂, s₃, e₃, h1, h2, h3, he⟩ := h
  unfold FileDescription.run FileDescription.runEnd runCore
  rw [he.plan]
  simp only [need, he.okStart, he.words₁, he.words₂, he.words₃, ↓reduceIte, h1, h2, he.start₃,
    h3, he.fin, bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]

end FlashVerify.Contract
