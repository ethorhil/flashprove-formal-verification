import FlashVerify.Contract.Compose
import FlashVerify.Arm.StepR

/-!
# `L_c`: the per-chain block sequence every lane writes its `Duty` over (4.4, contract §19.2)

**What this file fixes.**

1. **`chainSeq K lab ft bs`** `:= ArmSeqR bs (Arm.armStepR K lab ft bs)`: one position per block of
   the chain's flat block list `bs`; state `(S × ChainCarry) × Arm.RunCtx`; witness `BlockWit`; the
   step at position `k` is 4.3's `Arm.armStepB` at `Arm.BCtx.of K R`, `R` the STATE's per-proof
   context (`FlashVerify/Arm/StepR.lean`): Head's `readRounds` on the carry, the value-level path
   check of every opened leaf (`opensOK`), then `Contract.blockStep` of `bs[k]`. This is exactly the
   step `Ledger.ArmBFold.step₁/₂/₃` names (`FlashVerify/Contract/Ledger.lean:162`).
   **BCtx split (ruling 134):** only the static `K : Arm.BCfg` (`cfg`, `saltB`: configuration and
   plan) is an argument of the sequence; the per-proof `run`, `statement` and `taken` are the
   state's `RunCtx`, constant along the chain (`chainSeq_ctx_const`) and set at the chain's start by
   the boundary that starts it. Before the split this was `chainSeq (X : Arm.BCtx) …`, which bound
   the per-proof fields with the family, before `∀ pub` (unsound if instantiated; nothing was).
   The three chains of a file description `F`:
   `Lc₁ F K lab` (state `(F.S₁ × ChainCarry) × RunCtx`; for the proof arm `F.S₁ = First.S`), `Lc₂`, `Lc₃`
   (first own tree as in `DecisionAsFolds`: `0`, `0`, `F.lastChainFirstTreeNumber`). The key arm is
   the same `verifyWholeX` with three chains: the same three names at the key file's `F`/`K`.
   The link arm (one chain) is `chainSeq` at its chain; not instantiated here.

2. **Identity positions (review F5): none.** Decision: `L_c` has one position per block and no
   idle slots. A zero-step kind (K12 settle, a re-split of a lane's cells) is a **mid chunk of the
   duty that consumes its result**, with `posAt i = posAt (i+1)` and its own `Mid` cut (item 3).
   Why this is enough and sound: K12 settle (`wt/enc-sw-settle: Lane/Prox/K12SettleChunk.lean`,
   `K12SettleEnd.lean`) makes no fact on the arm state; its accumulator is the deferred BASE value
   that the BASE block's step consumes (`K12SettleEnd`: "the final BASE value binding"), i.e. local
   progress inside that block. The block-boundary layout `ArmCut k` is one layout per chain
   (4.4), so no zero-step chunk has to change it. A standalone zero-step `Duty k k` stays allowed
   as a pure re-cut (it maps `Bnd k` to `Bnd k` and makes nothing; `JoinB.segment_self`). If a
   later lane must hand a value *across* a duty boundary inside a block, that is the moment to add
   idle slots (`blk b | idle`, idle step `some x`); nothing below then changes but the list.

3. **The zero-step mid cut** `MidFrame.cut j` (design §1): `∃ x t, W pub d x ∧ Frame x s ∧
   Rel x t ∧ Lloc.Segment 0 j (init s) t`: the whole state `s` stays the block's start state; the
   lane's local sequence `Lloc` (its own state, kept unchanged) has run `0 … j`. Lemmas:
   `cut_start` (entry at local 0), `fwd_mid` (a mid chunk: local `j … j'`, whole `k … k`),
   `fwd_end` (the chunk that ends the block: local `j … Lloc.len` + the lane's whole-step lemma
   `WholeStep` ⇒ `L.Segment k (k+1)`; K2's `block_of_runs` shape). All are generic in the
   collision exit `E` (lanes put `Blake2bCollision`), so they match `Join.ChunkFwd` by unfolding.
   **Additive W form** (round-2 ruling): `WholeStepW k (Done : L.σ → Lloc.σ → L.ω k → L.σ → Prop)`
   (`Done` sees the block's start state and the step's witness) with `fwd_endW` / `fwd_wholeW` (same
   `∨ E` and `Bout` shape) and adapters `wholeStepW_of_wholeStep`, `wholeStep_of_wholeStepW(_forall)`,
   `wholeStepW_of_step`. `WholeStep` / `fwd_end` / `fwd_whole` are unchanged. Concrete-chain form
   `Lk K lab c` with the bridge `Lc₁_eq_Lk` (`rfl`).

4. **Symbolic positions** (design §5 rule 1, no evaluation of the block list):
   `blocksInOrder_split` (`Chain.blocksInOrder = chainPre ++ links.flatMap Link.blocksInOrder ++
   chainPost`, by unfolding), the `flatMap` index lemma `getElem?_flatMap_append`, the named
   hypothesis **`BlocksDecomp c n linkOf`** (`c.links = (List.range n).map linkOf`) with
   `blocks_at_link` (`bs[pre + linkOff j + i]? = (linkOf j).blocksInOrder[i]?`), and the in-link
   slot lemmas `link_slot_*`. **`BlocksDecomp` for the stored chain 1 is not proved here**: the
   chain is built by upstream's driver (`Johnson/Desc/First/Driver/Chain.lean:237`,
   `links := ls`); its intended proof unfolds the driver's link loop once per link shape (odd,
   even, head) at a generic link index. Left to the next worker.

The mini `JoinB.Duty` instance over `L_c` is in `ChainSeqDuty.lean` (it needs `LaneBnd`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Contract.ChainSeq

open FlashVerify.Contract
open Air.Flat
open VerifiableInference.Desc

/-! ## 1. `L_c` -/

section Seq

variable {S Cl : Type}

/-- **The arm of one chain with its per-proof context in the state**: as `Contract.ArmSeq`
(`Contract/State.lean`), but the state also carries the chain's `Arm.RunCtx`. Kept here rather than
generalising `ArmSeq` in the shared `State.lean`. -/
def ArmSeqR (bs : List (Block S Cl))
    (step : ℕ → (S × ChainCarry) × Arm.RunCtx → BlockWit → Option ((S × ChainCarry) × Arm.RunCtx)) :
    SeqSpec where
  σ := (S × ChainCarry) × Arm.RunCtx
  ω := fun _ => BlockWit
  step := step
  len := bs.length
  inh := fun _ => ⟨⟨[], []⟩⟩

/-- **`L_c`**: the arm of one chain as a carried sequence over its flat block list `bs`, with
4.3's step at the state's context (`Arm.armStepR`): rounds read from the carry, opened leaves
path-checked, `blockStep`. Only the static `K` is an argument; `run`, `statement` and `taken` are
in the state. -/
abbrev chainSeq (K : Arm.BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) : SeqSpec :=
  ArmSeqR bs (Arm.armStepR K lab ft bs)

theorem chainSeq_len (K : Arm.BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) :
    (chainSeq K lab ft bs).len = bs.length := rfl

theorem chainSeq_σ (K : Arm.BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) :
    (chainSeq K lab ft bs).σ = ((S × ChainCarry) × Arm.RunCtx) := rfl

/-- **The step of `L_c` taken apart** (`Arm.armStepR_eq_some`, `Arm.armStepB_eq_some`): the context
is kept, and the openings are checked at `BCtx.of K R`. -/
theorem chainSeq_step_iff (K : Arm.BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) (k : ℕ)
    (s s' : S) (c c' : ChainCarry) (R R' : Arm.RunCtx) (w : BlockWit) :
    (chainSeq K lab ft bs).step k ((s, c), R) w = some ((s', c'), R') ↔
      R' = R ∧ ∃ b vs, bs[k]? = some b ∧
        FlashVerify.Lane.Head.RoundChannel.readRounds lab c b.rounds w.rounds = some (vs, c') ∧
        Arm.opensOK (Arm.BCtx.of K R) c.roots b.rounds (vs.map (·.drawn)) w.rounds w.leaves = true ∧
        Arm.wordsOK vs (w.leaves.map Arm.colOfLeaf) = true ∧
        blockStep ft b s (vs, w.leaves.map Arm.colOfLeaf) = some s' := by
  exact (Arm.armStepR_eq_some K lab ft bs k (s, c) (s', c') R R' w).trans
    (and_congr_right fun _ => Arm.armStepB_eq_some (Arm.BCtx.of K R) lab ft bs k s s' c c' w)

/-- **One block as a segment of `L_c`**: a step at `k` is `Segment k (k+1)`. -/
theorem segment_of_step (K : Arm.BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) (k : ℕ)
    (x x' : (S × ChainCarry) × Arm.RunCtx) (w : BlockWit)
    (h : (chainSeq K lab ft bs).step k x w = some x') :
    (chainSeq K lab ft bs).Segment k (k + 1) x x' := by
  refine ⟨fun _ => w, ?_⟩
  rw [show k + 1 - k = 1 by omega]
  show ((chainSeq K lab ft bs).step k x w).bind _ = _
  rw [h]
  rfl

/-- **Running `L_c` never changes the context.** -/
theorem chainSeq_runFrom_ctx (K : Arm.BCfg) (lab ft : ℕ) (bs : List (Block S Cl))
    (ws : ∀ j, (chainSeq K lab ft bs).ω j) (n : ℕ) :
    ∀ (k : ℕ) (x x' : (S × ChainCarry) × Arm.RunCtx),
      (chainSeq K lab ft bs).runFrom ws k n x = some x' → x'.2 = x.2 := by
  induction n with
  | zero =>
    intro k x x' h
    simp only [SeqSpec.runFrom] at h
    obtain rfl := Option.some.inj h
    rfl
  | succ n ih =>
    intro k x x' h
    simp only [SeqSpec.runFrom] at h
    cases hs : (chainSeq K lab ft bs).step k x (ws k) with
    | none => rw [hs] at h; simp at h
    | some y =>
      rw [hs, Option.bind_some] at h
      rw [ih (k + 1) y x' h]
      exact Arm.armStepR_ctx K lab ft bs k x y (ws k) hs

/-- **The context is constant along `L_c`** (design 118 §1): within a chain it needs no `Fact`. -/
theorem chainSeq_ctx_const (K : Arm.BCfg) (lab ft : ℕ) (bs : List (Block S Cl)) {k k' : ℕ}
    {x x' : (S × ChainCarry) × Arm.RunCtx} (h : (chainSeq K lab ft bs).Segment k k' x x') :
    x'.2 = x.2 := by
  obtain ⟨ws, h⟩ := h
  exact chainSeq_runFrom_ctx K lab ft bs ws (k' - k) k x x' h

/-- **`L_c` at a concrete chain** `c` (first own tree `0`): lanes state their duties over
`Lk K lab c` at the concrete chain-1 type (`c : Chain First.S ProofFile.Cl`), never at an abstract
`F.S₁`. At any file description `F`, `Lc₁ F K lab` IS `Lk K lab F.first` (`Lc₁_eq_Lk`, by `rfl`), so
at the proof arm's `F` (`F.S₁ = First.S`, `F.Cl = ProofFile.Cl`) no cast is needed. -/
abbrev Lk (K : Arm.BCfg) (lab : ℕ) (c : Chain S Cl) : SeqSpec :=
  chainSeq K lab 0 c.blocksInOrder

end Seq

/-- **One step as a segment, for any carried sequence** `Q` (the witness at `k` is placed in a
witness family by `Function.update`). Used by `MidFrame.wholeStepW_of_step`. -/
theorem segment_of_stepQ (Q : SeqSpec) {k : ℕ} {x x' : Q.σ} {w : Q.ω k}
    (h : Q.step k x w = some x') : Q.Segment k (k + 1) x x' := by
  refine ⟨Function.update (fun j => Classical.choice (Q.inh j) : ∀ j, Q.ω j) k w, ?_⟩
  rw [show k + 1 - k = 1 by omega]
  show (Q.step k x (Function.update (fun j => Classical.choice (Q.inh j) : ∀ j, Q.ω j) k w k)).bind
      (Q.runFrom (Function.update (fun j => Classical.choice (Q.inh j) : ∀ j, Q.ω j) k w)
        (k + 1) 0) = some x'
  rw [Function.update_self, h]
  rfl

/-- **Chain 1 of a file description** (proof arm: state `First.S × ChainCarry`). -/
abbrev Lc₁ {Xi : Type} (F : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ) : SeqSpec :=
  chainSeq K lab 0 F.first.blocksInOrder

/-- **Chain 2** (the shared chain). -/
abbrev Lc₂ {Xi : Type} (F : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ) : SeqSpec :=
  chainSeq K lab 0 F.shared.blocksInOrder

/-- **Chain 3** (the second chain; first own tree `F.lastChainFirstTreeNumber`). -/
abbrev Lc₃ {Xi : Type} (F : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ) : SeqSpec :=
  chainSeq K lab F.lastChainFirstTreeNumber F.second.blocksInOrder

theorem Lc₁_σ {Xi : Type} (F : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ) :
    (Lc₁ F K lab).σ = ((F.S₁ × ChainCarry) × Arm.RunCtx) := rfl

/-- **The bridge to the concrete chain** (round-2 ruling 4): `Lc₁ F K lab` is `Lk K lab F.first`,
definitionally, for every `F`; at the proof arm's `F` (`F.S₁ = First.S`, `F.Cl = ProofFile.Cl`) the
right side is `Lk` at a `Chain First.S ProofFile.Cl`, so a duty stated over `Lk K lab c` with
`c := F.first` is a duty over `Lc₁ F K lab` with no cast. -/
theorem Lc₁_eq_Lk {Xi : Type} (F : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ) :
    Lc₁ F K lab = Lk K lab F.first := rfl

/-! ## 2. The zero-step mid cut -/

/-- **A lane's mid-block frame** over `L` with local sequence `Lloc`: the cell record `X`, the
digest law `W pub d x` (`d = H(enc x)`), the frame law `Frame x s` (the whole state behind the
frame handle in the cells; the lane's rows copy it), the local relation `Rel x t`, and the local
start `init s` from the block's start state. -/
structure MidFrame (nP nO : ℕ) (L Lloc : SeqSpec) where
  X : Type
  W : PubIn nP nO (F P) → Digest32 (F P) → X → Prop
  Frame : X → L.σ → Prop
  Rel : X → Lloc.σ → Prop
  init : L.σ → Lloc.σ

namespace MidFrame

variable {nP nO : ℕ} {L Lloc : SeqSpec} (M : MidFrame nP nO L Lloc)

/-- **The mid cut at local position `j`** (a `Join.DigPred nP nO L`): the whole state `s` is the
block's start state, the cells hold a record `x` that frames `s` and stands for the local state
`t`, and the local sequence ran from `init s` to `t` over `0 … j`. -/
def cut (j : ℕ) : PubIn nP nO (F P) → Digest32 (F P) → L.σ → Prop := fun pub d s =>
  ∃ x t, M.W pub d x ∧ M.Frame x s ∧ M.Rel x t ∧ Lloc.Segment 0 j (M.init s) t

/-- **Entry**: a record that frames `s` and stands for `init s` is the cut at local `0`. -/
theorem cut_start {pub : PubIn nP nO (F P)} {d : Digest32 (F P)} {s : L.σ} (x : M.X)
    (hW : M.W pub d x) (hF : M.Frame x s) (hR : M.Rel x (M.init s)) : M.cut 0 pub d s :=
  ⟨x, M.init s, hW, hF, hR, Lloc.segment_refl 0 _⟩

/-- **A mid chunk** (zero steps of `L`): if the chunk carries every record behind `d` (framing `s`,
standing for `t`) to a record behind `d'` framing the same `s` and standing for some `t'` with a
local segment `j … j'` (or the exit `E` holds), then the mid cut `j` goes to the mid cut `j'` at
the same whole position. -/
theorem fwd_mid {E : Prop} {j j' : ℕ} (hj : j ≤ j') (k : ℕ) {pub : PubIn nP nO (F P)}
    {d d' : Digest32 (F P)}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → M.Rel x t →
      (∃ x' t', M.W pub d' x' ∧ M.Frame x' s ∧ M.Rel x' t' ∧ Lloc.Segment j j' t t') ∨ E) :
    ∀ s, M.cut j pub d s → (∃ s', M.cut j' pub d' s' ∧ L.Segment k k s s') ∨ E := by
  intro s ⟨x, t, hW, hF, hR, hseg⟩
  rcases hloc x t s hW hF hR with ⟨x', t', hW', hF', hR', hseg'⟩ | hE
  · exact Or.inl ⟨s, ⟨x', t', hW', hF', hR',
      Lloc.segment_trans (Nat.zero_le j) hj hseg hseg'⟩, L.segment_refl k s⟩
  · exact Or.inr hE

/-- **The lane's whole-step lemma** for block `k`: a whole local run from `init s` to a local end
`t` with `Done t s'` is one step of `L` at `k` (K2: `block_of_runs` with `Done t s' := t = post
s'`). -/
def WholeStep (k : ℕ) (Done : Lloc.σ → L.σ → Prop) : Prop :=
  ∀ s t s', Lloc.Segment 0 Lloc.len (M.init s) t → Done t s' → L.Segment k (k + 1) s s'

/-- **The chunk that ends the block**: from the mid cut `j`, the chunk's local segment to
`Lloc.len`, ending in `Done t' s'` with the exit cut `Bout` at `s'` (or `E`), gives
`L.Segment k (k+1)` by the whole-step lemma. -/
theorem fwd_end {E : Prop} {j k : ℕ} (hj : j ≤ Lloc.len) {Done : Lloc.σ → L.σ → Prop}
    (hW : M.WholeStep k Done) {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)}
    {Bout : PubIn nP nO (F P) → Digest32 (F P) → L.σ → Prop}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → M.Rel x t →
      (∃ t' s', Lloc.Segment j Lloc.len t t' ∧ Done t' s' ∧ Bout pub d' s') ∨ E) :
    ∀ s, M.cut j pub d s → (∃ s', Bout pub d' s' ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s ⟨x, t, hWx, hF, hR, hseg⟩
  rcases hloc x t s hWx hF hR with ⟨t', s', hseg', hD, hB⟩ | hE
  · exact Or.inl ⟨s', hB, hW s t' s' (Lloc.segment_trans (Nat.zero_le j) hj hseg hseg') hD⟩
  · exact Or.inr hE

/-- **A block in one chunk** (no mid cut): from the entry cut, the chunk's whole local run and the
whole-step lemma give `L.Segment k (k+1)`. Entry-side form of `fwd_end` at `j = 0`. -/
theorem fwd_whole {E : Prop} {k : ℕ} {Done : Lloc.σ → L.σ → Prop} (hW : M.WholeStep k Done)
    {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)}
    {Bin Bout : PubIn nP nO (F P) → Digest32 (F P) → L.σ → Prop}
    (hloc : ∀ s, Bin pub d s →
      (∃ t' s', Lloc.Segment 0 Lloc.len (M.init s) t' ∧ Done t' s' ∧ Bout pub d' s') ∨ E) :
    ∀ s, Bin pub d s → (∃ s', Bout pub d' s' ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s hs
  rcases hloc s hs with ⟨t', s', hseg, hD, hB⟩ | hE
  · exact Or.inl ⟨s', hB, hW s t' s' hseg hD⟩
  · exact Or.inr hE

/-! ### The variant with start state and witness (additive; round-2 ruling 1)

`WholeStep`'s `Done t s'` sees neither the block's start state `s` nor the step's witness. The
variant `WholeStepW` gives `Done` both: `Done s t w s'` with `w : L.ω k` (the witness type of `L` at
`k`; for `L_c` that is `BlockWit`, but nothing here fixes it). `fwd_endW` / `fwd_wholeW` have the same
`∨ E` exit and the same `Bout` shape as `fwd_end` / `fwd_whole`; only `hloc` also names `w`. -/

/-- **The lane's whole-step lemma, with start state and witness**: a whole local run from `init s`
to `t`, with a witness `w : L.ω k` and `Done s t w s'`, is one step of `L` at `k`. -/
def WholeStepW (k : ℕ) (Done : L.σ → Lloc.σ → L.ω k → L.σ → Prop) : Prop :=
  ∀ s t w s', Lloc.Segment 0 Lloc.len (M.init s) t → Done s t w s' → L.Segment k (k + 1) s s'

/-- **Adapter, plain ⇒ W**: a plain whole-step lemma is a `WholeStepW` that ignores `s` and `w`. -/
theorem wholeStepW_of_wholeStep {k : ℕ} {Done : Lloc.σ → L.σ → Prop} (h : M.WholeStep k Done) :
    M.WholeStepW k (fun _ t _ s' => Done t s') :=
  fun s t _ s' hseg hD => h s t s' hseg hD

/-- **Adapter, W ⇒ plain, for a `Done` that ignores `s` and `w`** (a witness exists: `L.inh k`). -/
theorem wholeStep_of_wholeStepW {k : ℕ} {Done : Lloc.σ → L.σ → Prop}
    (h : M.WholeStepW k (fun _ t _ s' => Done t s')) : M.WholeStep k Done :=
  fun s t s' hseg hD => h s t (Classical.choice (L.inh k)) s' hseg hD

/-- **Adapter, W ⇒ plain, general `Done`**: the plain form only sees `t s'`, so its `Done` must
give a witness for EVERY start state. (No converse for a `Done` that really uses `s` or `w`.) -/
theorem wholeStep_of_wholeStepW_forall {k : ℕ} {Done : L.σ → Lloc.σ → L.ω k → L.σ → Prop}
    (h : M.WholeStepW k Done) : M.WholeStep k (fun t s' => ∀ s, ∃ w, Done s t w s') :=
  fun s t s' hseg hD => (hD s).elim fun w hw => h s t w s' hseg hw

/-- **Building `WholeStepW` from the step itself**: if the local run and `Done s t w s'` make the
step of `L` at `k` with witness `w` give `s'`, that is `WholeStepW`. This is how a lane whose local
run determines the witness hands it over. -/
theorem wholeStepW_of_step {k : ℕ} {Done : L.σ → Lloc.σ → L.ω k → L.σ → Prop}
    (h : ∀ s t w s', Lloc.Segment 0 Lloc.len (M.init s) t → Done s t w s' → L.step k s w = some s') :
    M.WholeStepW k Done :=
  fun s t w s' hseg hD => segment_of_stepQ L (h s t w s' hseg hD)

/-- **The chunk that ends the block, W form**: as `fwd_end`, with the chunk's `hloc` also giving the
witness `w` and `Done s t' w s'` seeing the block's start state `s`. -/
theorem fwd_endW {E : Prop} {j k : ℕ} (hj : j ≤ Lloc.len)
    {Done : L.σ → Lloc.σ → L.ω k → L.σ → Prop}
    (hW : M.WholeStepW k Done) {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)}
    {Bout : PubIn nP nO (F P) → Digest32 (F P) → L.σ → Prop}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → M.Rel x t →
      (∃ t' w s', Lloc.Segment j Lloc.len t t' ∧ Done s t' w s' ∧ Bout pub d' s') ∨ E) :
    ∀ s, M.cut j pub d s → (∃ s', Bout pub d' s' ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s ⟨x, t, hWx, hF, hR, hseg⟩
  rcases hloc x t s hWx hF hR with ⟨t', w, s', hseg', hD, hB⟩ | hE
  · exact Or.inl ⟨s', hB, hW s t' w s' (Lloc.segment_trans (Nat.zero_le j) hj hseg hseg') hD⟩
  · exact Or.inr hE

/-- **A block in one chunk, W form**: as `fwd_whole`, with `hloc` also giving the witness. -/
theorem fwd_wholeW {E : Prop} {k : ℕ} {Done : L.σ → Lloc.σ → L.ω k → L.σ → Prop}
    (hW : M.WholeStepW k Done)
    {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)}
    {Bin Bout : PubIn nP nO (F P) → Digest32 (F P) → L.σ → Prop}
    (hloc : ∀ s, Bin pub d s →
      (∃ t' w s', Lloc.Segment 0 Lloc.len (M.init s) t' ∧ Done s t' w s' ∧ Bout pub d' s') ∨ E) :
    ∀ s, Bin pub d s → (∃ s', Bout pub d' s' ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s hs
  rcases hloc s hs with ⟨t', w, s', hseg, hD, hB⟩ | hE
  · exact Or.inl ⟨s', hB, hW s t' w s' hseg hD⟩
  · exact Or.inr hE

end MidFrame

/-! ## 3. Symbolic positions in a chain's block list -/

section Pos

variable {S Cl : Type}

/-- Upstream's `bare` (the local `let` of `Chain.blocksInOrder`). -/
def bare (b : Block S Cl) : Block S Cl :=
  { b with planOk := b.planOk && b.hasNoClaimsAndNothingAfter }

/-- The blocks in front of the links: `first` and `front`. -/
def chainPre (c : Chain S Cl) : List (Block S Cl) := bare c.first :: c.front.map bare

/-- The blocks behind the links: `back` and `last`. -/
def chainPost (c : Chain S Cl) : List (Block S Cl) := c.back.map bare ++ [bare c.last]

/-- **The chain's flat list in three parts** (by unfolding `Chain.blocksInOrder`). -/
theorem blocksInOrder_split (c : Chain S Cl) :
    c.blocksInOrder = chainPre c ++ (c.links.flatMap Link.blocksInOrder ++ chainPost c) := by
  simp only [Chain.blocksInOrder, chainPre, chainPost, List.append_assoc, List.cons_append]
  rfl

/-- **The `flatMap` index lemma**: entry `i` of piece `j` sits at the sum of the earlier pieces'
lengths plus `i`, whatever follows. -/
theorem getElem?_flatMap_append {α β : Type} (f : α → List β) (rest : List β) :
    ∀ (ls : List α) (j i : ℕ) (hj : j < ls.length), i < (f ls[j]).length →
      (ls.flatMap f ++ rest)[((ls.take j).map fun a => (f a).length).sum + i]? = (f ls[j])[i]?
  | [], _, _, hj, _ => absurd hj (by simp)
  | a :: ls, 0, i, _, hi => by
    simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
      List.append_assoc]
    exact List.getElem?_append_left hi
  | a :: ls, j + 1, i, hj, hi => by
    simp only [List.getElem_cons_succ] at hi ⊢
    rw [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.append_assoc,
      Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact getElem?_flatMap_append f rest ls j i (by simp at hj; omega) hi

/-- **Named hypothesis: the chain's links are `linkOf 0 … linkOf (n-1)`.** For the stored chain 1
(`n = 25`) it is to be proved from upstream's driver (`Johnson/Desc/First/Driver/Chain.lean:237`)
per link shape; not proved here. -/
def BlocksDecomp (c : Chain S Cl) (n : ℕ) (linkOf : ℕ → Link S Cl) : Prop :=
  c.links = (List.range n).map linkOf

/-- The position of link `j`'s first block inside the links part: the earlier links' lengths. -/
def linkOff (linkOf : ℕ → Link S Cl) (j : ℕ) : ℕ :=
  ((List.range j).map fun j' => (linkOf j').blocksInOrder.length).sum

theorem linkOff_succ (linkOf : ℕ → Link S Cl) (j : ℕ) :
    linkOff linkOf (j + 1) = linkOff linkOf j + (linkOf j).blocksInOrder.length := by
  simp [linkOff, List.range_succ, List.sum_append]

/-- **Uniform links**: if every link has `ℓ` blocks, link `j` starts at `j * ℓ`. -/
theorem linkOff_uniform (linkOf : ℕ → Link S Cl) (ℓ : ℕ)
    (hℓ : ∀ j, (linkOf j).blocksInOrder.length = ℓ) : ∀ j, linkOff linkOf j = j * ℓ
  | 0 => by simp [linkOff]
  | j + 1 => by rw [linkOff_succ, linkOff_uniform linkOf ℓ hℓ j, hℓ, Nat.succ_mul]

/-- **Block `i` of link `j`**, symbolically: under `BlocksDecomp`, the chain's flat list at
`|chainPre| + linkOff j + i` is the link's block `i`. -/
theorem blocks_at_link {c : Chain S Cl} {n : ℕ} {linkOf : ℕ → Link S Cl}
    (hD : BlocksDecomp c n linkOf) {j i : ℕ} (hj : j < n)
    (hi : i < (linkOf j).blocksInOrder.length) :
    c.blocksInOrder[(chainPre c).length + linkOff linkOf j + i]? =
      (linkOf j).blocksInOrder[i]? := by
  rw [blocksInOrder_split, Nat.add_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]
  have hl : j < ((List.range n).map linkOf).length := by simp [hj]
  have hget : ((List.range n).map linkOf)[j] = linkOf j := by simp
  have htake : (((List.range n).map linkOf).take j).map
      (fun a => a.blocksInOrder.length) =
      (List.range j).map fun j' => (linkOf j').blocksInOrder.length := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hj), List.map_map]
    rfl
  have h := getElem?_flatMap_append Link.blocksInOrder (chainPost c) ((List.range n).map linkOf)
    j i hl (by rw [hget]; exact hi)
  rw [htake, hget] at h
  rw [hD]
  exact h

/-- **The blocks behind the links**: block `m` of `chainPost` sits behind all the links. -/
theorem blocks_at_post (c : Chain S Cl) (m : ℕ) :
    c.blocksInOrder[(chainPre c).length + (c.links.flatMap Link.blocksInOrder).length + m]? =
      (chainPost c)[m]? := by
  rw [blocksInOrder_split, Nat.add_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- **The blocks in front of the links.** -/
theorem blocks_at_pre (c : Chain S Cl) {m : ℕ} (hm : m < (chainPre c).length) :
    c.blocksInOrder[m]? = (chainPre c)[m]? := by
  rw [blocksInOrder_split, List.getElem?_append_left hm]

/-! ### Slots inside one link (`Link.blocksInOrder`: laid · hear · batching · behind · close ·
cleared) -/

theorem link_length (L : Link S Cl) :
    L.blocksInOrder.length = L.hear.length + L.close.length + 4 := by
  simp only [Link.blocksInOrder, List.length_cons, List.length_append, List.length_nil]
  omega

/-- Slot `1 + h`: block `h` of `hear`. -/
theorem link_slot_hear (L : Link S Cl) {h : ℕ} (hh : h < L.hear.length) :
    L.blocksInOrder[1 + h]? = L.hear[h]? := by
  simp only [Link.blocksInOrder, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 1 + h = h + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_left hh]

/-- Slot `1 + |hear|`: the batching at the claims of `hear`. -/
theorem link_slot_batch (L : Link S Cl) :
    L.blocksInOrder[1 + L.hear.length]? =
      some (L.batch (claimsInBy L.each L.hear L.order)) := by
  simp only [Link.blocksInOrder, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 1 + L.hear.length = L.hear.length + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]

/-- Slot `2 + |hear|`: the frame block behind the batching (`runBehind`). -/
theorem link_slot_behind (L : Link S Cl) :
    L.blocksInOrder[2 + L.hear.length]? =
      some (roundlessBlock (L.name ++ ": behind the batching") L.chain (some L.number)
        (L.hear.length + 2) L.runBehind) := by
  simp only [Link.blocksInOrder, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 2 + L.hear.length = (L.hear.length + 1) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), show L.hear.length + 1 - L.hear.length = 1 by omega,
    List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- Slot `3 + |hear| + m`: block `m` of `close`. -/
theorem link_slot_close (L : Link S Cl) {m : ℕ} (hm : m < L.close.length) :
    L.blocksInOrder[3 + L.hear.length + m]? = L.close[m]? := by
  simp only [Link.blocksInOrder, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 3 + L.hear.length + m = (L.hear.length + (m + 1 + 1)) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (by omega),
    show L.hear.length + (m + 1 + 1) - L.hear.length = m + 1 + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_append_left hm]

/-- Slot `3 + |hear| + |close|`: the frame block that clears the link's record. -/
theorem link_slot_cleared (L : Link S Cl) :
    L.blocksInOrder[3 + L.hear.length + L.close.length]? =
      some (roundlessBlock (L.name ++ ": cleared") L.chain (some L.number)
        (L.hear.length + L.close.length + 3) L.clear) := by
  simp only [Link.blocksInOrder, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 3 + L.hear.length + L.close.length =
      (L.hear.length + (L.close.length + 1 + 1)) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (by omega),
    show L.hear.length + (L.close.length + 1 + 1) - L.hear.length = L.close.length + 1 + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_append_right (le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]

end Pos

/-! ## 4. Positions of `L_c` at link `j`, slot `i` -/

/-- **The step of `L_c` at block `i` of link `j`** (under `BlocksDecomp`): the step at the symbolic
position is `armStepB` at the link's block, no evaluation of the list. -/
theorem chainSeq_step_at_link {S Cl : Type} (K : Arm.BCfg) (lab ft : ℕ) {c : Chain S Cl}
    {n : ℕ} {linkOf : ℕ → Link S Cl} (hD : BlocksDecomp c n linkOf) {j i : ℕ} (hj : j < n)
    (hi : i < (linkOf j).blocksInOrder.length) {b : Block S Cl}
    (hb : (linkOf j).blocksInOrder[i]? = some b) (s s' : S) (cr cr' : ChainCarry)
    (R R' : Arm.RunCtx) (w : BlockWit) :
    (chainSeq K lab ft c.blocksInOrder).step ((chainPre c).length + linkOff linkOf j + i)
        ((s, cr), R) w = some ((s', cr'), R') ↔
      R' = R ∧
      ∃ vs, FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds w.rounds = some (vs, cr') ∧
        Arm.opensOK (Arm.BCtx.of K R) cr.roots b.rounds (vs.map (·.drawn)) w.rounds w.leaves =
          true ∧
        Arm.wordsOK vs (w.leaves.map Arm.colOfLeaf) = true ∧
        blockStep ft b s (vs, w.leaves.map Arm.colOfLeaf) = some s' := by
  rw [chainSeq_step_iff, blocks_at_link hD hj hi, hb]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨b', vs, hb', h⟩
    cases hb'
    exact ⟨vs, h⟩
  · rintro ⟨vs, h⟩
    exact ⟨b, vs, rfl, h⟩

end FlashVerify.Contract.ChainSeq
