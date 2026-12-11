import FlashVerify.Lane.Head.RoundChannel.Spec
import FlashVerify.Lane.Head.MerkleGrid.Spec

/-!
# Arm ties, piece A3: the arm's step at one block (`armStepB`)

`Contract.ArmSeq bs step` is the arm of one chain as a carried sequence over its blocks, with state
`S × ChainCarry` and witness `BlockWit` (the rounds' items and nonces, the opened leaves). This file
defines the step every lane's whole-step lemma lands on (`Ledger.ArmBFold.step₁/₂/₃`):

1. **the transcript**: Head's `RoundChannel.readRounds lab` over the block's declared rounds, from
   the carry (Fiat-Shamir chain value, round counter, roots sent): the round views and the next
   carry;
2. **the openings**: every opened leaf, in the order `Block.step` owes the columns (`groupsOf`:
   per round, stored parts first, then the opened trees), passes a decidable path check
   (`pathOKB` = Head's `MerkleGrid.PathOK` body) against its tree's root, with the leaf digest
   `Merkle.leafHash Fmt.formatHash sh start pos (column, salt)`. Roots: an own tree's from the roots
   sent so far *including the round's own* (as upstream's `TraceL`/`OpenFacts` reads them); a taken
   tree's from the context (another chain's root and run value); a stored part's from the
   statement item (`Fmt.itemRoot`), leaf start the configuration (`Fmt.readStored`);
3. **the block**: `Contract.blockStep ft b s (views, columns)` (all columns taken).

The context `BCtx` holds what is fixed per file and chain but not per block: the vertex
configuration `cfg`, this chain's run value (own trees' leaf start), the statement (stored roots),
and the taken trees' (start, root). In the arm theorem they are the file's values (A8).

Main names: `BCtx`, `Slot`, `pathOKB`, `slotPlan`, `slotOK`, `opensOK`, `colOfLeaf`, **`armStepB`**;
`armStepB_eq_some` (the step taken apart), `pathOKB_spec`, `opensOK_spec`.
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open FlashVerify.Contract (ChainCarry BlockWit OpenedLeaf blockStep)
open FlashVerify.Lane.Head.RoundChannel (readRounds rootsOf)
open FlashVerify.Lane.Head.MerkleGrid (foldPath)
open VerifiableInference.Desc (Block OpenedColumn)

/-- What the arm's step reads beside the block, fixed per file and chain. -/
structure BCtx where
  /-- the chain's vertex configuration (the file's `cfg`, 32 bytes) -/
  cfg : ByteArray
  /-- this chain's run value: the leaf start of its own trees (R7.4) -/
  run : ByteArray
  /-- the statement whose items hold the stored trees' roots -/
  statement : ByteArray
  /-- a taken tree `(chain, sent)`: its (leaf start, root) — the sender's run value and root -/
  taken : ℕ → ℕ → Option (ByteArray × ByteArray)
  /-- the bytes of a leaf's salt in an opened (own or taken) tree: the chain plan's `salt` -/
  saltB : ℕ

/-- One owed slot: the tree's shape, the leaf start, the root (none: unknown, the check fails), the
bytes of the leaf's salt. -/
structure Slot where
  sh : Fmt.Shape
  start : ByteArray
  root : Option ByteArray
  saltB : ℕ

/-- **One slot's path check, on values** (the body of Head's `MerkleGrid.PathOK`, lane/head
83e1df7): a 32-byte leaf digest, `d` path digests of 32 bytes, `pos < 2^d`, and the path folds from
the leaf to `root` under the vertex hash `GridRowT.vhT cfg`. -/
def pathOKB (cfg root : ByteArray) (d pos : ℕ) (lf : ByteArray) (path : List ByteArray) : Bool :=
  decide (lf.size = 32) && decide (path.length = d) && path.all (fun x => decide (x.size = 32)) &&
    decide (pos < 2 ^ d) &&
      ((foldPath (Merkle.GridRowT.vhT cfg) pos lf path).data == root.data)

theorem pathOKB_spec {cfg root : ByteArray} {d pos : ℕ} {lf : ByteArray} {path : List ByteArray}
    (h : pathOKB cfg root d pos lf path = true) :
    lf.size = 32 ∧ path.length = d ∧ (∀ x ∈ path, x.size = 32) ∧ pos < 2 ^ d ∧
      foldPath (Merkle.GridRowT.vhT cfg) pos lf path = root := by
  simp only [pathOKB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, ByteArray.ext h5⟩

/-- **The slots a block's rounds owe**, one per owed column in `groupsOf`'s order. `roots`: the
roots this chain has sent before the round; each round's own roots (from its items `w.1`) are added
before its openings are looked up (as `TraceL`'s `OpenFacts` reads them). Stored parts: root from
the statement item, leaf start `cfg`, the table's salt bytes. -/
def slotPlan (X : BCtx) : List ByteArray → List Fmt.DeclaredRound → List Fmt.Drawn →
    List (List Fmt.ItemValue × ℕ) → List Slot
  | roots, d :: ds, R :: Rs, w :: ws =>
    let roots' := roots ++ rootsOf w.1
    (d.stored.flatMap fun s =>
      (Fmt.listOf ((Fmt.partOf s R.poss).map (· % 2 ^ s.sh.a))).map fun _ =>
        (⟨s.sh, X.cfg, Fmt.itemRoot X.statement s.item, s.salt⟩ : Slot)) ++
    (d.opens.flatMap fun o =>
      (Fmt.listOf (R.poss.map (· % 2 ^ o.1.a))).map fun _ =>
        match o.2 with
        | .own n => (⟨o.1, X.run, roots'[n]?, X.saltB⟩ : Slot)
        | .taken ch s => ⟨o.1, ((X.taken ch s).map (·.1)).getD ByteArray.empty,
            (X.taken ch s).map (·.2), X.saltB⟩) ++
    slotPlan X roots' ds Rs ws
  | _, _, _, _ => []

/-- One leaf against its slot: the salt's length, the leaf digest of its column and salt, and the
path check. -/
def slotOK (X : BCtx) (p : Slot) (l : OpenedLeaf) : Bool :=
  match p.root with
  | none => false
  | some root =>
    decide (l.salt.size = p.saltB) &&
      pathOKB X.cfg root p.sh.a l.pos
        (Merkle.leafHash Fmt.formatHash p.sh p.start l.pos (l.column, l.salt)) l.path

/-- **All of a block's openings checked**: one leaf per owed slot, each passing `slotOK`. -/
def opensOK (X : BCtx) (roots : List ByteArray) (ds : List Fmt.DeclaredRound)
    (drs : List Fmt.Drawn) (ws : List (List Fmt.ItemValue × ℕ)) (ls : List OpenedLeaf) : Bool :=
  decide (ls.length = (slotPlan X roots ds drs ws).length) &&
    ((slotPlan X roots ds drs ws).zip ls).all fun q => slotOK X q.1 q.2

theorem opensOK_spec {X : BCtx} {roots : List ByteArray} {ds : List Fmt.DeclaredRound}
    {drs : List Fmt.Drawn} {ws : List (List Fmt.ItemValue × ℕ)} {ls : List OpenedLeaf}
    (h : opensOK X roots ds drs ws ls = true) :
    List.Forall₂ (fun p l => slotOK X p l = true) (slotPlan X roots ds drs ws) ls := by
  simp only [opensOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  generalize slotPlan X roots ds drs ws = pl at hl ha
  induction pl generalizing ls with
  | nil => cases ls with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | cons p pl ih => cases ls with
    | nil => simp at hl
    | cons l ls =>
      refine .cons (ha (p, l) (by simp)) (ih (by simpa using hl) fun q hq => ha q ?_)
      simp only [List.zip_cons_cons, List.mem_cons]
      exact Or.inr hq

/-- **`opensOK` from the per-leaf checks** (the converse of `opensOK_spec`): one leaf per owed slot,
each passing `slotOK` (the shared path gadget, Head's value-level `PathOK` = `pathOKB`). A lane whose
block opens columns discharges `opensOK` with this from its gadget calls in `slotPlan` order. -/
theorem opensOK_of_forall₂ {X : BCtx} {roots : List ByteArray} {ds : List Fmt.DeclaredRound}
    {drs : List Fmt.Drawn} {ws : List (List Fmt.ItemValue × ℕ)} {ls : List OpenedLeaf}
    (h : List.Forall₂ (fun p l => slotOK X p l = true) (slotPlan X roots ds drs ws) ls) :
    opensOK X roots ds drs ws ls = true := by
  simp only [opensOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  generalize slotPlan X roots ds drs ws = pl at h
  refine ⟨h.length_eq.symm, ?_⟩
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro q hq
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hr
    · exact ih q hq

/-- Rounds that store and open nothing owe no slot. -/
theorem slotPlan_plain (X : BCtx) : ∀ (roots : List ByteArray) (ds : List Fmt.DeclaredRound)
    (drs : List Fmt.Drawn) (ws : List (List Fmt.ItemValue × ℕ)),
    (∀ d ∈ ds, d.stored = [] ∧ d.opens = []) → slotPlan X roots ds drs ws = []
  | _, [], _, _, _ => by simp [slotPlan]
  | _, _ :: _, [], _, _ => by simp [slotPlan]
  | _, _ :: _, _ :: _, [], _ => by simp [slotPlan]
  | roots, d :: ds, R :: Rs, w :: ws, h => by
    obtain ⟨h1, h2⟩ := h d (by simp)
    have ih := slotPlan_plain X (roots ++ rootsOf w.1) ds Rs ws fun d' hd' => h d' (by simp [hd'])
    simp [slotPlan, h1, h2, ih]

/-- **A block that opens nothing** (no stored part, no opened tree in its rounds; e.g. Head's K11):
`opensOK` holds at no leaf. -/
theorem opensOK_nil (X : BCtx) (roots : List ByteArray) (ds : List Fmt.DeclaredRound)
    (drs : List Fmt.Drawn) (ws : List (List Fmt.ItemValue × ℕ))
    (h : ∀ d ∈ ds, d.stored = [] ∧ d.opens = []) : opensOK X roots ds drs ws [] = true := by
  apply opensOK_of_forall₂
  rw [slotPlan_plain X roots ds drs ws h]
  exact .nil

/-- The column a leaf hands the block: key (`tree`), position, words. -/
def colOfLeaf (l : OpenedLeaf) : OpenedColumn := (l.tree, l.pos, l.column)

/-- **The block's words below the prime** (4.4 decision, 13 Nov): FlashProve's `viewWordsBelowPrime`
on the view made of this block's rounds and columns alone. `runCore` asks it of each whole view; it
splits over `++` (`viewWordsBelowPrime_append`), so the blocks' checks give the whole view's. -/
def wordsOK (vs : List _root_.Fmt.RoundView) (cols : List OpenedColumn) : Bool :=
  VerifiableInference.Desc.viewWordsBelowPrime ⟨vs, cols⟩

theorem viewWordsBelowPrime_append (r₁ r₂ : List _root_.Fmt.RoundView) (o₁ o₂ : List OpenedColumn) :
    VerifiableInference.Desc.viewWordsBelowPrime ⟨r₁ ++ r₂, o₁ ++ o₂⟩ =
      (wordsOK r₁ o₁ && wordsOK r₂ o₂) := by
  unfold wordsOK VerifiableInference.Desc.viewWordsBelowPrime
  simp only [List.all_append]
  cases List.all r₁ _ <;> cases List.all r₂ _ <;> cases List.all o₁ _ <;> cases List.all o₂ _ <;> rfl

/-- **A3: the arm's step at block `k`** of the chain's blocks `bs` (label `lab`, first own tree
`ft`): read the block's rounds from the carry (Head's `readRounds`), check every opened leaf
against its root (`opensOK`, roots before the block plus each round's own), then the block's step
on the views and the leaves' columns, after the words test `wordsOK` on them. The carry after is
the reader's. -/
def armStepB {S Cl : Type} (X : BCtx) (lab ft : ℕ) (bs : List (Block S Cl)) (k : ℕ)
    (x : S × ChainCarry) (w : BlockWit) : Option (S × ChainCarry) :=
  match bs[k]? with
  | none => none
  | some b =>
    match readRounds lab x.2 b.rounds w.rounds with
    | none => none
    | some (vs, c') =>
      if opensOK X x.2.roots b.rounds (vs.map (·.drawn)) w.rounds w.leaves &&
          wordsOK vs (w.leaves.map colOfLeaf) then
        (blockStep ft b x.1 (vs, w.leaves.map colOfLeaf)).map fun s' => (s', c')
      else none

/-- **The step taken apart.** -/
theorem armStepB_eq_some {S Cl : Type} (X : BCtx) (lab ft : ℕ) (bs : List (Block S Cl)) (k : ℕ)
    (s s' : S) (c c' : ChainCarry) (w : BlockWit) :
    armStepB X lab ft bs k (s, c) w = some (s', c') ↔
      ∃ b vs, bs[k]? = some b ∧ readRounds lab c b.rounds w.rounds = some (vs, c') ∧
        opensOK X c.roots b.rounds (vs.map (·.drawn)) w.rounds w.leaves = true ∧
        wordsOK vs (w.leaves.map colOfLeaf) = true ∧
        blockStep ft b s (vs, w.leaves.map colOfLeaf) = some s' := by
  unfold armStepB
  constructor
  · intro h
    cases hb : bs[k]? with
    | none => rw [hb] at h; simp at h
    | some b =>
      rw [hb] at h
      cases hr : readRounds lab c b.rounds w.rounds with
      | none => simp only [hr] at h; simp at h
      | some p =>
        obtain ⟨vs, c₁⟩ := p
        simp only [hr] at h
        by_cases ho : (opensOK X c.roots b.rounds (vs.map (·.drawn)) w.rounds w.leaves &&
            wordsOK vs (w.leaves.map colOfLeaf)) = true
        · rw [if_pos ho] at h
          obtain ⟨ho, hwd⟩ := Bool.and_eq_true_iff.1 ho
          cases hs : blockStep ft b s (vs, w.leaves.map colOfLeaf) with
          | none => rw [hs] at h; simp at h
          | some s₁ =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨b, vs, rfl, hr, ho, hwd, hs⟩
        · rw [if_neg ho] at h; simp at h
  · rintro ⟨b, vs, hb, hr, ho, hwd, hs⟩
    simp only [hb, hr, ho, hwd, Bool.and_self, if_true, hs, Option.map_some]

end FlashVerify.Arm
