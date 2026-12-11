import FlashVerify.Lane.Prox.K12ChunkSeq
import FlashVerify.Lane.Prox.K12OpensSplit
import FlashVerify.Arm.StepR

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

/-! # Route (A): K12's local step with `armStepB`'s two checks (prox-6, 14 Nov)

**Why.** `OpensTie` (`K12ArmLift.lean`) has to hold for *every* input list a K12 run accepts. But
`readPart` is only `readRounds` + `blockStep`, and `blockStep` checks neither Merkle paths nor
words below the prime. `armStepB` (`Arm/Step.lean`) does both checks *beside* `blockStep`, so a
local run implies neither, and `OpensTie` as stated cannot be paid (lead's ruling, 14 Nov:
reclassified; `K12ArmLift` is in effect open). Route (A), ruled class (a): the local step does the
same checks `armStepB` does. The words check copies upstream `runCore`'s
`need … (viewWordsBelowPrime vᵢ)` (`Johnson/Desc/Block.lean:736`), which runs before any chain.

**What this file gives.** `readPartG` = `armStepB`'s guard, then `readPart` unchanged. So every fact
about `readPart`/`runParts`/`seq` carries over through `runPartsG_base`/`segmentG_base`, and nothing
existing is edited. `opensTie_of_runPartsG` is the **term** `OpensTie` asked for: from a guarded run,
the leaves exist, match the columns, pass `opensOK` over the whole block, and pass the words test.
Per part → whole uses `K12OpensSplit.opensOK_append` (roots carried by `readRounds_roots`) and
`viewWordsBelowPrime` over `++`.

**Not here: who pays the guard.** The chunk soundness pays it from the cells (`K12ChunkBaseReadG`).
Its words half needs `value < P` on each message and column word cell, which is **the circuit's
obligation** (a `canonicalWord` range check per word, ruled option (i)). It is never assumed of
prover-supplied data.

The words test is spelled `Arm.wordsOK views w.base.cols` (`Arm/Step.lean:177`, `rfl` to upstream's
`viewWordsBelowPrime ⟨views, w.base.cols⟩`), so there is ONE definition by name, the one agreed with
Enc (ruling 252 Q1).

**Context in the state (Gate C, ruling 134, route (i)).** `guard X`, `readPartG X`, `runPartsG X` and
their lemmas take a VALUE-LEVEL `X : Arm.BCtx`; they are sound when `X := Arm.BCtx.of K R` with `R`
read from the state. The sequence is `seqGR i K lab ft` (state `State × Arm.RunCtx`, static `K`), whose
segments are guarded `runPartsG (BCtx.of K R)` runs (`runPartsG_of_segmentR`) and keep `R`
(`seqGR_ctx_const`). The old `seqG i X` (a `BCtx` fixed before `∀ pub`) is deleted. **The switch is
done in this change**: `Lloc₁₂ := seqGR` (`K12Duty.lean`), `armLift` through `opensTie_of_runPartsG`
with `OpensTie` dropped (`K12ArmLift.lean`). The guarded `chunkSoundR` twin over `seqGR` is `K12ChunkSoundG.chunkFwdRG` / `chunkSoundRG`; it pays
`K12Duty.FwdR` (the duty's `hK`) in `K12ChunkSoundG.hK_of_twin`, wired into
`K12ChunkSoundG.k12Duty₁_sound_twin` (ruling 252). -/

namespace FlashVerify.Lane.Prox.K12ChunkSeqG

open FlashVerify.Contract FlashVerify.Compose
open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Lane.Head.RoundChannel (readRounds rootsOf)
open FlashVerify.Lane.Prox.K12ChunkSeq (State Input readPart runParts parts seq)

/-- A part's input with the opened leaves (salt and path) that `armStepB`'s witness carries. -/
structure InputG where
  base : Input
  leaves : List OpenedLeaf

/-- **`armStepB`'s guard at one part**: paths against the part's own start roots, words below the
prime on the views and columns, and the columns are the leaves' columns. -/
def guard (X : Arm.BCtx) (b : Block T12 Unit) (s : State) (w : InputG)
    (views : List Fmt.RoundView) : Bool :=
  Arm.opensOK X s.chain.roots b.rounds (views.map (·.drawn)) w.base.rounds w.leaves &&
    Arm.wordsOK views w.base.cols &&
    (w.leaves.map Arm.colOfLeaf == w.base.cols)

/-- **The guarded part step**: read, check the guard, then the unchanged `readPart`. -/
def readPartG (X : Arm.BCtx) (lab ft : Nat) (b : Block T12 Unit) (s : State) (w : InputG) :
    Option (State × BWit) :=
  match readRounds lab s.chain b.rounds w.base.rounds with
  | none => none
  | some (views, _) => if guard X b s w views then readPart lab ft b s w.base else none

/-- **The guarded local sequence, context in the state** (ruling 134; route (i)): the state is
`State × Arm.RunCtx`, the guard is checked at `Arm.BCtx.of K R` for the state's own `R`, and `R` is
kept. Only the static `K : Arm.BCfg` (configuration R4.9, plan R4.3) is a Lean argument; the run
value, statement, taken trees and `decl` are per proof and live in the state (`Arm/StepR.lean`).
This replaces the old `seqG i (X : Arm.BCtx)`, which fixed a per-proof `BCtx` before `∀ pub`. -/
def seqGR (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat) : SeqSpec where
  σ := State × Arm.RunCtx
  ω _ := InputG
  step k x w := ((parts i)[k]?).bind fun b =>
    (readPartG (Arm.BCtx.of K x.2) lab ft b x.1 w).map fun y => (y.1, x.2)
  len := (parts i).length
  inh _ := ⟨⟨⟨[], []⟩, []⟩⟩

def runPartsG (X : Arm.BCtx) (lab ft : Nat) : List (Block T12 Unit) → List InputG → State →
    Option (State × List BWit)
  | [], [], s => some (s, [])
  | b :: bs, w :: ws, s => do
    let (s', wit) ← readPartG X lab ft b s w
    let (s'', wits) ← runPartsG X lab ft bs ws s'
    return (s'', wit :: wits)
  | _, _, _ => none

/-! ## The guarded step taken apart -/

theorem readPart_some' (lab ft : Nat) (b : Block T12 Unit) (s s' : State) (w : Input)
    (wit : BWit) (h : readPart lab ft b s w = some (s', wit)) :
    readRounds lab s.chain b.rounds w.rounds = some (wit.1, s'.chain) ∧ wit.2 = w.cols := by
  unfold readPart at h
  cases hr : readRounds lab s.chain b.rounds w.rounds with
  | none => simp [hr] at h
  | some rc =>
    cases hb : blockStep ft b s.test (rc.1, w.cols) with
    | none => simp [hr, hb] at h
    | some test =>
      simp only [hr, hb, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem readPartG_some (X : Arm.BCtx) (lab ft : Nat) (b : Block T12 Unit) (s s' : State)
    (w : InputG) (wit : BWit) (h : readPartG X lab ft b s w = some (s', wit)) :
    readPart lab ft b s w.base = some (s', wit) ∧ guard X b s w wit.1 = true := by
  unfold readPartG at h
  cases hr : readRounds lab s.chain b.rounds w.base.rounds with
  | none => simp [hr] at h
  | some rc =>
    obtain ⟨views, c⟩ := rc
    simp only [hr] at h
    by_cases hg : guard X b s w views = true
    · rw [if_pos hg] at h
      refine ⟨h, ?_⟩
      have := (readPart_some' lab ft b s s' w.base wit h).1
      rw [hr] at this
      have hv : views = wit.1 := (Prod.mk.inj (Option.some.inj this)).1
      rw [← hv]; exact hg
    · rw [if_neg hg] at h; cases h

/-- From the guard and an accepted `readPart`, the guarded step accepts too (the converse; what the
chunk soundness uses to build guarded runs). -/
theorem readPartG_of (X : Arm.BCtx) (lab ft : Nat) (b : Block T12 Unit) (s s' : State)
    (w : InputG) (wit : BWit) (h : readPart lab ft b s w.base = some (s', wit))
    (hg : guard X b s w wit.1 = true) : readPartG X lab ft b s w = some (s', wit) := by
  have hr := (readPart_some' lab ft b s s' w.base wit h).1
  unfold readPartG
  rw [hr]
  simp only
  rw [if_pos hg]
  exact h

theorem runPartsG_base (X : Arm.BCtx) (lab ft : Nat) :
    ∀ (bs : List (Block T12 Unit)) (ws : List InputG) (s t : State) (wits : List BWit),
      runPartsG X lab ft bs ws s = some (t, wits) →
      runParts lab ft bs (ws.map (·.base)) s = some (t, wits)
  | [], [], s, t, wits, h => h
  | b :: bs, w :: ws, s, t, wits, h => by
    simp only [runPartsG] at h
    cases hr : readPartG X lab ft b s w with
    | none => simp [hr] at h
    | some r =>
      obtain ⟨r1, r2⟩ := r
      cases ht : runPartsG X lab ft bs ws r1 with
      | none => simp [hr, ht] at h
      | some z =>
        obtain ⟨z1, z2⟩ := z
        simp only [hr, ht, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h1 := (readPartG_some X lab ft b s r1 w r2 hr).1
        have h2 := runPartsG_base X lab ft bs ws r1 z1 z2 ht
        simp [runParts, h1, h2]
  | [], _ :: _, _, _, _, h => by simp [runPartsG] at h
  | _ :: _, [], _, _, _, h => by simp [runPartsG] at h

/-! ## The context-carrying sequence taken apart -/

/-- **One step of `seqGR`**: the context is kept, and the part's guarded step ran at
`BCtx.of K R`. -/
theorem seqGR_step_some (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft k : Nat)
    (x y : State × Arm.RunCtx) (w : InputG) (h : (seqGR i K lab ft).step k x w = some y) :
    y.2 = x.2 ∧ ∃ (b : Block T12 Unit) (wit : BWit), (parts i)[k]? = some b ∧
      readPartG (Arm.BCtx.of K x.2) lab ft b x.1 w = some (y.1, wit) := by
  change (((parts i)[k]?).bind fun b =>
    (readPartG (Arm.BCtx.of K x.2) lab ft b x.1 w).map fun y => (y.1, x.2)) = some y at h
  cases hb : (parts i)[k]? with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb, Option.bind_some] at h
    cases hr : readPartG (Arm.BCtx.of K x.2) lab ft b x.1 w with
    | none => rw [hr] at h; cases h
    | some r =>
      obtain ⟨r1, r2⟩ := r
      rw [hr, Option.map_some] at h
      obtain rfl := Option.some.inj h
      exact ⟨rfl, b, r2, rfl, hr⟩

/-- **Running `seqGR` never changes the context.** -/
theorem seqGR_runFrom_ctx (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (ws : ∀ j, (seqGR i K lab ft).ω j) (n : Nat) :
    ∀ (k : Nat) (x y : State × Arm.RunCtx), (seqGR i K lab ft).runFrom ws k n x = some y →
      y.2 = x.2 := by
  induction n with
  | zero =>
    intro k x y h
    change some x = some y at h
    obtain rfl := Option.some.inj h
    rfl
  | succ n ih =>
    intro k x y h
    change ((seqGR i K lab ft).step k x (ws k)).bind ((seqGR i K lab ft).runFrom ws (k + 1) n) =
      some y at h
    cases hs : (seqGR i K lab ft).step k x (ws k) with
    | none => rw [hs] at h; cases h
    | some z =>
      rw [hs, Option.bind_some] at h
      exact (ih (k + 1) z y h).trans (seqGR_step_some i K lab ft k x z (ws k) hs).1

/-- **The context is constant along `seqGR`** (as `ChainSeq.chainSeq_ctx_const`). -/
theorem seqGR_ctx_const (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat) {k k' : Nat}
    {x y : State × Arm.RunCtx} (h : (seqGR i K lab ft).Segment k k' x y) : y.2 = x.2 := by
  obtain ⟨ws, h⟩ := h
  exact seqGR_runFrom_ctx i K lab ft ws (k' - k) k x y h

/-- **A run of `seqGR` from `k` to the end is a guarded `runPartsG` of the parts from `k`**, at
the state's own context. -/
theorem runPartsG_of_runFromR (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (ws : ∀ j, (seqGR i K lab ft).ω j) :
    ∀ (n k : Nat) (x y : State × Arm.RunCtx), k + n = (parts i).length →
      (seqGR i K lab ft).runFrom ws k n x = some y →
      y.2 = x.2 ∧ ∃ (inputs : List InputG) (wits : List BWit),
        runPartsG (Arm.BCtx.of K x.2) lab ft ((parts i).drop k) inputs x.1 = some (y.1, wits) := by
  intro n
  induction n with
  | zero =>
    intro k x y hk h
    change some x = some y at h
    obtain rfl := Option.some.inj h
    have hd : (parts i).drop k = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨rfl, [], [], by rw [hd]; rfl⟩
  | succ n ih =>
    intro k x y hk h
    have hk' : k < (parts i).length := by omega
    change ((seqGR i K lab ft).step k x (ws k)).bind ((seqGR i K lab ft).runFrom ws (k + 1) n) =
      some y at h
    cases hs : (seqGR i K lab ft).step k x (ws k) with
    | none => rw [hs] at h; cases h
    | some z =>
      rw [hs, Option.bind_some] at h
      obtain ⟨hz, b, wit, hb, hr⟩ := seqGR_step_some i K lab ft k x z (ws k) hs
      obtain ⟨hy, inputs, wits, hrun⟩ := ih (k + 1) z y (by omega) h
      rw [hz] at hrun
      refine ⟨hy.trans hz, (ws k : InputG) :: inputs, wit :: wits, ?_⟩
      have hb' : (parts i)[k] = b := by
        rw [List.getElem?_eq_getElem hk'] at hb
        exact Option.some.inj hb
      rw [List.drop_eq_getElem_cons hk', hb']
      simp [runPartsG, hr, hrun]

/-- **A whole segment of `seqGR`** keeps the context and is a guarded `runPartsG` of all the
parts at `BCtx.of K R`, `R` the start state's context. -/
theorem runPartsG_of_segmentR (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (x y : State × Arm.RunCtx) (h : (seqGR i K lab ft).Segment 0 (seqGR i K lab ft).len x y) :
    y.2 = x.2 ∧ ∃ (inputs : List InputG) (wits : List BWit),
      runPartsG (Arm.BCtx.of K x.2) lab ft (parts i) inputs x.1 = some (y.1, wits) := by
  obtain ⟨ws, h⟩ := h
  have := runPartsG_of_runFromR i K lab ft ws ((seqGR i K lab ft).len - 0) 0 x y
    (by show 0 + ((parts i).length - 0) = _; omega) h
  rw [List.drop_zero] at this
  exact this

/-! ## `OpensTie` as a term -/

theorem flatten_cons' (x : BWit) (xs : List BWit) :
    K12Stages.flatten (x :: xs) = K12Stages.bwit_append x (K12Stages.flatten xs) := by
  change (x :: xs).foldl K12Stages.bwit_append ([], []) = _
  rw [List.foldl_cons, K12Stages.flatten_acc, K12Stages.bwit_nil_append]

theorem words_append (r₁ r₂ : List Fmt.RoundView) (o₁ o₂ : List OpenedColumn)
    (h₁ : viewWordsBelowPrime ⟨r₁, o₁⟩ = true) (h₂ : viewWordsBelowPrime ⟨r₂, o₂⟩ = true) :
    viewWordsBelowPrime ⟨r₁ ++ r₂, o₁ ++ o₂⟩ = true := by
  simp only [viewWordsBelowPrime, List.all_append, Bool.and_eq_true] at h₁ h₂ ⊢
  exact ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩

/-- **`OpensTie`'s conclusion, proved from a guarded run.** -/
theorem opensTie_of_runPartsG (X : Arm.BCtx) (lab ft : Nat) :
    ∀ (bs : List (Block T12 Unit)) (ws : List InputG) (s t : State) (wits : List BWit),
      runPartsG X lab ft bs ws s = some (t, wits) →
      (ws.flatMap (·.leaves)).map Arm.colOfLeaf = (ws.map (·.base)).flatMap (·.cols) ∧
      Arm.opensOK X s.chain.roots (bs.flatMap (·.rounds))
          ((K12Stages.flatten wits).1.map (·.drawn)) ((ws.map (·.base)).flatMap (·.rounds))
          (ws.flatMap (·.leaves)) = true ∧
      viewWordsBelowPrime ⟨(K12Stages.flatten wits).1,
          (ws.flatMap (·.leaves)).map Arm.colOfLeaf⟩ = true
  | [], [], s, t, wits, h => by
    simp only [runPartsG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, rfl⟩
    exact K12OpensSplit.opensOK_nil_rounds X s.chain.roots
  | b :: bs, w :: ws, s, t, wits, h => by
    simp only [runPartsG] at h
    cases hr : readPartG X lab ft b s w with
    | none => simp [hr] at h
    | some r =>
      obtain ⟨r1, r2⟩ := r
      cases ht : runPartsG X lab ft bs ws r1 with
      | none => simp [hr, ht] at h
      | some z =>
        obtain ⟨z1, z2⟩ := z
        simp only [hr, ht, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hp, hg⟩ := readPartG_some X lab ft b s r1 w r2 hr
        obtain ⟨hrd, hc2⟩ := readPart_some' lab ft b s r1 w.base r2 hp
        obtain ⟨ihc, iho, ihw⟩ := opensTie_of_runPartsG X lab ft bs ws r1 z1 z2 ht
        simp only [guard, Bool.and_eq_true, beq_iff_eq] at hg
        obtain ⟨⟨ho, hw⟩, hcl⟩ := hg
        obtain ⟨lw, lv⟩ := FlashVerify.Arm.readRounds_length lab _ _ _ _ _ hrd
        have hroots := FlashVerify.Arm.readRounds_roots lab _ _ _ _ _ hrd
        rw [flatten_cons']
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.map_cons, List.map_append]
          rw [hcl, ihc]
        · simp only [List.flatMap_cons, List.map_cons, K12Stages.bwit_append, List.map_append]
          rw [hroots] at iho
          exact K12OpensSplit.opensOK_append X s.chain.roots b.rounds _ _ _ w.base.rounds _
            w.leaves _ (by simp [lv]) lw ho iho
        · simp only [List.flatMap_cons, List.map_append, K12Stages.bwit_append]
          rw [hcl]
          exact words_append _ _ _ _ hw ihw
  | [], _ :: _, _, _, _, h => by simp [runPartsG] at h
  | _ :: _, [], _, _, _, h => by simp [runPartsG] at h

end FlashVerify.Lane.Prox.K12ChunkSeqG
