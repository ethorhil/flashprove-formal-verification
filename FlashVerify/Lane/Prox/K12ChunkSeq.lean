import FlashVerify.Lane.Prox.K12Kind
import FlashVerify.Lane.Head.RoundChannel.Reader

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! K12-C's executable whole-part sequence. A position includes the actual
transcript reads and the upstream block step. Positions count parts, including
roundless parts; transcript counters are state, not sequence positions.
Mapping the micro rows and their pending fold accumulator to these positions
is a separate, still required circuit duty. -/
namespace FlashVerify.Lane.Prox.K12ChunkSeq

open FlashVerify.Contract FlashVerify.Compose
open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Lane.Head.RoundChannel (readRounds)

structure State where
  test : T12
  chain : ChainCarry

/-- Only raw transcript items/nonces and columns are supplied. Views are
computed by RC-1's readRounds, whose readRound calls Fmt.Chain.queryW. -/
structure Input where
  rounds : List (List Fmt.ItemValue × Nat)
  cols : List OpenedColumn

def readPart (lab ft : Nat) (b : Block T12 Unit) (s : State) (w : Input) :
    Option (State × BWit) := do
  let (views, chain) ← readRounds lab s.chain b.rounds w.rounds
  let wit : BWit := (views, w.cols)
  let test ← blockStep ft b s.test wit
  return (⟨test, chain⟩, wit)

def parts (i : K12Kind.Instance) : List (Block T12 Unit) :=
  K12Stages.k12Parts guardedProximityTestParts (K12Kind.params i)
    (K12Kind.first i) (K12Kind.rest i) (K12Kind.laid i)

def seq (i : K12Kind.Instance) (lab ft : Nat) : SeqSpec where
  σ := State
  ω _ := Input
  step k s w := ((parts i)[k]?).bind fun b => (readPart lab ft b s w).map Prod.fst
  len := (parts i).length
  inh _ := ⟨⟨[], []⟩⟩

/-- Successful execution records the very witness passed to blockStep. -/
theorem readPart_step (lab ft : Nat) (b : Block T12 Unit) (s s' : State) (w : Input)
    (wit : BWit) (h : readPart lab ft b s w = some (s', wit)) :
    blockStep ft b s.test wit = some s'.test := by
  unfold readPart at h
  cases hr : readRounds lab s.chain b.rounds w.rounds with
  | none => simp [hr] at h
  | some rc =>
    cases hb : blockStep ft b s.test (rc.1, w.cols) with
    | none => simp [hr, hb] at h
    | some test =>
      simp only [hr, hb, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hb

/-- The actual RC-1 chain plus a part adapter's blockStep result constructs
the executable part transition, preserving the transcript's roots and work. -/
theorem readPart_of_chain (lab ft : Nat) (b : Block T12 Unit) (s : State) (t' : T12)
    (x y : Head.RoundChannel.CarryC (F P)) (w : Input) (views : List Fmt.RoundView)
    (hr : Head.RoundChannel.ReadChain lab x b.rounds w.rounds views y)
    (hx : x.Holds s.chain)
    (hb : blockStep ft b s.test (views, w.cols) = some t') :
    ∃ c', readPart lab ft b s w = some (⟨t', c'⟩, (views, w.cols)) ∧ y.Holds c' ∧
      c'.roots = s.chain.roots ++ w.rounds.flatMap (fun r => Head.RoundChannel.rootsOf r.1) ∧
      c'.work = s.chain.work := by
  obtain ⟨c', hc, hy, hroots, hwork⟩ :=
    Head.RoundChannel.readsOfChain lab b.rounds x y w.rounds views s.chain hr hx
  refine ⟨c', ?_, hy, hroots, hwork⟩
  simp [readPart, hc, hb, bind, pure, Option.bind]

theorem segment_one (i : K12Kind.Instance) (lab ft k : Nat) (b : Block T12 Unit)
    (s s' : State) (w : Input) (wit : BWit) (hp : (parts i)[k]? = some b)
    (h : readPart lab ft b s w = some (s', wit)) :
    (seq i lab ft).Segment k (k + 1) s s' := by
  refine ⟨fun _ => w, ?_⟩
  simp [SeqSpec.runFrom, seq, hp, h]

def runParts (lab ft : Nat) : List (Block T12 Unit) → List Input → State →
    Option (State × List BWit)
  | [], [], s => some (s, [])
  | b :: bs, w :: ws, s => do
    let (s', wit) ← readPart lab ft b s w
    let (s'', wits) ← runParts lab ft bs ws s'
    return (s'', wit :: wits)
  | _, _, _ => none

/-- Transcript reads cannot replace a part's executable decision. Every
successful refined run gives the exact list of whole-part blockStep facts. -/
theorem runParts_steps (lab ft : Nat) (bs : List (Block T12 Unit)) (ws : List Input)
    (s s' : State) (wits : List BWit)
    (h : runParts lab ft bs ws s = some (s', wits)) :
    FlashVerify.Compose.steps ft bs wits s.test = some s'.test := by
  induction bs generalizing ws s wits with
  | nil =>
    cases ws with
    | nil =>
      simp only [runParts, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | cons w ws => simp [runParts] at h
  | cons b bs ih =>
    cases ws with
    | nil => simp [runParts] at h
    | cons w ws =>
      simp only [runParts] at h
      cases hr : readPart lab ft b s w with
      | none => simp [hr] at h
      | some r =>
        cases ht : runParts lab ft bs ws r.1 with
        | none => simp [hr, ht] at h
        | some z =>
          simp only [hr, ht, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hs, hw⟩
          rw [← hw, FlashVerify.Compose.steps, readPart_step lab ft b s r.1 w r.2 hr]
          simp only [Option.bind_some]
          exact ih ws r.1 z.2 (by simpa only [← hs, Prod.mk.eta] using ht)

/-- A successful run of the actual instance's guarded parts has K12-9's
whole-kind conclusion, with the authenticated views as its flattened witness.
This is an executable refinement lemma, not ensemble soundness. -/
theorem whole_kind (i : K12Kind.Instance) (lab ft : Nat) (ws : List Input)
    (s s' : State) (wits : List BWit)
    (h : runParts lab ft (parts i) ws s = some (s', wits)) :
    blockStep ft (K12Kind.kind i) s.test (K12Stages.flatten wits) = some s'.test := by
  exact K12Stages.k12_steps guardedProximityTestParts (K12Kind.params i)
    (K12Kind.first i) (K12Kind.rest i) (K12Kind.rounds i) (K12Kind.stages_cons i)
    (K12Kind.rounds_made i) (K12Kind.oracles_made i) wits s.test s'.test
    (runParts_steps lab ft (parts i) ws s s' wits h)

end FlashVerify.Lane.Prox.K12ChunkSeq
