import FlashVerify.Front.RunSt
import FlashVerify.Contract.Statement

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `InitRun`: the run's start state of a public input (Front run stack (3), ruling 257)

The run-level `Init` of the frame `qB` (`QFrameData.Init`) for `Q`. Consumer: Lookup and range's
arm_lemma (`docs/lane-notes/arm-lemma-plan.md` §1, §5 item 5, lane/lookup 9b996eac), whose
`SoundSpec` needs `PubOk pub` (nothing in the run gives it) and the front record's tie to `pub`.

`InitRun pub s₀` has three parts, each a named field:
1. `pubOk : PubOk pub` (the commitment cells are bytes);
2. the front record's public parts are `pub`'s: `commitment`, `prompt`, `output`;
3. every arm is at its start value: `armT`, `armL`, `armB` are `.pre`.

The front record's other fields (`cm`, `rcd`, `leafCm`, `leafRcd`) are left FREE: the front step's
`frontOk` and `seedJOk` refusals test them (`Front/BndSteps.lean`), so the run carries their facts.

**Provenance.** `InitRun` reads `pub` only; no configuration-, plan- or proof-level value. **Who
establishes it:** the front chunk, as the class (a) output of its `ChunkProd`/`FrontSpec` (`PubOk` is
a range check on the 32 commitment cells; the tie is a copy of the public cells into the front
record's cells). That is item 4 of `docs/lane-notes/front-run-stack.md` § "front_exported route,
seat (3)".
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract

/-- **The run's start state of a public input.** -/
structure InitRun {nP nO : ℕ} (pub : PubIn nP nO (F P)) (s₀ : RunSt) : Prop where
  pubOk : PubOk pub
  commitment : s₀.front.commitment = commitmentOf pub
  prompt : s₀.front.prompt = tokensOf pub.prompt
  output : s₀.front.output = tokensOf pub.output
  armT : s₀.armT = .pre
  armL : s₀.armL = .pre
  armB : s₀.armB = .pre

namespace InitRun

variable {nP nO : ℕ} {pub : PubIn nP nO (F P)} {s₀ : RunSt}

/-- A start state is `RunSt.init` of its own front record. -/
theorem eq_init (h : InitRun pub s₀) : s₀ = RunSt.init s₀.front := by
  obtain ⟨f, aT, aL, aB⟩ := s₀
  obtain ⟨_, _, _, _, hT, hL, hB⟩ := h
  cases hT; cases hL; cases hB
  rfl

/-- The front record's public parts are `pub`'s. -/
theorem pubParts (h : InitRun pub s₀) :
    s₀.front.pubParts = (commitmentOf pub, tokensOf pub.prompt, tokensOf pub.output) := by
  show (s₀.front.commitment, s₀.front.prompt, s₀.front.output) = _
  rw [h.commitment, h.prompt, h.output]

/-- **`InitRun` of `RunSt.init f`**: `PubOk` and the three public parts of `f`. -/
theorem of_init (f : FrontRec) (hp : PubOk pub) (hc : f.commitment = commitmentOf pub)
    (hpr : f.prompt = tokensOf pub.prompt) (ho : f.output = tokensOf pub.output) :
    InitRun pub (RunSt.init f) :=
  ⟨hp, hc, hpr, ho, rfl, rfl, rfl⟩

/-- The front record of `RunSt.init f` is `f`. -/
theorem front_init (f : FrontRec) : (RunSt.init f).front = f := rfl

end InitRun

end FlashVerify.Front.RunSt
