import FlashVerify.Contract.LaneBnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `LensDown` from a per-step obligation (4.4, 15 Nov 2026)

`LensDown ℓ` (`LaneBnd.lean`) asks that every WHOLE-run segment inside the lane's span project to a
local segment of the lane's part. The lead ruled it an **instantiation obligation**: discharged when
the lens is CONSTRUCTED, not assumed. Nothing in the tree proves one; every occurrence is either the
definition or a hypothesis (`ChainSeq.Placed.down`, `Placed.owes_local`, Lookup's `K3DutyB`).

**Two things that look like they give it and do not.**

* `LensFixes` fixes the **frame** across whole segments in the span. `LensDown` is about the other
  half — that the lens's own part MOVES along `L` — so the frame law cannot supply it.
* `Lens.ofDerived` takes `law` as an ARGUMENT, and `law` runs the other way (a local segment gives a
  whole segment). Nothing in a lens's fields relates `Q`'s steps to `L`'s.

So the obligation is irreducibly about `Q`'s steps inside the span. What this file does is reduce it
from a statement about SEGMENTS to one about a SINGLE STEP, which a lane can read off its block's
semantics: `StepDown` says one whole step inside the span projects to a local segment, and
`lensDown_of_step` chains them over the run. **The lane still owes `StepDown`; it no longer owes an
induction over `runFrom`.**

Note `StepDown`'s conclusion is a `Segment`, not a step: one whole block step may advance the lane's
local run by several positions, or by none.
-/

namespace FlashVerify.Contract.JoinB

open FlashVerify.Contract
open FlashVerify.Contract.Join (Lens)

variable {Q : SeqSpec}

/-- One step of `runFrom`. A local copy of `Lane.Enc.K2ChunkSeqC.runFrom_one`, which `Contract` may
not import; same proof. -/
theorem runFrom_one' (ws : ∀ j, Q.ω j) (k : ℕ) (x : Q.σ) :
    Q.runFrom ws k 1 x = Q.step k x (ws k) := by
  show (Q.step k x (ws k)).bind (Q.runFrom ws (k + 1) 0) = _
  cases Q.step k x (ws k) <;> rfl

/-- **One whole step projects into the lane.** The per-step form of `LensDown`: a single step of the
whole run, taken at a position inside the lane's span, carries the lane's part along a local
segment. A lane discharges this from its block's own semantics. -/
def StepDown {L : SeqSpec} (ℓ : Lens Q L) : Prop :=
  ∀ k s w s', ℓ.lo ≤ k → k < ℓ.hi → Q.step k s w = some s' →
    L.Segment (ℓ.lpos k) (ℓ.lpos (k + 1)) (ℓ.get s) (ℓ.get s')

/-- **`LensDown` from `StepDown`**, by induction over the run. `hmono` is the monotonicity of `lpos`
that the lens does not carry as a field (`chunkFwd_liftAt` takes it the same way). -/
theorem lensDown_of_step {L : SeqSpec} {ℓ : Lens Q L}
    (hmono : ∀ p p', p ≤ p' → ℓ.lpos p ≤ ℓ.lpos p')
    (hstep : StepDown ℓ) : LensDown ℓ := by
  intro p p' s s' hlo hpp hhi hseg
  obtain ⟨ws, hrun⟩ := hseg
  have key : ∀ n q x y, ℓ.lo ≤ q → q + n ≤ ℓ.hi → Q.runFrom ws q n x = some y →
      L.Segment (ℓ.lpos q) (ℓ.lpos (q + n)) (ℓ.get x) (ℓ.get y) := by
    intro n
    induction n with
    | zero =>
      intro q x y _ _ hr
      have hr' : (some x : Option Q.σ) = some y := hr
      have hxy : x = y := Option.some.inj hr'
      subst hxy
      simpa using SeqSpec.segment_refl L (ℓ.lpos q) (ℓ.get x)
    | succ n ih =>
      intro q x y hq hhi' hr
      rw [show n + 1 = 1 + n from Nat.add_comm n 1, SeqSpec.runFrom_add, runFrom_one'] at hr
      cases hs : Q.step q x (ws q) with
      | none => rw [hs] at hr; simp at hr
      | some z =>
        rw [hs, Option.bind_some] at hr
        have h1 : L.Segment (ℓ.lpos q) (ℓ.lpos (q + 1)) (ℓ.get x) (ℓ.get z) :=
          hstep q x (ws q) z hq (by omega) hs
        have h2 : L.Segment (ℓ.lpos (q + 1)) (ℓ.lpos (q + 1 + n)) (ℓ.get z) (ℓ.get y) :=
          ih (q + 1) z y (by omega) (by omega) hr
        have h3 := SeqSpec.segment_trans L (hmono q (q + 1) (by omega))
          (hmono (q + 1) (q + 1 + n) (by omega)) h1 h2
        rwa [show q + 1 + n = q + (n + 1) from by omega] at h3
  have h := key (p' - p) p s s' hlo (by omega) hrun
  rwa [show p + (p' - p) = p' from by omega] at h

end FlashVerify.Contract.JoinB
