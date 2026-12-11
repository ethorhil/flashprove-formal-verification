import FlashVerify.Contract.QFrame
import FlashVerify.Front.BndSteps

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The six boundary duties: a template whose hypotheses are the checklist (ruling 185)

Builder Composition; owner of record Front run stack (ruling 166). The obligations, their provenance and a size
estimate are in `docs/lane-notes/composition-boundary.md`.

**This file proves nothing about any circuit.** `Duty.boundary` packages a one-chunk duty `k … k + 1` from
exactly the three things a boundary circuit must supply, and each hypothesis is NAMED for that thing:

* `chunk_opens_entry_writes_exit`: the chunk's soundness. From the entry record `Bnd k` (the previous chain's END
  cut, the live facts and `Keep`) to the exit cut at `k + 1` (the next chain's START cut, including the new
  `RunCtxH` handle cells) and `sets`, the arm phase and context the boundary writes, or a collision;
* `step_keeps`: the boundary step `QSteps.bnd k` keeps the run's `Keep`;
* `step_makes`: every fact made at `k + 1` holds at the exit, from `sets`.

It is a template, not a closer: an instance is a boundary circuit plus these three proofs. `boundary_span` gives the
span equations `Meets.ofSpans` asks for, so each instance is one row of the join table.

`Duty.boundaryAt` restates the chunk obligation with the cuts given by equations. The six
`QFrameData.<k>Duty` constructors then state it at the chain cuts that `qB_bnd_<k>` names, so an instance writes
its soundness against `cT`/`cL`/`cB` directly, never against `qCut`'s `if` chain.

**First callers (rulings 216/218/220; nothing cites this file yet, so it is PROVED, NOT WIRED):** (1) the join
table `joinTable` / `meets_run` in `Contract/MeetsSpans.lean` (ruling 166; owed by Composition, waits for `Layout`
and `Q` on main), one row per boundary position `tc12, tc23, tl, lb, c12, c23`; (2) the six boundary CIRCUITS
(ruling 224: owner Front run stack, builder Composition), each an instance of one `QFrameData.<k>Duty`.
`Contract/MainB.lean`'s six boundary leaves (on `composition/mainb-map`, which never lands) are the map, not a caller.
-/

namespace FlashVerify.Contract.JoinB

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd)

variable {nP nO : ℕ} {Q : SeqSpec}
variable (B : BFrame nP nO Q) (Fs : Facts Q)

/-- **A boundary duty** `k … k + 1`: one chunk, whose three hypotheses are what the boundary circuit must
supply (module doc). `Duty.idStep` is the special case of a step that changes nothing. -/
def Duty.boundary {k : ℕ} (sets : Q.σ → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ sets s) k (k + 1)))
    (step_keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (step_makes : ∀ (i : Fs.ι) (s s' : Q.σ), Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' →
      sets s' → k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    Duty B Fs k (k + 1) where
  M := 1
  hM := Nat.one_pos
  Mid := fun _ => Bnd B Fs k
  Out := sets
  posAt := fun j => min (k + j) (k + 1)
  pos0 := by omega
  posM := by omega
  mono := by intro i j hij _; omega
  ens := fun _ => chunk
  fwd i balance := fun c hts ha hst => by
    have hi0 : i.val = 0 := by have := i.isLt; omega
    rw [hi0]
    have h0 : min (k + 0) (k + 1) = k := by omega
    have h1 : min (k + (0 + 1)) (k + 1) = k + 1 := by omega
    rw [h0, h1]
    refine chunkFwd_mono ?_ ?_ (chunk_opens_entry_writes_exit balance c hts ha hst)
    · exact fun pub d s h => h
    · exact fun pub d s h => h
  keeps := step_keeps
  makes := step_makes

/-- `Duty.boundary` with the entry and exit cuts given by equations: the chunk obligation is stated against
`entry` and `exit` rather than `B.ArmCut k` and `B.ArmCut (k + 1)`. -/
def Duty.boundaryAt {k : ℕ} {entry exit : DigPred nP nO Q} (h_entry : B.ArmCut k = entry)
    (h_exit : B.ArmCut (k + 1) = exit) (sets : Q.σ → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (fun pub d s => entry pub d s ∧ Fs.Inv k s ∧ B.Keep s)
        (fun pub d s => exit pub d s ∧ sets s) k (k + 1)))
    (step_keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (step_makes : ∀ (i : Fs.ι) (s s' : Q.σ), Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' →
      sets s' → k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    Duty B Fs k (k + 1) :=
  Duty.boundary B Fs sets chunk
    (by subst h_entry; subst h_exit; exact chunk_opens_entry_writes_exit) step_keeps step_makes

/-- **A one-step duty is one row of the join table**: its span equations, as `Meets.ofSpans` wants them. -/
theorem boundary_span {k : ℕ} (D : Duty B Fs k (k + 1)) :
    (DutyAt.mk k (k + 1) D).k = k ∧ (DutyAt.mk k (k + 1) D).k' = k + 1 :=
  ⟨rfl, rfl⟩

/-- **One step is a one-position segment**: a step taken on some witness carries the sequence from `k` to `k + 1`
(the other positions' witnesses are irrelevant to a run of length one). -/
theorem segment_one_of_step {k : ℕ} {s s' : Q.σ} (w : Q.ω k) (h : Q.step k s w = some s') :
    Q.Segment k (k + 1) s s' :=
  ⟨Function.update (fun j => Classical.choice (Q.inh j)) k w, by
    rw [Nat.add_sub_cancel_left]
    simp [SeqSpec.runFrom, h]⟩

/-- **A boundary duty on its step function.** `Duty.boundary` with the chunk obligation stated against a step
`stp` (taken on some witness) instead of `Q.Segment`: from the entry record, the chunk yields a witness `w` and a
state `s'` with `stp s w = some s'`, the exit cut at `s'` and `sets s'`, or a collision. `step_sound` says the step
IS the sequence's step at `k`. With `stp` a concrete boundary step, the chunk's checklist is exactly the named
parts of its `_eq_some` lemma. -/
def Duty.boundaryStep {k : ℕ} {W : Type} (stp : Q.σ → W → Option Q.σ)
    (step_sound : ∀ s w s', stp s w = some s' → Q.Segment k (k + 1) s s')
    (sets : Q.σ → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_step : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, Bnd B Fs k c.pub c.digIn s →
        (∃ w s', stp s w = some s' ∧ B.ArmCut (k + 1) c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (step_makes : ∀ (i : Fs.ι) (s s' : Q.σ), Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' →
      sets s' → k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    Duty B Fs k (k + 1) :=
  Duty.boundary B Fs sets chunk
    (fun balance c hts ha hst s hs => by
      rcases chunk_takes_step balance c hts ha hst s hs with ⟨w, s', h1, h2, h3⟩ | hc
      · exact Or.inl ⟨s', ⟨h2, h3⟩, step_sound s w s' h1⟩
      · exact Or.inr hc)
    step_keeps step_makes

end FlashVerify.Contract.JoinB

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd)
open FlashVerify.Contract.JoinB (BFrame Facts Duty)

noncomputable section QBoundary

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

namespace QFrameData

variable (D : QFrameData nP nO y BW inhB St) (Fq : Facts (Q y BW inhB St))

/-- **`tc12`**: key chain 1's end → key chain 2's start. The chunk must check the sealing and join rounds
and `pJ.answers = ansL rcd`, plus the key-file R3 making checks; `sets` is `ArmT` phase 2 with `sent₁`. -/
def tc12Duty (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (fun pub d s => D.cT .one y.t₁ pub d s ∧ Fq.Inv y.tc12 s ∧ D.Keep s)
        (fun pub d s => D.cT .two 0 pub d s ∧ sets s) y.tc12 (y.tc12 + 1)))
    (step_keeps : ∀ s s', Fq.Inv y.tc12 s → D.Keep s → (Q y BW inhB St).Segment y.tc12 (y.tc12 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.tc12 s → D.Keep s →
      (Q y BW inhB St).Segment y.tc12 (y.tc12 + 1) s s' → sets s' → y.tc12 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.tc12 + 1 → y.tc12 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.tc12 (y.tc12 + 1) :=
  Duty.boundaryAt D.qB Fq D.qB_bnd_tc12.1 D.qB_bnd_tc12.2 sets chunk chunk_opens_entry_writes_exit
    step_keeps step_makes

/-- **`tc23`**: key chain 2's end → key chain 3's start. The chunk must check the seam round; `sets` is
`ArmT` phase 3. -/
def tc23Duty (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (fun pub d s => D.cT .two y.t₂ pub d s ∧ Fq.Inv y.tc23 s ∧ D.Keep s)
        (fun pub d s => D.cT .three 0 pub d s ∧ sets s) y.tc23 (y.tc23 + 1)))
    (step_keeps : ∀ s s', Fq.Inv y.tc23 s → D.Keep s → (Q y BW inhB St).Segment y.tc23 (y.tc23 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.tc23 s → D.Keep s →
      (Q y BW inhB St).Segment y.tc23 (y.tc23 + 1) s s' → sets s' → y.tc23 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.tc23 + 1 → y.tc23 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.tc23 (y.tc23 + 1) :=
  Duty.boundaryAt D.qB Fq D.qB_bnd_tc23.1 D.qB_bnd_tc23.2 sets chunk chunk_opens_entry_writes_exit
    step_keeps step_makes

/-- **`tl`**: key chain 3's end → the link chain's start. The chunk must check the key file's `fin`, hash the
leaf-pair cells into `seedJ` and the leaf handle, and start the link chain (`linkStart`, `startChainW`);
`sets` is `ArmL.run … ctx`. -/
def tlDuty (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (fun pub d s => D.cT .three y.t₃ pub d s ∧ Fq.Inv y.tl s ∧ D.Keep s)
        (fun pub d s => D.cL 0 pub d s ∧ sets s) y.tl (y.tl + 1)))
    (step_keeps : ∀ s s', Fq.Inv y.tl s → D.Keep s → (Q y BW inhB St).Segment y.tl (y.tl + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.tl s → D.Keep s →
      (Q y BW inhB St).Segment y.tl (y.tl + 1) s s' → sets s' → y.tl < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.tl + 1 → y.tl + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.tl (y.tl + 1) :=
  Duty.boundaryAt D.qB Fq D.qB_bnd_tl.1 D.qB_bnd_tl.2 sets chunk chunk_opens_entry_writes_exit
    step_keeps step_makes

/-- **`lb`**: the link chain's end → proof chain 1's start. The chunk must check `cfg = K.cfg`, the run value
from `run₁` (nonzero), `statement`, `taken = []`, `decl = encD declC`, `buildReq`, `okStart` and the front
plains; `sets` is `ArmB.p1 … ctx₁`. -/
def lbDuty (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (fun pub d s => D.cL y.l pub d s ∧ Fq.Inv y.lb s ∧ D.Keep s)
        (fun pub d s => D.cB .one 0 pub d s ∧ sets s) y.lb (y.lb + 1)))
    (step_keeps : ∀ s s', Fq.Inv y.lb s → D.Keep s → (Q y BW inhB St).Segment y.lb (y.lb + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.lb s → D.Keep s →
      (Q y BW inhB St).Segment y.lb (y.lb + 1) s s' → sets s' → y.lb < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.lb + 1 → y.lb + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.lb (y.lb + 1) :=
  Duty.boundaryAt D.qB Fq D.qB_bnd_lb.1 D.qB_bnd_lb.2 sets chunk chunk_opens_entry_writes_exit
    step_keeps step_makes

/-- **`c12`**: proof chain 1's end → proof chain 2's start. The chunk must check `sent₁`, that `ctx₂.run` is the
binding root (not `pJ`'s bytes), `statement`, `taken` from the plan and `decl = empty`; `sets` is
`ArmB2 … sent₁ ctx₂`. -/
def c12Duty (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (fun pub d s => D.cB .one y.b₁ pub d s ∧ Fq.Inv y.c12 s ∧ D.Keep s)
        (fun pub d s => D.cB .two 0 pub d s ∧ sets s) y.c12 (y.c12 + 1)))
    (step_keeps : ∀ s s', Fq.Inv y.c12 s → D.Keep s → (Q y BW inhB St).Segment y.c12 (y.c12 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.c12 s → D.Keep s →
      (Q y BW inhB St).Segment y.c12 (y.c12 + 1) s s' → sets s' → y.c12 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.c12 + 1 → y.c12 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.c12 (y.c12 + 1) :=
  Duty.boundaryAt D.qB Fq D.qB_bnd_c12.1 D.qB_bnd_c12.2 sets chunk chunk_opens_entry_writes_exit
    step_keeps step_makes

/-- **`c23`**: proof chain 2's end → proof chain 3's start. The chunk must check `ctx₃.run` from chain 3's
bytes, the two seals, `taken = [(1, stored sent₁), (2, ⟨ctx₂.run, roots⟩)]`, `decl = empty` and `start₃`'s
refusals; `sets` is `ArmB3 … ctx₃`. -/
def c23Duty (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_opens_entry_writes_exit : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (ChunkFwd (fun pub d s => D.cB .two y.b₂ pub d s ∧ Fq.Inv y.c23 s ∧ D.Keep s)
        (fun pub d s => D.cB .three 0 pub d s ∧ sets s) y.c23 (y.c23 + 1)))
    (step_keeps : ∀ s s', Fq.Inv y.c23 s → D.Keep s → (Q y BW inhB St).Segment y.c23 (y.c23 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.c23 s → D.Keep s →
      (Q y BW inhB St).Segment y.c23 (y.c23 + 1) s s' → sets s' → y.c23 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.c23 + 1 → y.c23 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.c23 (y.c23 + 1) :=
  Duty.boundaryAt D.qB Fq D.qB_bnd_c23.1 D.qB_bnd_c23.2 sets chunk chunk_opens_entry_writes_exit
    step_keeps step_makes

/-! ### The proof-side duties on the concrete steps (ruling 186)

`Front/BndSteps.lean` defines `stepLb`, `stepC12`, `stepC23` with their `_eq_some` iff lemmas, but does not
instantiate `QSteps.bnd` with them. So each constructor below takes that instantiation as a NAMED hypothesis
(`h_bnd_is_step<k>`), together with the map `toW` from `Q`'s boundary witness to the step's witness. The chunk's
obligation is stated against the step, so its checklist is the named parts of `step<k>_eq_some`. -/

/-- At a boundary position, a boundary step taken on a witness is a one-position segment of `Q`. -/
theorem bnd_segment {k : ℕ} {p : Pos} (hp : y.posAt k = p)
    (hb : ∀ (s : RunSt) (w : QWit BW k), stepAt St p k s w = St.bnd k s w.2)
    {s s' : RunSt} (w : BW k) (h : St.bnd k s w = some s') :
    (Q y BW inhB St).Segment k (k + 1) s s' :=
  JoinB.segment_one_of_step (Q := Q y BW inhB St) ((⟨[], []⟩, w) : QWit BW k)
    (by rw [Q_step_bnd hp hb]; exact h)

/-- **`lb` on `stepLb`.** The chunk must give, from the link chain's end cut, a witness `w` with
`stepLb cfgP (toW w) s = some s'` — i.e. every part of `stepLb_eq_some` — and proof chain 1's start cut at `s'`. -/
def lbDutyOfStep {WLb : Type} (cfgP : FlashVerify.Front.RunSt.Bnd.ArmLbPub WLb)
    (toW : BW y.lb → FlashVerify.Front.RunSt.Bnd.LbW WLb)
    (h_bnd_is_stepLb : ∀ s w, St.bnd y.lb s w = FlashVerify.Front.RunSt.Bnd.stepLb cfgP (toW w) s)
    (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_stepLb : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, (D.cL y.l c.pub c.digIn s ∧ Fq.Inv y.lb s ∧ D.Keep s) →
        (∃ w s', FlashVerify.Front.RunSt.Bnd.stepLb cfgP (toW w) s = some s' ∧
          D.cB .one 0 c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fq.Inv y.lb s → D.Keep s → (Q y BW inhB St).Segment y.lb (y.lb + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.lb s → D.Keep s →
      (Q y BW inhB St).Segment y.lb (y.lb + 1) s s' → sets s' → y.lb < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.lb + 1 → y.lb + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.lb (y.lb + 1) :=
  JoinB.Duty.boundaryStep D.qB Fq (fun s w => FlashVerify.Front.RunSt.Bnd.stepLb cfgP (toW w) s)
    (fun s w s' h => bnd_segment Layout.posAt_lb (fun _ _ => rfl) w (by rw [h_bnd_is_stepLb]; exact h))
    sets chunk
    (fun balance c hts ha hst s hs => by
      obtain ⟨hA, hI, hK⟩ := hs
      rw [D.qB_bnd_lb.1] at hA
      rcases chunk_takes_stepLb balance c hts ha hst s ⟨hA, hI, hK⟩ with ⟨w, s', h1, h2, h3⟩ | hc
      · exact Or.inl ⟨w, s', h1, by rw [D.qB_bnd_lb.2]; exact h2, h3⟩
      · exact Or.inr hc)
    step_keeps step_makes

/-- **`c12` on `stepC12`.** From proof chain 1's end cut, a witness with `stepC12 cfgP (toW w) s = some s'` (every
part of `stepC12_eq_some`) and proof chain 2's start cut at `s'`. -/
def c12DutyOfStep {W₁ W₂ WJ : Type} (cfgP : FlashVerify.Front.RunSt.Bnd.ArmBPub W₁ W₂ WJ)
    (toW : BW y.c12 → FlashVerify.Front.RunSt.Bnd.C12W W₁ WJ)
    (h_bnd_is_stepC12 : ∀ s w, St.bnd y.c12 s w = FlashVerify.Front.RunSt.Bnd.stepC12 cfgP (toW w) s)
    (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_stepC12 : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, (D.cB .one y.b₁ c.pub c.digIn s ∧ Fq.Inv y.c12 s ∧ D.Keep s) →
        (∃ w s', FlashVerify.Front.RunSt.Bnd.stepC12 cfgP (toW w) s = some s' ∧
          D.cB .two 0 c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fq.Inv y.c12 s → D.Keep s → (Q y BW inhB St).Segment y.c12 (y.c12 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.c12 s → D.Keep s →
      (Q y BW inhB St).Segment y.c12 (y.c12 + 1) s s' → sets s' → y.c12 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.c12 + 1 → y.c12 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.c12 (y.c12 + 1) :=
  JoinB.Duty.boundaryStep D.qB Fq (fun s w => FlashVerify.Front.RunSt.Bnd.stepC12 cfgP (toW w) s)
    (fun s w s' h => bnd_segment Layout.posAt_c12 (fun _ _ => rfl) w (by rw [h_bnd_is_stepC12]; exact h))
    sets chunk
    (fun balance c hts ha hst s hs => by
      obtain ⟨hA, hI, hK⟩ := hs
      rw [D.qB_bnd_c12.1] at hA
      rcases chunk_takes_stepC12 balance c hts ha hst s ⟨hA, hI, hK⟩ with ⟨w, s', h1, h2, h3⟩ | hc
      · exact Or.inl ⟨w, s', h1, by rw [D.qB_bnd_c12.2]; exact h2, h3⟩
      · exact Or.inr hc)
    step_keeps step_makes

/-- **`c23` on `stepC23`.** From proof chain 2's end cut, a witness with `stepC23 cfgP (toW w) s = some s'` (every
part of `stepC23_eq_some`) and proof chain 3's start cut at `s'`. -/
def c23DutyOfStep {W₁ W₂ WJ : Type} (cfgP : FlashVerify.Front.RunSt.Bnd.ArmBPub W₁ W₂ WJ)
    (toW : BW y.c23 → FlashVerify.Front.RunSt.Bnd.C23W W₂)
    (h_bnd_is_stepC23 : ∀ s w, St.bnd y.c23 s w = FlashVerify.Front.RunSt.Bnd.stepC23 cfgP (toW w) s)
    (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_stepC23 : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, (D.cB .two y.b₂ c.pub c.digIn s ∧ Fq.Inv y.c23 s ∧ D.Keep s) →
        (∃ w s', FlashVerify.Front.RunSt.Bnd.stepC23 cfgP (toW w) s = some s' ∧
          D.cB .three 0 c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fq.Inv y.c23 s → D.Keep s → (Q y BW inhB St).Segment y.c23 (y.c23 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.c23 s → D.Keep s →
      (Q y BW inhB St).Segment y.c23 (y.c23 + 1) s s' → sets s' → y.c23 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.c23 + 1 → y.c23 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.c23 (y.c23 + 1) :=
  JoinB.Duty.boundaryStep D.qB Fq (fun s w => FlashVerify.Front.RunSt.Bnd.stepC23 cfgP (toW w) s)
    (fun s w s' h => bnd_segment Layout.posAt_c23 (fun _ _ => rfl) w (by rw [h_bnd_is_stepC23]; exact h))
    sets chunk
    (fun balance c hts ha hst s hs => by
      obtain ⟨hA, hI, hK⟩ := hs
      rw [D.qB_bnd_c23.1] at hA
      rcases chunk_takes_stepC23 balance c hts ha hst s ⟨hA, hI, hK⟩ with ⟨w, s', h1, h2, h3⟩ | hc
      · exact Or.inl ⟨w, s', h1, by rw [D.qB_bnd_c23.2]; exact h2, h3⟩
      · exact Or.inr hc)
    step_keeps step_makes

/-! ### Any boundary on any step function, and the key side (ruling 186; Lead 5 after it)

`bndDutyOfStep` is the general form of the three constructors above: a boundary position `k` (its `posAt`
lemma), the cut equations `qB_bnd_<k>`, a step function `stp` with its witness map `toW`, and the instantiation
`h_bnd_is_step`. The key-side constructors below take `stp` itself as a parameter, because `front`/`tc12`/`tc23`/`tl`
have no concrete step on any ref yet. When Front run stack lands `stepTc12`, `stepTc23` and `stepTl`, each instance
is `stp := step<k> cfgP`, and the checklist becomes that step's `_eq_some`. -/

/-- **A boundary duty at position `k` on a step function `stp`.** -/
def bndDutyOfStep {k : ℕ} {p : Pos} (hp : y.posAt k = p)
    (hb : ∀ (s : RunSt) (w : QWit BW k), stepAt St p k s w = St.bnd k s w.2)
    {entry exit : DigPred nP nO (Q y BW inhB St)} (h_entry : D.qB.ArmCut k = entry)
    (h_exit : D.qB.ArmCut (k + 1) = exit) {W : Type} (stp : RunSt → W → Option RunSt) (toW : BW k → W)
    (h_bnd_is_step : ∀ s w, St.bnd k s w = stp s (toW w))
    (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_step : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, (entry c.pub c.digIn s ∧ Fq.Inv k s ∧ D.Keep s) →
        (∃ w s', stp s (toW w) = some s' ∧ exit c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fq.Inv k s → D.Keep s → (Q y BW inhB St).Segment k (k + 1) s s' → D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv k s → D.Keep s →
      (Q y BW inhB St).Segment k (k + 1) s s' → sets s' → k < (Fq.fact i).made →
      (Fq.fact i).made ≤ k + 1 → k + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq k (k + 1) :=
  JoinB.Duty.boundaryStep D.qB Fq (fun s w => stp s (toW w))
    (fun s w s' h => bnd_segment hp hb w (by rw [h_bnd_is_step]; exact h))
    sets chunk
    (fun balance c hts ha hst s hs => by
      obtain ⟨hA, hI, hK⟩ := hs
      rw [h_entry] at hA
      rcases chunk_takes_step balance c hts ha hst s ⟨hA, hI, hK⟩ with ⟨w, s', h1, h2, h3⟩ | hc
      · exact Or.inl ⟨w, s', h1, by rw [h_exit]; exact h2, h3⟩
      · exact Or.inr hc)
    step_keeps step_makes

/-- **`tc12` on its step** (step not yet concrete): key chain 1's end → key chain 2's start. -/
def tc12DutyOfStep {W : Type} (stp : RunSt → W → Option RunSt) (toW : BW y.tc12 → W)
    (h_bnd_is_step : ∀ s w, St.bnd y.tc12 s w = stp s (toW w))
    (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_step : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, (D.cT .one y.t₁ c.pub c.digIn s ∧ Fq.Inv y.tc12 s ∧ D.Keep s) →
        (∃ w s', stp s (toW w) = some s' ∧ D.cT .two 0 c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fq.Inv y.tc12 s → D.Keep s → (Q y BW inhB St).Segment y.tc12 (y.tc12 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.tc12 s → D.Keep s →
      (Q y BW inhB St).Segment y.tc12 (y.tc12 + 1) s s' → sets s' → y.tc12 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.tc12 + 1 → y.tc12 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.tc12 (y.tc12 + 1) :=
  D.bndDutyOfStep Fq Layout.posAt_tc12 (fun _ _ => rfl) D.qB_bnd_tc12.1 D.qB_bnd_tc12.2 stp toW
    h_bnd_is_step sets chunk chunk_takes_step step_keeps step_makes

/-- **`tc23` on its step** (step not yet concrete): key chain 2's end → key chain 3's start. -/
def tc23DutyOfStep {W : Type} (stp : RunSt → W → Option RunSt) (toW : BW y.tc23 → W)
    (h_bnd_is_step : ∀ s w, St.bnd y.tc23 s w = stp s (toW w))
    (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_step : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, (D.cT .two y.t₂ c.pub c.digIn s ∧ Fq.Inv y.tc23 s ∧ D.Keep s) →
        (∃ w s', stp s (toW w) = some s' ∧ D.cT .three 0 c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fq.Inv y.tc23 s → D.Keep s → (Q y BW inhB St).Segment y.tc23 (y.tc23 + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.tc23 s → D.Keep s →
      (Q y BW inhB St).Segment y.tc23 (y.tc23 + 1) s s' → sets s' → y.tc23 < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.tc23 + 1 → y.tc23 + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.tc23 (y.tc23 + 1) :=
  D.bndDutyOfStep Fq Layout.posAt_tc23 (fun _ _ => rfl) D.qB_bnd_tc23.1 D.qB_bnd_tc23.2 stp toW
    h_bnd_is_step sets chunk chunk_takes_step step_keeps step_makes

/-- **`tl` on its step** (step not yet concrete): key chain 3's end → the link chain's start. -/
def tlDutyOfStep {W : Type} (stp : RunSt → W → Option RunSt) (toW : BW y.tl → W)
    (h_bnd_is_step : ∀ s w, St.bnd y.tl s w = stp s (toW w))
    (sets : RunSt → Prop) (chunk : Ensemble (F P) (ChunkPub nP nO))
    (chunk_takes_step : ∀ balance : Balance (F P), chunk.Soundness balance (fun _ _ => True)
      (fun c => ∀ s, (D.cT .three y.t₃ c.pub c.digIn s ∧ Fq.Inv y.tl s ∧ D.Keep s) →
        (∃ w s', stp s (toW w) = some s' ∧ D.cL 0 c.pub c.digOut s' ∧ sets s') ∨ Blake2bCollision))
    (step_keeps : ∀ s s', Fq.Inv y.tl s → D.Keep s → (Q y BW inhB St).Segment y.tl (y.tl + 1) s s' →
      D.Keep s')
    (step_makes : ∀ (i : Fq.ι) (s s' : RunSt), Fq.Inv y.tl s → D.Keep s →
      (Q y BW inhB St).Segment y.tl (y.tl + 1) s s' → sets s' → y.tl < (Fq.fact i).made →
      (Fq.fact i).made ≤ y.tl + 1 → y.tl + 1 ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty D.qB Fq y.tl (y.tl + 1) :=
  D.bndDutyOfStep Fq Layout.posAt_tl (fun _ _ => rfl) D.qB_bnd_tl.1 D.qB_bnd_tl.2 stp toW
    h_bnd_is_step sets chunk chunk_takes_step step_keeps step_makes

end QFrameData

end QBoundary

/-! ## The six duties on `Q` with its concrete boundary steps (`Bnd.qSteps`)

`Front/BndSteps.lean` assembles every boundary step into `Bnd.qSteps y C PT PL PB : QSteps (fun _ => BndW …)`,
with `bndAt_<pos>` giving each position's step. On that `Q` the instantiation hypotheses `h_bnd_is_step<k>` are
those lemmas, so they are DISCHARGED here, not assumed. Each instance is a partial application: what remains (the
`sets` predicate, the chunk, `chunk_takes_step…`, `step_keeps`, `step_makes`) is exactly what the boundary circuit
and the run-level `Keep`/`Facts` must supply. The checklist is that step's `_eq_some`. -/

noncomputable section QBoundaryConcrete

variable {nP nO : ℕ} {y : Layout} {WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type}
  {inhB : ∀ _ : ℕ, Nonempty (Bnd.BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB)} {C : QChains}
  (PT : Bnd.ArmTPub WF WS₁ WJ WS₂ WTl) (PL : Bnd.ArmLbPub WLb) (PB : Bnd.ArmBPub W₁ W₂ WJB)
  (D : QFrameData nP nO y (fun _ => Bnd.BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) inhB
    (Bnd.qSteps y C PT PL PB))
  (Fq : Facts (Q y (fun _ => Bnd.BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) inhB (Bnd.qSteps y C PT PL PB)))

namespace QFrameData

/-- **`tc12` on `Q` with `qSteps`**: on `stepTc12 PT`, the instantiation discharged by `bndAt_tc12`. -/
def tc12DutyQ :=
  D.tc12DutyOfStep Fq (fun s w => Bnd.stepTc12 PT w s) Bnd.BndW.tc12
    (fun s w => Bnd.bndAt_tc12 y PT PL PB s w)

/-- **`tc23` on `Q` with `qSteps`**: on `stepTc23 PT`, by `bndAt_tc23`. -/
def tc23DutyQ :=
  D.tc23DutyOfStep Fq (fun s w => Bnd.stepTc23 PT w s) Bnd.BndW.tc23
    (fun s w => Bnd.bndAt_tc23 y PT PL PB s w)

/-- **`tl` on `Q` with `qSteps`**: on `stepTl PT`, by `bndAt_tl`. -/
def tlDutyQ :=
  D.tlDutyOfStep Fq (fun s w => Bnd.stepTl PT w s) Bnd.BndW.tl
    (fun s w => Bnd.bndAt_tl y PT PL PB s w)

/-- **`lb` on `Q` with `qSteps`**: on `stepLb PL`, by `bndAt_lb`. -/
def lbDutyQ :=
  D.lbDutyOfStep Fq PL Bnd.BndW.lb (fun s w => Bnd.bndAt_lb y PT PL PB s w)

/-- **`c12` on `Q` with `qSteps`**: on `stepC12 PB`, by `bndAt_c12`. -/
def c12DutyQ :=
  D.c12DutyOfStep Fq PB Bnd.BndW.c12 (fun s w => Bnd.bndAt_c12 y PT PL PB s w)

/-- **`c23` on `Q` with `qSteps`**: on `stepC23 PB`, by `bndAt_c23`. -/
def c23DutyQ :=
  D.c23DutyOfStep Fq PB Bnd.BndW.c23 (fun s w => Bnd.bndAt_c23 y PT PL PB s w)

end QFrameData

end QBoundaryConcrete

end FlashVerify.Front.RunSt
