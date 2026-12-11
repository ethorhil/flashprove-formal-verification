import FlashVerify.Lane.Batch.K10RowVals

/-!
# Chunk D's exit cut: the closing's delta (entry core copied, round views carried)

**Why the output core cannot be written by chunk D.** At phase 1 the old relation (`K10RowCut.relR`,
through `K10CoreView.relD`) asks the output core cells to read `Serial.firstCore s'` for the state
`s' = putRec s ⟨none, closeOut …, d2.st⟩` the closing returns. The core reading `absCore` is a
**parameter** of the whole lane (`CC`, `absCore` are never fixed), and `firstCore s'` holds the
statement `d2.st` (beginRun, then spendAsMask) and the frame's new single rows (`foldOutput`: the
form `c.fixLow`, the kept forms, `d[0]`, `d[1]`, the target). No gadget can make an arbitrary
`absCore` read them: that is a duty on whoever fixes `CC`, not a circuit of this lane. Besides, the
arithmetic parts need the run rows' targets and mask sums, which are in the statement (the abstract
core) and are not in the run-row read (`K10RowVals`: a plan skeleton plus the pair bits only).

**The cheapest exit form (this file).** At phase 1 the cut does not read `firstCore s'`. It holds
* the entry core cells `CC` (**copied**, 0 cells of work) and the 20 rest cells (copied, as before),
* the step's round-view cells `VC` (read by `rv` as the views and columns; **copied** from the step
  row's hint cells), 9 + 9 k cells for 2 + k round views (BAT draw 3; FOLD epsilon sum and draw 6;
  each FOLD round c0, c2, g 9),

and reads the state **the closing returns from the entry state behind those cells, at those
views** (`Exit`): the entry state `s0` (the copied core and rest represent it), its entry checks
`BeforeD` and `ValsAt` (chunk D's own checks), the step `stepD s0 views = some s`, and `AfterD s`.
`unique`: `s0` is unique up to a collision (4.4's `FirstBlockRel`), and the step is a function.

* `relO`: phase ≠ 1 is `relIn` = `K10RowVals.relRV … K` (skeleton plus values: the run-row handle
  read as `rowHandleV K s`; over core `CC × VC`; the view cells are scratch at entry), phase 1 is
  `Exit`. (Until 9 Nov this was `K10RowCut.relR`, the full-stream handle; swapped here, only `relIn`
  and `base_of_in` changed.)
* `toIn`, `entry_of_in` (the previous chunk's duty: `K10RowVals.entry_of_rowsV`,
  `K10CoreView.entry_of_view`), `base_of_in` (the entry core and rest represent the entry state).
* **`exit_of_step`**: chunk D's transport (the copies and the step's own checks give `Exit`).
* **`exit_close`** (for the consumer): an exit cut gives the entry state `s0`, K10's `Guards` at the
  carried views and `s = putRec s0 ⟨none, closeOut …, d2.st⟩` (by `K10Chunk.stepD_split`, the
  checks→yes direction), i.e. exactly the premises of `K10.k10_sound` / `K10.k10_mask` /
  `K10Step.batch_of_sparse`.

**The consumer's duty (named).** The chunk that enters on this exit cut (the first chain's next
block, K9's `shut`; or a fused D+shut row) represents `s` in its own cut. Its BAT/FOLD/`d[0]` parts
are `k10_sound` (target: BAT 6 cells per run row, FOLD epsilon 3, FOLD round 15 per round; gamma =
the views' draws), `k10_mask`/`batch_of_sparse` (`d[0]`: 3 cells per entry per flagged row, 3 per
entry for `· s`; at `D = 8192` ≈ 24.6k cells for the `Mul` rows, the blob ≈ 3.07k compressions), all
fed from `exit_close`; the run rows' targets and mask sums must be read from the statement (not in
the run-row blob yet). The bookkeeping (`d2.st`, link + 1, mask none, next first, owed none) is a
duty on the fixed `CC`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10OutCut

open OnBytes
open FlashVerify.Contract
open FlashVerify.Pilot
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.First (S)
open Air.Flat

variable (CC : TypeMap) [ProvableType CC] (VC : TypeMap) [ProvableType VC]
  (absCore : CC (F P) → Serial.FirstCore)
  (rv : VC (F P) → List Fmt.RoundView × List OpenedColumn) (n : ℕ) (Q : Par) (ft : ℕ)
  (K : K10RowVals.RowK)

/-- The core cells with the exit view cells. -/
abbrev CO : TypeMap := ProvablePair CC VC

/-- The core reading ignores the view cells (their reading is `Exit`'s). -/
def absCoreO (x : CO CC VC (F P)) : Serial.FirstCore := absCore x.1

/-- The entry relation (phase ≠ 1): K10RowVals' skeleton-plus-values cut (the run-row handle read
as `rowHandleV K s`), over the core with the view cells. -/
abbrev relIn : StateRelR (K10Chunk.seqD Q ft).σ :=
  K10RowVals.relRV (CO CC VC) (absCoreO CC VC absCore) n Q ft K

/-- The cut's cells, spelled out (also on expressions). -/
abbrev OCells (T : Type) : Type :=
  (ProvablePair (ProvablePair (K10CoreView.CoreCells (K10RowCut.CoreH (CO CC VC)) n)
    Serial.RestCut) field) T

/-- The original core cells. -/
def coreOf {T : Type} (x : OCells CC VC n T) : CC T := x.1.1.1.1.1

/-- The round-view cells. -/
def viewOf {T : Type} (x : OCells CC VC n T) : VC T := x.1.1.1.1.2

/-- The rest cells (the 20-cell log handle). -/
def restOf {T : Type} (x : OCells CC VC n T) : Serial.RestCut T := x.1.2

/-- **The closing's exit**: the state the closing returns, at the carried views, from the entry
state that the copied core and rest cells represent (with chunk D's entry checks on it). -/
def Exit (x : OCells CC VC n (F P)) (s : S) : Prop :=
  ∃ s0, (Serial.FirstBlockRel CC absCore).rel.Rel (coreOf CC VC n x, restOf CC VC n x) s0 ∧
    K10Chunk.BeforeD Q s0 ∧ K10Chunk.ValsAt Q s0 (rv (viewOf CC VC n x)).1 ∧
    K10Chunk.stepD Q ft s0 (rv (viewOf CC VC n x)) = some s ∧ K10Chunk.AfterD s

omit [ProvableType VC] in
theorem exit_unique (x : OCells CC VC n (F P)) (s s' : S)
    (h : Exit CC VC absCore rv n Q ft x s) (h' : Exit CC VC absCore rv n Q ft x s') :
    s = s' ∨ HashCollision := by
  obtain ⟨s0, hb, -, -, hs, -⟩ := h
  obtain ⟨s0', hb', -, -, hs', -⟩ := h'
  rcases (Serial.FirstBlockRel CC absCore).rel.unique _ s0 s0' hb hb' with e | c
  · subst e
    rw [hs] at hs'
    exact Or.inl (Option.some.inj hs')
  · exact Or.inr c

/-- **Chunk D's cut relation with the closing's exit**: K10RowVals' relation off phase 1, the
closing's delta (`Exit`) at phase 1. -/
def relO : StateRelR (K10Chunk.seqD Q ft).σ where
  Cells := (relIn CC VC absCore n Q ft K).Cells
  Rel x s := (x.2 ≠ 1 → (relIn CC VC absCore n Q ft K).Rel x s) ∧
    (x.2 = 1 → Exit CC VC absCore rv n Q ft x s)
  unique x s s' h h' := by
    by_cases h1 : x.2 = 1
    · exact exit_unique CC VC absCore rv n Q ft x s s' (h.2 h1) (h'.2 h1)
    · exact (relIn CC VC absCore n Q ft K).unique x s s' (h.1 h1) (h'.1 h1)

/-- At entry the relation is K10RowVals'. -/
theorem toIn {x : (relO CC VC absCore rv n Q ft K).Cells (F P)} {s : S}
    (h : (relO CC VC absCore rv n Q ft K).Rel x s) (h0 : x.2 = 0) :
    (relIn CC VC absCore n Q ft K).Rel x s :=
  h.1 (by rw [h0]; exact zero_ne_one)

/-- **The previous chunk's duty**: K10RowVals' entry relation at phase 0
(`K10RowVals.entry_of_rowsV`: the view, and the handle `rowHandleV K s`). -/
theorem entry_of_in {x : (relO CC VC absCore rv n Q ft K).Cells (F P)} {s : S}
    (h : (relIn CC VC absCore n Q ft K).Rel x s) (h0 : x.2 = 0) :
    (relO CC VC absCore rv n Q ft K).Rel x s :=
  ⟨fun _ => h, fun h1 => absurd (h0.symm.trans h1) zero_ne_one⟩

/-- The entry relation's core and rest cells represent the state in 4.4's `FirstBlockRel`. -/
theorem base_of_in {x : (relIn CC VC absCore n Q ft K).Cells (F P)} {s : S}
    (h : (relIn CC VC absCore n Q ft K).Rel x s) :
    (Serial.FirstBlockRel CC absCore).rel.Rel (coreOf CC VC n x, restOf CC VC n x) s := by
  have hb := (K10CoreView.forget (K10RowCut.CoreH (CO CC VC))
    (K10RowCut.absCoreH (CO CC VC) (absCoreO CC VC absCore)) n Q ft
    (K10RowVals.toViewV (CO CC VC) (absCoreO CC VC absCore) n Q ft K h)).1
  exact ⟨hb.1, hb.2⟩

/-- **Chunk D's transport**: from the entry relation at phase 0, the step's checks on the views,
the copied core and rest cells and the views carried in the output's view cells, the output at
phase 1 represents the state the step returns. -/
theorem exit_of_step {x o : (relO CC VC absCore rv n Q ft K).Cells (F P)} {s s' : S}
    (h : (relO CC VC absCore rv n Q ft K).Rel x s) (h0 : x.2 = 0) (h1 : o.2 = 1)
    (hc : coreOf CC VC n o = coreOf CC VC n x) (hr : restOf CC VC n o = restOf CC VC n x)
    (hB : K10Chunk.BeforeD Q s) (hv : K10Chunk.ValsAt Q s (rv (viewOf CC VC n o)).1)
    (hst : K10Chunk.stepD Q ft s (rv (viewOf CC VC n o)) = some s') (hA : K10Chunk.AfterD s') :
    (relO CC VC absCore rv n Q ft K).Rel o s' := by
  refine ⟨fun h1' => absurd h1 h1', fun _ => ⟨s, ?_, hB, hv, hst, hA⟩⟩
  rw [hc, hr]
  exact base_of_in CC VC absCore n Q ft K (toIn CC VC absCore rv n Q ft K h h0)

omit [ProvableType VC] in
/-- **What the consumer reads** (checks→yes direction of upstream's `close_yes_split`, through
`K10Chunk.stepD_split`): an exit cut gives the entry state, K10's `Guards` at the carried views,
and the state as the closing's record written back. -/
theorem exit_close {x : OCells CC VC n (F P)} {s : S} (h : Exit CC VC absCore rv n Q ft x s) :
    ∃ s0, (Serial.FirstBlockRel CC absCore).rel.Rel (coreOf CC VC n x, restOf CC VC n x) s0 ∧
      K10Chunk.BeforeD Q s0 ∧
      ∃ G lay row m d2 sum eps ms,
        K10.Guards (K9.recOf s0).owed (K9.recOf s0).frame (K9.recOf s0).st (entries Q)
          ((rv (viewOf CC VC n x)).1.map noDigest) G lay row m d2 sum eps ms ∧
        s = K9.putRec s0
          ⟨none, K10.closeOut (K9.recOf s0).frame G lay row m d2.st sum eps ms, d2.st⟩ := by
  obtain ⟨s0, hb, hB, hv, hs, -⟩ := h
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, hst, -⟩ :=
    K10Chunk.stepD_split hB ft (rv (viewOf CC VC n x)).1 (rv (viewOf CC VC n x)).2 hv
  rw [Prod.mk.eta, hs] at hst
  exact ⟨s0, hb, hB, G, lay, row, m, d2, sum, eps, ms, hg, Option.some.inj hst⟩

/-- Cut width: K10RowVals' (= K10RowCut's) over the core with the view cells. -/
theorem relO_size : ProvableType.size (relO CC VC absCore rv n Q ft K).Cells =
    ProvableType.size CC + ProvableType.size VC + 65 + 17 * n := by
  change ProvableType.size (relIn CC VC absCore n Q ft K).Cells = _
  rw [K10RowVals.relRV_size]
  rfl

end FlashVerify.Lane.Batch.K10OutCut
