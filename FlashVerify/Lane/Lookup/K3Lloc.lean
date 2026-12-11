import FlashVerify.Lane.Lookup.K3ChunkView
import FlashVerify.Lane.Head.RoundChannel.Slot
import FlashVerify.Lane.Head.RoundChannel.Facts
import FlashVerify.Lane.Lookup.K3LaySpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, card K3-C piece 4: the chain step that keeps its round view

**The fact this file is built on.** `K3Chunk.roundStep` (`:66-72`) calls `Fmt.Chain.queryW` and
matches `some (c, _)` — it **discards `blocks`**. And `blocks` is exactly where the draws live:
`Contract.RoundOK` (`Channels.lean:80`) is `queryW … = some (…, blocks) ∧ drawnOf m.drawn =
Fmt.drawRound .two e k (Fmt.rowOf blocks)`. So a round's view is a function of the chain state and
the witness, computed by the very call `roundStep` throws away
(`docs/lane-notes/K3-piece4-sizing.md` §12).

**`roundStepV` is that call, discarding less**: the next chain state *and* the round's
`Fmt.RoundView`. It is the step the block-local spec for link 24's K3-calls block (`p3`) needs, so
that spec produces one view per round from its own witness and `LensDown`
(`Contract/LaneBnd.lean:557`) becomes dischargeable **by construction** rather than assumed — the
witnesses of two lenses at one offset are otherwise independent, since `SeqSpec.Segment` quantifies
them existentially (`Contract/Compose.lean:54`).

**Why the chain lens will be free.** `roundStepV` makes the *same* `queryW` call as `roundStep`, so
its chain component is equal by construction, not by proof: that is `roundStepV_fst`.

**Scope of this file today.** The step and its agreement with `roundStep`, and nothing else. The
block-local spec, its two lenses and `LensDown` come next, on top of a checked base rather than
under one. The remaining tie — that the view `roundStepV` derives from the witness is the view
`K3ChunkView.viewOfRow` builds from a step row's cells — needs `wordsBA` injectivity, which exists
and is audited (`Lane/Head/RoundChannel/Slot.lean:95`), with its equal-lengths side condition free
here; **where that lemma should live is an open interface question with the lead** (§14a), so this
file does not reach for it yet.
-/

namespace FlashVerify.Lane.Lookup.K3Lloc

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Lane.Lookup.K3Chunk (Shape TS RH roundStep)
open FlashVerify.Lane.Lookup.K3ChunkView (itemsOf viewOfRow)
open FlashVerify.Lane.Head.RoundChannel (wordsBA_inj)
open FlashVerify.Lane.Lookup.K3LaySpec (LayS layStep layQ)
open FlashVerify.Pilot.ChunkVmM (PlanE)
open OnBytes.Model (Aff)

/-- **One round on the chain, keeping its view**: `K3Chunk.roundStep`'s own `queryW` call, returning
the next chain state together with the `Fmt.RoundView` the round's message and draws make. The
message words become the view's items (`itemsOf`); the draws are `Fmt.drawRound` on the row of the
blocks `roundStep` discards, which is the same expression `Contract.RoundOK` uses. -/
def roundStepV (lab : ℕ) (sh : Shape) (s : TS) (w : List UInt64 × ℕ) :
    Option (TS × Fmt.RoundView) :=
  if w.1.length = sh.n then
    match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.rc⟩ (wordsBA w.1) sh.kd 0 w.2
        sh.K with
    | some (c, blocks) =>
        some (⟨c.rho, c.round⟩, ⟨itemsOf w.1, Fmt.drawRound .two sh.e sh.kd (Fmt.rowOf blocks)⟩)
    | none => none
  else none

/-- **The chain half is `roundStep` exactly.** `roundStepV` differs from `K3Chunk.roundStep` only in
discarding less, so a block-local spec stepping with `roundStepV` carries the chain through the same
states the chunk's own sequence does — by construction, not by a proof about two computations. -/
theorem roundStepV_fst (lab : ℕ) (sh : Shape) (s : TS) (w : List UInt64 × ℕ) :
    (roundStepV lab sh s w).map Prod.fst = roundStep lab sh s w := by
  unfold roundStepV roundStep
  -- `split` alone takes the FIRST `if` it finds, which is one side's only: the two bodies are
  -- separate definitions even though they are written alike, so the other side keeps an unreduced
  -- `if` and `rfl` cannot close either branch (gate `chk-...-120232-39884`, two errors at one line).
  -- Split both sides together on the shared condition, then case the one shared `queryW` call.
  by_cases hl : w.1.length = sh.n
  · rw [if_pos hl, if_pos hl]
    cases hq : Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.rc⟩ (wordsBA w.1) sh.kd 0
        w.2 sh.K with
    | none => rfl
    | some p => obtain ⟨c, blocks⟩ := p; rfl
  · rw [if_neg hl, if_neg hl]
    rfl

/-- The view a successful `roundStepV` returns, named for the next file. -/
theorem roundStepV_view {lab : ℕ} {sh : Shape} {s s' : TS} {w : List UInt64 × ℕ}
    {v : Fmt.RoundView} (h : roundStepV lab sh s w = some (s', v)) :
    v.vals = itemsOf w.1 := by
  unfold roundStepV at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h


/-! ## The tie to a step row's cells

`roundStepV` builds the view from the **witness**; `K3ChunkView.viewOfRow` builds it from a step
row's **cells**. They agree, and this is the lemma that says so — the one place where the two
layers meet.

`wordsBA_inj` is **Head's** (`Lane/Head/RoundChannel/Slot.lean:95`, audited at
`Axioms/Lane/Head.lean:229`), imported rather than copied: a local copy would be unaudited while
sharing a bare name with an audited one, and `branch-check:582` credits any audited full name
ending in `.<bare name>` — so the copy would be **reported as audited with nothing having printed
its axioms** (lead's ruling, 15 Nov, option 2). Head's module is on `main`, so this import carries
no landing-order constraint. **No audit line is added here for it: it is Head's declaration and
Head audits it.**

Note the equality is injectivity **at equal lengths**, and the side condition is free: `roundStep`
and `roundStepV` both guard `w.1.length = sh.n`, and the row's `msg : Vector (Word F) sh.n` has
that length by construction.
-/

/-- **The witness-built view is the cell-built view.** Given a row whose drawn cells are the round's
draws (`RoundOK`'s second conjunct, `hdr`) and a witness whose words spell the row's message
(`hw`, which is how `RoundOK`'s `queryW` equation relates them — equal only **after `wordsBA`**),
the view `roundStepV` derives equals `K3ChunkView.viewOfRow` of the row. -/
theorem view_eq_of_roundOK {n : ℕ} {e : Fmt.Entry} {kd : Fmt.Kind} {h : RH n e (F P)}
    {blocks : Array ByteArray}
    (hdr : drawnOf h.drawn = Fmt.drawRound .two e kd (Fmt.rowOf blocks))
    {w : List UInt64} (hlen : w.length = n)
    (hw : wordsBA w = wordsBA (h.msg.toList.map wordOf)) :
    (⟨itemsOf w, Fmt.drawRound .two e kd (Fmt.rowOf blocks)⟩ : Fmt.RoundView) = viewOfRow h := by
  have hlen' : w.length = (h.msg.toList.map wordOf).length := by
    simp [hlen]
  have hwe : w = h.msg.toList.map wordOf := wordsBA_inj _ _ hlen' hw
  rw [hwe, ← hdr]
  rfl


/-! ## The block-local spec: chain and record advancing together

Head's shape, not a new one. `K7Lens.Lens7` takes `Lens Q (q7 …)` where `q7`'s state is
`k7Get s rho = ⟨entS s, s.out.reply, rho⟩` — **the record's fields and the chain value together** —
with `ω = List UInt64 × ℕ` and a step that calls `queryW` (`Pilot/K7Chunk.lean:47`,
`Lane/Head/K7Tie.lean:180`). That is the only shape that can work here, and §16 says why: a lens
whose local spec omits the chain puts the chain in the **frame**, and `frame_put` then pins it
across a span whose positions are rounds.

So `LState` carries both, `ω` is the **chain** witness, and the record's view is **derived** by
`roundStepV` rather than witnessed independently. `layQ`'s own `ω` is `List Fmt.RoundView`; this
spec supplies those views instead of quantifying over them, which is what makes the down-direction
provable by construction (`docs/lane-notes/K3-piece4-sizing.md` §7a, §12, §16).
-/

/-- **The block-local state at K3's positions**: the chain inside the place, and the record with
the views heard so far. -/
structure LState where
  ts : TS
  lay : LayS

/-- **One position of the block-local run.** A round position runs `roundStepV` on the chain and
appends the view it derives to the record; position `n` is the decide, which leaves the chain
alone. The single witness drives both halves — that is the whole point. -/
def llocStep (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n k : ℕ)
    (t : LState) (w : List UInt64 × ℕ) : Option LState :=
  if k < n then
    match plan[k]? with
    | some e =>
        (roundStepV lab (shapes e.1) t.ts w).bind fun p =>
          (layStep claim p3 n k t.lay [p.2]).map fun lay' => ⟨p.1, lay'⟩
    | none => none
  else if k = n then
    (layStep claim p3 n k t.lay []).map fun lay' => ⟨t.ts, lay'⟩
  else none

/-- **The block-local sequence**: `n` round positions then the decide, one chain witness each. -/
abbrev lloc (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ) :
    SeqSpec where
  σ := LState
  ω _ := List UInt64 × ℕ
  step := llocStep lab shapes plan claim p3 n
  len := n + 1
  inh _ := ⟨([], 0)⟩

/-- **Every block-local step is a `layQ` step on the record half**, for views this step supplies
rather than views quantified over. This is the one-step content of the down-direction that
`K3LaySpec.owes_step` now takes as `hdown`; the segment form is its induction. -/
theorem llocStep_lay {lab : ℕ} {m : ℕ} {shapes : Fin m → Shape} {plan : List (PlanE m 0)}
    {Cl : Type} {claim : Aff → Cl} {p3 : VerifiableInference.Desc.First.Look.P} {n k : ℕ}
    {t t' : LState} {w : List UInt64 × ℕ}
    (h : llocStep lab shapes plan claim p3 n k t w = some t') :
    ∃ ws, layStep claim p3 n k t.lay ws = some t'.lay := by
  unfold llocStep at h
  split at h
  · split at h
    · rename_i p _
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lay', hlay, h⟩ := Option.map_eq_some_iff.mp h
      exact ⟨[q.2], by rw [hlay]; cases h; rfl⟩
    · cases h
  · split at h
    · obtain ⟨lay', hlay, h⟩ := Option.map_eq_some_iff.mp h
      exact ⟨[], by rw [hlay]; cases h; rfl⟩
    · cases h


/-! ## The down-direction, by construction

**The views are DERIVED FROM THE CHAIN STEP, not supplied by the prover.** `layQ`'s own `ω` is
`List Fmt.RoundView`, so a spec that quantified over the views would hand a prover freedom that a
derived view does not: it could choose views unrelated to the round the chain actually ran. Here
the single witness is the **chain** witness, and `roundStepV` computes the view from it, so there
is nothing left to choose. That is why `hdown` is **provable** here where it is **assumed** in
`K3LaySpec.owes_step`, and it is Head's `q7` instinct — `ω` is the chain witness and the record
effect is derived (`Pilot/K7Chunk.lean:47`).
-/

/-- **Every block-local run is a `layQ` run on the record half.** The witness function is built
*along* the run rather than mapped pointwise from `ws`, because the view at position `k` depends on
the state at `k`. `runFrom_congr` makes the glue cheap: witnesses outside `[k, k + steps)` are
irrelevant, so patching position `k` cannot disturb the tail. -/
theorem lloc_runFrom_lay (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ) :
    ∀ (steps k : ℕ) (t t' : LState) (ws : ∀ j, (lloc lab shapes plan claim p3 n).ω j),
      (lloc lab shapes plan claim p3 n).runFrom ws k steps t = some t' →
      ∃ ws' : ∀ j, (layQ claim p3 n).ω j,
        (layQ claim p3 n).runFrom ws' k steps t.lay = some t'.lay := by
  intro steps
  induction steps with
  | zero =>
    intro k t t' _ h
    refine ⟨fun _ => [], ?_⟩
    have ht : t = t' := by simpa [SeqSpec.runFrom] using h
    subst ht
    rfl
  | succ s ih =>
    intro k t t' ws h
    simp only [SeqSpec.runFrom] at h
    obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv⟩ := llocStep_lay h1
    obtain ⟨ws'', hws''⟩ := ih (k + 1) t1 t' ws h2
    refine ⟨fun j => if j = k then v else ws'' j, ?_⟩
    -- the tail is unaffected: the patched witness differs from `ws''` only at `k`, and
    -- `runFrom_congr` says only `[k+1, k+1+s)` matters there.
    have hcong : (layQ claim p3 n).runFrom (fun j => if j = k then v else ws'' j) (k + 1) s t1.lay
        = (layQ claim p3 n).runFrom ws'' (k + 1) s t1.lay :=
      SeqSpec.runFrom_congr (layQ claim p3 n) _ ws'' (k + 1) s t1.lay
        (fun j hj _ => if_neg (by omega))
    -- `simp` is deliberate here rather than `simp only` + `rw`: an earlier attempt let `simp only`
    -- normalise `k = k` to `True` and then could not rewrite the term it had just moved.
    simp [SeqSpec.runFrom, hv, hcong, hws'']

/-- The `Segment` form of the same fact. -/
theorem lloc_segment_lay (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ)
    {a b : ℕ} {t t' : LState}
    (h : (lloc lab shapes plan claim p3 n).Segment a b t t') :
    (layQ claim p3 n).Segment a b t.lay t'.lay := by
  obtain ⟨ws, hws⟩ := h
  exact lloc_runFrom_lay lab shapes plan claim p3 n (b - a) a t t' ws hws

/-- **`K3LaySpec.owes_step`'s `hdown`, at a real `Lloc`.** `lloc`'s positions are `0 … n + 1`, so at
`j₀ = 0` this is literally the premise that theorem takes — which is what turns it from
instantiable-in-principle into instantiable here. -/
theorem hdown_lloc (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ) :
    ∀ t t', (lloc lab shapes plan claim p3 n).Segment 0 (0 + (n + 1)) t t' →
      (layQ claim p3 n).Segment 0 (n + 1) (LState.lay t) (LState.lay t') := by
  intro t t' h
  -- not `rfl`: `Nat.add` recurses on its SECOND argument, so `0 + n` is not definitionally `n`
  -- for a variable `n`.
  rw [Nat.zero_add] at h
  exact lloc_segment_lay lab shapes plan claim p3 n h


/-! ## `owes_step` at the real `lloc`

`K3LaySpec.owes_step` with its `get` and `hdown` **supplied**, not bound: `get := LState.lay`,
`j₀ := 0`, `hdown := hdown_lloc`. So the lens side of K3's owed fact is no longer a hypothesis at
this block.

**Scope — read before citing.** This closes **only** `owes_step`'s `get`/`hdown` premise. Every
other premise is still a bound hypothesis, unchanged from `owes_step`, and each stays bound for a
stated reason:

* `hp` (`placeAt X 24 false = some p3`), `hs` (`p3.shape = some h3`), `hX` (`k6PubC X`),
  `hcensus` (`seatSh p h3 ∧ 0 < h3.v`), `ht` (the head's take count), `hns` (`X.H.ns = nsP`),
  `hZ` (`InScope Z`), `hXZ` (`publicOf … = .ok X`): **class (c)**, facts of the stored public
  files. Nothing in this lane concludes them at the stored files; closing them is not this file's
  work and none is closed here.
* `Entry3 p3 (t.lay).rcd` on the left of the conclusion: **class (b)**, the block's entry fact
  carried across the cut, as in `owes_step`.

Not touched here: `course_of_rows`'s `DrawOk`-at-the-course-window premises (still open). The
register's `LensDown`/`hdown` row is front44's generic route and is **not** discharged by this
instance. -/

/-- **K3-lay's owed fact on the block-local run `lloc`**, with the down-direction supplied by
`hdown_lloc` instead of assumed. Every whole `lloc` run from an `Entry3` record ends in a record
with `FromK3Lay6` at the stored head seat. Premises (c) as listed above. -/
theorem owes_lloc (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
    (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP n : ℕ)
    {h3 : OnBytes.Model.Forest.Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : K3LaySeat.seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X) :
    ∀ t t', (lloc lab shapes plan claim p3 n).Segment 0 (0 + (n + 1)) t t' →
      K3LayOwes.Entry3 p3 t.lay.rcd →
      K3LayOwes.FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP
        t'.lay.rcd :=
  K3LaySpec.owes_step claim X p h6 iU3 p3 lt lPd nsP n hp hs hX hcensus ht hns hZ hXZ
    (Lloc := lloc lab shapes plan claim p3 n) LState.lay 0
    (hdown_lloc lab shapes plan claim p3 n)


/-- **`Join.K3LayOwes` at the real `lloc`** (W3): `K3LaySpec.k3LayOwes_lay` with `get := LState.lay`,
`j₀ := 0` and `hdown := hdown_lloc` supplied.

**Still bound, and why:** `h : Join.Handover Q (lloc …) L6 S` — its `ℓ3` is a **law-carrying
`Join.Lens Q (lloc …)`**, an **instantiation obligation** (register row, OPEN): it needs the
block-level whole run `Q`, which this lane does not build, so it is **not constructed here**;
`hFr`, `hrec`, `hlo`, `hk6` are facts of that handover; `hp … hXZ` are class (c) as in `owes_lloc`. -/
def k3LayOwes_lloc (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
    (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP n : ℕ)
    {h3 : OnBytes.Model.Forest.Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : K3LaySeat.seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {Q L6 : SeqSpec}
    (h : Join.Handover Q (lloc lab shapes plan claim p3 n) L6 VerifiableInference.Desc.First.S)
    (hFr : ∀ s, h.FromK3Lay6 s ↔
      K3LayOwes.FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP s)
    (hrec : ∀ s, h.recOf s = (h.ℓ3.get s).lay.rcd)
    (hlo : h.ℓ3.lpos h.ℓ3.lo = 0) (hk6 : h.ℓ3.lpos h.k₆ = 0 + (n + 1)) :
    Join.K3LayOwes h (fun t => K3LayOwes.Entry3 p3 t.lay.rcd) :=
  K3LaySpec.k3LayOwes_lay claim X p h6 iU3 p3 lt lPd nsP n hp hs hX hcensus ht hns hZ hXZ
    h LState.lay hFr hrec 0 hlo hk6 (hdown_lloc lab shapes plan claim p3 n)


/-! ## The up-direction's decide: what the missing K3-lay chunk must deliver

**Ruled by lead 3, 15 Nov (window-w step, option (b) then (a)).** On the `layQ` route the decide's
success *is* the spec, so `K3LayCourse.course_of_rows` matters only on the **up-direction**: a K3
chunk's accepted rows must make `lloc`'s decide step at position `n` return `.ok`.
`decide_ok_of_rows` states exactly that, and it is `course_of_rows`'s **first consumer**.

The round positions are free: `llocStep` at `k < n` succeeds exactly when `roundStep` does
(`roundStepV_fst`, and `layStep` only asks a one-view witness, which it always gets). So the whole
content is the decide, and the **window step** — the four draw stages `s1`, `s2`, `s5`, `s9` — is
proved here from the run itself: the view `lloc` appends at a draw round of a no-message shape is a
draw view (`view_draws`), with no step row needed, because `roundStepV` derives the view's draws
from the chain's own blocks.

**⚠ NO CONSUMER until `k3DutyLloc`, and `k3DutyLloc` waits on the K3-lay chunk** (register row
*"K3-lay chunk obligation"*, `docs/obligations.md`). `s3`, `s4`, `s6`, `s7`, `s8`, `s10`, `Tail`
and `toHeard` are **BOUND here** (`LayChunkObl`) **and must become circuit outputs** of that chunk:
they are properties of the prover's views, and `MainStatementB` forbids assuming them. The seat
facts at the entry record (`SeatEntry`) are new **(b)** carries; `DrawAt` at the stage rounds is an
**instantiation obligation** at the public plan (R4.3). Two further register rows name those.
-/

section Up

open OnBytes (E zeroE)
open OnBytes.Model (Fork)
open VerifiableInference.Desc.Part.MaskedSum (roundOf scalars)
open VerifiableInference.Desc.First.ProdV (elementsAlone)
open VerifiableInference.Desc.K3 (seatCalls faceOf toHeard toHeardG)
open FlashVerify.Lane.Lookup.K3LayRefine (CW Tail gOf hearVia_of decideVia_of)
open FlashVerify.Lane.Lookup.K3LayCourse (DrawOk DrawsOk RowSpecs course_of_rows)

/-- A successful `roundStepV` returns the witness's items and `Fmt.drawRound` on some row. -/
theorem roundStepV_eq {lab : ℕ} {sh : Shape} {s s' : TS} {w : List UInt64 × ℕ}
    {v : Fmt.RoundView} (h : roundStepV lab sh s w = some (s', v)) :
    w.1.length = sh.n ∧ ∃ row, v = ⟨itemsOf w.1, Fmt.drawRound .two sh.e sh.kd row⟩ := by
  unfold roundStepV at h
  split at h
  · rename_i hl
    split at h
    · cases h
      exact ⟨hl, _, rfl⟩
    · cases h
  · cases h

/-- **The view of a draw round is a draw view** — from the chain step alone. A no-message shape
(`sh.n = 0`) drawing no position and no matrix entry, with `drawNZ ≤ drawE`, gives a view whose
draws are elements alone and which `roundOf 0 drawE` reads with no scalar sent. The lengths are
upstream's `drawRound_len` and Head's `drawElems_len` / `tritsOf_len`, as `fitsOne_drawRound`
uses them. -/
theorem view_draws {lab : ℕ} {sh : Shape} {s s' : TS} {w : List UInt64 × ℕ}
    {v : Fmt.RoundView} (h : roundStepV lab sh s w = some (s', v)) (hn : sh.n = 0)
    (hp : sh.e.poss = 0) (ht : sh.e.trits = 0) (hE : sh.e.drawNZ ≤ sh.e.drawE) :
    elementsAlone [v] = true ∧
      roundOf 0 sh.e.drawE v = some ([], v.drawn.elems.map E.ofTriple) := by
  obtain ⟨hl, row, rfl⟩ := roundStepV_eq h
  have hw : w.1 = [] := List.eq_nil_of_length_eq_zero (hl.trans hn)
  have hposs : (Fmt.drawRound .two sh.e sh.kd row).poss = [] :=
    List.eq_nil_of_length_eq_zero ((Fmt.drawRound_len _ _ _ _).trans hp)
  have htr : (Fmt.drawRound .two sh.e sh.kd row).trits = [] := by
    apply List.eq_nil_of_length_eq_zero
    show (Fmt.tritsOf _ sh.e.trits).length = 0
    exact (FlashVerify.Lane.Head.RoundChannel.tritsOf_len _ _ (Fmt.times_len _ _ _ _)).trans ht
  have hel : (Fmt.drawRound .two sh.e sh.kd row).elems.length = sh.e.drawE :=
    FlashVerify.Lane.Head.RoundChannel.drawElems_len _ _ _ _ _ hE
  refine ⟨?_, ?_⟩
  · simp [elementsAlone, hposs, htr]
  · simp [roundOf, hw, hel, itemsOf, scalars]

/-- **The views an `lloc` run appends over round positions**: the record is kept, and the views
are one per position, each the view `roundStepV` derives at that position's plan entry. -/
theorem lloc_run_views (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ) :
    ∀ (steps k : ℕ) (t t' : LState) (ws : ∀ j, (lloc lab shapes plan claim p3 n).ω j),
      k + steps ≤ n →
      (lloc lab shapes plan claim p3 n).runFrom ws k steps t = some t' →
      t'.lay.rcd = t.lay.rcd ∧ ∃ vs : List Fmt.RoundView, t'.lay.rs = t.lay.rs ++ vs ∧
        vs.length = steps ∧ ∀ (i : ℕ) (v : Fmt.RoundView), vs[i]? = some v →
          ∃ e s s', plan[k + i]? = some e ∧
            roundStepV lab (shapes e.1) s (ws (k + i)) = some (s', v) := by
  intro steps
  induction steps with
  | zero =>
    intro k t t' ws _ h
    have ht : t = t' := by simpa [SeqSpec.runFrom] using h
    subst ht
    exact ⟨rfl, [], by simp, rfl, fun i v hv => by simp at hv⟩
  | succ s ih =>
    intro k t t' ws hk h
    simp only [SeqSpec.runFrom] at h
    obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hkn : k < n := by omega
    have h1' : llocStep lab shapes plan claim p3 n k t (ws k) = some t1 := h1
    unfold llocStep at h1'
    rw [if_pos hkn] at h1'
    cases hpl : plan[k]? with
    | none => rw [hpl] at h1'; cases h1'
    | some e =>
      rw [hpl] at h1'
      obtain ⟨q, hq, h1''⟩ := Option.bind_eq_some_iff.mp h1'
      obtain ⟨lay', hlay, rfl⟩ := Option.map_eq_some_iff.mp h1''
      have hlay' : lay' = ⟨t.lay.rcd, t.lay.rs ++ [q.2]⟩ := by
        unfold layStep at hlay
        rw [if_pos hkn, if_pos (by simp)] at hlay
        exact (Option.some.inj hlay).symm
      subst hlay'
      obtain ⟨hr, vs, hvs, hlen, hall⟩ := ih (k + 1) _ t' ws (by omega) h2
      refine ⟨hr, q.2 :: vs, ?_, ?_, ?_⟩
      · rw [hvs]; simp
      · simp [hlen]
      · intro i v hv
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          exact ⟨e, t.ts, q.1, by simpa using hpl, by simpa using hq⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hv
          obtain ⟨e', s0, s1, he', hs'⟩ := hall i v hv
          rw [show k + (i + 1) = k + 1 + i by omega]
          exact ⟨e', s0, s1, he', hs'⟩

/-- **A draw round of the plan** (instantiation obligation at the public plan, R4.3): the plan's
entry at round `k` has a no-message shape drawing `d` elements and no position or matrix entry.
Static data — the plan and the shapes are public — so a family may fix it. -/
def DrawAt {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0)) (k d : ℕ) : Prop :=
  ∀ e, plan[k]? = some e → (shapes e.1).n = 0 ∧ (shapes e.1).e.poss = 0 ∧
    (shapes e.1).e.trits = 0 ∧ (shapes e.1).e.drawE = d ∧ (shapes e.1).e.drawNZ ≤ d

/-- **The seat facts at K3's entry record** — new class **(b)** carries, not in `Entry3` (which has
only `reply` and `left`): a ledger, nothing heard yet, nothing owed waiting, the ledger at the
place's first slot. -/
structure SeatEntry {Cl : Type} (claim : Aff → Cl) (s : VerifiableInference.Desc.First.S)
    (F0 : Fork) (p3 : VerifiableInference.Desc.First.Look.P) : Prop where
  fork : (seatCalls claim).fork s = some F0
  heard : ((seatCalls claim).heard s).isNone = true
  owed : ((seatCalls claim).owed s).noneWaits = true
  next : F0.next = p3.first

/-- **The K3-lay chunk obligation** (register row of that name): what a K3-lay chunk must deliver
about the views `rs` K3's rounds produced — the course's values `c`, the ten stage windows, the six
**non-draw** stages, the tail, the heard record, and, at the four draw stages, that the window is the
one view at that stage's round with `c`'s value equal to what it drew. **Every field is about
prover-supplied views, so every field must be a circuit output; `MainStatementB` forbids assuming
any of them.** `k1`, `k2`, `k5`, `k9` are the draw stages' round indices (public, see `DrawAt`). -/
structure LayChunkObl (h : OnBytes.Model.Forest.Shape) (rs : List Fmt.RoundView)
    (k1 k2 k5 k9 : ℕ) where
  c : CW
  H : OnBytes.Model.Forest.Heard
  w1 : List Fmt.RoundView
  w2 : List Fmt.RoundView
  w3 : List Fmt.RoundView
  w4 : List Fmt.RoundView
  w5 : List Fmt.RoundView
  w6 : List Fmt.RoundView
  w7 : List Fmt.RoundView
  w8 : List Fmt.RoundView
  w9 : List Fmt.RoundView
  w10 : List Fmt.RoundView
  split : rs = w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10
  s3 : K3LayCourse.Spec3 (faceOf h) c w3
  s4 : K3LayCourse.Spec4 (faceOf h) c w4
  s6 : K3LayCourse.Spec6 (faceOf h) c w6
  s7 : K3LayCourse.Spec7 (faceOf h) c w7
  s8 : K3LayCourse.Spec8 (faceOf h) c w8
  s10 : K3LayCourse.Spec10 (faceOf h) c w10
  tail : Tail (faceOf h) c
  heard : toHeard h (toHeardG (gOf (faceOf h) c)) = some H
  unshifted : (faceOf h).shifted = false → w1 = [] ∧ c.theta = zeroE ∧ c.F4 = K3Place.F3 c.F0
  at1 : (faceOf h).shifted = true → ∃ v, rs[k1]? = some v ∧ w1 = [v] ∧
    v.drawn.elems.map E.ofTriple = [c.theta] ∧ c.F4 = K3Place.F3 c.F0
  at2 : ∃ v, rs[k2]? = some v ∧ w2 = [v] ∧ v.drawn.elems.map E.ofTriple = [c.alpha] ∧ c.F5 = c.F4
  at5 : ∃ v, rs[k5]? = some v ∧ w5 = [v] ∧ c.rho = (v.drawn.elems.map E.ofTriple).toArray ∧
    c.F8 = c.F7
  at9 : ∃ v, rs[k9]? = some v ∧ w9 = [v] ∧ c.r5 = (v.drawn.elems.map E.ofTriple).toArray ∧
    c.F12 = c.F11

/-- **The up-direction's decide.** An `lloc` run over K3's `n` round positions, from a state with
no views yet, extends by the decide at position `n` to a whole `lloc` segment `0 … n + 1` — given
the K3-lay chunk obligation `A` on the views the run produced, the seat facts `B` at the entry
record, the draw rounds `DrawAt` of the public plan, and the place's public shape facts.

**What is PROVED here:** the window step — `s1`, `s2`, `s5`, `s9` from the run's own views
(`lloc_run_views`, `view_draws`) — and the chain `course_of_rows` → `hearVia_of` → `decideVia_of`
→ the decide step. **What is BOUND:** `A` (must become circuit outputs, see `LayChunkObl`), `B`
(class (b)), `hd1 … hd9` (instantiation obligation), `hs`, `hNC`, `hok` (public place facts).
**No consumer until `k3DutyLloc`, which waits on the K3-lay chunk.**

**The draw facts come from the RUN'S view, not from a K3-C step row** (lead 4, ruling 122).
`K3Chunk.stepDuty` checks a row's `RoundAt` but **discards its draws conjunct** (`obtain ⟨blocks,
hq, -⟩`, `K3Chunk.lean:~228`), so the K3-C circuit's draw checks are **not** what this route relies
on. That is sound here — the decide reads the views `roundStepV` derives from the chain witness,
and `view_draws` proves the draw facts on exactly those — but **do not assume a step row carries
them**: tying "the K3-C row at round `k`" to "`lloc`'s view at `k`" would need `view_eq_of_roundOK`
plus a K3-C export of `RoundAt` per round, which does not exist. -/
theorem decide_ok_of_rows (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ)
    (t tn : LState) (ws : ∀ j, (lloc lab shapes plan claim p3 n).ω j)
    (hrun : (lloc lab shapes plan claim p3 n).runFrom ws 0 n t = some tn) (h0 : t.lay.rs = [])
    {h : OnBytes.Model.Forest.Shape} (hs : p3.shape = some h) (hNC : 1 < h.NC)
    (hok : (faceOf h).ok = true) (k1 k2 k5 k9 : ℕ)
    (hd1 : (faceOf h).shifted = true → DrawAt shapes plan k1 1) (hd2 : DrawAt shapes plan k2 1)
    (hd5 : DrawAt shapes plan k5 (faceOf h).mu)
    (hd9 : DrawAt shapes plan k9 ((faceOf h).mu + (faceOf h).d))
    (A : LayChunkObl h tn.lay.rs k1 k2 k5 k9) (B : SeatEntry claim t.lay.rcd A.c.F0 p3) :
    ∃ t', (lloc lab shapes plan claim p3 n).Segment 0 (n + 1) t t' := by
  obtain ⟨hrcd, vs, hvs, -, hall⟩ := lloc_run_views lab shapes plan claim p3 n n 0 t tn ws
    (by omega) hrun
  rw [h0, List.nil_append] at hvs
  -- the window step: a view at a draw round of the plan is a draw view
  have hview : ∀ (k d : ℕ) (v : Fmt.RoundView), DrawAt shapes plan k d → tn.lay.rs[k]? = some v →
      elementsAlone [v] = true ∧ roundOf 0 d v = some ([], v.drawn.elems.map E.ofTriple) := by
    intro k d v hd hv
    rw [hvs] at hv
    obtain ⟨e, s, s', hpe, hst⟩ := hall k v hv
    rw [Nat.zero_add] at hpe hst
    obtain ⟨hn, hp, ht, hE, hNZ⟩ := hd e hpe
    have hvd := view_draws hst hn hp ht (by omega)
    rw [hE] at hvd
    exact hvd
  have s1 : K3LayCourse.Spec1 (faceOf h) A.c A.w1 := by
    refine ⟨fun hsh => ?_, A.unshifted⟩
    obtain ⟨v, hv, hw, hx, hF⟩ := A.at1 hsh
    obtain ⟨hal, hro⟩ := hview k1 1 v (hd1 hsh) hv
    exact ⟨v, [], hw, hal, by rw [hro, hx], hF⟩
  have s2 : K3LayCourse.Spec2 (faceOf h) A.c A.w2 := by
    obtain ⟨v, hv, hw, hx, hF⟩ := A.at2
    obtain ⟨hal, hro⟩ := hview k2 1 v hd2 hv
    exact ⟨v, [], hw, hal, by rw [hro, hx], hF⟩
  have s5 : K3LayCourse.Spec5 (faceOf h) A.c A.w5 := by
    obtain ⟨v, hv, hw, hx, hF⟩ := A.at5
    obtain ⟨hal, hro⟩ := hview k5 _ v hd5 hv
    exact ⟨v, [], _, hw, hal, hro, hx, hF⟩
  have s9 : K3LayCourse.Spec9 (faceOf h) A.c A.w9 := by
    obtain ⟨v, hv, hw, hx, hF⟩ := A.at9
    obtain ⟨hal, hro⟩ := hview k9 _ v hd9 hv
    exact ⟨v, [], _, hw, hal, hro, hx, hF⟩
  have hrs : RowSpecs (faceOf h) A.c A.w1 A.w2 A.w3 A.w4 A.w5 A.w6 A.w7 A.w8 A.w9 A.w10 :=
    ⟨s1, s2, A.s3, A.s4, s5, A.s6, A.s7, A.s8, s9, A.s10⟩
  have hc := course_of_rows (faceOf h) A.c A.w1 A.w2 A.w3 A.w4 A.w5 A.w6 A.w7 A.w8 A.w9 A.w10
    hrs A.tail
  rw [← A.split] at hc
  have hx := hearVia_of p3 h A.c.F0 tn.lay.rs A.c A.H hs hNC hok hc A.heard
  have hd := decideVia_of (seatCalls claim) p3 tn.lay.rcd tn.lay.rs A.c.F0 (A.H, A.c.F13)
    (hrcd ▸ B.fork) (hrcd ▸ B.heard) (hrcd ▸ B.owed) B.next hx
  -- the decide step at position `n` (its witness is unused: the decide reads the record)
  have hstep : llocStep lab shapes plan claim p3 n n tn (ws n) =
      some ⟨tn.ts, ⟨(seatCalls claim).put tn.lay.rcd A.H A.c.F13, []⟩⟩ := by
    simp [llocStep, layStep, hd]
  refine ⟨⟨tn.ts, ⟨(seatCalls claim).put tn.lay.rcd A.H A.c.F13, []⟩⟩, ws, ?_⟩
  rw [Nat.sub_zero, SeqSpec.runFrom_add _ ws 0 n 1, hrun, Nat.zero_add]
  show (llocStep lab shapes plan claim p3 n n tn (ws n)).bind
    ((lloc lab shapes plan claim p3 n).runFrom ws (n + 1) 0) = _
  rw [hstep]
  rfl

end Up

end FlashVerify.Lane.Lookup.K3Lloc
