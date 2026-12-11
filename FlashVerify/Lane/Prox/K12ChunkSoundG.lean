import FlashVerify.Lane.Prox.K12ChunkValueLaw
import FlashVerify.Lane.Prox.K12ChunkRefine
import FlashVerify.Lane.Prox.K12ChunkSeqG
import FlashVerify.Lane.Prox.K12Duty
import FlashVerify.Lane.Prox.K12DutyEns
import FlashVerify.Arm.Step

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! # The guarded twin of `K12Chunk.chunkSoundR` over Gate C's `seqGR` (rulings 188 Q1, 252)

**What.** ONE guarded twin of `K12Chunk.chunkSoundR` (`K12ChunkValueLaw.lean:419`), over Gate C's
guarded local sequence `K12ChunkSeqG.seqGR i K lab ft` (state `K12ChunkSeq.State × Arm.RunCtx`; each
part's guard runs at `Arm.BCtx.of K R` for the state's own `R`, and `R` is kept). The guard is
`K12ChunkSeqG.guard`: `armStepB`'s paths (`Arm.opensOK`), words below the prime spelled
`Arm.wordsOK views cols` (`Arm/Step.lean:177`, the predicate agreed with Enc, never restated), and
the leaves' columns are the input's columns. There is one guard definition; the earlier words-only
`seqW`/`readPartW` of this file is deleted (ruling 252: one guard, not two).

* `chunkFwdRG`: the twin's forward clause, `K12ChunkViewSound.Forward` at `K12Duty.relER` (the value
  law `relE` beside the context law `Ctx`) over `seqGR` cuts. Every chunk index, no `hgi`.
* `chunkSoundRG`: the mirror of `chunkSoundR`'s statement, `ChunkSpecR (relER …)`, at a non-first
  global cut (`hgi`), from `chunkFwdRG`.
* `hK_of_twin`: **discharges Gate C's `hK`** (`K12Duty.k12Duty₁`'s premise: `FwdR` over `seqGR` for
  every chunk and every balance) from `chunkFwdRG` and `K12DutyEns.assembly_indep`.
* `k12Duty₁_sound_twin`: `K12Duty.k12Duty₁_sound` with `ens` the assembled K12-C chunks and `hK`
  discharged by `hK_of_twin`. This is the twin's caller.

**Why the congruence needs nothing new.** `readView`'s step congruence keeps the SAME block witness
(`K12ChunkViewParts.ReadView`), and under `stEquivR` the chain carry (so its roots) and the context
`R` are equal. `guard` reads only the witness's views, the input, the chain roots and `R`, so it is
transported for free: `stepViewGR` takes the unchanged `ci : CI E StoreOrder ft`.

**What a consumer gets (sequence layer).** `segmentGR_base` drops the guard (a `seqGR` segment is a
plain `K12ChunkSeq.seq` segment of the first components, inputs `.base`), so every fact about `seq`
carries. `partsWords_of_segmentGR`: the upstream part steps AND `Arm.wordsOK wit.1 wit.2` for every
part's block witness; `wholeWords_of_segmentGR`: the same for the whole kind plus the flattened
witness. `whole_of_segmentGR`: a whole segment keeps `R` and gives `runParts`, the leaves' columns,
`opensOK` at `BCtx.of K R` and `wordsOK` of the whole view (via `K12ChunkSeqG.opensTie_of_runPartsG`).

**The context law `Ctx` (ruling 252 Q2, sharpened by ruling 261).** Because the K12-C kind's type
mentions `Ctx`, `Ctx` is in effect a CIRCUIT-FAMILY parameter, and it is sound only as the STATIC
relation `Ctx := fun x R => x.ctx.Holds E R` (the `ArmCut.RunCtxH` handle read from the cells,
`E : ArmCut.CtxEnc` the public context encoding). That is the instantiation obligation. `hCtx`
(injectivity) alone does NOT exclude a law that pins one proof's `R` (e.g. `fun _ R => R = R₀` is
injective and is forbidden: `R` is per-proof). **Paid by `K12ChunkValueLaw.ctxLaw`** (exactly that
form; `K12ChunkValueLaw.Cells` now carries the handle, `RecCut.ctx`) with `hCtx :=
K12ChunkValueLaw.ctxLaw_inj` (from `RunCtxH.holds_inj`, given `E.H.InStatement`); instantiated in
`K12Duty.relERctx` and `K12ChunkSoundG.k12Duty₁_sound_ctx`. Still open, at the CIRCUIT layer: that
K12-C's cells really carry the chain's handle (the `KC` rows' (a) duty: the handle cells are copied
from the cut, so `ctxLaw` holds at every cut), and which `CtxEnc` is used (ArmCut's instantiation
obligation on main).
Here `Ctx`, `hCtx` stay THEOREM VARIABLES of the generic statements; `KC` is typed against
`quotientRel … (relVG … Ctx hCtx)`, so the relation the circuit must refine mentions `Ctx`.

**Layer and what is NOT paid here.** This is the SeqSpec/ensemble layer. The twin is conditional on
`KC : MKind … (cuts of seqGR) …` exactly as the original is on `K` over `seq`: K12-C's nine rows must
refine `seqGR`, so at the CIRCUIT layer each row must check the guard: `value < P` on every view and
column word cell (`canonicalWord`, ruled option (i)), and the opens (paths, from the start-from-cells
tree fact: `StartTie`, class (b), OPEN, see `K12PathHalf`). That is a check the chunk performs
(class (a)) carried by `KC`'s `PosDuty` premise, never assumed of prover-supplied data. -/

namespace FlashVerify.Lane.Prox.K12ChunkSoundG

open FlashVerify.Contract FlashVerify.Compose FlashVerify.Pilot
open VerifiableInference.Desc VerifiableInference.Desc.K12
open K12ChunkSeq (State Input readPart parts)
open K12ChunkSeqG (InputG readPartG seqGR)
open K12ChunkViewParts

/-! ## The guarded step taken apart -/

/-- **One `seqGR` step**: the context is kept, the part exists, `readPart` accepts the base input
with some witness, the guard passed at `BCtx.of K R`, and the witness's words are below the prime. -/
theorem stepGR_some (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft k : Nat)
    (x y : State × Arm.RunCtx) (w : InputG) (h : (seqGR i K lab ft).step k x w = some y) :
    y.2 = x.2 ∧ ∃ (b : Block T12 Unit) (wit : BWit), (parts i)[k]? = some b ∧
      readPart lab ft b x.1 w.base = some (y.1, wit) ∧
      K12ChunkSeqG.guard (Arm.BCtx.of K x.2) b x.1 w wit.1 = true ∧
      FlashVerify.Arm.wordsOK wit.1 wit.2 = true := by
  obtain ⟨hy, b, wit, hb, hr⟩ := K12ChunkSeqG.seqGR_step_some i K lab ft k x y w h
  obtain ⟨hp, hg⟩ := K12ChunkSeqG.readPartG_some _ lab ft b x.1 y.1 w wit hr
  have hc := (K12ChunkSeqG.readPart_some' lab ft b x.1 y.1 w.base wit hp).2
  refine ⟨hy, b, wit, hb, hp, hg, ?_⟩
  have hg' := hg
  simp only [K12ChunkSeqG.guard, Bool.and_eq_true] at hg'
  rw [hc]
  exact hg'.1.2

/-- Dropping the guard: a guarded step is an unguarded one on the first components. -/
theorem stepGR_base (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft k : Nat)
    (x y : State × Arm.RunCtx) (w : InputG) (h : (seqGR i K lab ft).step k x w = some y) :
    (K12ChunkSeq.seq i lab ft).step k x.1 w.base = some y.1 := by
  obtain ⟨_, b, wit, hb, hr, _, _⟩ := stepGR_some i K lab ft k x y w h
  change ((parts i)[k]?.bind fun b => (readPart lab ft b x.1 w.base).map Prod.fst) = some y.1
  rw [hb, Option.bind_some, hr]
  rfl

theorem runFromGR_base (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (ws : ∀ k, (seqGR i K lab ft).ω k) :
    ∀ (n k : Nat) (x y : State × Arm.RunCtx), (seqGR i K lab ft).runFrom ws k n x = some y →
      (K12ChunkSeq.seq i lab ft).runFrom (fun j => InputG.base (ws j)) k n x.1 = some y.1
  | 0, _, x, y, h => by
    change some x = some y at h
    obtain rfl := Option.some.inj h
    rfl
  | n + 1, k, x, y, h => by
    change ((seqGR i K lab ft).step k x (ws k)).bind ((seqGR i K lab ft).runFrom ws (k + 1) n) =
      some y at h
    obtain ⟨x', hs, hrest⟩ := Option.bind_eq_some_iff.1 h
    have h1 := stepGR_base i K lab ft k x x' (ws k) hs
    have h2 := runFromGR_base i K lab ft ws n (k + 1) x' y hrest
    change ((K12ChunkSeq.seq i lab ft).step k x.1 (InputG.base (ws k))).bind
      ((K12ChunkSeq.seq i lab ft).runFrom (fun j => InputG.base (ws j)) (k + 1) n) = some y.1
    rw [h1]
    exact h2

/-- **The guard drops out**: a `seqGR` segment is a plain `seq` segment of the first components,
so every fact about the unguarded `seq` carries. -/
theorem segmentGR_base (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft a b : Nat)
    (x y : State × Arm.RunCtx) (h : (seqGR i K lab ft).Segment a b x y) :
    (K12ChunkSeq.seq i lab ft).Segment a b x.1 y.1 := by
  obtain ⟨ws, hw⟩ := h
  exact ⟨fun j => InputG.base (ws j), runFromGR_base i K lab ft ws (b - a) a x y hw⟩

/-! ## What a guarded segment gives: every part's words below the prime -/

/-- A guarded run gives the upstream part steps, with every part's block witness below the prime. -/
theorem partsWords_of_runFromGR (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (ws : ∀ k, (seqGR i K lab ft).ω k) :
    ∀ (n k : Nat) (x y : State × Arm.RunCtx), k + n ≤ (parts i).length →
      (seqGR i K lab ft).runFrom ws k n x = some y →
      ∃ wits : List BWit, wits.length = n ∧
        FlashVerify.Compose.steps ft (((parts i).drop k).take n) wits x.1.test = some y.1.test ∧
        ∀ wit ∈ wits, FlashVerify.Arm.wordsOK wit.1 wit.2 = true
  | 0, k, x, y, _, h => by
    change some x = some y at h
    obtain rfl := Option.some.inj h
    exact ⟨[], rfl, rfl, by simp⟩
  | n + 1, k, x, y, hlen, h => by
    have hk : k < (parts i).length := by omega
    have hd := List.drop_eq_getElem_cons hk
    change ((seqGR i K lab ft).step k x (ws k)).bind ((seqGR i K lab ft).runFrom ws (k + 1) n) =
      some y at h
    obtain ⟨r, hs, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, b, wit, hp, hr, _, hw⟩ := stepGR_some i K lab ft k x r (ws k) hs
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hp
    subst b
    obtain ⟨wits, hl, hst, hall⟩ := partsWords_of_runFromGR i K lab ft ws n (k + 1) r y
      (by omega) hrest
    refine ⟨wit :: wits, by simp [hl], ?_, ?_⟩
    · rw [hd, List.take_succ_cons, FlashVerify.Compose.steps,
        K12ChunkSeq.readPart_step lab ft _ x.1 r.1 _ wit hr, Option.bind_some]
      exact hst
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hw
      · exact hall z hz

/-- **Every part's views below the prime, from a guarded segment** (sequence layer). -/
theorem partsWords_of_segmentGR (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft a b : Nat)
    (x y : State × Arm.RunCtx) (hab : a ≤ b) (hb : b ≤ (parts i).length)
    (h : (seqGR i K lab ft).Segment a b x y) :
    ∃ wits : List BWit, wits.length = b - a ∧
      FlashVerify.Compose.steps ft (((parts i).drop a).take (b - a)) wits x.1.test =
        some y.1.test ∧
      ∀ wit ∈ wits, FlashVerify.Arm.wordsOK wit.1 wit.2 = true := by
  obtain ⟨ws, hws⟩ := h
  exact partsWords_of_runFromGR i K lab ft ws (b - a) a x y (by omega) hws

/-- Per-part words checks give the flattened witness's check (`viewWordsBelowPrime_append`). -/
theorem wordsOK_flatten : ∀ wits : List BWit,
    (∀ wit ∈ wits, FlashVerify.Arm.wordsOK wit.1 wit.2 = true) →
      FlashVerify.Arm.wordsOK (K12Stages.flatten wits).1 (K12Stages.flatten wits).2 = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [K12ChunkSeqG.flatten_cons']
    change VerifiableInference.Desc.viewWordsBelowPrime ⟨x.1 ++ (K12Stages.flatten xs).1,
      x.2 ++ (K12Stages.flatten xs).2⟩ = true
    rw [FlashVerify.Arm.viewWordsBelowPrime_append, Bool.and_eq_true]
    exact ⟨h x (List.mem_cons_self ..),
      wordsOK_flatten xs (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

/-- A whole guarded segment: K12-9's whole-kind step on a witness whose words are below the prime. -/
theorem wholeWords_of_segmentGR (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (x y : State × Arm.RunCtx)
    (h : (seqGR i K lab ft).Segment 0 (seqGR i K lab ft).len x y) :
    ∃ wits : List BWit,
      FlashVerify.Compose.steps ft (parts i) wits x.1.test = some y.1.test ∧
      (∀ wit ∈ wits, FlashVerify.Arm.wordsOK wit.1 wit.2 = true) ∧
      FlashVerify.Arm.wordsOK (K12Stages.flatten wits).1 (K12Stages.flatten wits).2 = true := by
  obtain ⟨wits, _, hs, hall⟩ :=
    partsWords_of_segmentGR i K lab ft 0 (parts i).length x y (by omega) le_rfl h
  simp only [List.drop_zero, Nat.sub_zero, List.take_length] at hs
  exact ⟨wits, hs, hall, wordsOK_flatten wits hall⟩

/-- **A whole guarded segment, all of the guard**: it keeps the context, is a plain `runParts` of
the base inputs, and its leaves give the columns, pass `opensOK` at `BCtx.of K R` and `wordsOK`. -/
theorem whole_of_segmentGR (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (x y : State × Arm.RunCtx)
    (h : (seqGR i K lab ft).Segment 0 (seqGR i K lab ft).len x y) :
    y.2 = x.2 ∧ ∃ (inputs : List InputG) (wits : List BWit),
      K12ChunkSeq.runParts lab ft (parts i) (inputs.map (·.base)) x.1 = some (y.1, wits) ∧
      (inputs.flatMap (·.leaves)).map Arm.colOfLeaf = (inputs.map (·.base)).flatMap (·.cols) ∧
      Arm.opensOK (Arm.BCtx.of K x.2) x.1.chain.roots ((parts i).flatMap (·.rounds))
          ((K12Stages.flatten wits).1.map (·.drawn)) ((inputs.map (·.base)).flatMap (·.rounds))
          (inputs.flatMap (·.leaves)) = true ∧
      FlashVerify.Arm.wordsOK (K12Stages.flatten wits).1
          ((inputs.flatMap (·.leaves)).map Arm.colOfLeaf) = true := by
  obtain ⟨hy, inputs, wits, hrun⟩ := K12ChunkSeqG.runPartsG_of_segmentR i K lab ft x y h
  obtain ⟨hc, ho, hw⟩ := K12ChunkSeqG.opensTie_of_runPartsG _ lab ft _ _ _ _ _ hrun
  exact ⟨hy, inputs, wits, K12ChunkSeqG.runPartsG_base _ lab ft _ _ _ _ _ hrun, hc, ho, hw⟩

/-! ## Per-part congruence: the unchanged K12-CI suffices -/

variable (E : T12 → T12 → Prop) (StoreOrder : T12 → Prop) (ft : Nat)

/-- The equivalence on `State × RunCtx`: `stateEquiv E` on the state, the context equal. -/
abbrev stEquivR (a b : State × Arm.RunCtx) : Prop := stateEquiv E a.1 b.1 ∧ a.2 = b.2

/-- The store order on `State × RunCtx`: `stateOrder` of the state. -/
abbrev stOrderR (a : State × Arm.RunCtx) : Prop := stateOrder StoreOrder a.1

theorem stEquivR_equivalence (he : Equivalence E) : Equivalence (stEquivR E) :=
  ⟨fun a => ⟨(state_equivalence E he).refl a.1, rfl⟩,
    fun h => ⟨(state_equivalence E he).symm h.1, h.2.symm⟩,
    fun h h' => ⟨(state_equivalence E he).trans h.1 h'.1, h.2.trans h'.2⟩⟩

/-- **`seqGR`'s per-part congruence, from the SAME `CI` as the unguarded `seq`**: `readView` keeps
the block witness, and `stEquivR` keeps the chain carry and the context, so the guard is transported
unchanged. -/
theorem stepViewGR (ci : CI E StoreOrder ft) (i : K12Kind.Instance) (K : Arm.BCfg) (lab : Nat) :
    K12ChunkViewSeq.StepView (seqGR i K lab ft) (stEquivR E) (stOrderR StoreOrder) := by
  constructor
  · intro k x w y ho h
    obtain ⟨_, b, wit, hp, hr, _, _⟩ := stepGR_some i K lab ft k x y w h
    have hv := readView E StoreOrder ft lab b (part_view E StoreOrder ft ci i b
      (List.mem_of_getElem? hp))
    exact hv.order_step x.1 w.base y.1 wit ho hr
  · intro k x z w x' hx hz he h
    obtain ⟨hctx, b, wit, hp, hr, hg, _⟩ := stepGR_some i K lab ft k x x' w h
    have hv := readView E StoreOrder ft lab b (part_view E StoreOrder ft ci i b
      (List.mem_of_getElem? hp))
    obtain ⟨t', hr', he'⟩ := hv.step_view x.1 z.1 w.base x'.1 wit hx hz he.1 hr
    have hg' : K12ChunkSeqG.guard (Arm.BCtx.of K z.2) b z.1 w wit.1 = true := by
      rw [← he.2]
      unfold K12ChunkSeqG.guard at hg ⊢
      rw [← he.1.2]
      exact hg
    refine ⟨(t', z.2), ?_, he', hctx.trans he.2⟩
    change ((parts i)[k]?.bind fun b =>
      (readPartG (Arm.BCtx.of K z.2) lab ft b z.1 w).map fun y => (y.1, z.2)) = some (t', z.2)
    rw [hp, Option.bind_some, K12ChunkSeqG.readPartG_of _ lab ft b z.1 t' w wit hr' hg']
    rfl

end FlashVerify.Lane.Prox.K12ChunkSoundG

/-! ## The twin -/
namespace FlashVerify.Lane.Prox.K12ChunkSoundG

open FlashVerify.Contract FlashVerify.Pilot
open K12ChunkValueLaw K12ChunkViewParts
open K12ChunkSeqG (seqGR)

/-- `K12Chunk.stepViewV`'s twin over `seqGR`. -/
theorem stepViewGRV {V : Type} (formVals : OnBytes.Form → V) (i : K12Kind.Instance)
    (K : Arm.BCfg) (lab ft : Nat) (ci : CI (EV12 formVals) K12ChunkValueLaw.Inv ft) :
    K12ChunkViewSeq.StepView (seqGR i K lab ft) (stEquivR (EV12 formVals))
      (stOrderR K12ChunkValueLaw.Inv) :=
  stepViewGR (EV12 formVals) K12ChunkValueLaw.Inv ft ci i K lab

section Rel

variable {V : Type} {formVals : OnBytes.Form → V}
  (RB : Ledger.BlobFor VerifiableInference.Desc.K12.T12)
  (R : Nat) (H : CutHashI) (hH : H.InStatement) (HL : HistLaw formVals)
  (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
  (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision)

/-- Internal relation over `State × RunCtx` (E = `EV12` on the state, context equal): `relV` beside
the context law. Same cells and law as `K12Duty.relER`. -/
def relVG : StateRelR (K12ChunkSeq.State × Arm.RunCtx) (stEquivR (EV12 formVals)) :=
  K12Duty.withCtx (relV RB R H hH HL) Ctx hCtx

theorem relVG_order : ∀ (x : K12ChunkValueLaw.Cells R (F P))
    (a : K12ChunkSeq.State × Arm.RunCtx),
    (relVG RB R H hH HL Ctx hCtx).Rel x a → stOrderR K12ChunkValueLaw.Inv a := by
  intro x a h
  obtain ⟨h1, _⟩ := h
  exact relV_order RB R H hH HL h1

theorem relVG_closed : ∀ (x : K12ChunkValueLaw.Cells R (F P))
    (a b : K12ChunkSeq.State × Arm.RunCtx),
    (relVG RB R H hH HL Ctx hCtx).Rel x a → stOrderR K12ChunkValueLaw.Inv b →
      stEquivR (EV12 formVals) a b → (relVG RB R H hH HL Ctx hCtx).Rel x b := by
  intro x a b h hb he
  obtain ⟨h1, h2⟩ := h
  refine ⟨relV_closed RB R H hH HL h1 hb he.1, ?_⟩
  rw [← he.2]
  exact h2

end Rel

/-- **The guarded twin's forward clause** (`K12ChunkViewSound.Forward` at `K12Duty.relER`, the value
law beside the context law), over Gate C's `seqGR`: every record behind `digIn` standing for a local
state and context goes to a record behind `digOut` standing for a state reached by a GUARDED segment
(paths at `BCtx.of K R`, `Arm.wordsOK`, leaves' columns), at the same context. Premises as
`K12Chunk.chunkSoundR`: `RB`, `HL`, `ci` (the unchanged K12-CI), `KC` (K12-C, Ends and the nine rows
with PosDuty, against `seqGR`'s cuts, so the rows carry the guard's checks), `closure` (K12-C); plus
the context law `Ctx`/`hCtx` (paid at `ctxLaw`, see `k12Duty₁_sound_ctx`). Every chunk index. -/
theorem chunkFwdRG {V : Type} (formVals : OnBytes.Form → V)
    (RB : Ledger.BlobFor VerifiableInference.Desc.K12.T12)
    (HL : HistLaw formVals) (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (ci : CI (EV12 formVals) K12ChunkValueLaw.Inv ft)
    (R : Nat) (H : CutHashI) (hH : H.InStatement)
    (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
    (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision)
    {nP nO N L : Nat} (cs : Cuts (seqGR i K lab ft) N)
    (sb : StateBytes (K12ChunkValueLaw.Cells R) L)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (gi : Fin N)
    {C : TypeMap} [ProvableType C]
    {RC : C (F P) → (K12ChunkViewSeq.seq (seqGR i K lab ft) (stEquivR (EV12 formVals))
      (stEquivR_equivalence _ (ev12_equivalence formVals)) (stOrderR K12ChunkValueLaw.Inv)
      (stepViewGRV formVals i K lab ft ci)).σ → Prop}
    {ρ : Nat → Nat} {n : Nat} {name : String}
    (KC : Pilot.ChunkVmM.MKind nP nO
      (K12ChunkViewRel.quotientRel (stEquivR_equivalence _ (ev12_equivalence formVals))
        (stOrderR K12ChunkValueLaw.Inv) (relVG RB R H hH HL Ctx hCtx))
      (K12ChunkViewSeq.cuts (seqGR i K lab ft) (stEquivR (EV12 formVals))
        (stEquivR_equivalence _ (ev12_equivalence formVals)) (stOrderR K12ChunkValueLaw.Inv)
        (stepViewGRV formVals i K lab ft ci) cs)
      sb Start Finish gi C RC ρ n name 9 10)
    {balance : Balance (F P)}
    (base : Air.Flat.SoundEnsemble (F P) (ChunkPub nP nO) balance)
    (closure : K12ChunkAssembly.Closure KC base) :
    (K12ChunkAssembly.ensemble KC base closure).ensemble.Soundness balance (fun _ _ => True)
      (K12ChunkViewSound.Forward (K12Duty.relER RB HL R H hH Ctx hCtx) cs sb Finish gi) := by
  intro c heights ha hs
  -- implicits by name (lean-pitfalls: inferring `Q` from `Q.σ` times out in `whnf`)
  exact K12ChunkViewSound.chunkSoundR (Q := seqGR i K lab ft)
    (E := stEquivR (EV12 formVals)) (C := C) (RC := RC) (ρ := ρ) (n := n) (name := name)
    (balance := balance)
    (stEquivR_equivalence _ (ev12_equivalence formVals)) (stOrderR K12ChunkValueLaw.Inv)
    (stepViewGRV formVals i K lab ft ci) (relVG RB R H hH HL Ctx hCtx)
    (relVG_order RB R H hH HL Ctx hCtx) (relVG_closed RB R H hH HL Ctx hCtx)
    cs sb Start Finish gi KC base closure c heights ha hs

/-- **The guarded twin of `K12Chunk.chunkSoundR`** (`ChunkSpecR` at `K12Duty.relER`), over Gate C's
`seqGR`: `chunkSoundR`'s statement with `seq` replaced by `seqGR` in the cuts and in `KC`'s quotient
sequence, and `relE` by `relER` (beside the context law). At a non-first global cut (`hgi`, 4.7). -/
theorem chunkSoundRG {V : Type} (formVals : OnBytes.Form → V)
    (RB : Ledger.BlobFor VerifiableInference.Desc.K12.T12)
    (HL : HistLaw formVals) (i : K12Kind.Instance) (K : Arm.BCfg) (lab ft : Nat)
    (ci : CI (EV12 formVals) K12ChunkValueLaw.Inv ft)
    (R : Nat) (H : CutHashI) (hH : H.InStatement)
    (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
    (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision)
    {nP nO N L : Nat} (cs : Cuts (seqGR i K lab ft) N)
    (sb : StateBytes (K12ChunkValueLaw.Cells R) L)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (gi : Fin N) (hgi : gi.val ≠ 0)
    {C : TypeMap} [ProvableType C]
    {RC : C (F P) → (K12ChunkViewSeq.seq (seqGR i K lab ft) (stEquivR (EV12 formVals))
      (stEquivR_equivalence _ (ev12_equivalence formVals)) (stOrderR K12ChunkValueLaw.Inv)
      (stepViewGRV formVals i K lab ft ci)).σ → Prop}
    {ρ : Nat → Nat} {n : Nat} {name : String}
    (KC : Pilot.ChunkVmM.MKind nP nO
      (K12ChunkViewRel.quotientRel (stEquivR_equivalence _ (ev12_equivalence formVals))
        (stOrderR K12ChunkValueLaw.Inv) (relVG RB R H hH HL Ctx hCtx))
      (K12ChunkViewSeq.cuts (seqGR i K lab ft) (stEquivR (EV12 formVals))
        (stEquivR_equivalence _ (ev12_equivalence formVals)) (stOrderR K12ChunkValueLaw.Inv)
        (stepViewGRV formVals i K lab ft ci) cs)
      sb Start Finish gi C RC ρ n name 9 10)
    {balance : Balance (F P)}
    (base : Air.Flat.SoundEnsemble (F P) (ChunkPub nP nO) balance)
    (closure : K12ChunkAssembly.Closure KC base) :
    (K12ChunkAssembly.ensemble KC base closure).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (K12Duty.relER RB HL R H hH Ctx hCtx) cs sb Start Finish gi) := by
  intro c heights ha hs
  exact K12ChunkViewSound.chunkSpecR_of_forward (Q := seqGR i K lab ft)
    (E := fun a b => stateEquiv ErasedEq12 a.1 b.1 ∧ a.2 = b.2)
    (K12Duty.relER RB HL R H hH Ctx hCtx) cs sb Finish gi Start hgi c
    (chunkFwdRG formVals RB HL i K lab ft ci R H hH Ctx hCtx cs sb Start Finish gi KC base closure
      c heights ha hs)

end FlashVerify.Lane.Prox.K12ChunkSoundG

/-! ## Wiring: the twin discharges Gate C's `hK` -/
namespace FlashVerify.Lane.Prox.K12ChunkSoundG

open FlashVerify.Contract FlashVerify.Contract.ChainSeq FlashVerify.Pilot
open Air.Flat
open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Contract.JoinB (BFrame Facts Duty)
open FlashVerify.Lane.Prox.K12DutyGen
open K12ChunkValueLaw K12ChunkViewParts
open K12ChunkSeqG (seqGR)
open K12Duty (Lloc₁₂ k₁₂ FwdR FrameCopy K12ArmLift mf₁₂ k12Duty₁)

section Chain1

variable {Xi : Type} (FD : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ)
variable {V : Type} (formVals : OnBytes.Form → V) (RB : Ledger.BlobFor T12)
  (HL : K12ChunkValueLaw.HistLaw formVals) (ci : CI (EV12 formVals) K12ChunkValueLaw.Inv 0)
  (R : ℕ) (H : CutHashI) (hH : H.InStatement)
  (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
  (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision)
  {Lb : ℕ} (sb : StateBytes (K12ChunkValueLaw.Cells R) Lb)
variable {nP nO : ℕ}

/-- The twin's quotient sequence at `proof_1_2` (chain 1, first own tree `0`); passed by name to
`K12ChunkAssembly.ensemble` (lean-pitfalls: `Q` is not inferred from `R : StateRelR Q.σ`). -/
noncomputable abbrev qG : SeqSpec :=
  K12ChunkViewSeq.seq (seqGR .proof_1_2 K lab 0) (stEquivR (EV12 formVals))
    (stEquivR_equivalence _ (ev12_equivalence formVals)) (stOrderR K12ChunkValueLaw.Inv)
    (stepViewGRV formVals .proof_1_2 K lab 0 ci)

/-- **One K12-C chunk `gi` of the twin, as data**: its circuit's cell type `C` (with its
`ProvableType`), `RC`, `ρ`, `n`, `name`, its kind `KC` (K12-C: Ends and the nine rows with PosDuty,
against `seqGR`'s cuts at `relVG`, so the rows carry the guard's checks), a balance-uniform base
(`hbase`: the uniform chip base + K12 tables) and the closure. Per-chunk circuit data may differ by
chunk. `ens` is the chunk assembled at `b0`. -/
structure TwinChunk {N : ℕ} (cs : Cuts (Lloc₁₂ K lab) N)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop) (gi : Fin N) where
  C : TypeMap
  [inst : ProvableType C]
  RC : C (F P) → (qG K lab formVals ci).σ → Prop
  ρ : ℕ → ℕ
  n : ℕ
  name : String
  KC : Pilot.ChunkVmM.MKind nP nO
    (K12ChunkViewRel.quotientRel (stEquivR_equivalence _ (ev12_equivalence formVals))
      (stOrderR K12ChunkValueLaw.Inv) (relVG RB R H hH HL Ctx hCtx))
    (K12ChunkViewSeq.cuts (seqGR .proof_1_2 K lab 0) (stEquivR (EV12 formVals))
      (stEquivR_equivalence _ (ev12_equivalence formVals)) (stOrderR K12ChunkValueLaw.Inv)
      (stepViewGRV formVals .proof_1_2 K lab 0 ci) cs)
    sb Start Finish gi C RC ρ n name 9 10
  base : ∀ balance : Balance (F P), SoundEnsemble (F P) (ChunkPub nP nO) balance
  hbase : ∀ b b', (base b).ensemble = (base b').ensemble
  cl : ∀ balance, K12ChunkAssembly.Closure KC (base balance)
  b0 : Balance (F P)

attribute [instance] TwinChunk.inst

/-- The chunk assembled at `b0`. -/
noncomputable def TwinChunk.ens {N : ℕ} {cs : Cuts (Lloc₁₂ K lab) N}
    {Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop} {gi : Fin N}
    (T : TwinChunk K lab formVals RB HL ci R H hH Ctx hCtx sb cs Start Finish gi) :
    Ensemble (F P) (ChunkPub nP nO) :=
  (K12ChunkAssembly.ensemble (Q := qG K lab formVals ci) T.KC (T.base T.b0) (T.cl T.b0)).ensemble

/-- **Gate C's `hK`, discharged by the guarded twin.** For K12-C's chunks given as `TwinChunk`s,
each chunk `gi`'s ensemble built at `b0` has the duty's guarded forward clause `K12Duty.FwdR` (over
`seqGR` segments, at `relE` beside `Ctx`) at EVERY balance: `K12DutyEns.assembly_indep` moves to that
balance's base, then `chunkFwdRG`. -/
theorem hK_of_twin {N : ℕ} (cs : Cuts (Lloc₁₂ K lab) N)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (T : ∀ gi : Fin N, TwinChunk K lab formVals RB HL ci R H hH Ctx hCtx sb cs Start Finish gi) :
    ∀ (gi : Fin N) (balance : Balance (F P)),
      (T gi).ens.Soundness balance (fun _ _ => True)
        (FwdR K lab RB HL R H hH sb Ctx cs Finish gi) := by
  intro gi balance
  unfold TwinChunk.ens
  rw [K12DutyEns.assembly_indep (Q := qG K lab formVals ci) (T gi).KC (T gi).base (T gi).hbase
    (T gi).cl (T gi).b0 balance]
  intro c heights ha hs
  exact chunkFwdRG formVals RB HL .proof_1_2 K lab 0 ci R H hH Ctx hCtx cs sb Start Finish gi
    (T gi).KC ((T gi).base balance) ((T gi).cl balance) c heights ha hs

/-- **K12's duty at chain 1 is a sound span, with `hK` discharged by the guarded twin**:
`K12Duty.k12Duty₁_sound` at `ens gi := (T gi).ens` (K12-C's chunk `gi` assembled at its `b0`), its
`hK` given by `hK_of_twin`. Remaining premises are `k12Duty₁_sound`'s (`hlift`, `hE`, `hX`, `hFr`,
`hkeep`, `hmakes`, `hb`) plus the twin's (`ci`, the chunks `T`) and the context law `Ctx`, `hCtx` (instantiated at
`ctxLaw` in `k12Duty₁_sound_ctx`). -/
theorem k12Duty₁_sound_twin (B : BFrame nP nO (Lc₁ FD K lab)) (Fs : Facts (Lc₁ FD K lab))
    (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ) {N : ℕ} (hN : 0 < N)
    (cs : Cuts (Lloc₁₂ K lab) N)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (Out : (Lc₁ FD K lab).σ → Prop)
    (Done : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ → (Lc₁ FD K lab).σ → Prop)
    (b : Block FD.S₁ FD.Cl) (hb : (chainPost FD.first)[1]? = some b)
    (hlift : K12ArmLift FD K lab b init Done)
    (hE : EntryTie B Fs (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init Ctx))
    (hX : ExitTie B (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init Ctx) Finish Out Done)
    (T : ∀ gi : Fin N, TwinChunk K lab formVals RB HL ci R H hH Ctx hCtx sb cs Start Finish gi)
    (hFr : ∀ (gi : Fin N) (balance : Balance (F P)),
      (T gi).ens.Soundness balance (fun _ _ => True) (FrameCopy FD K lab R sb Fr))
    (hkeep : ∀ s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → B.Keep s')
    (hmakes : ∀ i s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → Out s' →
      (Fs.fact i).made = k₁₂ FD + 1 → k₁₂ FD + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    JoinB.SpanSound B Fs (k₁₂ FD) (k₁₂ FD + 1)
      (k12Duty₁ FD K lab RB HL R H hH sb B Fs Fr init Ctx hN cs Finish Out Done b hb hlift hE hX
        (fun gi => (T gi).ens)
        (hK_of_twin K lab formVals RB HL ci R H hH Ctx hCtx sb cs Start Finish T)
        hFr hkeep hmakes).Acc :=
  K12Duty.k12Duty₁_sound FD K lab RB HL R H hH sb B Fs Fr init Ctx hN cs Finish Out Done b hb
    hlift hE hX (fun gi => (T gi).ens)
    (hK_of_twin K lab formVals RB HL ci R H hH Ctx hCtx sb cs Start Finish T)
    hFr hkeep hmakes

/-- **`k12Duty₁_sound_twin` with the context law paid** (ruling 252 Q2 / 261): `Ctx := ctxLaw R E`,
i.e. `fun x R => x.ctx.Holds E R` (the `ArmCut.RunCtxH` handle read from the cells, a static relation
quantified over every context), and `hCtx := ctxLaw_inj R E hEH` (from `ArmCut.RunCtxH.holds_inj`).
Neither `Ctx` nor `hCtx` is a premise any more; in their place the public context encoding
`E : ArmCut.CtxEnc` (static: cut hash, `WitSplit` of `RunCtx`, injective cell bytes; no per-proof
data) and `hEH : E.H.InStatement` (its cut hash's collision is in the statement, as `hH` for `H`).
The other premises are `k12Duty₁_sound_twin`'s. -/
theorem k12Duty₁_sound_ctx (E : ArmCut.CtxEnc) (hEH : E.H.InStatement)
    (B : BFrame nP nO (Lc₁ FD K lab)) (Fs : Facts (Lc₁ FD K lab))
    (Fr : K12ChunkValueLaw.Cells R (F P) → (Lc₁ FD K lab).σ → Prop)
    (init : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ) {N : ℕ} (hN : 0 < N)
    (cs : Cuts (Lloc₁₂ K lab) N)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (Out : (Lc₁ FD K lab).σ → Prop)
    (Done : (Lc₁ FD K lab).σ → (Lloc₁₂ K lab).σ → (Lc₁ FD K lab).σ → Prop)
    (b : Block FD.S₁ FD.Cl) (hb : (chainPost FD.first)[1]? = some b)
    (hlift : K12ArmLift FD K lab b init Done)
    (hE : EntryTie B Fs (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init (ctxLaw R E)))
    (hX : ExitTie B (k₁₂ FD) (mf₁₂ FD K lab RB HL R H hH sb Fr init (ctxLaw R E)) Finish Out Done)
    (T : ∀ gi : Fin N, TwinChunk K lab formVals RB HL ci R H hH (ctxLaw R E) (ctxLaw_inj R E hEH)
      sb cs Start Finish gi)
    (hFr : ∀ (gi : Fin N) (balance : Balance (F P)),
      (T gi).ens.Soundness balance (fun _ _ => True) (FrameCopy FD K lab R sb Fr))
    (hkeep : ∀ s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → B.Keep s')
    (hmakes : ∀ i s s', Fs.Inv (k₁₂ FD) s → B.Keep s →
      (Lc₁ FD K lab).Segment (k₁₂ FD) (k₁₂ FD + 1) s s' → Out s' →
      (Fs.fact i).made = k₁₂ FD + 1 → k₁₂ FD + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    JoinB.SpanSound B Fs (k₁₂ FD) (k₁₂ FD + 1)
      (k12Duty₁ FD K lab RB HL R H hH sb B Fs Fr init (ctxLaw R E) hN cs Finish Out Done b hb hlift
        hE hX (fun gi => (T gi).ens)
        (hK_of_twin K lab formVals RB HL ci R H hH (ctxLaw R E) (ctxLaw_inj R E hEH) sb cs Start
          Finish T)
        hFr hkeep hmakes).Acc :=
  k12Duty₁_sound_twin FD K lab formVals RB HL ci R H hH (ctxLaw R E) (ctxLaw_inj R E hEH) sb B Fs Fr
    init hN cs Start Finish Out Done b hb hlift hE hX T hFr hkeep hmakes

end Chain1

end FlashVerify.Lane.Prox.K12ChunkSoundG
