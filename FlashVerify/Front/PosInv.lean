import FlashVerify.Serial.NoFormsC12
import FlashVerify.Front.ReqFit
import FlashVerify.Lane.Batch.K10Kind

/-!
# `PosInv₁`: the zero-cell position invariant of the proof arm's chain 1 (4.4)

Chain 1's state is `First.S × ChainCarry`. `PosInv₁ rb T V k s c` collects the chain-wide facts
that hold at every block boundary `k` of chain 1 (design: `docs/lane-notes/value-law-r2.md` §6,
`docs/reviews/fable52-4-7-design.md` §2 table). It costs no cells: it is a conjunct of the
block-boundary cut `ArmCut k` (contract §19, `JoinB.BFrame.ArmCut`), not of `Keep` (no `k`).

Conjuncts (all reused, none redefined):
* `round`: `c.round = rb k` (`rb = roundsBefore`, a parameter: rounds read before block `k`);
* `failed`: `s.failed = none` (upstream's mark field);
* `reqFit`: `ReqFit T V s` (`Front/ReqFit.lean`);
* `written`: `K10Kind.WrittenGroups (K9.recOf s).frame`;
* `order`: `ValueLaw.OrderAll s` (every form path, `check`/`here` included);
* `runEmpty`, `sampleFree`: `NoFormsC12.RunEmpty`, `NoFormsC12.SampleFree`;
* `ownFree`: `OwnFreeEnd s` — `NoFormsC12.OwnFree s.st e.lin.own` wherever `s.firstEnd? = some e`
  (the own group's index exists only once W's number is laid; before that it is vacuous).

Proved here:
* **`posInv₁_start`**: at upstream's lawful start `(S.firstRecord codes shape layout).withReq req`
  (`startReqP`; at the stored files `Zp.s₀.withReq req`, `Front/StartExact.lean`), from `lb`'s
  request test, the written shape and the boundary carry; `posInv₁_startReqP` from `startReqP`.
* **`posInv₁_noForms`**: with `untestedButOwnL` (chain 1's end block asks it), `PosInv₁` gives
  `noForms_firstOfS`'s conclusion at `c12`; `posInv₁_noFormsPrem` the three premises alone.
* Keepers: `RoundKeeper`, `FailedKeeper`, `ReqFitKeeper`, `WrittenKeeper`, `OrderKeeper`,
  `RunEmptyKeeper`, `SampleFreeKeeper`, `OwnFreeKeeper` (statements only: what a block kind with
  step `step` at block `k` owes); `posInv₁_keep` assembles them; `reqFitKeeper_of_stays`,
  `failedKeeper_of_exit` discharge two from per-step facts.
* **`posInv₁_iff_split`** (contract §19.2): `PosInv₁ ↔ PosPart₁ ∧ Rest₁`, (a) round + `failed`
  (the `posFact k` family, `posR₁`) and (b) the position-free rest.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Front.PosInv

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract (ChainCarry)
open FlashVerify.Serial.NoFormsC12 (RunEmpty SampleFree OwnFree)

/-- The own group's rows are form-free once chain 1's end record exists (its `lin.own`). -/
def OwnFreeEnd (s : S) : Prop := ∀ e, s.firstEnd? = some e → OwnFree s.st e.lin.own

/-- **`PosInv₁`**: chain 1's zero-cell invariant at block boundary `k`. `rb` is `roundsBefore`. -/
structure PosInv₁ (rb : ℕ → ℕ) (T V k : ℕ) (s : S) (c : ChainCarry) : Prop where
  round : c.round = rb k
  failed : s.failed = none
  reqFit : ReqFit T V s
  written : FlashVerify.Lane.Batch.K10Kind.WrittenGroups (VerifiableInference.Desc.K9.recOf s).frame
  order : FlashVerify.Serial.ValueLaw.OrderAll s
  runEmpty : RunEmpty s.st
  sampleFree : SampleFree s.st
  ownFree : OwnFreeEnd s

/-! ## 1. The start -/

/-- The lawful start holds no form: its only form is the walk frame's empty row form. -/
theorem orderAll_start (codes : OnBytes.Codes) (shape : OnBytes.Params.ReqShape)
    (layout : OnBytes.Params.ReqLayout) (req : Array UInt32) :
    FlashVerify.Serial.ValueLaw.OrderAll ((S.firstRecord codes shape layout).withReq req) := by
  intro p c hc
  have h0 : c = {} := by
    cases p with
    | rowsC cp =>
      cases cp <;> simp [FlashVerify.Serial.formAt, FlashVerify.Serial.frameAt, S.firstRecord,
        S.withReq] at hc
      all_goals first | exact hc.symm | exact hc | (rw [← hc]; rfl)
    | rowsKept cp k =>
      cases cp <;> simp [FlashVerify.Serial.formAt, FlashVerify.Serial.frameAt, S.firstRecord,
        S.withReq] at hc
    | _ => simp [FlashVerify.Serial.formAt, FlashVerify.Serial.stFormAt, S.firstRecord,
        S.withReq] at hc
  subst h0
  exact OnBytes.Slice.ProxRun.orderForm_empty

/-- The start holds no group (`firstRecord`'s `st.groups = #[]`). -/
theorem start_groups (codes : OnBytes.Codes) (shape : OnBytes.Params.ReqShape)
    (layout : OnBytes.Params.ReqLayout) (req : Array UInt32) :
    ((S.firstRecord codes shape layout).withReq req).st.groups = #[] := rfl

/-- The start holds no oracle (`firstRecord`'s `st.oracles = #[]`). -/
theorem start_oracles (codes : OnBytes.Codes) (shape : OnBytes.Params.ReqShape)
    (layout : OnBytes.Params.ReqLayout) (req : Array UInt32) :
    ((S.firstRecord codes shape layout).withReq req).st.oracles = #[] := rfl

/-- **`PosInv₁` at chain 1's start.** -/
theorem posInv₁_start {rb : ℕ → ℕ} {T V : ℕ} {codes : OnBytes.Codes}
    {shape : OnBytes.Params.ReqShape} {layout : OnBytes.Params.ReqLayout} {req : Array UInt32} {c : ChainCarry}
    -- (a) circuit check: `lb`'s instance test on the request (upstream `startReqP`'s `reqOk`)
    (hReq : ((S.firstRecord codes shape layout).withReq req).reqOk T V = true)
    -- (c) public fact: the stored files' shape is the written one (`writtenGroupsStart`,
    --     upstream `AtMg.shape_full`)
    (hShape : shape = VerifiableInference.Desc.ReqLit.shapeFull)
    -- (b) earlier chunk: the boundary step that opens chain 1 lays the carry's round counter
    (hRound : c.round = rb 0) :
    PosInv₁ rb T V 0 ((S.firstRecord codes shape layout).withReq req) c where
  round := hRound
  failed := rfl
  reqFit := reqFit_of_reqOk hReq
  written := by
    unfold FlashVerify.Lane.Batch.K10Kind.WrittenGroups
    exact ⟨hShape, rfl⟩
  order := orderAll_start codes shape layout req
  runEmpty := by
    intro G hG
    rw [start_groups] at hG
    exact absurd hG (Array.not_mem_empty G)
  sampleFree := by
    intro x hx
    rw [start_oracles] at hx
    exact absurd hx (Array.not_mem_empty x)
  ownFree := by
    intro e _ G hG
    rw [start_groups, Array.getElem?_empty] at hG
    cases hG

/-- The same from upstream's `startReqP` (its `reqOk` test is `lb`'s (a) check). -/
theorem posInv₁_startReqP {rb : ℕ → ℕ} {T V : ℕ} {P : VerifiableInference.Desc.First.Par}
    {codes : OnBytes.Codes} {shape : OnBytes.Params.ReqShape} {layout : OnBytes.Params.ReqLayout}
    {req : Array UInt32} {s : S}
    {c : ChainCarry}
    -- (a) circuit check
    (hS : S.startReqP P codes shape layout T V req = some s)
    -- (c) public fact
    (hShape : shape = VerifiableInference.Desc.ReqLit.shapeFull)
    -- (b) earlier chunk
    (hRound : c.round = rb 0) :
    PosInv₁ rb T V 0 s c := by
  unfold S.startReqP at hS
  obtain ⟨s0, h0, h1⟩ := Option.bind_eq_some_iff.mp hS
  unfold S.startP at h0
  split at h0
  · cases h0
    try dsimp only at h1
    split at h1
    · cases h1
      exact posInv₁_start (by assumption) hShape hRound
    · cases h1
  · cases h0

/-! ## 2. The c12 cut -/

/-- **`PosInv₁` gives `noForms_firstOfS`'s premises** (besides `untestedButOwnL`). -/
theorem posInv₁_noFormsPrem {rb : ℕ → ℕ} {T V k : ℕ} {s : S} {c : ChainCarry}
    (h : PosInv₁ rb T V k s c) {e : OnBytes.Proof.FirstEnd} (he : s.firstEnd? = some e) :
    RunEmpty s.st ∧ OwnFree s.st e.lin.own ∧ SampleFree s.st :=
  ⟨h.runEmpty, h.ownFree e he, h.sampleFree⟩

/-- **`NoForms (firstOfS s)` at c12** from `PosInv₁` and the end block's `untestedButOwnL`. -/
theorem posInv₁_noForms {rb : ℕ → ℕ} {T V k : ℕ} {s : S} {c : ChainCarry}
    (h : PosInv₁ rb T V k s c) {e : OnBytes.Proof.FirstEnd} (he : s.firstEnd? = some e)
    (hU : ∀ c ∈ VerifiableInference.Desc.First.untestedButOwnL s, c.2 = true) :
    ∀ f, VerifiableInference.Desc.Third.firstOfS s = some f → FlashVerify.Serial.NoFormsC12.lawEnd.NoForms f :=
  FlashVerify.Serial.NoFormsC12.noForms_firstOfS s he hU h.runEmpty (h.ownFree e he) h.sampleFree

/-! ## 3. Keepers: what a block kind owes

`step s c s' c'`: the block at position `k` of chain 1 leads from `(s, c)` to `(s', c')`. Each
keeper may use all of `PosInv₁` at `k` and must give its conjunct at `k + 1`. -/

section Keepers

variable (rb : ℕ → ℕ) (T V k : ℕ) (step : S → ChainCarry → S → ChainCarry → Prop)

/-- Each `readRounds` adds the block's round count: `rb (k + 1)`. -/
def RoundKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c → c'.round = rb (k + 1)
/-- The exit check: no block leaves a mark. -/
def FailedKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c → s'.failed = none
/-- The request's tokens still fit (`ReqStays` suffices: `reqFitKeeper_of_stays`). -/
def ReqFitKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c → ReqFit T V s'
/-- The live frame stays on the written request (K10: `written_closeOut`; others: frame unchanged). -/
def WrittenKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c →
  FlashVerify.Lane.Batch.K10Kind.WrittenGroups (VerifiableInference.Desc.K9.recOf s').frame
/-- Every stored form stays in order (each maker). -/
def OrderKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c →
  FlashVerify.Serial.ValueLaw.OrderAll s'
/-- Begun groups hold no open row. -/
def RunEmptyKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c → RunEmpty s'.st
/-- Sample rows stay form-free. -/
def SampleFreeKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c → SampleFree s'.st
/-- Once the end record exists, the own group's rows are form-free (K13 lays it). -/
def OwnFreeKeeper : Prop := ∀ s c s' c', step s c s' c' → PosInv₁ rb T V k s c → OwnFreeEnd s'

/-- **The eight keepers keep `PosInv₁` across the step.** -/
theorem posInv₁_keep {rb T V k step} (h1 : RoundKeeper rb T V k step)
    (h2 : FailedKeeper rb T V k step) (h3 : ReqFitKeeper rb T V k step)
    (h4 : WrittenKeeper rb T V k step) (h5 : OrderKeeper rb T V k step)
    (h6 : RunEmptyKeeper rb T V k step) (h7 : SampleFreeKeeper rb T V k step)
    (h8 : OwnFreeKeeper rb T V k step) {s : S} {c : ChainCarry} {s' : S} {c' : ChainCarry}
    (hs : step s c s' c') (h : PosInv₁ rb T V k s c) : PosInv₁ rb T V (k + 1) s' c' :=
  ⟨h1 s c s' c' hs h, h2 s c s' c' hs h, h3 s c s' c' hs h, h4 s c s' c' hs h,
    h5 s c s' c' hs h, h6 s c s' c' hs h, h7 s c s' c' hs h, h8 s c s' c' hs h⟩

/-- `ReqFitKeeper` from upstream's `ReqStays` at each step. -/
theorem reqFitKeeper_of_stays {rb T V k step}
    (h : ∀ s c s' c', step s c s' c' → Meaning.K2.ReqStays s s') : ReqFitKeeper rb T V k step :=
  fun s c s' c' hs hP => reqFit_of_stays (h s c s' c' hs) hP.reqFit

/-- `FailedKeeper` from an exit check that passes only unmarked states. -/
theorem failedKeeper_of_exit {rb T V k step}
    (h : ∀ s c s' c', step s c s' c' → s.failed = none → s'.failed = none) :
    FailedKeeper rb T V k step :=
  fun s c s' c' hs hP => h s c s' c' hs hP.failed

end Keepers

/-! ## 4. The split: position facts and the rest (contract §19.2)

Contract §19.2(3): the position-dependent conjuncts (the round counter, `failed = none`) are a fact
family `posFact k` with `made = used = k` (`Contract/PosFact.lean`: `posFact`, `Facts.withPos`,
`Bnd.pos`), made by the duty whose span ends at `k`; they are neither `Keep` nor `ArmCut` fields.
`PosPart₁ rb k s c` is that family's predicate for chain 1 (`R k (s, c)`); `Rest₁ T V s` is the
rest (no `k`, no carry). -/

/-- (a) Chain 1's position facts at boundary `k`: the `posFact k` predicate. -/
structure PosPart₁ (rb : ℕ → ℕ) (k : ℕ) (s : S) (c : ChainCarry) : Prop where
  round : c.round = rb k
  failed : s.failed = none

/-- (b) The rest of `PosInv₁`: no position, no carry. -/
structure Rest₁ (T V : ℕ) (s : S) : Prop where
  reqFit : ReqFit T V s
  written : FlashVerify.Lane.Batch.K10Kind.WrittenGroups (VerifiableInference.Desc.K9.recOf s).frame
  order : FlashVerify.Serial.ValueLaw.OrderAll s
  runEmpty : RunEmpty s.st
  sampleFree : SampleFree s.st
  ownFree : OwnFreeEnd s

/-- **`PosInv₁` is (a) the position facts and (b) the rest.** -/
theorem posInv₁_iff_split {rb : ℕ → ℕ} {T V k : ℕ} {s : S} {c : ChainCarry} :
    PosInv₁ rb T V k s c ↔ PosPart₁ rb k s c ∧ Rest₁ T V s :=
  ⟨fun h => ⟨⟨h.round, h.failed⟩,
      ⟨h.reqFit, h.written, h.order, h.runEmpty, h.sampleFree, h.ownFree⟩⟩,
    fun h => ⟨h.1.round, h.1.failed, h.2.reqFit, h.2.written, h.2.order, h.2.runEmpty,
      h.2.sampleFree, h.2.ownFree⟩⟩

/-- The position facts as one predicate on chain 1's state `(s, c)` (the `R` of `posFact R k`). -/
def posR₁ (rb : ℕ → ℕ) (k : ℕ) (x : S × ChainCarry) : Prop := PosPart₁ rb k x.1 x.2

end FlashVerify.Front.PosInv
