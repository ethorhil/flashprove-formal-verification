import Johnson.Desc.Ground.Calls
import Johnson.Desc.K1.Law.SendP3
import FlashVerify.Transcript.Positions

/-!
# K1-1: the shared K1 send gadget

Spec = upstream `Desc.Plain.sendP G gp own d sent r₁ r₂` (`Ground/Calls.lean:104`), both `own`.

* `sendP_eq_some`: `sendP = some out` iff its parts hold: `recv`, shapes, `seedsMade`,
  `answersOf`, the state tests (`stateOk`), the round numbers (`Counts.ok own`), the seed factors
  (`seedsOk`), `sampleLoop` with no answer left.
* Rows: `Counts.circuit own` (round numbers, 9 constraints) and `NonZero.circuit` (a seed factor is
  not 0: one inverse witness), both `FormalAssertion`s, sound and complete.
* `Spec` / `spec_iff`: the exported spec (K2 own := false; K12, K14, K15), equal to `sendP = some`.
* `spec_of_decide`: own = true from K1's `decideSend` (upstream `sendP_of_decide`).

TODO (K1-1b): `recv`, the seed cut, answer decoding, `stateOk` and `sampleLoop`/`admit` as rows;
here they are the `Spec` fields that the state-side sub-gadgets must give.
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain
open FlashVerify.Narrow
open FlashVerify.Draw (P P_eq)

variable {L : Type}

/-- The messages to sample (sendP's `todo`). -/
def todoOf (ids : Array Nat) (S : Statement) : List Nat :=
  ids.toList.filter fun o => ((S.oracles[o]?).map (·.shape.answers)).getD 0 != 0

/-- The shapes of the messages to sample. -/
def shapesOf (todo : List Nat) (S : Statement) : Option (List OracleShape) :=
  todo.mapM fun o => (S.oracles[o]?).map (·.shape)

def bitsOf (S : Statement) (shapes : List OracleShape) : Nat :=
  shapes.foldl (fun b s => max b (Send.cube S.codes s).bits) 0
def answersN (shapes : List OracleShape) : Nat := shapes.foldl (fun a s => max a s.answers) 0
def needOf (shapes : List OracleShape) : Nat := shapes.foldl (fun a s => a + s.answers) 0


/-- The tests on the state: something to sample, rising numbers, none sampled before. -/
def stateOk (todo : List Nat) (S : Statement) : Bool :=
  !todo.isEmpty && VerifiableInference.Desc.Own.rising todo &&
    todo.all (fun o => ((S.oracles[o]?).map (!·.sampled)).getD false)

/-- No seed factor is zero. -/
def seedsOk (seeds : List SampleSeed) : Bool :=
  seeds.all (fun s => !VerifiableInference.Desc.Own.allZero s.beta)

/-- The numbers the sending's round tests read. -/
structure Counts where
  v1 : Nat
  p1 : Nat
  t1 : Nat
  sd : Nat
  bits : Nat
  ans : Nat
  need : Nat
  an : Nat
  v2 : Nat
  e2 : Nat
  p2 : Nat
  t2 : Nat

/-- The round tests of `sendP` on the numbers. -/
def Counts.ok (own : Bool) (c : Counts) : Bool :=
  c.v1 == 0 && c.p1 == 0 && c.t1 == 0 && c.sd == (c.bits + 1) * c.ans && c.an == c.need &&
    (!own || (c.v2 == c.need && (c.e2 == 0 && c.p2 == 0 && c.t2 == 0)))

/-- The numbers of a sending. -/
def countsOf (S : Statement) (shapes : List OracleShape) (r₁ r₂ : Fmt.RoundView) (an : List E) :
    Counts :=
  ⟨r₁.vals.length, r₁.drawn.poss.length, r₁.drawn.trits.length, r₁.drawn.elems.length,
    bitsOf S shapes, answersN shapes, needOf shapes, an.length, r₂.vals.length,
    r₂.drawn.elems.length, r₂.drawn.poss.length, r₂.drawn.trits.length⟩

theorem cond_iff (own : Bool) (todo : List Nat) (S : Statement) (shapes : List OracleShape)
    (r₁ r₂ : Fmt.RoundView) (seeds : List SampleSeed) (an : List E) :
    (!todo.isEmpty && VerifiableInference.Desc.Own.rising todo &&
      todo.all (fun o => ((S.oracles[o]?).map (!·.sampled)).getD false) &&
      r₁.vals.isEmpty && r₁.drawn.poss.isEmpty && r₁.drawn.trits.isEmpty &&
      (r₁.drawn.elems.map E.ofTriple).length == (bitsOf S shapes + 1) * answersN shapes &&
      seeds.all (fun s => !VerifiableInference.Desc.Own.allZero s.beta) &&
      an.length == needOf shapes && (!own || (r₂.vals.length == needOf shapes && silent r₂))) = true
    ↔ stateOk todo S = true ∧ (countsOf S shapes r₁ r₂ an).ok own = true ∧ seedsOk seeds = true := by
  cases own <;>
  simp only [stateOk, seedsOk, Counts.ok, countsOf, silent, Bool.and_eq_true, List.length_map,
    List.isEmpty_iff_length_eq_zero, beq_iff_eq, Bool.not_true, Bool.not_false,
    Bool.true_or, Bool.false_or, and_true] <;> tauto

/-- **The sending, cut into its parts.** `sendP` answers `some out` exactly when: `recv` lays the
messages, their shapes are found, the drawn elements cut into seeds, the second round's first items
are answers, the three groups of tests hold (state, round numbers, seed factors), and the sample loop
admits every message with no answer left. -/
theorem sendP_eq_some (G : Ground L) (p : GPar) (own : Bool) (d : DState L)
    (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView)
    (out : Array Nat × List E × List E × Nat × DState L) :
    sendP G p own d sent r₁ r₂ = some out ↔
      ∃ ids d₁ shapes seeds an d₂,
        G.recv p d sent = some (ids, d₁) ∧
        shapesOf (todoOf ids d₁.st) d₁.st = some shapes ∧
        VerifiableInference.Desc.Own.seedsMade (bitsOf d₁.st shapes) (answersN shapes)
          (r₁.drawn.elems.map E.ofTriple) = some seeds ∧
        answersOf { r₂ with vals := r₂.vals.take (needOf shapes) } = some an ∧
        stateOk (todoOf ids d₁.st) d₁.st = true ∧
        (countsOf d₁.st shapes r₁ r₂ an).ok own = true ∧ seedsOk seeds = true ∧
        sampleLoop G p d₁.st.codes seeds ((todoOf ids d₁.st).zip shapes) an d₁ = some (d₂, []) ∧
        out = (ids, r₁.drawn.elems.map E.ofTriple, an, needOf shapes, d₂) := by
  constructor
  · intro h
    simp only [sendP, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ids, d₁⟩, hr, h⟩ := h
    obtain ⟨shapes, hs, seeds, hsd, an, han, h⟩ := h
    split at h
    · rename_i hc
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨d₂, left⟩, hl, h⟩ := h
      dsimp only at h
      split at h
      · rename_i he
        obtain ⟨h1, h2, h3⟩ := (cond_iff own _ _ shapes r₁ r₂ seeds an).1 hc
        have hle : left = [] := List.isEmpty_iff.1 he
        subst hle
        exact ⟨ids, d₁, shapes, seeds, an, d₂, hr, hs, hsd, han, h1, h2, h3, hl,
          (Option.some.inj h).symm⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro ⟨ids, d₁, shapes, seeds, an, d₂, hr, hs, hsd, han, h1, h2, h3, hl, rfl⟩
    have hc := (cond_iff own (todoOf ids d₁.st) d₁.st shapes r₁ r₂ seeds an).2 ⟨h1, h2, h3⟩
    simp only [shapesOf, todoOf] at hs
    simp only [todoOf] at hl hc
    simp only [bitsOf, answersN, needOf] at hsd han hc hl
    simp only [sendP, Option.bind_eq_bind, hr, Option.bind_some, hs, hsd, han, hc, hl,
      ↓reduceIte, List.isEmpty_nil]
    rfl

/-! ## Rows: the round numbers -/

/-- The round numbers as cells. -/
structure CountsC (F : Type) where
  v1 : F
  p1 : F
  t1 : F
  sd : F
  bits : F
  ans : F
  need : F
  an : F
  v2 : F
  e2 : F
  p2 : F
  t2 : F
deriving ProvableStruct

/-- The numbers the cells hold. -/
def toCounts (x : CountsC (F P)) : Counts :=
  ⟨x.v1.val, x.p1.val, x.t1.val, x.sd.val, x.bits.val, x.ans.val, x.need.val, x.an.val, x.v2.val,
    x.e2.val, x.p2.val, x.t2.val⟩

/-- Every cell below `2^31` (so `(bits + 1) · ans` does not wrap). -/
def Small (x : CountsC (F P)) : Prop :=
  x.v1.val < 2^31 ∧ x.p1.val < 2^31 ∧ x.t1.val < 2^31 ∧ x.sd.val < 2^31 ∧ x.bits.val < 2^31 ∧
  x.ans.val < 2^31 ∧ x.need.val < 2^31 ∧ x.an.val < 2^31 ∧ x.v2.val < 2^31 ∧ x.e2.val < 2^31 ∧
  x.p2.val < 2^31 ∧ x.t2.val < 2^31

/-- The constant 1 when the second round is the sending's own, else 0. -/
def ownC (own : Bool) : F P := if own then 1 else 0

def countsMain (own : Bool) (x : Var CountsC (F P)) : Circuit (F P) Unit := do
  assertZero x.v1
  assertZero x.p1
  assertZero x.t1
  assertZero (x.sd - (x.bits + 1) * x.ans)
  assertZero (x.an - x.need)
  assertZero (Expression.const (ownC own) * (x.v2 - x.need))
  assertZero (Expression.const (ownC own) * x.e2)
  assertZero (Expression.const (ownC own) * x.p2)
  assertZero (Expression.const (ownC own) * x.t2)

instance countsElaborated (own : Bool) : ElaboratedCircuit (F P) CountsC unit (countsMain own) := by
  elaborate_circuit

theorem prod_lt {b c : ℕ} (hb : b < 2^31) (hc : c < 2^31) : (b + 1) * c < P := by
  calc (b + 1) * c ≤ 2^31 * 2^31 := Nat.mul_le_mul (by omega) hc.le
    _ < P := by rw [P_eq]; norm_num

theorem cast_prod (a b : F P) : (((b.val + 1) * a.val : ℕ) : F P) = (b + 1) * a := by
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring

theorem counts_sound (own : Bool) (x : CountsC (F P)) (hx : Small x)
    (h1 : x.v1 = 0) (h2 : x.p1 = 0) (h3 : x.t1 = 0) (h4 : x.sd - (x.bits + 1) * x.ans = 0)
    (h5 : x.an - x.need = 0) (h6 : ownC own * (x.v2 - x.need) = 0) (h7 : ownC own * x.e2 = 0)
    (h8 : ownC own * x.p2 = 0) (h9 : ownC own * x.t2 = 0) : (toCounts x).ok own = true := by
  obtain ⟨-, -, -, -, hb, ha, -⟩ := hx
  have e4 : x.sd.val = (x.bits.val + 1) * x.ans.val := by
    rw [sub_eq_zero.mp h4, ← cast_prod, ZMod.val_natCast_of_lt (prod_lt hb ha)]
  have e5 : x.an.val = x.need.val := by rw [sub_eq_zero.mp h5]
  simp only [Counts.ok, toCounts, h1, h2, h3, ZMod.val_zero, e4, e5, beq_self_eq_true,
    Bool.true_and]
  cases own
  · rfl
  · simp only [ownC, if_true, one_mul] at h6 h7 h8 h9
    simp [sub_eq_zero.mp h6, h7, h8, h9]

theorem counts_complete (own : Bool) (x : CountsC (F P)) (h : (toCounts x).ok own = true) :
    x.v1 = 0 ∧ x.p1 = 0 ∧ x.t1 = 0 ∧ x.sd - (x.bits + 1) * x.ans = 0 ∧ x.an - x.need = 0 ∧
    ownC own * (x.v2 - x.need) = 0 ∧ ownC own * x.e2 = 0 ∧ ownC own * x.p2 = 0 ∧
    ownC own * x.t2 = 0 := by
  have hv : ∀ a b : F P, a.val = b.val → a = b := fun a b h => ZMod.val_injective _ h
  have hz : ∀ a : F P, a.val = 0 → a = 0 := fun a => (ZMod.val_eq_zero a).1
  simp only [Counts.ok, toCounts, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨hz _ h1, hz _ h2, hz _ h3, ?_, by rw [hv _ _ h5, sub_self], ?_⟩
  · rw [sub_eq_zero, ← ZMod.natCast_zmod_val x.sd, h4, cast_prod]
  · cases own
    · simp [ownC]
    · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h6
      obtain ⟨e, ⟨e2, p2⟩, t2⟩ := h6
      simp only [ownC, if_true, one_mul]
      exact ⟨by rw [hv _ _ e, sub_self], hz _ e2, hz _ p2, hz _ t2⟩

/-- **The sending's round tests, as rows** (nine constraints, no witness). Spec: `Counts.ok own`
of the cells' numbers, for cells below `2^31`. -/
def Counts.circuit (own : Bool) : FormalAssertion (F P) CountsC where
  main := countsMain own
  Assumptions := Small
  Spec x := (toCounts x).ok own = true
  soundness := by
    circuit_proof_start [countsMain]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h_holds
    exact counts_sound own _ h_assumptions h1 h2 h3 (by simpa using h4) (by simpa using h5)
      (by simpa using h6) (by simpa using h7) (by simpa using h8) (by simpa using h9)
  completeness := by
    circuit_proof_start [countsMain]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := counts_complete own _ h_spec
    exact ⟨h1, h2, h3, by simpa using h4, by simpa using h5, by simpa using h6,
      by simpa using h7, by simpa using h8, by simpa using h9⟩

/-! ## Rows: a seed factor is not zero -/

/-- An element of E as three limb words. -/
structure BetaC (F : Type) where
  c0 : Word F
  c1 : Word F
  c2 : Word F
deriving ProvableStruct

def BetaC.Ok (x : BetaC (F P)) : Prop := x.c0.Ok ∧ x.c1.Ok ∧ x.c2.Ok

/-- **Each of the element's three words is below the prime** (route (A), sites (ii)/(iii)).
`BetaC` is an element of E as three limb words, so `value < P` is part of what it means to BE one
— which is why this belongs here and NOT on `Narrow.Word`, a bare two-limb carrier that
`Blake2b`/`Narrow` also use for hash words, where `< P` is false and unwanted. -/
def BetaC.Below (x : BetaC (F P)) : Prop :=
  x.c0.value < P ∧ x.c1.value < P ∧ x.c2.value < P

/-- The element the words spell. -/
def BetaC.toE (x : BetaC (F P)) : E := ⟨x.c0.toU, x.c1.toU, x.c2.toU⟩

/-- The sum of the six limbs. -/
def limbSum (x : Var BetaC (F P)) : Expression (F P) :=
  x.c0.lo + x.c0.hi + x.c1.lo + x.c1.hi + x.c2.lo + x.c2.hi

/-- Witness the inverse of the limb sum and check `sum · inv = 1`. -/
def nzMain (x : Var BetaC (F P)) : Circuit (F P) Unit := do
  let i ← witness (Witgen.FExpr.inv (.expr (limbSum x)) : field (Witgen.FExpr (F P)))
  assertZero (limbSum x * i - 1)

instance nzElaborated : ElaboratedCircuit (F P) BetaC unit nzMain := by
  elaborate_circuit

theorem toU_eq_zero {w : Word (F P)} (h : w.Ok) : w.toU = 0 ↔ w.lo.val + w.hi.val = 0 := by
  constructor
  · intro hz
    have := congrArg UInt64.toNat hz
    rw [FlashVerify.Transcript.Query.toU_toNat_word h] at this
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0] at this; omega
  · intro hz
    exact FlashVerify.Transcript.Query.toU_zero ((ZMod.val_eq_zero _).1 (by omega))
      ((ZMod.val_eq_zero _).1 (by omega))

/-- The limb sum is zero exactly when the element is zero (`allZero`). -/
theorem sum_eq_zero_iff (x : BetaC (F P)) (h : x.Ok) :
    x.c0.lo + x.c0.hi + x.c1.lo + x.c1.hi + x.c2.lo + x.c2.hi = 0 ↔
      VerifiableInference.Desc.Own.allZero x.toE = true := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := h
  have hs : x.c0.lo + x.c0.hi + x.c1.lo + x.c1.hi + x.c2.lo + x.c2.hi =
      ((x.c0.lo.val + x.c0.hi.val + x.c1.lo.val + x.c1.hi.val + x.c2.lo.val + x.c2.hi.val : ℕ) :
        F P) := by
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  have hlt : x.c0.lo.val + x.c0.hi.val + x.c1.lo.val + x.c1.hi.val + x.c2.lo.val + x.c2.hi.val
      < P := by have := P_eq; omega
  rw [hs, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hlt]
  simp only [VerifiableInference.Desc.Own.allZero, BetaC.toE, Bool.and_eq_true, beq_iff_eq,
    toU_eq_zero ⟨a0, a1⟩, toU_eq_zero ⟨b0, b1⟩, toU_eq_zero ⟨c0, c1⟩]
  omega

/-- **A seed factor is not zero, as rows** (one witness, one constraint). Spec: `allZero` of the
element is false, for limbs below `2^32`. -/
def NonZero.circuit : FormalAssertion (F P) BetaC where
  main := nzMain
  Assumptions := BetaC.Ok
  Spec x := VerifiableInference.Desc.Own.allZero x.toE = false
  soundness := by
    circuit_proof_start [nzMain, limbSum]
    rw [Bool.eq_false_iff]
    intro hz
    rw [← sum_eq_zero_iff _ h_assumptions] at hz
    rw [hz, zero_mul] at h_holds
    simp at h_holds
  completeness := by
    circuit_proof_start [nzMain, limbSum]
    rw [h_env, mul_inv_cancel₀, sub_self]
    intro hz
    rw [sum_eq_zero_iff _ h_assumptions] at hz
    rw [hz] at h_spec; exact Bool.noConfusion h_spec

/-! ## The exported spec -/

/-- The seed factors are not zero when each seed's factor has rows that pass `NonZero.circuit`
(cells spelling it). -/
theorem seedsOk_of (seeds : List SampleSeed)
    (h : ∀ s ∈ seeds, ∃ x : BetaC (F P), x.toE = s.beta ∧
      VerifiableInference.Desc.Own.allZero x.toE = false) : seedsOk seeds = true := by
  simp only [seedsOk, List.all_eq_true, Bool.not_eq_true']
  intro s hs
  obtain ⟨x, hx, hz⟩ := h s hs
  rw [← hx]; exact hz

/-- **The K1 send gadget's spec.** `Spec G p own d sent r₁ r₂ out` holds exactly when
`sendP G p own d sent r₁ r₂ = some out` (`spec_iff`). Its three test groups are the row gadgets'
specs: `Counts.circuit own` (round numbers) and `NonZero.circuit` (one per seed); the rest
(`recv`, shapes, the seed cut, answer decoding, the state tests and `sampleLoop`) are the
interface for the state-side sub-gadgets (K1-1 TODO: `sampleLoop`/`admit` as rows). -/
structure Spec (G : Ground L) (p : GPar) (own : Bool) (d : DState L) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (out : Array Nat × List E × List E × Nat × DState L) where
  ids : Array Nat
  d₁ : DState L
  shapes : List OracleShape
  seeds : List SampleSeed
  an : List E
  d₂ : DState L
  recv : G.recv p d sent = some (ids, d₁)
  shapes_eq : shapesOf (todoOf ids d₁.st) d₁.st = some shapes
  seeds_eq : VerifiableInference.Desc.Own.seedsMade (bitsOf d₁.st shapes) (answersN shapes)
    (r₁.drawn.elems.map E.ofTriple) = some seeds
  answers : answersOf { r₂ with vals := r₂.vals.take (needOf shapes) } = some an
  state : stateOk (todoOf ids d₁.st) d₁.st = true
  /-- `Counts.circuit own`'s spec at cells holding these numbers -/
  counts : (countsOf d₁.st shapes r₁ r₂ an).ok own = true
  /-- `NonZero.circuit`'s spec, seed by seed (`seedsOk_of`) -/
  nonzero : seedsOk seeds = true
  loop : sampleLoop G p d₁.st.codes seeds ((todoOf ids d₁.st).zip shapes) an d₁ = some (d₂, [])
  out_eq : out = (ids, r₁.drawn.elems.map E.ofTriple, an, needOf shapes, d₂)

/-- **Sound and complete against upstream:** the spec is `sendP = some out`, both `own`. -/
theorem spec_iff (G : Ground L) (p : GPar) (own : Bool) (d : DState L) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (out : Array Nat × List E × List E × Nat × DState L) :
    Nonempty (Spec G p own d sent r₁ r₂ out) ↔ sendP G p own d sent r₁ r₂ = some out := by
  rw [sendP_eq_some]
  constructor
  · rintro ⟨s⟩
    exact ⟨_, _, _, _, _, _, s.recv, s.shapes_eq, s.seeds_eq, s.answers, s.state, s.counts,
      s.nonzero, s.loop, s.out_eq⟩
  · rintro ⟨ids, d₁, shapes, seeds, an, d₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨ids, d₁, shapes, seeds, an, d₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- **own = true is K1's `decideSend`** (upstream `sendP_of_decide`): a yes of K1's decision gives
the gadget's spec at `groundG`, with the same numbers and record. -/
theorem spec_of_decide (P : VerifiableInference.Desc.K1.Par) (owed : Option Nat) (d d' : DState L)
    (r₁ r₂ : Fmt.RoundView) (ids : Array Nat)
    (hB : VerifiableInference.Desc.K1.planOkOwn P = true) (hl : P.codes.lengthsOk = true)
    (hfit : VerifiableInference.Desc.roundsFit (VerifiableInference.Desc.K1.rounds P)
      [r₁, r₂] = true)
    (hyes : VerifiableInference.Desc.K1.decideSend P owed d [r₁, r₂] = .ok (ids, d')) :
    Nonempty (Spec groundG P.gp true d P.sent r₁ r₂
      (ids, r₁.drawn.elems.map E.ofTriple, VerifiableInference.Desc.K1.answersIn r₂, P.answers,
        d')) :=
  (spec_iff _ _ _ _ _ _ _ _).2
    (VerifiableInference.Desc.K1.sendP_of_decide P owed d d' r₁ r₂ ids hB hl hfit hyes)

end FlashVerify.Lane.Enc.Send
