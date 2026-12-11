import FlashVerify.Lane.Enc.SendAll
import FlashVerify.Lane.Enc.K2LimbRange

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K1-1e: the K1 send gadget as one circuit (`Send.circuit`)

`circuit Pl` is one CLean `FormalAssertion` for one sending, at plan-fixed sizes `Pl` (`SendPlan`:
`own`, seed point length `bits`, seeds `ans`, answers `need`, trees `trees`, with their bounds).
Its input cells (`SendIn`):

* `cnt`: the eight round numbers the tests read (`r₁` vals / poss / trits / elems, `r₂` vals /
  elems / poss / trits);
* `drawn`: the `(bits + 1) · ans` drawn elements of `r₁`, as limb words;
* `answers`: the first `need` items of `r₂` (answers), as limb words;
* `roots`: the state's `roots` before and after.

Its rows: range checks on every cell the spec reads (`rangeCheck 31` on the round numbers,
`rangeCheck 32` on every limb and on `roots`), `Counts.circuit own` on the round numbers with the
plan's `bits`, `ans`, `need` as constants, `NonZero.circuit` on every seed's factor (the seed cut is
wiring: seed `k`'s factor is drawn cell `k (bits + 1) + bits`), `Roots.circuit trees`.

The cells are bound to the transcript views and the state by `Tie` (cell = round length, drawn
cell `k` = `r₁.drawn.elems[k]`, answer cell `k` = `r₂.vals[k]`, `roots` = `d.roots`). The
plan-level facts are `PlanSend` (no transcript value).

* `sound`: the circuit's spec (`CellSpec`) + `PlanSend` + `Tie` ⇒ `Nonempty (Spec groundG …)`, with
  `out` read off the cells (`drawnE`, `answersE`, `need`) and its `roots` the `roots'` cell.
* `complete`: `sendP groundG … = some out` + `PlanSend` + `Tie` + honest limbs ⇒ `CellSpec`.
* `spec_of_circuit` / `circuit_of_sendP`: the same at the level of the constraints.
* `admitAll_some`: the admits pass by themselves at plan-fixed shapes (no admit hypothesis).
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain
open FlashVerify.Narrow
open FlashVerify.Draw (P P_eq)

/-! ## Range gadgets -/

theorem p32 : 2 ^ 32 < P := by rw [P_eq]; norm_num
theorem p31 : 2 ^ 31 < P := by rw [P_eq]; norm_num

@[reducible] def rc32 (e : Expression (F P)) : Circuit (F P) Unit :=
  Gadgets.ToBits.rangeCheck 32 p32 e
@[reducible] def rc31 (e : Expression (F P)) : Circuit (F P) Unit :=
  Gadgets.ToBits.rangeCheck 31 p31 e

@[circuit_norm] theorem rangeCheck_req (n : ℕ) (h : 2 ^ n < P) :
    (Gadgets.ToBits.rangeCheck n h).channelsWithRequirements = [] := rfl

def wordOkMain (x : Var Word (F P)) : Circuit (F P) Unit := do
  rc32 x.lo
  rc32 x.hi

instance wordOkElaborated : ElaboratedCircuit (F P) Word unit wordOkMain := by
  elaborate_circuit

/-- **A limb word is `Ok`, as rows** (64 range bits). -/
def WordOk.circuit : FormalAssertion (F P) Word where
  main := wordOkMain
  Spec x := x.Ok
  soundness := by
    circuit_proof_start [wordOkMain, rc32, Gadgets.ToBits.rangeCheck]
    exact h_holds
  completeness := by
    circuit_proof_start [wordOkMain, rc32, Gadgets.ToBits.rangeCheck]
    exact h_spec

@[circuit_norm] theorem wordOk_req : WordOk.circuit.channelsWithRequirements = [] := rfl

/-! ### One word: range checked AND below the prime (route (A), sites (ii)/(iii)) -/

def wordOkBMain (x : Var Word (F P)) : Circuit (F P) Unit := do
  WordOk.circuit x
  K2LimbRange.Below.circuit #v[x.lo, x.hi]

instance wordOkBElaborated : ElaboratedCircuit (F P) Word unit wordOkBMain := by
  elaborate_circuit

/-- **A limb word is `Ok` and its value is below `P`, as rows**: the 64 range bits of `WordOk`
plus `K2LimbRange.Below` (one witness, one constraint) on its two limbs. Without the second the
word can reach `2^64 - 1` (`K2LimbRange.limb_bound_insufficient`). -/
def WordOkB.circuit : FormalAssertion (F P) Word where
  main := wordOkBMain
  Spec x := x.Ok ∧ x.value < P
  soundness := by
    circuit_proof_start [wordOkBMain, WordOk.circuit, K2LimbRange.Below.circuit,
      K2LimbRange.BelowSpec]
    obtain ⟨hok, hb⟩ := h_holds
    refine ⟨hok, K2LimbRange.word_math hok.1 hok.2 ?_⟩
    simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using hb
  completeness := by
    circuit_proof_start [wordOkBMain, WordOk.circuit, K2LimbRange.Below.circuit,
      K2LimbRange.BelowSpec]
    obtain ⟨hok, hv⟩ := h_spec
    refine ⟨hok, ?_⟩
    simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using
      K2LimbRange.below_of_lt hok.2 hv

@[circuit_norm] theorem wordOkB_req : WordOkB.circuit.channelsWithRequirements = [] := rfl

/-! ### One element: three words -/

def betaLimbsMain (x : Var BetaC (F P)) : Circuit (F P) Unit := do
  WordOk.circuit x.c0
  WordOk.circuit x.c1
  WordOk.circuit x.c2

instance betaLimbsElaborated : ElaboratedCircuit (F P) BetaC unit betaLimbsMain := by
  elaborate_circuit

/-- **An element's three limb words are `Ok`, as rows** (`BetaC.Ok`, 192 range bits), and NOT
below-prime checked. This is the old content of `BetaOk.circuit`, kept for `VecOk` and so for
`DrawnR`/`Send.circuit` (the K1 send gadget), which this change does not touch. -/
def BetaLimbs.circuit : FormalAssertion (F P) BetaC where
  main := betaLimbsMain
  Spec x := x.Ok
  soundness := by
    circuit_proof_start [betaLimbsMain, WordOk.circuit]
    exact h_holds
  completeness := by
    circuit_proof_start [betaLimbsMain, WordOk.circuit]
    exact h_spec

@[circuit_norm] theorem betaLimbs_req : BetaLimbs.circuit.channelsWithRequirements = [] := rfl

def betaOkMain (x : Var BetaC (F P)) : Circuit (F P) Unit := do
  WordOkB.circuit x.c0
  WordOkB.circuit x.c1
  WordOkB.circuit x.c2

instance betaOkElaborated : ElaboratedCircuit (F P) BetaC unit betaOkMain := by
  elaborate_circuit

/-- **An element's three limb words are `Ok` AND below the prime, as rows** (`BetaC.Ok ∧
BetaC.Below`): 192 range bits and three below-prime checks. Strengthened 15 Nov from `x.Ok`
(lead's ruling: `value < P` belongs on `BetaC`, an element of E as three limb words, not on
`Narrow.Word`). -/
def BetaOk.circuit : FormalAssertion (F P) BetaC where
  main := betaOkMain
  Spec x := x.Ok ∧ x.Below
  soundness := by
    circuit_proof_start [betaOkMain, WordOkB.circuit]
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := h_holds
    exact ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩
  completeness := by
    circuit_proof_start [betaOkMain, WordOkB.circuit]
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := h_spec
    exact ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩

@[circuit_norm] theorem betaOk_req : BetaOk.circuit.channelsWithRequirements = [] := rfl
@[circuit_norm] theorem nonZero_req : NonZero.circuit.channelsWithRequirements = [] := rfl

theorem eval_at {M : TypeMap} [ProvableStruct M] {m : ℕ} (env : Environment (F P))
    (v : Var (ProvableVector M m) (F P)) (x : ProvableVector M m (F P)) (h : eval env v = x)
    (i : ℕ) (hi : i < m) : ProvableStruct.eval env v[i] = x[i] := by
  rw [← h, eval_vector]; simp [ProvableStruct.eval_eq_eval]

def vecOkMain (m : ℕ) (xs : Var (ProvableVector BetaC m) (F P)) : Circuit (F P) Unit := do
  let _ ← Circuit.map xs fun x => BetaLimbs.circuit x
  pure ()

instance vecOkElaborated (m : ℕ) :
    ElaboratedCircuit (F P) (ProvableVector BetaC m) unit (vecOkMain m) := by
  elaborate_circuit

/-- **Every element of a vector is `Ok`, as rows** — limb range checks ONLY.
**It does NOT imply `BetaC.Below`, and it must NOT be cited to discharge any `wordsOK` conjunct**:
an `Ok` word can reach `2^64 - 1` (`K2LimbRange.limb_bound_insufficient`). The below-prime version
is `VecOkB.circuit`. -/
def VecOk.circuit (m : ℕ) : FormalAssertion (F P) (ProvableVector BetaC m) where
  main := vecOkMain m
  Spec xs := ∀ i : Fin m, (xs[i.val]).Ok
  soundness := by
    circuit_proof_start [vecOkMain, BetaLimbs.circuit]
    intro i
    have := h_holds i
    rw [eval_at env input_var input h_input i.val i.isLt] at this
    exact this
  completeness := by
    circuit_proof_start [vecOkMain, BetaLimbs.circuit]
    intro i
    rw [eval_at env.toEnvironment input_var input h_input i.val i.isLt]
    exact h_spec i

@[circuit_norm] theorem vecOk_req (m : ℕ) : (VecOk.circuit m).channelsWithRequirements = [] := rfl

def vecOkBMain (m : ℕ) (xs : Var (ProvableVector BetaC m) (F P)) : Circuit (F P) Unit := do
  let _ ← Circuit.map xs fun x => BetaOk.circuit x
  pure ()

instance vecOkBElaborated (m : ℕ) :
    ElaboratedCircuit (F P) (ProvableVector BetaC m) unit (vecOkBMain m) := by
  elaborate_circuit

/-- **Every element of a vector is `Ok` AND below the prime, as rows** (`BetaOk` per element).
**This is the one that discharges `wordsOK` conjuncts (1) and (2)** — not `VecOk`, which checks
limb ranges only. The K2 close row calls it on the rounds' seeds (conjunct (1), drawn elements)
and answers `ansS`/`ansR` (conjunct (2), `.answer` items), binding `CSpec.qbelow`. -/
def VecOkB.circuit (m : ℕ) : FormalAssertion (F P) (ProvableVector BetaC m) where
  main := vecOkBMain m
  Spec xs := ∀ i : Fin m, (xs[i.val]).Ok ∧ (xs[i.val]).Below
  soundness := by
    circuit_proof_start [vecOkBMain, BetaOk.circuit]
    intro i
    have := h_holds i
    rw [eval_at env input_var input h_input i.val i.isLt] at this
    exact this
  completeness := by
    circuit_proof_start [vecOkBMain, BetaOk.circuit]
    intro i
    rw [eval_at env.toEnvironment input_var input h_input i.val i.isLt]
    exact h_spec i

@[circuit_norm] theorem vecOkB_req (m : ℕ) :
    (VecOkB.circuit m).channelsWithRequirements = [] := rfl

/-! ## The drawn elements: limbs `Ok`, every seed's factor not zero -/

/-- The place of seed `k`'s factor among the drawn elements. -/
theorem betaAt_lt (bits ans k : ℕ) (hk : k < ans) : k * (bits + 1) + bits < (bits + 1) * ans := by
  have : (k + 1) * (bits + 1) ≤ ans * (bits + 1) := Nat.mul_le_mul_right _ hk
  rw [Nat.mul_comm (bits + 1) ans]; rw [Nat.add_mul] at this; omega

/-- The seeds' factors, read off their fixed places. -/
def betasV {α : Type} (bits ans : ℕ) (xs : Vector α ((bits + 1) * ans)) : Vector α ans :=
  Vector.ofFn fun k : Fin ans => xs[k.val * (bits + 1) + bits]'(betaAt_lt bits ans k.val k.isLt)

def drawnMain (bits ans : ℕ) (xs : Var (ProvableVector BetaC ((bits + 1) * ans)) (F P)) :
    Circuit (F P) Unit := do
  VecOk.circuit _ xs
  let _ ← Circuit.map (betasV bits ans xs) fun b => NonZero.circuit b
  pure ()

instance drawnElaborated (bits ans : ℕ) :
    ElaboratedCircuit (F P) (ProvableVector BetaC ((bits + 1) * ans)) unit (drawnMain bits ans) := by
  elaborate_circuit

/-- The drawn cells: every limb `Ok`, and no seed's factor is zero. -/
def DrawnOk (bits ans : ℕ) (xs : ProvableVector BetaC ((bits + 1) * ans) (F P)) : Prop :=
  (∀ i : Fin ((bits + 1) * ans), (xs[i.val]).Ok) ∧
  ∀ k : Fin ans, VerifiableInference.Desc.Own.allZero
    (xs[k.val * (bits + 1) + bits]'(betaAt_lt bits ans k.val k.isLt)).toE = false

/-- **The drawn elements, as rows:** limb range checks and `NonZero.circuit` on every seed's
factor (the seed cut is wiring). -/
def DrawnR.circuit (bits ans : ℕ) : FormalAssertion (F P) (ProvableVector BetaC ((bits + 1) * ans)) where
  main := drawnMain bits ans
  Spec := DrawnOk bits ans
  soundness := by
    circuit_proof_start [drawnMain, VecOk.circuit, NonZero.circuit]
    obtain ⟨hok, hnz⟩ := h_holds
    refine ⟨hok, fun k => ?_⟩
    have e := eval_at env input_var input h_input _ (betaAt_lt bits ans k.val k.isLt)
    have := hnz k
    simp only [betasV, Vector.getElem_ofFn] at this
    rw [e] at this
    exact this (hok ⟨_, betaAt_lt bits ans k.val k.isLt⟩)
  completeness := by
    circuit_proof_start [drawnMain, VecOk.circuit, NonZero.circuit]
    obtain ⟨hok, hnz⟩ := h_spec
    refine ⟨hok, fun k => ?_⟩
    simp only [betasV, Vector.getElem_ofFn]
    rw [eval_at env.toEnvironment input_var input h_input _ (betaAt_lt bits ans k.val k.isLt)]
    exact ⟨hok ⟨_, betaAt_lt bits ans k.val k.isLt⟩, hnz k⟩

@[circuit_norm] theorem drawnR_req (bits ans : ℕ) :
    (DrawnR.circuit bits ans).channelsWithRequirements = [] := rfl

/-! ## The round numbers: range checks and `Counts.circuit` -/

/-- What the plan fixes for one sending. -/
structure SendPlan where
  own : Bool
  /-- the seed point's length (`bitsOf`) -/
  bits : ℕ
  /-- the number of seeds (`answersN`) -/
  ans : ℕ
  /-- the number of answers (`needOf`) -/
  need : ℕ
  /-- the number of trees laid (`treesMade`) -/
  trees : ℕ
  hbits : bits < 2 ^ 31
  hans : ans < 2 ^ 31
  hsd : (bits + 1) * ans < 2 ^ 31
  hneed : need < 2 ^ 31
  htrees : trees < 2 ^ 32

/-- The number of drawn elements. -/
abbrev SendPlan.sd (Pl : SendPlan) : ℕ := (Pl.bits + 1) * Pl.ans

/-- The eight round numbers the tests read. -/
structure CntC (F : Type) where
  v1 : F
  p1 : F
  t1 : F
  sd : F
  v2 : F
  e2 : F
  p2 : F
  t2 : F
deriving ProvableStruct

/-- A second-round number, only read when the round is the sending's own (else 0). -/
@[reducible] def ownE (own : Bool) (e : Expression (F P)) : Expression (F P) :=
  Expression.const (ownC own) * e

/-- `Counts.circuit`'s input: the cells, the plan's numbers as constants. -/
@[reducible] def cntIn (Pl : SendPlan) (x : Var CntC (F P)) : Var CountsC (F P) :=
  ⟨x.v1, x.p1, x.t1, x.sd, .const (Pl.bits : F P), .const (Pl.ans : F P), .const (Pl.need : F P),
    .const (Pl.need : F P), ownE Pl.own x.v2, ownE Pl.own x.e2, ownE Pl.own x.p2,
    ownE Pl.own x.t2⟩

def cntMain (Pl : SendPlan) (x : Var CntC (F P)) : Circuit (F P) Unit := do
  rc31 x.v1
  rc31 x.p1
  rc31 x.t1
  rc31 x.sd
  rc31 (ownE Pl.own x.v2)
  rc31 (ownE Pl.own x.e2)
  rc31 (ownE Pl.own x.p2)
  rc31 (ownE Pl.own x.t2)
  Counts.circuit Pl.own (cntIn Pl x)

instance cntElaborated (Pl : SendPlan) : ElaboratedCircuit (F P) CntC unit (cntMain Pl) := by
  elaborate_circuit

/-- The round tests on the cells, in plain numbers. -/
def CntOk (Pl : SendPlan) (x : CntC (F P)) : Prop :=
  x.v1.val = 0 ∧ x.p1.val = 0 ∧ x.t1.val = 0 ∧ x.sd.val = (Pl.bits + 1) * Pl.ans ∧
  (Pl.own = true → x.v2.val = Pl.need ∧ x.e2.val = 0 ∧ x.p2.val = 0 ∧ x.t2.val = 0)

theorem val_cast {n : ℕ} (h : n < 2 ^ 32) : ((n : F P)).val = n :=
  ZMod.val_natCast_of_lt (lt_trans h p32)

theorem ownC_mul_val (own : Bool) (a : F P) :
    (ownC own * a).val = if own then a.val else 0 := by
  cases own <;> simp [ownC]

theorem cnt_sound (Pl : SendPlan) (v1 p1 t1 sd v2 e2 p2 t2 : F P)
    (h : (toCounts ⟨v1, p1, t1, sd, (Pl.bits : F P), (Pl.ans : F P), (Pl.need : F P),
      (Pl.need : F P), ownC Pl.own * v2, ownC Pl.own * e2, ownC Pl.own * p2,
      ownC Pl.own * t2⟩).ok Pl.own = true) :
    CntOk Pl ⟨v1, p1, t1, sd, v2, e2, p2, t2⟩ := by
  have hb := val_cast (lt_trans Pl.hbits (by norm_num) : Pl.bits < 2 ^ 32)
  have ha := val_cast (lt_trans Pl.hans (by norm_num) : Pl.ans < 2 ^ 32)
  have hn := val_cast (lt_trans Pl.hneed (by norm_num) : Pl.need < 2 ^ 32)
  simp only [Counts.ok, toCounts, Bool.and_eq_true, beq_iff_eq, hb, ha, hn, ownC_mul_val] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, fun ho => ?_⟩
  simp only [ho, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, if_true] at h6
  exact ⟨h6.1, h6.2.1.1, h6.2.1.2, h6.2.2⟩

theorem cnt_complete (Pl : SendPlan) (v1 p1 t1 sd v2 e2 p2 t2 : F P)
    (h : CntOk Pl ⟨v1, p1, t1, sd, v2, e2, p2, t2⟩) :
    v1.val < 2 ^ 31 ∧ p1.val < 2 ^ 31 ∧ t1.val < 2 ^ 31 ∧ sd.val < 2 ^ 31 ∧
    (ownC Pl.own * v2).val < 2 ^ 31 ∧ (ownC Pl.own * e2).val < 2 ^ 31 ∧
    (ownC Pl.own * p2).val < 2 ^ 31 ∧ (ownC Pl.own * t2).val < 2 ^ 31 ∧
    Small (⟨v1, p1, t1, sd, (Pl.bits : F P), (Pl.ans : F P), (Pl.need : F P),
      (Pl.need : F P), ownC Pl.own * v2, ownC Pl.own * e2, ownC Pl.own * p2,
      ownC Pl.own * t2⟩ : CountsC (F P)) ∧
    (toCounts ⟨v1, p1, t1, sd, (Pl.bits : F P), (Pl.ans : F P), (Pl.need : F P),
      (Pl.need : F P), ownC Pl.own * v2, ownC Pl.own * e2, ownC Pl.own * p2,
      ownC Pl.own * t2⟩).ok Pl.own = true := by
  have hb := val_cast (lt_trans Pl.hbits (by norm_num) : Pl.bits < 2 ^ 32)
  have ha := val_cast (lt_trans Pl.hans (by norm_num) : Pl.ans < 2 ^ 32)
  have hn := val_cast (lt_trans Pl.hneed (by norm_num) : Pl.need < 2 ^ 32)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hsd := Pl.hsd
  have hne := Pl.hneed
  have hb' := Pl.hbits
  have ha' := Pl.hans
  have hv2 : (if Pl.own then v2.val else 0) < 2 ^ 31 := by
    cases ho : Pl.own
    · simp
    · simp only [if_true]; rw [(h5 ho).1]; exact hne
  have he2 : (if Pl.own then e2.val else 0) < 2 ^ 31 := by
    cases ho : Pl.own
    · simp
    · simp only [if_true]; rw [(h5 ho).2.1]; norm_num
  have hp2 : (if Pl.own then p2.val else 0) < 2 ^ 31 := by
    cases ho : Pl.own
    · simp
    · simp only [if_true]; rw [(h5 ho).2.2.1]; norm_num
  have ht2 : (if Pl.own then t2.val else 0) < 2 ^ 31 := by
    cases ho : Pl.own
    · simp
    · simp only [if_true]; rw [(h5 ho).2.2.2]; norm_num
  simp only [ownC_mul_val]
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num, by rw [h4]; exact hsd,
    hv2, he2, hp2, ht2, ?_, ?_⟩
  · simp only [Small, ownC_mul_val, hb, ha, hn]
    exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num, by rw [h4]; exact hsd,
      hb', ha', hne, hne, hv2, he2, hp2, ht2⟩
  · simp only [Counts.ok, toCounts, Bool.and_eq_true, beq_iff_eq, hb, ha, hn, ownC_mul_val]
    refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, trivial⟩, ?_⟩
    cases ho : Pl.own
    · rfl
    · obtain ⟨e1, e2', e3, e4⟩ := h5 ho
      simp [e1, e2', e3, e4]

theorem eval_cntIn (Pl : SendPlan) (env : Environment (F P))
    (a b c d e f g h : Expression (F P)) :
    ProvableStruct.eval env (cntIn Pl ⟨a, b, c, d, e, f, g, h⟩) =
      (⟨a.eval env, b.eval env, c.eval env, d.eval env, (Pl.bits : F P), (Pl.ans : F P),
        (Pl.need : F P), (Pl.need : F P), ownC Pl.own * e.eval env, ownC Pl.own * f.eval env,
        ownC Pl.own * g.eval env, ownC Pl.own * h.eval env⟩ : CountsC (F P)) := by
  simp [cntIn, ownE, circuit_norm, explicit_provable_type]

/-- **The round numbers, as rows:** `rangeCheck 31` on each (the second round's only when it is
the sending's own), then `Counts.circuit own` with the plan's numbers as constants. -/
def CntR.circuit (Pl : SendPlan) : FormalAssertion (F P) CntC where
  main := cntMain Pl
  Spec := CntOk Pl
  soundness := by
    circuit_proof_start [cntMain, rc31, Gadgets.ToBits.rangeCheck, Counts.circuit]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hc⟩ := h_holds
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h_input
    rw [eval_cntIn, e1, e2, e3, e4, e5, e6, e7, e8] at hc
    apply cnt_sound
    apply hc
    simp only [Small, ownC_mul_val] at h5 h6 h7 h8 ⊢
    have hb := val_cast (lt_trans Pl.hbits (by norm_num) : Pl.bits < 2 ^ 32)
    have ha := val_cast (lt_trans Pl.hans (by norm_num) : Pl.ans < 2 ^ 32)
    have hn := val_cast (lt_trans Pl.hneed (by norm_num) : Pl.need < 2 ^ 32)
    simp only [hb, ha, hn]
    exact ⟨h1, h2, h3, h4, Pl.hbits, Pl.hans, Pl.hneed, Pl.hneed, h5, h6, h7, h8⟩
  completeness := by
    circuit_proof_start [cntMain, rc31, Gadgets.ToBits.rangeCheck, Counts.circuit]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h_input
    rw [eval_cntIn, e1, e2, e3, e4, e5, e6, e7, e8]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs, hc⟩ := cnt_complete Pl _ _ _ _ _ _ _ _ h_spec
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs, hc⟩

@[circuit_norm] theorem cntR_req (Pl : SendPlan) : (CntR.circuit Pl).channelsWithRequirements = [] :=
  rfl

/-! ## The roots: range check and `Roots.circuit` -/

def rootsRMain (k : ℕ) (x : Var RootsC (F P)) : Circuit (F P) Unit := do
  rc32 x.r
  Roots.circuit k x

instance rootsRElaborated (k : ℕ) : ElaboratedCircuit (F P) RootsC unit (rootsRMain k) := by
  elaborate_circuit

theorem roots_bound {r k : ℕ} (hr : r < 2 ^ 32) (hk : k < 2 ^ 32) : r + k < P := by
  have := P_eq; omega

/-- **`roots' = roots + k`, with `roots < 2^32`, as rows.** -/
def RootsR.circuit (k : ℕ) (hk : k < 2 ^ 32) : FormalAssertion (F P) RootsC where
  main := rootsRMain k
  Spec x := x.r.val < 2 ^ 32 ∧ x.r'.val = x.r.val + k
  soundness := by
    circuit_proof_start [rootsRMain, rc32, Gadgets.ToBits.rangeCheck, Roots.circuit]
    obtain ⟨h1, h2⟩ := h_holds
    exact ⟨h1, h2 (roots_bound h1 hk)⟩
  completeness := by
    circuit_proof_start [rootsRMain, rc32, Gadgets.ToBits.rangeCheck, Roots.circuit]
    obtain ⟨h1, h2⟩ := h_spec
    exact ⟨h1, roots_bound h1 hk, h2⟩

@[circuit_norm] theorem rootsR_req (k : ℕ) (hk : k < 2 ^ 32) :
    (RootsR.circuit k hk).channelsWithRequirements = [] := rfl

/-! ## The whole sending -/

/-- The cells of one sending. -/
structure SendIn (sd na : ℕ) (F : Type) where
  cnt : CntC F
  drawn : Vector (BetaC F) sd
  answers : Vector (BetaC F) na
  roots : RootsC F
deriving ProvableStruct

def sendMain (Pl : SendPlan) (x : Var (SendIn Pl.sd Pl.need) (F P)) : Circuit (F P) Unit := do
  CntR.circuit Pl x.cnt
  DrawnR.circuit Pl.bits Pl.ans x.drawn
  VecOk.circuit Pl.need x.answers
  RootsR.circuit Pl.trees Pl.htrees x.roots

instance sendElaborated (Pl : SendPlan) :
    ElaboratedCircuit (F P) (SendIn Pl.sd Pl.need) unit (sendMain Pl) := by
  elaborate_circuit

/-- **What the rows give on the cells:** the round tests, every limb `Ok`, no seed factor zero,
`roots < 2^32` and `roots' = roots + trees`. -/
def CellSpec (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) : Prop :=
  CntOk Pl x.cnt ∧ DrawnOk Pl.bits Pl.ans x.drawn ∧ (∀ i : Fin Pl.need, (x.answers[i.val]).Ok) ∧
    x.roots.r.val < 2 ^ 32 ∧ x.roots.r'.val = x.roots.r.val + Pl.trees

/-- **The K1 send gadget, one circuit** (`FormalAssertion`, no assumptions): range checks,
`Counts.circuit`, `NonZero.circuit` per seed, `Roots.circuit`. Spec: `CellSpec`; with `Tie` and
`PlanSend` it is `Send.Spec` (`sound`, `complete`). -/
def circuit (Pl : SendPlan) : FormalAssertion (F P) (SendIn Pl.sd Pl.need) where
  main := sendMain Pl
  Spec := CellSpec Pl
  soundness := by
    circuit_proof_start [sendMain, CntR.circuit, DrawnR.circuit, VecOk.circuit, RootsR.circuit]
    obtain ⟨h1, h2, h3, h4⟩ := h_holds
    exact ⟨h1, h2, h3, h4⟩
  completeness := by
    circuit_proof_start [sendMain, CntR.circuit, DrawnR.circuit, VecOk.circuit, RootsR.circuit]
    obtain ⟨h1, h2, h3, h4⟩ := h_spec
    exact ⟨h1, h2, h3, h4⟩

/-! ## Binding the cells: transcript views, state numbers, plan -/

section Bind
variable {L : Type}

/-- **The cells read the sending's views** (the transcript reader's relation): the round numbers
are the rounds' lengths, drawn cell `k` is `r₁.drawn.elems[k]`, answer cell `k` is `r₂.vals[k]`
(an answer item), `roots` is the state's `roots`. -/
structure Tie (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) (d : DState L)
    (r₁ r₂ : Fmt.RoundView) : Prop where
  v1 : x.cnt.v1.val = r₁.vals.length
  p1 : x.cnt.p1.val = r₁.drawn.poss.length
  t1 : x.cnt.t1.val = r₁.drawn.trits.length
  sd : x.cnt.sd.val = r₁.drawn.elems.length
  v2 : x.cnt.v2.val = r₂.vals.length
  e2 : x.cnt.e2.val = r₂.drawn.elems.length
  p2 : x.cnt.p2.val = r₂.drawn.poss.length
  t2 : x.cnt.t2.val = r₂.drawn.trits.length
  drawn : ∀ k (hk : k < Pl.sd), r₁.drawn.elems[k]? = some (x.drawn[k]).toE.triple
  answers : ∀ k (hk : k < Pl.need), r₂.vals[k]? = some (.answer (x.answers[k]).toE.triple)
  roots : x.roots.r.val = d.roots

/-- **The plan-level facts of one sending** (no transcript value): `recv` lays the messages, their
shapes are found, something is to be sampled, every pad fits, and the circuit's sizes are the
plan's (`bits`, seeds, answers, trees). -/
structure PlanSend (Pl : SendPlan) (p : GPar) (d : DState L) (sent : Array OracleNotice) where
  ids : Array Nat
  d₁ : DState L
  shapes : List OracleShape
  recv : (groundG : Ground L).recv p d sent = some (ids, d₁)
  shapes_eq : shapesOf (todoOf ids d₁.st) d₁.st = some shapes
  todo : todoOf ids d₁.st ≠ []
  pad : ∀ s ∈ shapes, (VerifiableInference.Desc.Own.padMade d₁.st.codes s).isSome
  bits : Pl.bits = bitsOf d₁.st shapes
  ans : Pl.ans = answersN shapes
  need : Pl.need = needOf shapes
  trees : ∀ lay, VerifiableInference.Desc.Own.treesMade d.st.codes sent = some lay →
    lay.shapes.size = Pl.trees

/-- The drawn elements the cells spell. -/
def drawnE (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) : List E :=
  List.ofFn fun k : Fin Pl.sd => (x.drawn[k.val]).toE

/-- The answers the cells spell. -/
def answersE (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) : List E :=
  List.ofFn fun k : Fin Pl.need => (x.answers[k.val]).toE

theorem eq_ofFn_of_getElem? {α : Type} {n : ℕ} (l : List α) (f : Fin n → α) (hl : l.length = n)
    (h : ∀ k (hk : k < n), l[k]? = some (f ⟨k, hk⟩)) : l = List.ofFn f := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have := h i (by omega)
  rw [List.getElem?_eq_getElem h1] at this
  rw [List.getElem_ofFn]
  exact Option.some.inj this

theorem take_eq_ofFn {α : Type} {n : ℕ} (l : List α) (f : Fin n → α)
    (h : ∀ k (hk : k < n), l[k]? = some (f ⟨k, hk⟩)) : l.take n = List.ofFn f := by
  have hl : n ≤ l.length := by
    by_contra hc
    have := h l.length (by omega)
    rw [List.getElem?_eq_none (Nat.le_refl _)] at this
    exact absurd this (by simp)
  apply eq_ofFn_of_getElem? _ f (by simp only [List.length_take]; omega)
  intro k hk
  rw [List.getElem?_take_of_lt hk]
  exact h k hk

theorem headD_drop {α : Type} (l : List α) (i : ℕ) (a : α) (h : i < l.length) :
    (l.drop i).headD a = l[i] := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-- **The seed factors from the cells:** `seedsOk` of the fixed-place cut of the drawn cells is
`NonZero.circuit`'s spec on every seed's factor cell. -/
theorem seedsOk_cut_iff (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) :
    seedsOk (cut Pl.bits Pl.ans (drawnE Pl x)) = true ↔
      ∀ k : Fin Pl.ans, VerifiableInference.Desc.Own.allZero
        (x.drawn[k.val * (Pl.bits + 1) + Pl.bits]'(betaAt_lt _ _ k.val k.isLt)).toE = false := by
  have hb : ∀ k (hk : k < Pl.ans), ((cut Pl.bits Pl.ans (drawnE Pl x))[k]'(by
      rw [length_cut]; exact hk)).beta =
      (x.drawn[k * (Pl.bits + 1) + Pl.bits]'(betaAt_lt _ _ k hk)).toE := by
    intro k hk
    rw [cut_getElem _ _ _ k hk]
    dsimp only
    rw [headD_drop _ _ _ (by simp only [drawnE, List.length_ofFn]; exact betaAt_lt _ _ k hk)]
    simp [drawnE]
  simp only [seedsOk, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h k
    rw [← hb k.val k.isLt]
    exact h _ (List.getElem_mem _)
  · intro h s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have hk' : k < Pl.ans := by rw [length_cut] at hk; exact hk
    rw [hb k hk']
    exact h ⟨k, hk'⟩

/-- The drawn elements are the cells, once their number is the plan's. -/
theorem elems_eq (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) (r₁ r₂ : Fmt.RoundView)
    (d : DState L) (ht : Tie Pl x d r₁ r₂) (hl : r₁.drawn.elems.length = Pl.sd) :
    r₁.drawn.elems.map E.ofTriple = drawnE Pl x := by
  unfold drawnE
  apply eq_ofFn_of_getElem? _ _ (by rw [List.length_map, hl])
  intro k hk
  rw [List.getElem?_map, ht.drawn k hk]
  rfl

/-- The answers are the cells. -/
theorem answers_eq (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) (r₁ r₂ : Fmt.RoundView)
    (d : DState L) (ht : Tie Pl x d r₁ r₂) :
    answersOf { r₂ with vals := r₂.vals.take Pl.need } = some (answersE Pl x) := by
  rw [answers_iff]
  refine ⟨List.ofFn fun k : Fin Pl.need => (x.answers[k.val]).toE.triple, ?_, ?_⟩
  · rw [List.map_ofFn]
    exact take_eq_ofFn _ _ (fun k hk => ht.answers k hk)
  · rw [List.map_ofFn]; rfl

/-! ## The admits pass at plan-fixed shapes -/

theorem admitAll_some (p : GPar) : ∀ (ms : List (Nat × Array Row)) (d : DState L),
    (ms.map (·.1)).Nodup →
    (∀ m ∈ ms, ∃ x, d.st.oracles[m.1]? = some x ∧ x.sampled = false ∧
      (VerifiableInference.Desc.Own.padMade d.st.codes x.shape).isSome ∧
      m.2.size = x.shape.answers ∧ 1 ≤ x.shape.answers) →
    ∃ d', admitAll groundG p d ms = some d' ∧ d'.roots = d.roots
  | [], d, _, _ => ⟨d, rfl, rfl⟩
  | (o, rows) :: ms, d, hnd, h => by
    obtain ⟨x, hx, hs, hp, hr, ha⟩ := h (o, rows) (by simp)
    obtain ⟨places, hpl⟩ := Option.isSome_iff_exists.1 hp
    have h1 : VerifiableInference.Desc.Ground.admitP d o rows =
        some { d with st := OnBytes.Slice.admitted d.st o x.shape places rows } :=
      (admitP_eq_some_iff d _ o rows).2 ⟨x, places, hx, hpl, hs, hr, ha, rfl⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨d', h2, h3⟩ := admitAll_some p ms
      { d with st := OnBytes.Slice.admitted d.st o x.shape places rows } hnd.2 (fun m hm => by
        have hne : o ≠ m.1 := by
          intro e; apply hnd.1; rw [e]; exact List.mem_map_of_mem hm
        obtain ⟨y, hy, h'⟩ := h m (List.mem_cons_of_mem _ hm)
        refine ⟨y, ?_, h'⟩
        simp only [OnBytes.Slice.admitted]
        rw [Array.getElem?_modify, if_neg hne, hy])
    refine ⟨d', ?_, h3⟩
    show (VerifiableInference.Desc.Ground.admitP d o rows).bind
      (fun d' => admitAll groundG p d' ms) = some d'
    rw [h1]; exact h2

theorem admitAll_roots (p : GPar) : ∀ (ms : List (Nat × Array Row)) (d d' : DState L),
    admitAll groundG p d ms = some d' → d'.roots = d.roots
  | [], d, d', h => by simp only [admitAll, Option.some.injEq] at h; rw [h]
  | (o, rows) :: ms, d, d', h => by
    simp only [admitAll, Option.bind_eq_some_iff] at h
    obtain ⟨d₁, h1, h2⟩ := h
    obtain ⟨x, places, -, -, -, -, -, rfl⟩ := (admitP_eq_some_iff d d₁ o rows).1 h1
    have e := admitAll_roots p ms _ d' h2
    rw [e]

theorem shapesOf_zip (S : Statement) : ∀ (todo : List Nat) (shapes : List OracleShape),
    shapesOf todo S = some shapes → ∀ m ∈ todo.zip shapes,
      (S.oracles[m.1]?).map (·.shape) = some m.2
  | [], shapes, _, m, hm => by simp at hm
  | o :: todo, shapes, h, m, hm => by
    simp only [shapesOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, xs, hxs, rfl⟩ := h
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hs
    · exact shapesOf_zip S todo xs hxs m hm

theorem forall₂_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {ms : List β},
    List.Forall₂ R l ms → ∀ m ∈ ms, ∃ a ∈ l, R a m
  | _, _, .nil, m, hm => by simp at hm
  | _, _, .cons hab h, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons.2 (Or.inl rfl), hab⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem h m hm
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- **The admits pass by themselves** for the rows `loopRows` makes after `recv`: every message
to sample is there, unsampled, has at least one answer, and its pad fits (plan); the messages are
distinct (rising). The roots do not change. -/
theorem admits_of_plan (p : GPar) (d d₁ : DState L) (sent : Array OracleNotice) (ids : Array Nat)
    (shapes : List OracleShape) (seeds : List SampleSeed) (an z : List E)
    (ms : List (Nat × Array Row))
    (hrecv : (groundG : Ground L).recv p d sent = some (ids, d₁))
    (hshapes : shapesOf (todoOf ids d₁.st) d₁.st = some shapes)
    (htodo : todoOf ids d₁.st ≠ [])
    (hpad : ∀ s ∈ shapes, (VerifiableInference.Desc.Own.padMade d₁.st.codes s).isSome)
    (hms : loopRows d₁.st.codes seeds ((todoOf ids d₁.st).zip shapes) an = some (ms, z)) :
    ∃ d₂, admitAll groundG p d₁ ms = some d₂ ∧ d₂.roots = d₁.roots := by
  have hst := (state_of_recv p.firstTree d d₁ sent ids hrecv).2 htodo
  obtain ⟨-, hpw, hun⟩ := (stateOk_iff _ _).1 hst
  have hlen := (shapesOf_length _ _ _ hshapes).symm
  obtain ⟨-, hfst, -, -⟩ := loopRows_targets _ _ _ _ _ _ hms
  have hfo := loopRows_forms _ _ _ _ _ _ hms
  have e : ((todoOf ids d₁.st).zip shapes).map (·.1) = todoOf ids d₁.st :=
    List.map_fst_zip (by omega)
  apply admitAll_some p ms d₁
  · rw [hfst, e]
    exact hpw.imp (fun h => Nat.ne_of_lt h)
  · intro mr hmr
    obtain ⟨m, hm, h1, h2, -⟩ := forall₂_mem hfo mr hmr
    have ho : m.1 ∈ todoOf ids d₁.st := (List.of_mem_zip hm).1
    obtain ⟨x, hx, hs⟩ := hun m.1 ho
    have hsh := shapesOf_zip _ _ _ hshapes m hm
    rw [hx] at hsh
    simp only [Option.map_some, Option.some.injEq] at hsh
    have hans : x.shape.answers ≠ 0 := by
      have := ho
      simp only [todoOf, List.mem_filter, hx, Option.map_some, Option.getD_some,
        bne_iff_ne, ne_eq] at this
      exact this.2
    refine ⟨x, by rw [h1]; exact hx, hs, by rw [hsh]; exact hpad _ (List.of_mem_zip hm).2,
      by rw [h2, hsh], by omega⟩

/-! ## Sound and complete against `Send.Spec` -/

/-- **Soundness:** the circuit's spec on cells that read the sending's views, at the plan, gives
`Send.Spec groundG …` with `out` read off the cells (drawn elements, answers, `need`), and the
state after has the `roots'` cell's value. -/
theorem sound (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) (hx : CellSpec Pl x)
    (p : GPar) (d : DState L) (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView)
    (pl : PlanSend Pl p d sent) (ht : Tie Pl x d r₁ r₂) :
    ∃ d₂ : DState L, Nonempty (Spec groundG p Pl.own d sent r₁ r₂
      (pl.ids, drawnE Pl x, answersE Pl x, Pl.need, d₂)) ∧ d₂.roots = x.roots.r'.val := by
  obtain ⟨hc, ⟨-, hnz⟩, -, -, hr'⟩ := hx
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  have esd : r₁.drawn.elems.length = Pl.sd := by rw [← ht.sd, c4]
  have hel := elems_eq Pl x r₁ r₂ d ht esd
  have han : answersOf { r₂ with vals := r₂.vals.take (needOf pl.shapes) } =
      some (answersE Pl x) := by
    rw [← pl.need]; exact answers_eq Pl x r₁ r₂ d ht
  have ean : (answersE Pl x).length = needOf pl.shapes := by
    simp [answersE, pl.need]
  have hcounts : (countsOf pl.d₁.st pl.shapes r₁ r₂ (answersE Pl x)).ok Pl.own = true := by
    have e1 : r₁.vals.length = 0 := by rw [← ht.v1]; exact c1
    have e2 : r₁.drawn.poss.length = 0 := by rw [← ht.p1]; exact c2
    have e3 : r₁.drawn.trits.length = 0 := by rw [← ht.t1]; exact c3
    have e4 : r₁.drawn.elems.length = (bitsOf pl.d₁.st pl.shapes + 1) * answersN pl.shapes := by
      rw [esd, ← pl.bits, ← pl.ans]
    simp only [Counts.ok, countsOf, Bool.and_eq_true, beq_iff_eq, e1, e2, e3, e4, ean, true_and]
    cases ho : Pl.own
    · rfl
    · obtain ⟨f1, f2, f3, f4⟩ := c5 ho
      have g1 : r₂.vals.length = needOf pl.shapes := by rw [← ht.v2, f1, pl.need]
      have g2 : r₂.drawn.elems.length = 0 := by rw [← ht.e2]; exact f2
      have g3 : r₂.drawn.poss.length = 0 := by rw [← ht.p2]; exact f3
      have g4 : r₂.drawn.trits.length = 0 := by rw [← ht.t2]; exact f4
      simp [g1, g2, g3, g4]
  have hnz' : seedsOk (cut (bitsOf pl.d₁.st pl.shapes) (answersN pl.shapes)
      (r₁.drawn.elems.map E.ofTriple)) = true := by
    rw [← pl.bits, ← pl.ans, hel]; exact (seedsOk_cut_iff Pl x).2 hnz
  -- the rows are made
  have hl : ∀ m ∈ (todoOf pl.ids pl.d₁.st).zip pl.shapes,
      (VerifiableInference.Desc.Own.padMade pl.d₁.st.codes m.2).isSome ∧
        m.2.answers ≤ (cut (bitsOf pl.d₁.st pl.shapes) (answersN pl.shapes)
          (r₁.drawn.elems.map E.ofTriple)).length := by
    intro m hm
    have hs : m.2 ∈ pl.shapes := (List.of_mem_zip hm).2
    exact ⟨pl.pad _ hs, by rw [length_cut]; exact le_answersN pl.shapes _ hs⟩
  have hn : (answersE Pl x).length = needL ((todoOf pl.ids pl.d₁.st).zip pl.shapes) := by
    rw [needL_zip _ _ (shapesOf_length _ _ _ pl.shapes_eq).symm, ean, needOf_eq]
  obtain ⟨ms, hms⟩ := loopRows_all _ _ _ _ hl hn
  obtain ⟨d₂, had, hroots⟩ := admits_of_plan p d pl.d₁ sent pl.ids pl.shapes _ _ _ ms pl.recv
    pl.shapes_eq pl.todo pl.pad hms
  have hs := spec_of_rows p Pl.own d sent r₁ r₂ pl.ids pl.d₁ d₂ pl.shapes (answersE Pl x) pl.recv
    pl.shapes_eq pl.todo pl.pad han hcounts hnz' (fun ms' h' => by
      rw [hms] at h'
      cases h'
      exact had)
  rw [hel, ← pl.need] at hs
  refine ⟨d₂, hs, ?_⟩
  obtain ⟨lay, hlay, hr1⟩ := roots_of_recv p d pl.d₁ sent pl.ids pl.recv
  rw [hroots, hr1, hr', ht.roots, pl.trees lay hlay]

/-- **Completeness:** a sending that passes (`sendP groundG … = some out`), at the plan, read by
cells with canonical limbs (`Ok`) and `roots < 2^32`, with `roots'` the state after's, satisfies
the circuit's spec. -/
theorem complete (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P))
    (p : GPar) (d : DState L) (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView)
    (pl : PlanSend Pl p d sent) (ht : Tie Pl x d r₁ r₂)
    (out : Array Nat × List E × List E × Nat × DState L)
    (hs : sendP groundG p Pl.own d sent r₁ r₂ = some out)
    (hr' : x.roots.r'.val = out.2.2.2.2.roots)
    (hok : ∀ i : Fin Pl.sd, (x.drawn[i.val]).Ok) (haok : ∀ i : Fin Pl.need, (x.answers[i.val]).Ok)
    (hr : d.roots < 2 ^ 32) : CellSpec Pl x := by
  obtain ⟨ids, d₁, shapes, seeds, an, d₂, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ :=
    (sendP_eq_some _ _ _ _ _ _ _ _).1 hs
  rw [pl.recv] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨hid, hd₁⟩ := h1
  subst hid hd₁
  rw [pl.shapes_eq] at h2
  simp only [Option.some.injEq] at h2
  subst h2
  have hc := h6
  simp only [Counts.ok, countsOf, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, -⟩, c6⟩ := hc
  have esd : r₁.drawn.elems.length = Pl.sd := by rw [c4, ← pl.bits, ← pl.ans]
  have hel := elems_eq Pl x r₁ r₂ d ht esd
  obtain ⟨-, hseeds⟩ := (seeds_eq_iff _ _ r₁ seeds).1 h3
  rw [← pl.bits, ← pl.ans, hel] at hseeds
  subst hseeds
  unfold CellSpec CntOk DrawnOk
  refine ⟨⟨by rw [ht.v1]; exact c1, by rw [ht.p1]; exact c2, by rw [ht.t1]; exact c3,
    by rw [ht.sd, esd], fun ho => ?_⟩, ⟨hok, (seedsOk_cut_iff Pl x).1 h7⟩, haok,
    by rw [ht.roots]; exact hr, ?_⟩
  · rw [ho] at c6
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at c6
    obtain ⟨f1, ⟨f2, f3⟩, f4⟩ := c6
    exact ⟨by rw [ht.v2, f1, pl.need], by rw [ht.e2, f2], by rw [ht.p2, f3], by rw [ht.t2, f4]⟩
  · rw [h9] at hr'
    dsimp only at hr'
    obtain ⟨ms, -, hadm⟩ := (loop_iff groundG p _ _ _ _ _ _).1 h8
    obtain ⟨lay, hlay, hr1⟩ := roots_of_recv p d pl.d₁ sent pl.ids pl.recv
    rw [hr', admitAll_roots p ms _ _ hadm, hr1, ht.roots, pl.trees lay hlay]

/-! ## At the level of the constraints -/

/-- **Constraints ⇒ `Send.Spec`.** If `circuit Pl`'s constraints hold on cells that read the
sending's views (`Tie`), at the plan (`PlanSend`), then `Send.Spec groundG …` holds, with `out`
read off the cells and the state after's `roots` the `roots'` cell. -/
theorem spec_of_circuit (Pl : SendPlan) (offset : ℕ) (env : Environment (F P))
    (xv : Var (SendIn Pl.sd Pl.need) (F P)) (x : SendIn Pl.sd Pl.need (F P)) (hx : eval env xv = x)
    (hc : ConstraintsHold.Soundness env ((circuit Pl).main xv |>.operations offset))
    (p : GPar) (d : DState L) (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView)
    (pl : PlanSend Pl p d sent) (ht : Tie Pl x d r₁ r₂) :
    ∃ d₂ : DState L, Nonempty (Spec groundG p Pl.own d sent r₁ r₂
      (pl.ids, drawnE Pl x, answersE Pl x, Pl.need, d₂)) ∧ d₂.roots = x.roots.r'.val :=
  sound Pl x ((circuit Pl).soundness offset env xv x hx trivial hc).1 p d sent r₁ r₂ pl ht

/-- **`sendP` ⇒ the constraints hold** (honest witness): a sending that passes, read by cells
with canonical limbs, satisfies `circuit Pl`'s constraints. -/
theorem circuit_of_sendP (Pl : SendPlan) (offset : ℕ) (env : ProverEnvironment (F P))
    (xv : Var (SendIn Pl.sd Pl.need) (F P))
    (hw : env.UsesLocalWitnessesCompleteness offset ((circuit Pl).main xv |>.operations offset))
    (x : SendIn Pl.sd Pl.need (F P)) (hx : eval env xv = x)
    (p : GPar) (d : DState L) (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView)
    (pl : PlanSend Pl p d sent) (ht : Tie Pl x d r₁ r₂)
    (out : Array Nat × List E × List E × Nat × DState L)
    (hs : sendP groundG p Pl.own d sent r₁ r₂ = some out)
    (hr' : x.roots.r'.val = out.2.2.2.2.roots)
    (hok : ∀ i : Fin Pl.sd, (x.drawn[i.val]).Ok) (haok : ∀ i : Fin Pl.need, (x.answers[i.val]).Ok)
    (hr : d.roots < 2 ^ 32) :
    ConstraintsHold.Completeness env ((circuit Pl).main xv |>.operations offset) :=
  (circuit Pl).completeness offset env xv hw x hx trivial
    (complete Pl x p d sent r₁ r₂ pl ht out hs hr' hok haok hr)

/-- The cells of one sending at plan `Pl`. -/
abbrev Cells (Pl : SendPlan) : Type := SendIn Pl.sd Pl.need (F P)

/-- `circuit Pl`'s constraints hold on input cells with values `x` (at some environment, offset and
input variables). -/
def Holds (Pl : SendPlan) (x : Cells Pl) : Prop :=
  ∃ (offset : ℕ) (env : Environment (F P)) (xv : Var (SendIn Pl.sd Pl.need) (F P)),
    eval env xv = x ∧ ConstraintsHold.Soundness env ((circuit Pl).main xv |>.operations offset)

/-- **`spec_of_circuit`, packed:** the constraints hold ⇒ `Send.Spec groundG …`. -/
theorem spec_of_holds (Pl : SendPlan) (x : Cells Pl) (hc : Holds Pl x)
    (p : GPar) (d : DState L) (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView)
    (pl : PlanSend Pl p d sent) (ht : Tie Pl x d r₁ r₂) :
    ∃ d₂ : DState L, Nonempty (Spec groundG p Pl.own d sent r₁ r₂
      (pl.ids, drawnE Pl x, answersE Pl x, Pl.need, d₂)) ∧ d₂.roots = x.roots.r'.val := by
  obtain ⟨offset, env, xv, hx, hc⟩ := hc
  exact spec_of_circuit Pl offset env xv x hx hc p d sent r₁ r₂ pl ht

end Bind

end FlashVerify.Lane.Enc.Send
