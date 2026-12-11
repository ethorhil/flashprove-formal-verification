import FlashVerify.Lane.Prox.K12SettleEnd

/-!
# K12-T: K12 stages update the carried claim `T` (Δ-free claim design, lead 13 Nov)

Value-level bookkeeping for "each chunk that lays rows adds their share Ψ to `T`".

* A `Step` is one linear move of the claim form `c` (a fold `fixLow g t`, an `insertChoice`,
  a `scale`), with its value law under a shape guard (`ok`, kind (c)/`InvF`, Prox shape).
* `valAll rest v` pushes a value vector through the remaining steps, at the declared coins.
* `Tied rest T c`: the carried value `T` is what `c` gives at BASE if every later step runs
  with the declared coins and no more rows are laid. This is Prox's local view of 4.4's
  `ClaimTie` inside K12 (no pending door term: K12 runs after all links).
* `tied_step`: a stage moves `c` by its first step and adds new rows `N`; `T` gains
  `Ψ N = valAll rest (read N)`. Old rows are not touched again.
* `tied_end`: at BASE (`rest = [baseFold]`) `T` reads as `c.fixLow [zeroE]`'s entries, which is
  `K12BaseClaim.ClaimEnd.of_entries`'s `value` premise.

Nothing here is a chunk premise; `ok` guards are shape facts, and the coins in the steps are
`decl`'s, tied to the drawn ones by the coin = `decl` check in the drawing chunk.
-/

namespace FlashVerify.Lane.Prox.K12StageClaim

open FlashVerify.Lane.Prox.K12Settle (readE FoldValue foldValue_add foldValue_scale)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Entry readings of a form. -/
abbrev V := Nat → Cb.Gl.E

def read (f : OnBytes.Form) : V := fun j => readE (f.entry j)

/-- One linear move of the claim form, with its value law. -/
structure Step where
  run : OnBytes.Form → OnBytes.Form
  val : V → V
  ok : OnBytes.Form → Prop
  reads : ∀ f, ok f → read (run f) = val (read f)
  val_add : ∀ v w : V, val (fun j => v j + w j) = fun j => val v j + val w j

/-- The steps still to come, applied to a form. -/
def runAll : List Step → OnBytes.Form → OnBytes.Form
  | [], f => f
  | s :: ss, f => runAll ss (s.run f)

/-- The steps still to come, applied to a value vector. -/
def valAll : List Step → V → V
  | [], v => v
  | s :: ss, v => valAll ss (s.val v)

/-- Shape guards along the remaining steps. -/
def Guards : List Step → OnBytes.Form → Prop
  | [], _ => True
  | s :: ss, f => s.ok f ∧ Guards ss (s.run f)

theorem reads_all (ss : List Step) (f : OnBytes.Form) (h : Guards ss f) :
    read (runAll ss f) = valAll ss (read f) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    simp only [runAll, valAll]
    rw [ih _ h.2, s.reads f h.1]

theorem valAll_add (ss : List Step) (v w : V) :
    valAll ss (fun j => v j + w j) = fun j => valAll ss v j + valAll ss w j := by
  induction ss generalizing v w with
  | nil => rfl
  | cons s ss ih =>
    simp only [valAll]
    rw [s.val_add, ih]

/-- Ψ of new rows whose combined reading is `n`, pushed through the steps still to come. -/
def psi (rest : List Step) (n : V) : V := valAll rest n

/-- **The carried-claim invariant inside K12** (Prox's view of `ClaimTie`). -/
def Tied (rest : List Step) (T : V) (c : OnBytes.Form) : Prop := T = valAll rest (read c)

/-- **Per-stage step lemma.** The stage moves `c` by `s` and adds rows reading `n`
(`hc'`: the new claim form reads entrywise as `s.val (read c) + n`). Then the carried
claim plus `Ψ n` is tied to the new form for the remaining steps. -/
theorem tied_step (s : Step) (rest : List Step) (T : V) (c c' : OnBytes.Form) (n : V)
    (hT : Tied (s :: rest) T c) (hc' : read c' = fun j => s.val (read c) j + n j) :
    Tied rest (fun j => T j + psi rest n j) c' := by
  unfold Tied at hT ⊢
  rw [hc', valAll_add, hT]
  all_goals rfl

/-- A step with no new rows (FOLD stage): `T` is unchanged. -/
theorem tied_move (s : Step) (rest : List Step) (T : V) (c : OnBytes.Form)
    (hT : Tied (s :: rest) T c) (h : s.ok c) : Tied rest T (s.run c) := by
  unfold Tied at hT ⊢
  rw [hT, s.reads c h]
  all_goals rfl

/-- Several moves with no new rows. -/
theorem tied_moves (ss rest : List Step) (T : V) (c : OnBytes.Form)
    (hT : Tied (ss ++ rest) T c) (h : Guards ss c) : Tied rest T (runAll ss c) := by
  induction ss generalizing c with
  | nil => simpa [runAll] using hT
  | cons s ss ih => exact ih _ (tied_move s (ss ++ rest) T c hT h.1) h.2

/-- Rows added by `Form.plus` read as the sum. -/
theorem read_plus (f g : OnBytes.Form) : read (f.plus g) = fun j => read f j + read g j := by
  funext j
  exact OnBytes.Form.entry_plus OnBytes.Model.Reading.gl f g j

/-- **Stage step in `Form.plus` shape**: `c' = (moves c).plus N`. -/
theorem tied_plus (ss rest : List Step) (T : V) (c N : OnBytes.Form)
    (hT : Tied (ss ++ rest) T c) (h : Guards ss c) :
    Tied rest (fun j => T j + psi rest (read N) j) ((runAll ss c).plus N) := by
  have hm := tied_moves ss rest T c hT h
  unfold Tied at hm ⊢
  rw [read_plus, valAll_add, hm]
  all_goals rfl

/-! ## The steps a K12 stage uses -/

/-- FOLD: `c := c.fixLow gamma eps` (and the final BASE fold `[zeroE]`, `oneE`). -/
def foldStep (g : List OnBytes.E) (t : OnBytes.E) : Step where
  run f := f.fixLow g t
  val := FoldValue g t
  ok := FlashVerify.Lane.Batch.K10Delta.FixOk g
  reads f h := funext fun j => OnBytes.Form.fixLow_val OnBytes.Model.Reading.gl f g t h j
  val_add v w := foldValue_add g t v w

/-- One `insertChoice` (two of them make `switchLift`; one more is batch's layout insertion). -/
def insertStep (pos count value : Nat) : Step where
  run f := f.insertChoice pos count value
  val v J := (if J / 2 ^ pos % 2 ^ count = value % 2 ^ count then 1 else 0) *
    v (OnBytes.unshift pos count J)
  ok f := ∀ v ∈ f.tensors, pos ≤ v.vars
  reads f h := funext fun J =>
    OnBytes.Form.entry_insertChoice OnBytes.Model.Reading.gl f pos count value J h
  val_add v w := by funext J; simp only [mul_add]

/-- A scalar factor (batch coefficient `θ^i`, or a closing weight). -/
def scaleStep (x : OnBytes.E) : Step where
  run f := f.scale x
  val v J := v J * readE x
  ok _ := True
  reads f _ := funext fun J => OnBytes.Form.entry_scale OnBytes.Model.Reading.gl f x J
  val_add v w := by funext J; simp only [add_mul]

/-- BASE's own final fold. -/
def baseStep : Step := foldStep [OnBytes.zeroE] OnBytes.oneE

/-- **At BASE**: the carried claim reads as the entries of `c.fixLow [zeroE]`, i.e. the
`value` premise of `K12BaseClaim.ClaimEnd.of_entries`. -/
theorem tied_end (T : V) (c : OnBytes.Form) (hT : Tied [baseStep] T c)
    (h : FlashVerify.Lane.Batch.K10Delta.FixOk [OnBytes.zeroE] c) :
    ∀ j, T j = readE ((c.fixLow [OnBytes.zeroE]).entry j) := by
  intro j
  have hm := tied_move baseStep [] T c hT h
  unfold Tied at hm
  rw [hm]
  all_goals rfl

/-- The chain start inside K12: an empty form carries the zero claim. -/
theorem tied_zero (rest : List Step) (c : OnBytes.Form) (hc : read c = fun _ => 0) :
    Tied rest (valAll rest fun _ => 0) c := by
  unfold Tied; rw [hc]

/-! ## Composing the moves of one K12 stage -/

theorem runAll_append (ss tt : List Step) (f : OnBytes.Form) :
    runAll (ss ++ tt) f = runAll tt (runAll ss f) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem guards_append (ss tt : List Step) (f : OnBytes.Form) (h1 : Guards ss f)
    (h2 : Guards tt (runAll ss f)) : Guards (ss ++ tt) f := by
  induction ss generalizing f with
  | nil => exact h2
  | cons s ss ih => exact ⟨h1.1, ih _ h1.2 h2⟩

/-- The switch's carried-row lift (`OnBytes.switchLift`, `Cs.lean:241-244`) as two moves. -/
def liftSteps (vars : Nat) (cut : OnBytes.RowCut) (trb tb : Nat) : List Step :=
  [insertStep cut.bits (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits),
    insertStep (vars + (trb - cut.bits)) (tb - (vars + (trb - cut.bits))) 0]

theorem switchLift_eq (c : OnBytes.Form) (vars : Nat) (cut : OnBytes.RowCut) (trb tb : Nat) :
    OnBytes.switchLift c vars cut trb tb = runAll (liftSteps vars cut trb tb) c := rfl

/-- Batch's carry of a form onto the group's main table, then its coefficient
(`Own.formInto`, `Johnson/Desc/Own/Batch.lean:120-130`). -/
def carrySteps (a k first : Nat) (x : OnBytes.E) : List Step :=
  [insertStep a (k - a) (first / 2 ^ a), scaleStep x]

theorem carry_eq (f : OnBytes.Form) (a k first : Nat) (x : OnBytes.E) :
    (f.insertChoice a (k - a) (first / 2 ^ a)).scale x = runAll (carrySteps a k first x) f :=
  rfl

/-- **One K12 stage's moves of the old claim**: FOLD, the switch lift of the carried row, and
batch's carry with coefficient `oneE` (the carried row is row 0 of the behind batch). -/
def stageSteps (g : List OnBytes.E) (eps : OnBytes.E) (vars : Nat) (cut : OnBytes.RowCut)
    (trb tb a k first : Nat) : List Step :=
  [foldStep g eps] ++ liftSteps vars cut trb tb ++ carrySteps a k first OnBytes.oneE

/-- **Per-stage step lemma** (value form): after the stage's moves `ss`, the new claim form
reads as the moved old claim plus the new rows' reading `n`; `T` gains `Ψ n`. -/
theorem tied_stage (ss rest : List Step) (T : V) (c c' : OnBytes.Form) (n : V)
    (hT : Tied (ss ++ rest) T c) (h : Guards ss c)
    (hc' : read c' = fun j => read (runAll ss c) j + n j) :
    Tied rest (fun j => T j + psi rest n j) c' := by
  have hm := tied_moves ss rest T c hT h
  unfold Tied at hm ⊢
  rw [hc', valAll_add, hm]
  all_goals rfl

end FlashVerify.Lane.Prox.K12StageClaim
