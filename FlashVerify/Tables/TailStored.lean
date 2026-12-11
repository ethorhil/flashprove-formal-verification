import FlashVerify.Tables.PlaceStored

/-!
# The tail's smallness place at the record that its lookup reads

The tail's K3 place (`G:7`, `A:7`, `H:8`) is `Forest.pad #[tl.z1.call, tl.z2.call] tl.f9.pub
tl.lidb` inside `transcriptF` (`OnBytes/Model/Tail.lean:724`), where tl is what `drawMatrixF`
(Tail.lean:662) returns on the record handed to `transcriptF`. Only `piecesF` (Tail.lean:360) sets
z1 and z2; `shapeF` ends in `piecesF` (Tail.lean:470), and every other step between them keeps
the two calls.

* `pieces_of_shapeF`: if `shapeF` returns tl', then `piecesF` returned tl' (from some record).
* `FromPieces tl`: tl's z1 and z2 are those of a record that `piecesF` returned. It holds at what
  `shapeF` returns, and `addTreesF`, `ownerIs`, `borderMeans`, `closeFuns` and `drawMatrixF` keep it.
* `tail_place_pad`: at a record with `FromPieces` handed to `drawMatrixF`, the place circuit
  computes the row of the pad on the record that `drawMatrixF` returns: exactly the pad's calls.
-/

set_option maxRecDepth 100000

namespace FlashVerify.Tables.TailS
open OnBytes OnBytes.Model FlashVerify.Tables.Join FlashVerify.Tables.PlaceS

/-- A test `if c then throw e` written with a join point, that goes on. -/
theorem ok_of_have_if {β : Type} {c : Prop} [Decidable c] {e : String}
    {jp : PUnit.{1} → Except String β} {y : β}
    (h : (have j := jp; if c then (throw e >>= j) else (pure PUnit.unit >>= j)) = .ok y) :
    ¬ c ∧ jp PUnit.unit = .ok y := by
  by_cases hc : c
  · simp only [hc, if_true] at h; cases h
  · simp only [hc, if_false] at h; exact ⟨hc, h⟩

/-- Drops one `have` in front of a computation that returns. -/
theorem have_ok {α β : Type} {v : α} {f : α → Except String β} {y : β}
    (h : (have x := v; f x) = .ok y) : f v = .ok y := h

/-- A test `if c then throw e` whose continuation is written out, that goes on. -/
theorem ok_of_if {β : Type} {c : Prop} [Decidable c] {e : String}
    {k : PUnit.{1} → Except String β} {y : β}
    (h : (if c then (throw e >>= k) else (pure PUnit.unit >>= k)) = .ok y) :
    ¬ c ∧ k PUnit.unit = .ok y := by
  by_cases hc : c
  · simp only [hc, if_true] at h; cases h
  · simp only [hc, if_false] at h; exact ⟨hc, h⟩

/-- The same with a join point that takes two updated variables. -/
theorem ok_of_have_if2 {β A B : Type} {c : Prop} [Decidable c] {e : String}
    {jp : A → B → PUnit.{1} → Except String β} {a : A} {b : B} {y : β}
    (h : (have j := jp; if c then (throw e >>= j a b) else (pure PUnit.unit >>= j a b)) = .ok y) :
    ¬ c ∧ jp a b PUnit.unit = .ok y := by
  by_cases hc : c
  · simp only [hc, if_true] at h; cases h
  · simp only [hc, if_false] at h; exact ⟨hc, h⟩

/-- **`shapeF` returns what `piecesF` returns** (Tail.lean:470). -/
theorem pieces_of_shapeF {tl tl' : HTailF2} {m : Array TMat} {txOf : Array (Option Nat)}
    {f : Array T2Foreign} {hasU : Array Bool} {tau : Nat}
    (h : tl.shapeF m txOf f hasU tau = .ok tl') : ∃ tl0 : HTailF2, tl0.piecesF = .ok tl' := by
  unfold HTailF2.shapeF at h
  obtain ⟨-, h⟩ := ok_of_have_if h
  beta_reduce at h
  obtain ⟨-, h⟩ := ok_of_have_if h
  beta_reduce at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨kTX, pkMat, pxMat⟩ := r
  dsimp -zeta only at h
  obtain ⟨-, h⟩ := ok_of_have_if h
  beta_reduce at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨U, count⟩ := r
  dsimp -zeta only at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨gtTree, mz, nPK, nextF, off, plFor, plOwn⟩ := r
  dsimp -zeta only at h
  obtain ⟨-, h⟩ := ok_of_have_if h
  beta_reduce at h
  obtain ⟨-, h⟩ := ok_of_have_if h
  beta_reduce at h
  exact ⟨_, h⟩

/-- tl's two smallness calls are those of a record that `piecesF` returned. -/
def FromPieces (tl : HTailF2) : Prop :=
  ∃ tl0 tl1 : HTailF2, tl0.piecesF = .ok tl1 ∧ tl.z1 = tl1.z1 ∧ tl.z2 = tl1.z2

theorem fromPieces_shapeF {tl tl' : HTailF2} {m : Array TMat} {txOf : Array (Option Nat)}
    {f : Array T2Foreign} {hasU : Array Bool} {tau : Nat}
    (h : tl.shapeF m txOf f hasU tau = .ok tl') : FromPieces tl' := by
  obtain ⟨tl0, h0⟩ := pieces_of_shapeF h
  exact ⟨tl0, tl', h0, rfl, rfl⟩

theorem FromPieces.keep {tl tl' : HTailF2} (h : FromPieces tl) (e1 : tl'.z1 = tl.z1)
    (e2 : tl'.z2 = tl.z2) : FromPieces tl' := by
  obtain ⟨tl0, tl1, h0, a, b⟩ := h
  exact ⟨tl0, tl1, h0, e1.trans a, e2.trans b⟩

/-! ## Steps that keep the two calls -/

theorem ownerIs_keeps (tl : HTailF2) (no : ℕ) :
    (tl.ownerIs no).z1 = tl.z1 ∧ (tl.ownerIs no).z2 = tl.z2 := ⟨rfl, rfl⟩

theorem borderMeans_keeps {tl tl' : HTailF2} {iF ownerNo index : ℕ}
    (h : tl.borderMeans iF ownerNo index = .ok tl') : tl'.z1 = tl.z1 ∧ tl'.z2 = tl.z2 := by
  unfold HTailF2.borderMeans at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩

theorem closeFuns_keeps {tl tl' : HTailF2} {funs : Array HFun} (h : tl.closeFuns funs = some tl') :
    tl'.z1 = tl.z1 ∧ tl'.z2 = tl.z2 := by
  unfold HTailF2.closeFuns at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩

theorem subM_bind_ok {α β : Type} {x : SubM α} {f : α → SubM β} {F F' : Fork} {c c' : OnBytes.Ctx}
    {b : β} (h : (x >>= f) F c = .ok ((b, F'), c')) :
    ∃ a F1 c1, x F c = .ok ((a, F1), c1) ∧ f a F1 c1 = .ok ((b, F'), c') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hx : x F c with
  | error e => rw [hx] at h; cases h
  | ok r =>
    obtain ⟨⟨a, F1⟩, c1⟩ := r
    rw [hx] at h
    exact ⟨a, F1, c1, rfl, h⟩

theorem drawMatrixF_keeps {tl tl2 : HTailF2} {F F' : Fork} {c c' : OnBytes.Ctx}
    (h : tl.drawMatrixF F c = .ok ((tl2, F'), c')) : tl2.z1 = tl.z1 ∧ tl2.z2 = tl.z2 := by
  unfold HTailF2.drawMatrixF at h
  obtain ⟨_, F1, c1, -, h⟩ := subM_bind_ok h
  obtain ⟨_, F2, c2, -, h⟩ := subM_bind_ok h
  cases h
  exact ⟨rfl, rfl⟩

theorem addTreesF_keeps {tl tl' : HTailF2} {F F' : Fork} {T T' : Tail2} {nU aTX : Array ℕ}
    {hb hbLine : ℕ} (h : tl.addTreesF F T nU aTX hb hbLine = .ok (tl', F', T')) :
    tl'.z1 = tl.z1 ∧ tl'.z2 = tl.z2 := by
  unfold HTailF2.addTreesF at h
  obtain ⟨-, h⟩ := ok_of_have_if h
  beta_reduce at h
  replace h := have_ok h
  replace h := have_ok h
  obtain ⟨-, h⟩ := ok_of_if h
  beta_reduce at h
  replace h := have_ok h
  obtain ⟨-, h⟩ := ok_of_if h
  beta_reduce at h
  replace h := have_ok h
  obtain ⟨-, h⟩ := ok_of_if h
  beta_reduce at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨F1, T1⟩ := r
  dsimp -zeta only at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨F2, T2⟩ := r
  dsimp -zeta only at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨F3, T3⟩ := r
  dsimp -zeta only at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨gotZ, FZ, TZ⟩ := r
  dsimp -zeta only at h
  replace h := have_ok h
  obtain ⟨-, h⟩ := ok_of_if h
  beta_reduce at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨gotB, FB, TB⟩ := r
  dsimp -zeta only at h
  replace h := have_ok h
  obtain ⟨-, h⟩ := ok_of_if h
  beta_reduce at h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨F4, T4⟩ := r
  dsimp -zeta only at h
  obtain ⟨-, h⟩ := ok_of_have_if h
  beta_reduce at h
  cases h
  exact ⟨rfl, rfl⟩

/-! ## Kept along the steps -/

theorem fromPieces_shape {tl tl' : HTailF2} {m : Array TMat} {txOf : Array (Option Nat)}
    {f : Array T2Foreign} {hasU : Array Bool} {tau : Nat}
    (h : tl.shape m txOf f hasU tau = .ok tl') : FromPieces tl' :=
  fromPieces_shapeF h

theorem FromPieces.addTrees {tl tl' : HTailF2} {F F' : Fork} {T T' : Tail2} {nU aTX : Array ℕ}
    {hb hbLine : ℕ} (hP : FromPieces tl) (h : tl.addTrees F T nU aTX hb hbLine = .ok (tl', F', T')) :
    FromPieces tl' :=
  hP.keep (addTreesF_keeps h).1 (addTreesF_keeps h).2

theorem FromPieces.ownerIs {tl : HTailF2} (hP : FromPieces tl) (no : ℕ) :
    FromPieces (tl.ownerIs no) :=
  hP.keep rfl rfl

theorem FromPieces.borderMeans {tl tl' : HTailF2} {iF ownerNo index : ℕ} (hP : FromPieces tl)
    (h : tl.borderMeans iF ownerNo index = .ok tl') : FromPieces tl' :=
  hP.keep (borderMeans_keeps h).1 (borderMeans_keeps h).2

theorem FromPieces.closeFuns {tl tl' : HTailF2} {funs : Array HFun} (hP : FromPieces tl)
    (h : tl.closeFuns funs = some tl') : FromPieces tl' :=
  hP.keep (closeFuns_keeps h).1 (closeFuns_keeps h).2

/-! ## The place -/

/-- At a record whose calls come from `piecesF`, the place circuit computes the row of the pad
on its two calls. -/
theorem tail_row {tl : HTailF2} (h : FromPieces tl) :
    RowOK 10 1 2 tailDesc #[tl.z1.call, tl.z2.call] := by
  obtain ⟨tl0, tl1, h0, e1, e2⟩ := h
  rw [e1, e2]
  exact tail_place h0

/-- **The tail's place at the record that the pad reads** (`transcriptF`, Tail.lean:722–724): if
the record handed to `transcriptF` has its calls from `piecesF`, and `drawMatrixF` returns tl2 on
it, then the place circuit with 2 calls, cK = 1, kT = 10 and `tailDesc` computes the row of
`Forest.pad #[tl2.z1.call, tl2.z2.call] tl2.f9.pub tl2.lidb`. -/
theorem tail_place_pad {tl tl2 : HTailF2} {F F' : Fork} {c c' : OnBytes.Ctx} (hP : FromPieces tl)
    (hd : tl.drawMatrixF F c = .ok ((tl2, F'), c')) :
    RowOK 10 1 2 tailDesc #[tl2.z1.call, tl2.z2.call] := by
  obtain ⟨a, b⟩ := drawMatrixF_keeps hd
  exact tail_row (hP.keep a b)

end FlashVerify.Tables.TailS
