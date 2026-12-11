import FlashVerify.Field.E3
import FlashVerify.Lane.Batch.Codec
import OnBytes.Slice.ProgField
import Johnson.Desc.First.Batch.Add
import Johnson.Desc.First.Batch.Sums
import Johnson.Desc.First.Batch.Law.SumsMeans

/-!
# K9-3: K9's sums and the adding of a claim (`addOne`, `addList`, `freeSlot`), lane level (D-L)

Upstream (read-only): `Johnson/Desc/First/Batch/Add.lean` (`weightNext`, `addEntry`, `addSlot`,
`addForm`, `addRun`, `addRuns`, `addOne`, `addList`), `Batch/Sums.lean` (`freeSlot`). Upstream's own
laws used, not re-proved: `K9L.freeSlot_iff` (`Batch/Law/SumsMeans.lean`), `readE_pow`,
`readE_of_isZeroE`, `isZeroE_iff` (`OnBytes/Slice/ProgField.lean`). Upstream's shape laws
(`Shape/AddShape.lean`: `addOne_returns`) say *when* an adding returns; nothing upstream says what
the sums are. That is this file.

**The accumulators.** `Fork`'s sums are the column weights of the arrays' virtual rows (`trees`, an
entry `(t, r, i)` = column `i - L0` of row `r` of array `t`), the slot coefficients `LS` and the
constant `c0`. `readFork F : Key → Cb.Gl.E` reads all of them in the field (`readE`, which is
`Round.tw` by `rfl`), at keys `slot j`, `ent t r i` (`i` counted from the row's `L0`) and `const`.

**A claim is a list of terms** (`terms`): one `(key, s, x)` per form entry, per slot, the constant,
and per position of each run; adding the term puts `s · x` on the key (`apply`). The weight `s` is
`wOf F cl` (`chi^c`, or `chi^(n + first)` for a tie), and `w · coef` for a run (as upstream's
`runLoop`, whose zero test only skips a zero product).

**Theorems.**
* `weightNext_ok_iff`, `addOne_ok_iff`: upstream's text written out (tests and the new record).
* **`addOne_reads`** (the `addOne`-level theorem for K9-2): where `addOne F cl` returns `G` (and the
  slots are as many as `ns`), `readFork G` is `readFork F` with the claim's terms applied, and `G`
  is `F` with one number more counted and marked, the same `L0`s, `ns`, `theta`, plan.
* `addList_reads`: the same for a list (`listTerms`, claim `k` weighted at number `nClaim + k`).
* `read_wOf`: the weight reads as `chi^(expOf F cl)`.
* **The rows.** One `E3.MAdd` row per term (`acc' = acc + s · x`), one `E3.Mul` row per run
  (`w · coef`) and per weight step (`chi^(c+1) = chi^c · chi`): `rows_sound` (a chain of `MAdd` rows
  over the terms gives the terms' fold). `addOne_rows` / `addList_rows`: *where upstream's `addOne` /
  `addList` returns `g`* (a hypothesis), rows from `readFork f` end at `readFork g`.
* **The tests** (when upstream returns). `addOne` refuses only at `weightNext`'s tests (`NextOk`),
  `entryThere`, the slot bound and `runFitsRow`; the last two read the arrays only through their
  `shape` (each row's `L0` and width), which the adding keeps (`shape_modRow`, `runLoop_size`). So
  the tests are stated at the start record: `FormFits`, `ClaimFits := NextOk ∧ FormFits`, and for a
  list `ListFits` (door open, `chi` drawn, the numbers `nClaim … nClaim + len - 1` free, every form
  fits at the first record). **`addOne_ok_of_fits`** (tests ⇒ `addOne = .ok`), `fits_of_addOne_ok`
  (and back: `ClaimFits` is exactly upstream's refusals), **`addList_ok_of_fits`**.
  **`addOne_rows_fits`** / **`addList_rows_fits`**: rows + tests ⇒ upstream returns `g` and the rows
  end at `readFork g`. The tests are Props on the record; their cells (a range check per
  comparison and a lookup of the row's shape) are K9-C's, not built here. `pow_chain`,
  `weight_rows`, `kc_cell`.
* **`freeSlot`**: `freeSlot_read_iff` (in the field, at canonical words) and the slot tests
  `ZeroTest` (the merge's slot, 3 constraints) and `NonzeroTest` (every other slot, `E3.invMain`:
  3 cells), sound and complete; `freeSlot_rows`: one test per slot ⇒ upstream's `freeSlot` says
  yes (at `okE` words); `okE_of_canonE` and `freeSlot_rows_canon` (the same at `canonE` words, as
  `Codec.lean`'s `canonE_addE` etc. give); `freeSlot_complete`: and back.

Not here: the chunk (K9-C: the accumulators as logs or blobs, a G2 table with one row per term),
the claim intake (K9-2, `K9One.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false

namespace FlashVerify.Lane.Batch.K9Sums

open OnBytes.Model
open OnBytes (E addE mulE powE zeroE isZeroE okE)
open VerifiableInference.Desc
open OnBytes.Slice (readE readV readE_add readE_mul readE_zero readE_pow readE_of_isZeroE)

abbrev Fk : Type := OnBytes.Model.Fork
abbrev Cl : Type := VerifiableInference.Desc.Claim

namespace K9
export VerifiableInference.Desc.K9 (weightNext addEntry addSlot addForm addRun addRuns addOne
  addList entryThere runFitsRow freeSlot need)
end K9

/-! ## 0. Small facts -/

theorem bind_ok_iff {α β : Type} (a : Except String α) (f : α → Except String β) (y : β) :
    (a >>= f) = .ok y ↔ ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a <;> simp [bind, Except.bind]

theorem need_ok_iff (n : String) (b : Bool) (u : Unit) : K9.need n b = .ok u ↔ b = true := by
  cases b <;> simp [VerifiableInference.Desc.K9.need]

theorem pure_ok_iff {α : Type} (a b : α) : (pure a : Except String α) = .ok b ↔ b = a := by
  simp [pure, Except.pure, eq_comm]

/-! ## 1. Upstream's text, written out -/

/-- `weightNext`'s three tests. -/
def NextOk (F : Fk) : Prop :=
  F.doorShutF = false ∧ F.thetaDrawnF = true ∧ F.nClaim < F.planClaimsF ∧
    F.kapMapF.size = F.planClaimsF ∧ F.kapMapF.getD F.nClaim true = false

/-- The record with the next number marked and counted. -/
def nextFork (F : Fk) : Fk :=
  { F with kapMapF := F.kapMapF.set! F.nClaim true, nClaim := F.nClaim + 1 }

theorem weightNext_ok_iff (F : Fk) (x : E × Fk) :
    K9.weightNext F = .ok x ↔ NextOk F ∧ x = (powE F.theta F.nClaim, nextFork F) := by
  unfold VerifiableInference.Desc.K9.weightNext NextOk nextFork
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, ⟨⟨h3, h4⟩, h5⟩, rfl⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩
    exact ⟨h1, h2, ⟨⟨h3, h4⟩, h5⟩, rfl⟩

/-- The exponent of a claim's weight: its own number, or `n + first` for a tie. -/
def expOf (F : Fk) (cl : Cl) : ℕ :=
  match cl.eqFirst with
  | none => F.nClaim
  | some first => F.planClaimsF + first

/-- **The claim's weight**, as `addOne` computes it. -/
def wOf (F : Fk) (cl : Cl) : E :=
  (cl.eqFirst.map fun first => powE F.theta (F.planClaimsF + first)).getD (powE F.theta F.nClaim)

theorem wOf_eq (F : Fk) (cl : Cl) : wOf F cl = powE F.theta (expOf F cl) := by
  unfold wOf expOf
  cases cl.eqFirst <;> rfl

/-- **The weight reads as `chi^(expOf F cl)`.** -/
theorem read_wOf (F : Fk) (cl : Cl) : readE (wOf F cl) = readE F.theta ^ expOf F cl := by
  rw [wOf_eq, readE_pow]

/-- **`addOne` written out**: `weightNext`'s tests, then the entries, the slots and the runs one by
one (each may refuse), and the record with the number counted and the sums laid in. -/
theorem addOne_ok_iff (F G : Fk) (cl : Cl) :
    K9.addOne F cl = .ok G ↔ NextOk F ∧ ∃ trees1 LS1 trees2,
      cl.form.ents.foldlM (K9.addEntry (wOf F cl)) F.trees = .ok trees1 ∧
      cl.form.slots.foldlM (K9.addSlot (wOf F cl) F.ns) F.LS = .ok LS1 ∧
      cl.runs.foldlM (K9.addRun (wOf F cl)) trees1 = .ok trees2 ∧
      G = { nextFork F with trees := trees2, LS := LS1,
                            c0 := addE F.c0 (mulE (wOf F cl) cl.form.const) } := by
  unfold VerifiableInference.Desc.K9.addOne VerifiableInference.Desc.K9.addForm
    VerifiableInference.Desc.K9.addRuns
  simp only [bind_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨x, hx, G1, ⟨t1, ht1, L1, hL1, rfl⟩, t2, ht2, rfl⟩
    obtain ⟨hn, rfl⟩ := (weightNext_ok_iff F x).1 hx
    exact ⟨hn, t1, L1, t2, ht1, hL1, ht2, rfl⟩
  · rintro ⟨hn, t1, L1, t2, ht1, hL1, ht2, rfl⟩
    exact ⟨_, (weightNext_ok_iff F _).2 ⟨hn, rfl⟩, _, ⟨t1, ht1, L1, hL1, rfl⟩, t2, ht2, rfl⟩

/-! ## 2. The accumulators, read in the field -/

/-- A place of the sums: a slot's coefficient, a column weight of a virtual row (`i` counted from
the row's `L0`), the constant. -/
inductive Key where
  | slot (j : ℕ)
  | ent (t r i : ℕ)
  | const
  deriving DecidableEq

/-- Row `r` of array `t`, if there. -/
def rowOf (trees : Array HTree) (t r : ℕ) : Option HRow := (trees[t]?).bind fun X => X.rows[r]?

/-- The weight in column `i` (from `L0`) of row `r` of array `t`; the word 0 where there is none. -/
def entOf (trees : Array HTree) (t r i : ℕ) : E :=
  ((rowOf trees t r).map fun R => R.L.getD i zeroE).getD zeroE

/-- The first column that row `r` of array `t` holds (0 where there is none). -/
def l0Of (trees : Array HTree) (t r : ℕ) : ℕ := ((rowOf trees t r).map (·.L0)).getD 0

/-- The sums read in the field, from their three arrays. -/
def readAcc (trees : Array HTree) (LS : Array E) (c0 : E) : Key → Cb.Gl.E
  | .slot j => readV LS j
  | .ent t r i => readE (entOf trees t r i)
  | .const => readE c0

/-- **`Fork`'s sums read in the field.** -/
def readFork (F : Fk) : Key → Cb.Gl.E := readAcc F.trees F.LS F.c0

/-- A term: `s · x` goes onto the key. -/
abbrev Term : Type := Key × E × E

/-- **The term added.** -/
def apply (A : Key → Cb.Gl.E) (t : Term) : Key → Cb.Gl.E :=
  Function.update A t.1 (A t.1 + readE t.2.1 * readE t.2.2)

/-- The term of a form's entry (its column counted from its row's `L0`). -/
def entTerm (l0 : ℕ → ℕ → ℕ) (w : E) (x : Ent) : Term :=
  (.ent x.tree x.row (x.idx - l0 x.tree x.row), w, x.coef)

/-- The term of a form's slot. -/
def slotTerm (w : E) (x : ℕ × E) : Term := (.slot x.1, w, x.2)

/-- The terms of a run: position `j` gets `(w · coef) · w[w0 + j]`. -/
def runTerms (l0 : ℕ → ℕ → ℕ) (w : E) (r : Run2) : List Term :=
  (List.range r.n).map fun j =>
    (.ent r.tree r.row (r.first - l0 r.tree r.row + j), mulE w r.coef, r.w.getD (r.w0 + j) zeroE)

/-- **A claim's terms at weight `w`**, in upstream's order: entries, slots, constant, runs. -/
def terms (l0 : ℕ → ℕ → ℕ) (w : E) (cl : Cl) : List Term :=
  cl.form.ents.toList.map (entTerm l0 w) ++ cl.form.slots.toList.map (slotTerm w) ++
    ((.const, w, cl.form.const) :: cl.runs.toList.flatMap (runTerms l0 w))

/-! ### Rows of the arrays -/

/-- The weights of row `r` of array `t` changed by `g`, as `addEntry`/`addRun` do. -/
def modRow (trees : Array HTree) (t r : ℕ) (g : HRow → Array E) : Array HTree :=
  trees.modify t fun X => { X with rows := X.rows.modify r fun R => { R with L := g R } }

theorem rowOf_modRow (trees : Array HTree) (t r t' r' : ℕ) (g : HRow → Array E) :
    rowOf (modRow trees t r g) t' r' =
      if t = t' ∧ r = r' then (rowOf trees t' r').map (fun R => { R with L := g R })
      else rowOf trees t' r' := by
  unfold rowOf modRow
  rw [Array.getElem?_modify]
  by_cases ht : t = t'
  · subst ht
    rw [if_pos rfl]
    cases h : trees[t]? with
    | none => simp
    | some X =>
      simp only [Option.map_some, Option.bind_some, true_and]
      rw [Array.getElem?_modify]
  · simp [ht]

theorem l0Of_modRow (trees : Array HTree) (t r : ℕ) (g : HRow → Array E) :
    l0Of (modRow trees t r g) = l0Of trees := by
  funext t' r'
  unfold l0Of
  rw [rowOf_modRow]
  split
  · cases rowOf trees t' r' <;> rfl
  · rfl

/-- The row view of a reading: the weights of row `r` of array `t`. -/
def rowView (A : Key → Cb.Gl.E) (t r : ℕ) : ℕ → Cb.Gl.E := fun i => A (.ent t r i)

/-- The index of a key on row `r` of array `t`. -/
def Key.on (t r : ℕ) : Key → Option ℕ
  | .ent t' r' i => if t = t' ∧ r = r' then some i else none
  | _ => none

/-- A reading with row `r` of array `t` replaced by `B`. -/
def setRow (A : Key → Cb.Gl.E) (t r : ℕ) (B : ℕ → Cb.Gl.E) : Key → Cb.Gl.E := fun k =>
  match k.on t r with
  | some i => B i
  | none => A k

/-- A term on a row's column. -/
def applyL (B : ℕ → Cb.Gl.E) (p : ℕ × E × E) : ℕ → Cb.Gl.E :=
  Function.update B p.1 (B p.1 + readE p.2.1 * readE p.2.2)

theorem setRow_self (A : Key → Cb.Gl.E) (t r : ℕ) : setRow A t r (rowView A t r) = A := by
  funext k
  cases k with
  | ent t' r' i =>
    unfold setRow Key.on rowView
    by_cases h : t = t' ∧ r = r'
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]
  | slot j => rfl
  | const => rfl

theorem on_ent (t r i : ℕ) : (Key.ent t r i).on t r = some i := by simp [Key.on]

theorem update_on {A : Key → Cb.Gl.E} {t r i : ℕ} {v : Cb.Gl.E} (k : Key) :
    (Function.update A (.ent t r i) v k) =
      match k.on t r with
      | some i' => if i' = i then v else A k
      | none => A k := by
  cases k with
  | ent t' r' i' =>
    unfold Key.on
    by_cases h : t = t' ∧ r = r'
    · obtain ⟨rfl, rfl⟩ := h
      by_cases hi : i' = i
      · subst hi; simp
      · simp [Function.update_apply, hi]
    · have : Key.ent t' r' i' ≠ Key.ent t r i := by
        intro e; injection e with e1 e2; exact h ⟨e1.symm, e2.symm⟩
      simp [h, Function.update_of_ne this]
  | slot j => simp [Key.on, Function.update_apply]
  | const => simp [Key.on, Function.update_apply]

/-- **Terms on one row, folded, are the row's terms folded on its view.** -/
theorem foldl_row (t r : ℕ) : ∀ (ps : List (ℕ × E × E)) (A : Key → Cb.Gl.E),
    (ps.map fun p => ((Key.ent t r p.1, p.2) : Term)).foldl apply A =
      setRow A t r (ps.foldl applyL (rowView A t r))
  | [], A => by simp [setRow_self]
  | p :: ps, A => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, foldl_row t r ps]
    have hv : rowView (apply A (Key.ent t r p.1, p.2)) t r = applyL (rowView A t r) p := by
      funext i
      unfold rowView apply applyL
      by_cases hi : i = p.1
      · subst hi; simp
      · simp [Function.update_apply, hi]
    rw [hv]
    funext k
    unfold setRow
    cases hk : k.on t r with
    | some i => rfl
    | none =>
      show apply A (Key.ent t r p.1, p.2) k = A k
      unfold apply
      rw [update_on, hk]

/-- The reading of a record whose row `r` of array `t` (which is there, `R`) was changed by `g`. -/
theorem readAcc_modRow {trees : Array HTree} {t r : ℕ} {R : HRow} (hR : rowOf trees t r = some R)
    (g : HRow → Array E) (LS : Array E) (c0 : E) :
    readAcc (modRow trees t r g) LS c0 = setRow (readAcc trees LS c0) t r (readV (g R)) := by
  funext k
  cases k with
  | ent t' r' i =>
    show readE (entOf (modRow trees t r g) t' r' i) =
      setRow (readAcc trees LS c0) t r (readV (g R)) (.ent t' r' i)
    unfold setRow Key.on entOf
    rw [rowOf_modRow]
    by_cases h : t = t' ∧ r = r'
    · obtain ⟨rfl, rfl⟩ := h
      simp [hR, readV]
    · simp only [h, if_false]; rfl
  | slot j => rfl
  | const => rfl

theorem rowView_readAcc {trees : Array HTree} {t r : ℕ} {R : HRow} (hR : rowOf trees t r = some R)
    (LS : Array E) (c0 : E) : rowView (readAcc trees LS c0) t r = readV R.L := by
  funext i
  simp [rowView, readAcc, entOf, hR, readV]

/-- One term on a column inside the array. -/
theorem readV_modify (L : Array E) (k : ℕ) (hk : k < L.size) (s x : E) :
    readV (L.modify k fun v => addE v (mulE s x)) = applyL (readV L) (k, s, x) := by
  funext j
  unfold readV applyL
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : k = j
  · subst h
    rw [if_pos rfl, Array.getElem?_eq_getElem hk]
    simp [readE_add, readE_mul, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]
  · rw [if_neg h, ← Array.getD_eq_getD_getElem?]
    simp [Function.update_apply, Ne.symm h]

/-! ### Each step of the adding, read -/

theorem entryThere_iff (trees : Array HTree) (x : Ent) :
    K9.entryThere trees x = true ↔
      ∃ R, rowOf trees x.tree x.row = some R ∧ R.L0 ≤ x.idx ∧ x.idx - R.L0 < R.L.size := by
  unfold VerifiableInference.Desc.K9.entryThere rowOf
  cases trees[x.tree]? with
  | none => simp
  | some X =>
    simp only [Option.bind_some]
    split <;> simp_all

theorem l0Of_eq {trees : Array HTree} {t r : ℕ} {R : HRow} (hR : rowOf trees t r = some R) :
    l0Of trees t r = R.L0 := by
  simp [l0Of, hR]

/-- **An entry added, read.** -/
theorem addEntry_reads {w : E} {trees trees' : Array HTree} {x : Ent}
    (h : K9.addEntry w trees x = .ok trees') (LS : Array E) (c0 : E) :
    readAcc trees' LS c0 = apply (readAcc trees LS c0) (entTerm (l0Of trees) w x) ∧
      l0Of trees' = l0Of trees := by
  unfold VerifiableInference.Desc.K9.addEntry at h
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const] at h
  obtain ⟨hthere, rfl⟩ := h
  obtain ⟨R, hR, -, hk⟩ := (entryThere_iff trees x).1 hthere
  have e := readAcc_modRow hR (fun R => R.L.modify (x.idx - R.L0) fun v => addE v (mulE w x.coef))
    LS c0
  refine ⟨?_, l0Of_modRow _ _ _ _⟩
  show readAcc (modRow trees x.tree x.row _) LS c0 = _
  rw [e, readV_modify R.L _ hk, entTerm, l0Of_eq hR, ← rowView_readAcc hR LS c0]
  have := foldl_row x.tree x.row [(x.idx - R.L0, w, x.coef)] (readAcc trees LS c0)
  simpa using this.symm

/-- **A slot added, read** (with as many slots as `ns`). -/
theorem addSlot_reads {w : E} {ns : ℕ} {LS LS' : Array E} {x : ℕ × E}
    (h : K9.addSlot w ns LS x = .ok LS') (hs : LS.size = ns) (trees : Array HTree) (c0 : E) :
    readAcc trees LS' c0 = apply (readAcc trees LS c0) (slotTerm w x) ∧ LS'.size = LS.size := by
  unfold VerifiableInference.Desc.K9.addSlot at h
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const, decide_eq_true_eq] at h
  obtain ⟨hx, rfl⟩ := h
  refine ⟨?_, Array.size_modify⟩
  have e := readV_modify LS x.1 (hs ▸ hx) w x.2
  funext k
  cases k with
  | slot j =>
    show readV _ j = _
    rw [e]
    unfold applyL apply slotTerm readAcc
    by_cases hj : j = x.1
    · subst hj; simp
    · have : Key.slot j ≠ Key.slot x.1 := fun e => hj (Key.slot.inj e)
      simp [Function.update_apply, hj, this]
  | ent t r i => simp [apply, slotTerm, readAcc, Function.update_apply]
  | const => simp [apply, slotTerm, readAcc, Function.update_apply]

/-- **The constant added, read.** -/
theorem const_reads (trees : Array HTree) (LS : Array E) (c0 w k : E) :
    readAcc trees LS (addE c0 (mulE w k)) = apply (readAcc trees LS c0) (.const, w, k) := by
  funext key
  cases key with
  | const => simp [apply, readAcc, readE_add, readE_mul]
  | slot j => simp [apply, readAcc, Function.update_apply]
  | ent t r i => simp [apply, readAcc, Function.update_apply]

/-- `runLoop` on a row's weights, read: one term per position of the run. -/
theorem runLoop_reads (kc : E) (w : Array E) (w0 first : ℕ) :
    ∀ (count i : ℕ) (L : Array E), first + i + count ≤ L.size →
      readV (runLoop kc w w0 first count i L) =
        ((List.range' i count).map fun j => (first + j, kc, w.getD (w0 + j) zeroE)).foldl applyL
          (readV L) ∧ (runLoop kc w w0 first count i L).size = L.size
  | 0, i, L, _ => by simp [runLoop]
  | count + 1, i, L, hb => by
    simp only [runLoop]
    have hsz : (if isZeroE (w.getD (w0 + i) zeroE) then L
        else L.modify (first + i) fun v => addE v (mulE kc (w.getD (w0 + i) zeroE))).size =
        L.size := by
      split <;> simp
    obtain ⟨ih, ihs⟩ := runLoop_reads kc w w0 first count (i + 1) _ (by rw [hsz]; omega)
    refine ⟨?_, ihs.trans hsz⟩
    rw [ih, List.range'_succ, List.map_cons, List.foldl_cons]
    congr 1
    split
    · rename_i hz
      funext j
      unfold applyL
      rw [readE_of_isZeroE _ hz, mul_zero, add_zero]
      by_cases hj : j = first + i
      · subst hj; simp
      · simp [Function.update_apply, hj]
    · exact readV_modify L (first + i) (by omega) kc _

theorem runFitsRow_iff (trees : Array HTree) (r : Run2) :
    K9.runFitsRow trees r = true ↔
      ∃ R, rowOf trees r.tree r.row = some R ∧ r.w0 ≤ r.w.size ∧ r.n ≤ r.w.size - r.w0 ∧
        R.L0 ≤ r.first ∧ r.first - R.L0 ≤ R.L.size ∧ r.n ≤ R.L.size - (r.first - R.L0) := by
  unfold VerifiableInference.Desc.K9.runFitsRow rowOf
  cases trees[r.tree]? with
  | none => simp
  | some X =>
    simp only [Option.bind_some]
    split <;> simp_all [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **A run added, read.** -/
theorem addRun_reads {w : E} {trees trees' : Array HTree} {r : Run2}
    (h : K9.addRun w trees r = .ok trees') (LS : Array E) (c0 : E) :
    readAcc trees' LS c0 = (runTerms (l0Of trees) w r).foldl apply (readAcc trees LS c0) ∧
      l0Of trees' = l0Of trees := by
  unfold VerifiableInference.Desc.K9.addRun at h
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const] at h
  obtain ⟨hfit, rfl⟩ := h
  obtain ⟨R, hR, -, -, -, hf, hn⟩ := (runFitsRow_iff trees r).1 hfit
  refine ⟨?_, l0Of_modRow _ _ _ _⟩
  show readAcc (modRow trees r.tree r.row _) LS c0 = _
  rw [readAcc_modRow hR]
  obtain ⟨e, -⟩ := runLoop_reads (mulE w r.coef) r.w r.w0 (r.first - R.L0) r.n 0 R.L (by omega)
  rw [e, ← rowView_readAcc hR LS c0, ← foldl_row, runTerms, l0Of_eq hR, List.range_eq_range',
    List.map_map]
  rfl

/-! ### The folds -/

/-- A fold of steps, each read as a list of terms that depends on an invariant `I` of the state. -/
theorem foldlM_reads {α β γ : Type} (f : β → α → Except String β) (R : β → Key → Cb.Gl.E)
    (I : β → γ) (good : γ → Prop) (tm : γ → α → List Term)
    (h : ∀ b a b', good (I b) → f b a = .ok b' → R b' = (tm (I b) a).foldl apply (R b) ∧ I b' = I b) :
    ∀ (l : List α) (b b' : β), good (I b) → l.foldlM f b = .ok b' →
      R b' = (l.flatMap (tm (I b))).foldl apply (R b) ∧ I b' = I b
  | [], b, b', _, hl => by
    simp only [List.foldlM_nil, pure_ok_iff] at hl
    subst hl; simp
  | a :: l, b, b', hg, hl => by
    rw [List.foldlM_cons, bind_ok_iff] at hl
    obtain ⟨b1, h1, h2⟩ := hl
    obtain ⟨e1, i1⟩ := h b a b1 hg h1
    obtain ⟨e2, i2⟩ := foldlM_reads f R I good tm h l b1 b' (i1 ▸ hg) h2
    rw [i1] at e2
    refine ⟨?_, i2.trans i1⟩
    rw [e2, e1, List.flatMap_cons, List.foldl_append]

theorem flatMap_single {α β : Type} (g : α → β) (l : List α) : l.flatMap (fun a => [g a]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- What `addOne` keeps and moves of the record (beside the sums). -/
def Moves (F G : Fk) : Prop :=
  NextOk F ∧ l0Of G.trees = l0Of F.trees ∧ G.LS.size = F.LS.size ∧ G.ns = F.ns ∧
    G.nClaim = F.nClaim + 1 ∧ G.theta = F.theta ∧ G.planClaimsF = F.planClaimsF ∧
    G.kapMapF = F.kapMapF.set! F.nClaim true ∧ G.thetaDrawnF = F.thetaDrawnF ∧
    G.doorShutF = F.doorShutF

/-- **The adding of one claim, read** (the `addOne`-level theorem for K9-2): where upstream's
`addOne F cl` returns `G`, and `F` has as many slot coefficients as slots, `G`'s sums read as `F`'s
with the claim's terms at its weight `wOf F cl` added; and `G` is `F` with the next number counted
and marked (`Moves`). -/
theorem addOne_reads {F G : Fk} {cl : Cl} (h : K9.addOne F cl = .ok G) (hs : F.LS.size = F.ns) :
    readFork G = (terms (l0Of F.trees) (wOf F cl) cl).foldl apply (readFork F) ∧ Moves F G := by
  obtain ⟨hn, t1, L1, t2, ht1, hL1, ht2, rfl⟩ := (addOne_ok_iff F G cl).1 h
  rw [← Array.foldlM_toList] at ht1 hL1 ht2
  -- the entries
  obtain ⟨e1, i1⟩ := foldlM_reads (K9.addEntry (wOf F cl)) (fun tr => readAcc tr F.LS F.c0) l0Of
    (fun _ => True) (fun l0 x => [entTerm l0 (wOf F cl) x])
    (fun b a b' _ hb => addEntry_reads hb F.LS F.c0) _ _ _ trivial ht1
  -- the slots
  obtain ⟨e2, i2⟩ := foldlM_reads (K9.addSlot (wOf F cl) F.ns) (fun ls => readAcc t1 ls F.c0)
    Array.size (· = F.ns) (fun _ x => [slotTerm (wOf F cl) x])
    (fun b a b' hg hb => addSlot_reads hb hg t1 F.c0) _ _ _ hs hL1
  -- the runs
  obtain ⟨e3, i3⟩ := foldlM_reads (K9.addRun (wOf F cl))
    (fun tr => readAcc tr L1 (addE F.c0 (mulE (wOf F cl) cl.form.const))) l0Of
    (fun _ => True) (fun l0 r => runTerms l0 (wOf F cl) r)
    (fun b a b' _ hb => addRun_reads hb _ _) _ _ _ trivial ht2
  simp only [flatMap_single] at e1 e2
  refine ⟨?_, hn, i3.trans i1, i2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show readAcc t2 L1 _ = _
  rw [e3, i1, const_reads, e2, e1, terms, List.foldl_append, List.foldl_append, List.foldl_cons]
  rfl

/-! ### A list of claims -/

/-- The weight of claim number `c`, at `chi = θ` and a plan of `plan` claims. -/
def wAt (θ : E) (plan c : ℕ) (cl : Cl) : E :=
  (cl.eqFirst.map fun first => powE θ (plan + first)).getD (powE θ c)

theorem wOf_eq_wAt (F : Fk) (cl : Cl) : wOf F cl = wAt F.theta F.planClaimsF F.nClaim cl := rfl

/-- **A list's terms**: claim `k` of the list at the weight of number `c + k`. -/
def listTerms (l0 : ℕ → ℕ → ℕ) (θ : E) (plan : ℕ) : ℕ → List Cl → List Term
  | _, [] => []
  | c, cl :: cls => terms l0 (wAt θ plan c cl) cl ++ listTerms l0 θ plan (c + 1) cls

/-- **A list of claims added, read**: where upstream's `addList F cls` returns `G`, `G`'s sums read
as `F`'s with every claim's terms added, claim `k` at the weight of number `F.nClaim + k`. -/
theorem addList_reads : ∀ (cls : List Cl) (F G : Fk), K9.addList F cls = .ok G →
    F.LS.size = F.ns →
    readFork G = (listTerms (l0Of F.trees) F.theta F.planClaimsF F.nClaim cls).foldl apply
        (readFork F) ∧
      l0Of G.trees = l0Of F.trees ∧ G.LS.size = G.ns ∧ G.ns = F.ns ∧
      G.nClaim = F.nClaim + cls.length ∧ G.theta = F.theta ∧ G.planClaimsF = F.planClaimsF
  | [], F, G, h, hs => by
    unfold VerifiableInference.Desc.K9.addList at h
    simp only [List.foldlM_nil, pure_ok_iff] at h
    subst h
    exact ⟨rfl, rfl, hs, rfl, rfl, rfl, rfl⟩
  | cl :: cls, F, G, h, hs => by
    unfold VerifiableInference.Desc.K9.addList at h
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨F1, h1, h2⟩ := h
    obtain ⟨e1, hn, l1, s1, n1, c1, t1, p1, -⟩ := addOne_reads h1 hs
    obtain ⟨e2, l2, s2, n2, c2, t2, p2⟩ :=
      addList_reads cls F1 G h2 (by rw [s1, n1]; exact hs)
    rw [l1, t1, p1, c1] at e2
    refine ⟨?_, l2.trans l1, s2, n2.trans n1, by rw [c2, c1]; simp; omega, t2.trans t1,
      p2.trans p1⟩
    rw [e2, e1, listTerms, List.foldl_append, wOf_eq_wAt]

/-! ## 3. The rows

Each term is one `E3.MAdd` row (`acc' = acc + s · x`, 3 cells), reused from `Field/E3.lean`; the
run factor `w · coef` and each step of the weights `chi^(c+1) = chi^c · chi` are one `E3.Mul` row.
Here the accumulators are a reading `A i : Key → Cb.Gl.E` before row `i` (in the chunk, K9-C, a log
or blob); row `i` reads its key's sum from `A i` and writes its output there. -/

open FlashVerify.E3 (P Ext Triple Pair maddSpec mulSpec)

/-- **One adding row** at the accumulators `A` and the term `t`: `MAdd`'s spec, at cells that read
as the key's sum, the term's weight and its coefficient. -/
def RowOk (A : Key → Cb.Gl.E) (t : Term) (i : Triple (F P)) (o : Ext (F P)) : Prop :=
  maddSpec i o ∧ E3.toE i.a = A t.1 ∧ E3.toE i.s = readE t.2.1 ∧ E3.toE i.x = readE t.2.2

theorem row_sound {A : Key → Cb.Gl.E} {t : Term} {i : Triple (F P)} {o : Ext (F P)}
    (h : RowOk A t i o) : Function.update A t.1 (E3.toE o) = apply A t := by
  obtain ⟨hm, ha, hs, hx⟩ := h
  unfold apply maddSpec at *
  rw [hm, ha, hs, hx]

/-- The rows' chain over a list of terms: row `i` is sound and writes `A (i + 1)`. -/
def RowsOk (ts : List Term) (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P)) : Prop :=
  ∀ i (hi : i < ts.length), RowOk (A i) ts[i] (io i).1 (io i).2 ∧
    A (i + 1) = Function.update (A i) ts[i].1 (E3.toE (io i).2)

/-- **A chain of adding rows** gives the terms' fold (generic in the length; nothing unrolled). -/
theorem rows_sound : ∀ (ts : List Term) (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P)),
    RowsOk ts A io → A ts.length = ts.foldl apply (A 0)
  | [], _, _, _ => rfl
  | t :: ts, A, io, h => by
    have h0 := h 0 (by simp)
    have ih := rows_sound ts (fun i => A (i + 1)) (fun i => io (i + 1))
      (fun i hi => h (i + 1) (by simp; omega))
    simp only [List.length_cons, List.foldl_cons, List.getElem_cons_zero, Nat.zero_add] at ih h0 ⊢
    rw [ih, h0.2, row_sound h0.1]

/-- **The rows of one claim against upstream's `addOne`**: rows over the claim's terms from the
reading of `f` end at the reading of upstream's result. -/
theorem addOne_rows {f g : Fk} {cl : Cl} (h : K9.addOne f cl = .ok g) (hs : f.LS.size = f.ns)
    (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P)) (h0 : A 0 = readFork f)
    (hr : RowsOk (terms (l0Of f.trees) (wOf f cl) cl) A io) :
    A (terms (l0Of f.trees) (wOf f cl) cl).length = readFork g := by
  rw [rows_sound _ A io hr, h0, (addOne_reads h hs).1]

/-- **The rows of a list of claims against upstream's `addList`.** -/
theorem addList_rows {f g : Fk} {cls : List Cl} (h : K9.addList f cls = .ok g)
    (hs : f.LS.size = f.ns) (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P))
    (h0 : A 0 = readFork f)
    (hr : RowsOk (listTerms (l0Of f.trees) f.theta f.planClaimsF f.nClaim cls) A io) :
    A (listTerms (l0Of f.trees) f.theta f.planClaimsF f.nClaim cls).length = readFork g := by
  rw [rows_sound _ A io hr, h0, (addList_reads cls f g h hs).1]

/-! ### The tests: when upstream's adding returns

`addOne`'s refusals are `weightNext`'s tests (`NextOk`), `entryThere` per entry, the slot bound per
slot and `runFitsRow` per run. The last two read the arrays only through their *shape* (each row's
`L0` and width), which the adding keeps; so the tests can be stated at the record the claim starts
from (`FormFits`, `ClaimFits`), and for a list at the list's first record (`ListFits`). These are
tests on the record (Props, decidable); their cells are K9-C's. -/

/-- The shape of the arrays: each row's first column and width. -/
def shape (trees : Array HTree) (t r : ℕ) : Option (ℕ × ℕ) :=
  (rowOf trees t r).map fun R => (R.L0, R.L.size)

theorem entryThere_eq_of_shape {trees trees' : Array HTree} (h : shape trees = shape trees')
    (x : Ent) : K9.entryThere trees x = K9.entryThere trees' x := by
  apply Bool.eq_iff_iff.2
  rw [entryThere_iff, entryThere_iff]
  have hx := congrFun (congrFun h x.tree) x.row
  unfold shape at hx
  constructor
  · rintro ⟨R, hR, h1, h2⟩
    rw [hR] at hx
    obtain ⟨R', hR', e⟩ := Option.map_eq_some_iff.1 hx.symm
    simp only [Prod.mk.injEq] at e
    exact ⟨R', hR', e.1 ▸ h1, by rw [e.1, e.2]; exact h2⟩
  · rintro ⟨R, hR, h1, h2⟩
    rw [hR] at hx
    obtain ⟨R', hR', e⟩ := Option.map_eq_some_iff.1 hx
    simp only [Prod.mk.injEq] at e
    exact ⟨R', hR', e.1 ▸ h1, by rw [e.1, e.2]; exact h2⟩

theorem runFitsRow_eq_of_shape {trees trees' : Array HTree} (h : shape trees = shape trees')
    (r : Run2) : K9.runFitsRow trees r = K9.runFitsRow trees' r := by
  apply Bool.eq_iff_iff.2
  rw [runFitsRow_iff, runFitsRow_iff]
  have hx := congrFun (congrFun h r.tree) r.row
  unfold shape at hx
  constructor
  · rintro ⟨R, hR, h1, h2, h3, h4, h5⟩
    rw [hR] at hx
    obtain ⟨R', hR', e⟩ := Option.map_eq_some_iff.1 hx.symm
    simp only [Prod.mk.injEq] at e
    exact ⟨R', hR', h1, h2, e.1 ▸ h3, by rw [e.1, e.2]; exact h4, by rw [e.1, e.2]; exact h5⟩
  · rintro ⟨R, hR, h1, h2, h3, h4, h5⟩
    rw [hR] at hx
    obtain ⟨R', hR', e⟩ := Option.map_eq_some_iff.1 hx
    simp only [Prod.mk.injEq] at e
    exact ⟨R', hR', h1, h2, e.1 ▸ h3, by rw [e.1, e.2]; exact h4, by rw [e.1, e.2]; exact h5⟩

/-- A change of one row's weights that keeps their number keeps the shape. -/
theorem shape_modRow (trees : Array HTree) (t r : ℕ) (g : HRow → Array E)
    (hg : ∀ R, (g R).size = R.L.size) : shape (modRow trees t r g) = shape trees := by
  funext t' r'
  unfold shape
  rw [rowOf_modRow]
  split
  · cases rowOf trees t' r' with
    | none => rfl
    | some R => simp [hg R]
  · rfl

theorem runLoop_size (kc : E) (w : Array E) (w0 first : ℕ) :
    ∀ (count i : ℕ) (L : Array E), (runLoop kc w w0 first count i L).size = L.size
  | 0, _, _ => rfl
  | count + 1, i, L => by
    simp only [runLoop]
    rw [runLoop_size kc w w0 first count (i + 1)]
    split <;> simp

/-- **An entry passes** where `entryThere` holds; the shape is kept. -/
theorem addEntry_ok {w : E} {trees : Array HTree} {x : Ent} (h : K9.entryThere trees x = true) :
    ∃ trees', K9.addEntry w trees x = .ok trees' ∧ shape trees' = shape trees := by
  refine ⟨_, ?_, shape_modRow trees x.tree x.row
    (fun R => R.L.modify (x.idx - R.L0) fun v => addE v (mulE w x.coef)) (fun R => by simp)⟩
  unfold VerifiableInference.Desc.K9.addEntry
  simp only [bind, Except.bind, VerifiableInference.Desc.K9.need, h, if_true]
  rfl

/-- **A run passes** where `runFitsRow` holds; the shape is kept. -/
theorem addRun_ok {w : E} {trees : Array HTree} {r : Run2} (h : K9.runFitsRow trees r = true) :
    ∃ trees', K9.addRun w trees r = .ok trees' ∧ shape trees' = shape trees := by
  refine ⟨_, ?_, shape_modRow trees r.tree r.row
    (fun R => runLoop (mulE w r.coef) r.w r.w0 (r.first - R.L0) r.n 0 R.L)
    (fun R => runLoop_size _ _ _ _ _ _ _)⟩
  unfold VerifiableInference.Desc.K9.addRun
  simp only [bind, Except.bind, VerifiableInference.Desc.K9.need, h, if_true]
  rfl

/-- **A slot passes** where it is below `ns`. -/
theorem addSlot_ok {w : E} {ns : ℕ} {LS : Array E} {x : ℕ × E} (h : x.1 < ns) :
    ∃ LS', K9.addSlot w ns LS x = .ok LS' := by
  refine ⟨LS.modify x.1 fun v => addE v (mulE w x.2), ?_⟩
  unfold VerifiableInference.Desc.K9.addSlot
  simp only [bind, Except.bind, VerifiableInference.Desc.K9.need, decide_eq_true h, if_true]
  rfl

/-- A fold whose every step passes, under an invariant, passes. -/
theorem foldlM_ok {α β : Type} (f : β → α → Except String β) (J : β → Prop) :
    ∀ (l : List α) (b : β), J b → (∀ b a, J b → a ∈ l → ∃ b', f b a = .ok b' ∧ J b') →
      ∃ b', l.foldlM f b = .ok b' ∧ J b'
  | [], b, hb, _ => ⟨b, rfl, hb⟩
  | a :: l, b, hb, h => by
    obtain ⟨b1, h1, j1⟩ := h b a hb List.mem_cons_self
    obtain ⟨b2, h2, j2⟩ := foldlM_ok f J l b1 j1 fun b a hb ha => h b a hb (List.mem_cons_of_mem _ ha)
    exact ⟨b2, by rw [List.foldlM_cons, h1]; exact h2, j2⟩

/-- A fold that passes passed every step, under an invariant that every passing step keeps. -/
theorem foldlM_steps {α β : Type} (f : β → α → Except String β) (J : β → Prop) (T : β → α → Prop)
    (h : ∀ b a b', J b → f b a = .ok b' → T b a ∧ J b') :
    ∀ (l : List α) (b b' : β), J b → l.foldlM f b = .ok b' → J b' ∧ ∀ a ∈ l, ∃ b, J b ∧ T b a
  | [], b, b', hb, hl => by
    simp only [List.foldlM_nil, pure_ok_iff] at hl
    subst hl
    exact ⟨hb, fun _ ha => absurd ha List.not_mem_nil⟩
  | a :: l, b, b', hb, hl => by
    rw [List.foldlM_cons, bind_ok_iff] at hl
    obtain ⟨b1, h1, h2⟩ := hl
    obtain ⟨t1, j1⟩ := h b a b1 hb h1
    obtain ⟨jc, hc⟩ := foldlM_steps f J T h l b1 b' j1 h2
    refine ⟨jc, fun a' ha' => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨b, hb, t1⟩
    · exact hc a' ha'

/-- An entry that passes was there; the shape is kept. -/
theorem addEntry_step {w : E} {b b' : Array HTree} {a : Ent} (hs : K9.addEntry w b a = .ok b') :
    K9.entryThere b a = true ∧ shape b' = shape b := by
  unfold VerifiableInference.Desc.K9.addEntry at hs
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const] at hs
  obtain ⟨ht, rfl⟩ := hs
  exact ⟨ht, shape_modRow b a.tree a.row _ fun R => by simp⟩

/-- A run that passes fitted its row; the shape is kept. -/
theorem addRun_step {w : E} {b b' : Array HTree} {a : Run2} (hs : K9.addRun w b a = .ok b') :
    K9.runFitsRow b a = true ∧ shape b' = shape b := by
  unfold VerifiableInference.Desc.K9.addRun at hs
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const] at hs
  obtain ⟨ht, rfl⟩ := hs
  exact ⟨ht, shape_modRow b a.tree a.row _ fun R => runLoop_size _ _ _ _ _ _ _⟩

/-- The entries' fold, where it passes: every entry was there (at the start's shape), and the
shape is kept. -/
theorem addEntries_steps {w : E} {t t' : Array HTree} {l : List Ent} (h : l.foldlM (K9.addEntry w) t = .ok t') :
    shape t' = shape t ∧ ∀ x ∈ l, K9.entryThere t x = true := by
  obtain ⟨hs, hc⟩ := foldlM_steps (K9.addEntry w) (fun b => shape b = shape t)
    (fun b x => K9.entryThere b x = true)
    (fun b a b' hb hs => let e := addEntry_step hs; ⟨e.1, e.2.trans hb⟩) l t t' rfl h
  refine ⟨hs, fun x hx => ?_⟩
  obtain ⟨b, hb, hbx⟩ := hc x hx
  exact (entryThere_eq_of_shape hb x).symm.trans hbx

/-- The runs' fold, the same. -/
theorem addRuns_steps {w : E} {t t' : Array HTree} {l : List Run2} (h : l.foldlM (K9.addRun w) t = .ok t') :
    shape t' = shape t ∧ ∀ r ∈ l, K9.runFitsRow t r = true := by
  obtain ⟨hs, hc⟩ := foldlM_steps (K9.addRun w) (fun b => shape b = shape t)
    (fun b r => K9.runFitsRow b r = true)
    (fun b a b' hb hs => let e := addRun_step hs; ⟨e.1, e.2.trans hb⟩) l t t' rfl h
  refine ⟨hs, fun r hr => ?_⟩
  obtain ⟨b, hb, hbr⟩ := hc r hr
  exact (runFitsRow_eq_of_shape hb r).symm.trans hbr

/-- **A claim's form fits the record**: every entry is there, every slot below `ns`, every run fits
its row (upstream's three tests, at the record's arrays). -/
def FormFits (F : Fk) (cl : Cl) : Prop :=
  (∀ x ∈ cl.form.ents.toList, K9.entryThere F.trees x = true) ∧
    (∀ s ∈ cl.form.slots.toList, s.1 < F.ns) ∧ (∀ r ∈ cl.runs.toList, K9.runFitsRow F.trees r = true)

/-- **`addOne`'s tests**: `weightNext`'s and the form's. -/
def ClaimFits (F : Fk) (cl : Cl) : Prop := NextOk F ∧ FormFits F cl

theorem formFits_congr {F G : Fk} {cl : Cl} (hs : shape G.trees = shape F.trees) (hn : G.ns = F.ns)
    (h : FormFits F cl) : FormFits G cl :=
  ⟨fun x hx => (entryThere_eq_of_shape hs x).trans (h.1 x hx), fun s hx => hn ▸ h.2.1 s hx,
    fun r hr => (runFitsRow_eq_of_shape hs r).trans (h.2.2 r hr)⟩

/-- **The tests pass ⇒ `addOne` returns**, keeping the arrays' shape. -/
theorem addOne_ok_of_fits {F : Fk} {cl : Cl} (h : ClaimFits F cl) :
    ∃ G, K9.addOne F cl = .ok G ∧ shape G.trees = shape F.trees ∧ G.ns = F.ns := by
  obtain ⟨hn, he, hsl, hr⟩ := h
  obtain ⟨t1, ht1, s1⟩ := foldlM_ok (K9.addEntry (wOf F cl)) (fun t => shape t = shape F.trees)
    cl.form.ents.toList F.trees rfl fun b a hb ha => by
      obtain ⟨b', hb', sb⟩ := addEntry_ok (w := wOf F cl) ((entryThere_eq_of_shape hb a).trans (he a ha))
      exact ⟨b', hb', sb.trans hb⟩
  obtain ⟨L1, hL1, -⟩ := foldlM_ok (K9.addSlot (wOf F cl) F.ns) (fun _ => True)
    cl.form.slots.toList F.LS trivial fun b a _ ha => by
      obtain ⟨b', hb'⟩ := addSlot_ok (w := wOf F cl) (LS := b) (hsl a ha)
      exact ⟨b', hb', trivial⟩
  obtain ⟨t2, ht2, s2⟩ := foldlM_ok (K9.addRun (wOf F cl)) (fun t => shape t = shape F.trees)
    cl.runs.toList t1 s1 fun b a hb ha => by
      obtain ⟨b', hb', sb⟩ := addRun_ok (w := wOf F cl) ((runFitsRow_eq_of_shape hb a).trans (hr a ha))
      exact ⟨b', hb', sb.trans hb⟩
  rw [Array.foldlM_toList] at ht1 hL1 ht2
  exact ⟨_, (addOne_ok_iff F _ cl).2 ⟨hn, t1, L1, t2, ht1, hL1, ht2, rfl⟩, s2, rfl⟩

/-- **And back: `addOne` returns ⇒ the tests pass** (so `ClaimFits` is exactly upstream's
refusals), and the shape is kept. -/
theorem fits_of_addOne_ok {F G : Fk} {cl : Cl} (h : K9.addOne F cl = .ok G) :
    ClaimFits F cl ∧ shape G.trees = shape F.trees := by
  obtain ⟨hn, t1, L1, t2, ht1, hL1, ht2, rfl⟩ := (addOne_ok_iff F G cl).1 h
  rw [← Array.foldlM_toList] at ht1 hL1 ht2
  obtain ⟨s1, he⟩ := addEntries_steps ht1
  obtain ⟨s2, hr⟩ := addRuns_steps ht2
  obtain ⟨-, hc⟩ := foldlM_steps (K9.addSlot (wOf F cl) F.ns) (fun _ => True)
    (fun _ s => s.1 < F.ns) (fun b a b' _ hs => by
      unfold VerifiableInference.Desc.K9.addSlot at hs
      simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const, decide_eq_true_eq] at hs
      exact ⟨hs.1, trivial⟩)
    _ _ _ trivial hL1
  refine ⟨⟨hn, he, fun s hs => ?_, fun r hr' => (runFitsRow_eq_of_shape s1 r).symm.trans
    (hr r hr')⟩, s2.trans s1⟩
  obtain ⟨-, -, h⟩ := hc s hs
  exact h

/-- **Rows + tests ⇒ upstream's `addOne` returns, and the rows end at its result, read.** -/
theorem addOne_rows_fits {f : Fk} {cl : Cl} (hfit : ClaimFits f cl) (hs : f.LS.size = f.ns)
    (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P)) (h0 : A 0 = readFork f)
    (hr : RowsOk (terms (l0Of f.trees) (wOf f cl) cl) A io) :
    ∃ g, K9.addOne f cl = .ok g ∧ A (terms (l0Of f.trees) (wOf f cl) cl).length = readFork g := by
  obtain ⟨g, hg, -⟩ := addOne_ok_of_fits hfit
  exact ⟨g, hg, addOne_rows hg hs A io h0 hr⟩

/-- **A list's tests**, at the list's first record: the door open, `chi` drawn, the numbers
`nClaim, …, nClaim + len - 1` free in the plan, and every claim's form fits. -/
def ListFits (F : Fk) (cls : List Cl) : Prop :=
  F.doorShutF = false ∧ F.thetaDrawnF = true ∧ F.nClaim + cls.length ≤ F.planClaimsF ∧
    F.kapMapF.size = F.planClaimsF ∧
    (∀ k, k < cls.length → F.kapMapF.getD (F.nClaim + k) true = false) ∧
    ∀ cl ∈ cls, FormFits F cl

theorem getD_set!_ne (a : Array Bool) (i j : ℕ) (v d : Bool) (h : i ≠ j) :
    (a.set! i v).getD j d = a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_ne h]

/-- **The tests pass ⇒ `addList` returns.** -/
theorem addList_ok_of_fits : ∀ (cls : List Cl) (F : Fk), ListFits F cls →
    ∃ G, K9.addList F cls = .ok G
  | [], F, _ => ⟨F, rfl⟩
  | cl :: cls, F, ⟨hd, ht, hn, hsz, hk, hf⟩ => by
    have hnext : NextOk F := ⟨hd, ht, by simp at hn; omega, hsz, by simpa using hk 0 (by simp)⟩
    obtain ⟨G, hG, hsG, hnsG⟩ := addOne_ok_of_fits ⟨hnext, hf cl List.mem_cons_self⟩
    have hrest : ListFits G cls := by
      obtain ⟨-, t1, L1, t2, -, -, -, hGe⟩ := (addOne_ok_iff F G cl).1 hG
      have n1 : G.nClaim = F.nClaim + 1 := by rw [hGe]; rfl
      have p1 : G.planClaimsF = F.planClaimsF := by rw [hGe]; rfl
      have k1 : G.kapMapF = F.kapMapF.set! F.nClaim true := by rw [hGe]; rfl
      have t1 : G.thetaDrawnF = F.thetaDrawnF := by rw [hGe]; rfl
      have d1 : G.doorShutF = F.doorShutF := by rw [hGe]; rfl
      refine ⟨d1.trans hd, t1.trans ht, ?_, ?_, ?_, ?_⟩
      · rw [n1, p1]; simp at hn; omega
      · rw [k1, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz, p1]
      · intro k hk'
        rw [k1, n1, getD_set!_ne _ _ _ _ _ (by omega)]
        have := hk (k + 1) (by simp; omega)
        rwa [show F.nClaim + 1 + k = F.nClaim + (k + 1) by omega]
      · exact fun c hc => formFits_congr hsG hnsG (hf c (List.mem_cons_of_mem _ hc))
    obtain ⟨H, hH⟩ := addList_ok_of_fits cls G hrest
    refine ⟨H, ?_⟩
    unfold VerifiableInference.Desc.K9.addList
    rw [List.foldlM_cons, hG]
    exact hH

/-- **Rows + tests ⇒ upstream's `addList` returns, and the rows end at its result, read.** -/
theorem addList_rows_fits {f : Fk} {cls : List Cl} (hfit : ListFits f cls) (hs : f.LS.size = f.ns)
    (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P)) (h0 : A 0 = readFork f)
    (hr : RowsOk (listTerms (l0Of f.trees) f.theta f.planClaimsF f.nClaim cls) A io) :
    ∃ g, K9.addList f cls = .ok g ∧
      A (listTerms (l0Of f.trees) f.theta f.planClaimsF f.nClaim cls).length = readFork g := by
  obtain ⟨g, hg⟩ := addList_ok_of_fits cls f hfit
  exact ⟨g, hg, addList_rows hg hs A io h0 hr⟩

/-- Powers by a chain of products. -/
theorem pow_chain (θ : Cb.Gl.E) : ∀ (n : ℕ) (W : ℕ → Cb.Gl.E), W 0 = 1 →
    (∀ i < n, W (i + 1) = W i * θ) → W n = θ ^ n
  | 0, W, h0, _ => by simpa using h0
  | n + 1, W, h0, hs => by
    rw [hs n (by omega), pow_chain θ n W h0 (fun i hi => hs i (by omega)), pow_succ]

/-- **The weight rows**: `Mul` rows `W (i+1) = W i · chi` from 1, at a cell that reads as `chi`,
give the claim's weight `wOf f cl` after `expOf f cl` rows. -/
theorem weight_rows (f : Fk) (cl : Cl) (W : ℕ → Ext (F P)) (θc : Ext (F P))
    (hθ : E3.toE θc = readE f.theta) (h0 : E3.toE (W 0) = 1)
    (hs : ∀ i < expOf f cl, mulSpec ⟨W i, θc⟩ (W (i + 1))) :
    E3.toE (W (expOf f cl)) = readE (wOf f cl) := by
  rw [read_wOf, ← hθ]
  exact pow_chain _ _ (fun i => E3.toE (W i)) h0 (fun i hi => hs i hi)

/-- **The run factor row**: `Mul` at cells that read as `w` and `coef` gives `w · coef` (a run's
terms' weight in `runTerms`). -/
theorem kc_cell {a b o : Ext (F P)} {w coef : E} (h : mulSpec ⟨a, b⟩ o) (ha : E3.toE a = readE w)
    (hb : E3.toE b = readE coef) : E3.toE o = readE (mulE w coef) := by
  rw [readE_mul, ← ha, ← hb]
  exact h

/-! ## 4. The test on the sums: `freeSlot` -/

/-- **`freeSlot` in the field**: at canonical words, the test says yes iff every slot below `n`
reads 0 just where it is the merge's slot. -/
theorem freeSlot_read_iff (n : ℕ) (merge : Option ℕ) (f : Fk)
    (hok : ∀ j < n, okE (f.LS.getD j zeroE) = true) :
    K9.freeSlot n merge f = .ok () ↔ ∀ j < n, (readV f.LS j = 0 ↔ merge = some j) := by
  rw [VerifiableInference.Desc.K9L.freeSlot_iff]
  constructor
  · intro h j hj
    exact (OnBytes.Slice.isZeroE_iff _ (hok j hj)).symm.trans (h j hj)
  · intro h j hj
    exact (OnBytes.Slice.isZeroE_iff _ (hok j hj)).trans (h j hj)

/-- The zero test: three constraints. -/
def zeroMain (a : Var Ext (F P)) : Circuit (F P) Unit := do
  a.c0 === 0
  a.c1 === 0
  a.c2 === 0

instance zeroElaborated : ElaboratedCircuit (F P) Ext unit zeroMain := by
  elaborate_circuit

theorem zero_soundness :
    FormalAssertion.Soundness (F P) zeroMain (fun _ => True) (fun a => E3.toE a = 0) := by
  circuit_proof_start [zeroMain]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · simpa [E3.toE] using h0
  · simpa [E3.toE] using h1
  · simpa [E3.toE] using h2

theorem zero_completeness :
    FormalAssertion.Completeness (F P) zeroMain (fun _ => True) (fun a => E3.toE a = 0) := by
  circuit_proof_start [zeroMain]
  have e0 := congrArg Code.Cubic.c0 h_spec
  have e1 := congrArg Code.Cubic.c1 h_spec
  have e2 := congrArg Code.Cubic.c2 h_spec
  simp only [E3.toE, Code.Cubic.zero_c0, Code.Cubic.zero_c1, Code.Cubic.zero_c2] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

/-- **The zero test** (the merge's slot): the element is 0. -/
def ZeroTest : FormalAssertion (F P) Ext where
  main := zeroMain
  Spec a := E3.toE a = 0
  soundness := zero_soundness
  completeness := zero_completeness

/-- The non-zero test: `E3.invMain` (witness the inverse, check `a · c = 1`), with the spec that
`a` is not 0. -/
theorem nonzero_soundness :
    GeneralFormalCircuit.Soundness (Input := Ext) (Output := Ext) (F P) E3.invMain
      (fun _ _ => True) (fun a _ _ => E3.toE a ≠ 0) := by
  circuit_proof_start [E3.invMain, E3.mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  intro hz
  have hm : E3.toE ⟨input_c0, input_c1, input_c2⟩ *
      E3.toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ = 1 := by
    apply Code.Cubic.ext
    · simp only [E3.toE, Code.Cubic.mul_c0, Code.Cubic.one_c0]; exact h0
    · simp only [E3.toE, Code.Cubic.mul_c1, Code.Cubic.one_c1]; exact h1
    · simp only [E3.toE, Code.Cubic.mul_c2, Code.Cubic.one_c2]; exact h2
  rw [hz, zero_mul] at hm
  exact zero_ne_one hm

theorem nonzero_completeness :
    GeneralFormalCircuit.Completeness (Input := Ext) (Output := Ext) (F P) E3.invMain
      (fun a _ _ => E3.toE a ≠ 0) (fun _ _ _ => True) := by
  intro i₀ env a_var hw a ha hnz
  exact ⟨E3.inv_completeness i₀ env a_var hw a ha hnz, trivial⟩

/-- **The non-zero test** (every other slot): the element is not 0 (three witnessed cells). -/
def NonzeroTest : GeneralFormalCircuit (F P) Ext Ext where
  main := E3.invMain
  elaborated := E3.invElaborated
  Spec a _ _ := E3.toE a ≠ 0
  ProverAssumptions a _ _ := E3.toE a ≠ 0
  ProverSpec _ _ _ := True
  soundness := nonzero_soundness
  completeness := nonzero_completeness

/-- **The slot tests against upstream's `freeSlot`**: for every slot `j` below `n`, a cell that
reads as its coefficient passes the zero test at the merge's slot and the non-zero test elsewhere;
then upstream's `freeSlot n merge f` says yes (at canonical words). -/
theorem freeSlot_rows (n : ℕ) (merge : Option ℕ) (f : Fk)
    (hok : ∀ j < n, okE (f.LS.getD j zeroE) = true) (c : ℕ → Ext (F P))
    (hc : ∀ j < n, E3.toE (c j) = readV f.LS j)
    (ht : ∀ j < n, if merge = some j then E3.toE (c j) = 0 else E3.toE (c j) ≠ 0) :
    K9.freeSlot n merge f = .ok () := by
  rw [freeSlot_read_iff n merge f hok]
  intro j hj
  have h := ht j hj
  rw [hc j hj] at h
  by_cases hm : merge = some j
  · rw [if_pos hm] at h; exact ⟨fun _ => hm, fun _ => h⟩
  · rw [if_neg hm] at h; exact ⟨fun h' => absurd h' h, fun h' => absurd h' hm⟩

/-- **Canonical words pass upstream's word test** (`canonE → okE`): every word below `p`. -/
theorem okE_of_canonE {e : E} (h : FlashVerify.Log.canonE e) : okE e = true := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [FlashVerify.Lane.Batch.P_eq] at h0 h1 h2
  simp only [OnBytes.okE, OnBytes.okF, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    OnBytes.toNat_pW]
  exact ⟨⟨h0, h1⟩, h2⟩

/-- `freeSlot_rows` at canonical coefficients (as every sum upstream's field operations return
is, `Codec.lean`'s `canonE_addE` etc.). -/
theorem freeSlot_rows_canon (n : ℕ) (merge : Option ℕ) (f : Fk)
    (hcan : ∀ j < n, FlashVerify.Log.canonE (f.LS.getD j zeroE)) (c : ℕ → Ext (F P))
    (hc : ∀ j < n, E3.toE (c j) = readV f.LS j)
    (ht : ∀ j < n, if merge = some j then E3.toE (c j) = 0 else E3.toE (c j) ≠ 0) :
    K9.freeSlot n merge f = .ok () :=
  freeSlot_rows n merge f (fun j hj => okE_of_canonE (hcan j hj)) c hc ht

/-- **And back**: where upstream's `freeSlot` says yes, cells that read as the coefficients meet
the slot tests (the tests' prover assumptions). -/
theorem freeSlot_complete (n : ℕ) (merge : Option ℕ) (f : Fk)
    (hok : ∀ j < n, okE (f.LS.getD j zeroE) = true) (c : ℕ → Ext (F P))
    (hc : ∀ j < n, E3.toE (c j) = readV f.LS j) (h : K9.freeSlot n merge f = .ok ()) :
    ∀ j < n, if merge = some j then E3.toE (c j) = 0 else E3.toE (c j) ≠ 0 := by
  rw [freeSlot_read_iff n merge f hok] at h
  intro j hj
  rw [hc j hj]
  by_cases hm : merge = some j
  · rw [if_pos hm]; exact (h j hj).2 hm
  · rw [if_neg hm]; exact fun h0 => hm ((h j hj).1 h0)

end FlashVerify.Lane.Batch.K9Sums
