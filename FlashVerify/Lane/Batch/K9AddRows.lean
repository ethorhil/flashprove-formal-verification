import FlashVerify.Lane.Batch.K9Sums

/-!
# K9-3 for Lookup's `BatchRows`: an ordered, routed relation `Adds`, sound and complete for `addList`

Lookup's K8-7 (`FlashVerify.Lane.Lookup.K8Claims.BatchRows`, branch `lane/lookup`, not on main yet)
asks Batch for `Adds : Fork → List Claim → Fork → Prop` with `Adds f cs g ↔ K9.addList f cs = .ok g`
(the two fields `sound`, `complete`), built from Batch's row gadgets. When `lane/lookup` reaches main
the instance is `⟨Adds, adds_sound, adds_complete⟩` (or `batchRows_fields`).

**What `Adds f cs g` contains** (five fields, all from `K9Sums.lean`):
* `fits` — **the guards**: for a non-empty list, `ListFits f cs` (door open, `chi` drawn, the numbers
  `nClaim … nClaim + len - 1` free and marked in the plan, every entry there, every slot below `ns`,
  every run fits its row), all at the list's first record. The empty list has no guard (upstream's
  `addList f []` always returns `f`; Lookup's empty suffix needs this).
* `words` — **the state effects, as words**: `g = listWords f cs`, the record with each claim's
  number counted and marked (`nextFork`) and its weight times each entry / slot / constant / run
  laid into `trees`, `LS`, `c0` with upstream's own word operations (`addE`, `mulE`, `runLoop`),
  with no test. This field is needed: `readFork` reads only the sums, in the field, so it forgets the
  rest of the record (`kapMapF`, `nClaim`, the arrays' names, kinds, row coefficients, …) and a word's
  non-canonical spelling; `Moves` covers the counters but not those. So the frame is the whole
  record, stated word by word.
* `rows` — **the `E3.MAdd` chain** over `listTerms` (one row per term, claim `k` at the weight of
  number `nClaim + k`; the terms carry the routed addresses `slot j`, `ent t r (idx - L0)`, `const`),
  starting at `readFork f` and ending at `readFork g`; stated where `f.LS.size = f.ns` (`addList_reads`
  needs it; `adds_slots` shows `addList` keeps it, so a chain `f → p → g` composes).
* `weights` — **the powers**: an `E3.Mul` chain `W (i+1) = W i · chi` from 1, at a cell reading
  `chi`, up to the largest exponent of the list (`wTop`); `adds_weight`: claim `k`'s weight reads as
  `W (expAt …)`.
* `runs` — **the run factors**: one `E3.Mul` row per run at cells reading the claim's weight and the
  run's `coef` (by `K9Sums.kc_cell` its output reads as the run terms' weight `mulE w coef`).

**Theorems.** `adds_sound`, `adds_complete` (exactly `BatchRows`'s field types), `batchRows_fields`
(the triple), `adds_append` / `adds_split` (composition and its converse), `adds_slots`,
`adds_moves`, `adds_weight`, `addList_word` (upstream's `addList` returns `listWords`),
`listFits_of_addList` (and back: `addList` returns ⇒ the guards hold).

**Still not a circuit.** The guards (`NextOk`, `entryThere`, the slot bound, `runFitsRow`) are Props
on the record; their cells (range checks, the row-shape lookup) are K9-C's. The rows are cell
predicates (`maddSpec`/`mulSpec` at cells), not yet laid out in a chunk; the accumulators `A i` are
readings, not logs or blobs (K9-C). `words` is a word-level equation, not a constraint.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false

namespace FlashVerify.Lane.Batch.K9AddRows

open OnBytes.Model
open OnBytes (E addE mulE powE zeroE isZeroE)
open VerifiableInference.Desc
open OnBytes.Slice (readE readV readE_pow)
open FlashVerify.Lane.Batch.K9Sums
open FlashVerify.E3 (P Ext Triple Pair maddSpec mulSpec)

/-! ## 1. The words: upstream's sums, without the tests -/

/-- `addEntry` without its test. -/
def entWord (w : E) (trees : Array HTree) (x : Ent) : Array HTree :=
  trees.modify x.tree fun X =>
    { X with rows := X.rows.modify x.row fun r =>
      { r with L := r.L.modify (x.idx - r.L0) fun v => addE v (mulE w x.coef) } }

/-- `addSlot` without its test. -/
def slotWord (w : E) (LS : Array E) (x : ℕ × E) : Array E :=
  LS.modify x.1 fun v => addE v (mulE w x.2)

/-- `addRun` without its test. -/
def runWord (w : E) (trees : Array HTree) (r : Run2) : Array HTree :=
  trees.modify r.tree fun X =>
    { X with rows := X.rows.modify r.row fun R =>
      { R with L := runLoop (mulE w r.coef) r.w r.w0 (r.first - R.L0) r.n 0 R.L } }

/-- **One claim's state effect**: the number counted and marked, the sums laid in. -/
def oneWords (f : Fk) (cl : Cl) : Fk :=
  { nextFork f with
    trees := cl.runs.foldl (runWord (wOf f cl)) (cl.form.ents.foldl (entWord (wOf f cl)) f.trees)
    LS := cl.form.slots.foldl (slotWord (wOf f cl)) f.LS
    c0 := addE f.c0 (mulE (wOf f cl) cl.form.const) }

/-- **A list's state effect**, in order. -/
def listWords (f : Fk) (cs : List Cl) : Fk := cs.foldl oneWords f

theorem foldlM_eq_foldl {α β : Type} (m : β → α → Except String β) (g : β → α → β)
    (hg : ∀ b a b', m b a = .ok b' → b' = g b a) :
    ∀ (l : List α) (b b' : β), l.foldlM m b = .ok b' → b' = l.foldl g b
  | [], b, b', h => by
    simp only [List.foldlM_nil, pure_ok_iff] at h
    simp [h]
  | a :: l, b, b', h => by
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨b1, h1, h2⟩ := h
    rw [List.foldl_cons, ← hg b a b1 h1]
    exact foldlM_eq_foldl m g hg l b1 b' h2

theorem addEntry_word {w : E} {b b' : Array HTree} {a : Ent} (h : K9.addEntry w b a = .ok b') :
    b' = entWord w b a := by
  unfold VerifiableInference.Desc.K9.addEntry at h
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const] at h
  exact h.2

theorem addSlot_word {w : E} {ns : ℕ} {b b' : Array E} {a : ℕ × E}
    (h : K9.addSlot w ns b a = .ok b') : b' = slotWord w b a := by
  unfold VerifiableInference.Desc.K9.addSlot at h
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const] at h
  exact h.2

theorem addRun_word {w : E} {b b' : Array HTree} {a : Run2} (h : K9.addRun w b a = .ok b') :
    b' = runWord w b a := by
  unfold VerifiableInference.Desc.K9.addRun at h
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const] at h
  exact h.2

/-- **Upstream's `addOne` returns `oneWords`.** -/
theorem addOne_word {f g : Fk} {cl : Cl} (h : K9.addOne f cl = .ok g) : g = oneWords f cl := by
  obtain ⟨-, t1, L1, t2, ht1, hL1, ht2, rfl⟩ := (addOne_ok_iff f g cl).1 h
  rw [← Array.foldlM_toList] at ht1 hL1 ht2
  have e1 := foldlM_eq_foldl _ (entWord (wOf f cl)) (fun _ _ _ => addEntry_word) _ _ _ ht1
  have e2 := foldlM_eq_foldl _ (slotWord (wOf f cl)) (fun _ _ _ => addSlot_word) _ _ _ hL1
  have e3 := foldlM_eq_foldl _ (runWord (wOf f cl)) (fun _ _ _ => addRun_word) _ _ _ ht2
  subst e1 e2 e3
  simp only [oneWords, Array.foldl_toList]

/-- **Upstream's `addList` returns `listWords`.** -/
theorem addList_word (cs : List Cl) (f g : Fk) (h : K9.addList f cs = .ok g) :
    g = listWords f cs := by
  unfold VerifiableInference.Desc.K9.addList at h
  exact foldlM_eq_foldl _ oneWords (fun _ _ _ => addOne_word) cs f g h

theorem listWords_moves : ∀ (cs : List Cl) (f : Fk),
    (listWords f cs).nClaim = f.nClaim + cs.length ∧ (listWords f cs).ns = f.ns ∧
      (listWords f cs).theta = f.theta ∧ (listWords f cs).planClaimsF = f.planClaimsF
  | [], f => ⟨rfl, rfl, rfl, rfl⟩
  | cl :: cls, f => by
    obtain ⟨h1, h2, h3, h4⟩ := listWords_moves cls (oneWords f cl)
    refine ⟨?_, h2, h3, h4⟩
    show (listWords (oneWords f cl) cls).nClaim = _
    rw [h1]
    show f.nClaim + 1 + cls.length = _
    simp only [List.length_cons]
    omega

/-! ## 2. The guards: `addList` returns ⇒ `ListFits` -/

theorem listFits_cons {f f1 : Fk} {cl : Cl} {cls : List Cl} (hg : K9.addOne f cl = .ok f1)
    (hrest : cls ≠ [] → ListFits f1 cls) : ListFits f (cl :: cls) := by
  obtain ⟨⟨hn, hform⟩, hsh⟩ := fits_of_addOne_ok hg
  have hw := addOne_word hg
  subst hw
  obtain ⟨hd, ht, hlt, hsz, hk⟩ := hn
  refine ⟨hd, ht, ?_, hsz, ?_, ?_⟩
  · by_cases hc : cls = []
    · subst hc; simpa using hlt
    · have := (hrest hc).2.2.1
      change f.nClaim + 1 + cls.length ≤ f.planClaimsF at this
      simp only [List.length_cons]
      omega
  · intro k hk'
    cases k with
    | zero => simpa using hk
    | succ k =>
      have hc : cls ≠ [] := by
        intro hc; subst hc; simp at hk'
      have := (hrest hc).2.2.2.2.1 k (by simp at hk'; omega)
      change (f.kapMapF.set! f.nClaim true).getD (f.nClaim + 1 + k) true = false at this
      rw [getD_set!_ne _ _ _ _ _ (by omega)] at this
      rwa [show f.nClaim + (k + 1) = f.nClaim + 1 + k by omega]
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact hform
    · have hne : cls ≠ [] := List.ne_nil_of_mem hc'
      exact formFits_congr hsh.symm rfl ((hrest hne).2.2.2.2.2 c hc')

/-- **And back: `addList` returns ⇒ the guards hold** (for a non-empty list). -/
theorem listFits_of_addList : ∀ (cs : List Cl) (f g : Fk), K9.addList f cs = .ok g →
    cs ≠ [] → ListFits f cs
  | [], _, _, _, hne => absurd rfl hne
  | cl :: cls, f, g, h, _ => by
    unfold VerifiableInference.Desc.K9.addList at h
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨f1, h1, h2⟩ := h
    exact listFits_cons h1 (listFits_of_addList cls f1 g h2)

/-! ## 3. The rows -/

/-- Three cells spelling an element of E. -/
def cell (v : Cb.Gl.E) : Ext (F P) := ⟨v.c0, v.c1, v.c2⟩

theorem toE_cell (v : Cb.Gl.E) : E3.toE (cell v) = v := rfl

/-- **A chain of `MAdd` rows exists for any terms**, from any reading, ending at their fold. -/
theorem rows_exist : ∀ (ts : List Term) (A0 : Key → Cb.Gl.E),
    ∃ (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P)),
      A 0 = A0 ∧ RowsOk ts A io ∧ A ts.length = ts.foldl apply A0
  | [], A0 => ⟨fun _ => A0, fun _ => (⟨cell 0, cell 0, cell 0⟩, cell 0), rfl,
      fun i hi => absurd hi (by simp), rfl⟩
  | t :: ts, A0 => by
    obtain ⟨A, io, h0, hr, hl⟩ := rows_exist ts (apply A0 t)
    refine ⟨fun | 0 => A0 | i + 1 => A i,
      fun | 0 => (⟨cell (A0 t.1), cell (readE t.2.1), cell (readE t.2.2)⟩, cell (apply A0 t t.1))
          | i + 1 => io i, rfl, ?_, hl⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨⟨?_, rfl, rfl, rfl⟩, ?_⟩
      · show apply A0 t t.1 = A0 t.1 + readE t.2.1 * readE t.2.2
        simp [apply]
      · show A 0 = Function.update A0 t.1 (apply A0 t t.1)
        rw [h0]
        simp [apply]
    | succ i =>
      have := hr i (by simp at hi; omega)
      simpa only [List.getElem_cons_succ] using this

/-- The rows of a list: an `MAdd` chain over its terms from `readFork f` to `readFork g`. -/
def Rows (f : Fk) (cs : List Cl) (g : Fk) : Prop :=
  f.LS.size = f.ns → ∃ (A : ℕ → Key → Cb.Gl.E) (io : ℕ → Triple (F P) × Ext (F P)),
    A 0 = readFork f ∧ RowsOk (listTerms (l0Of f.trees) f.theta f.planClaimsF f.nClaim cs) A io ∧
      A (listTerms (l0Of f.trees) f.theta f.planClaimsF f.nClaim cs).length = readFork g

/-- The exponent of claim number `c`'s weight (`expOf` at a number). -/
def expAt (plan c : ℕ) (cl : Cl) : ℕ :=
  match cl.eqFirst with
  | none => c
  | some first => plan + first

/-- The largest exponent of a list's weights. -/
def wTop (plan : ℕ) : ℕ → List Cl → ℕ
  | _, [] => 0
  | c, cl :: cls => max (expAt plan c cl) (wTop plan (c + 1) cls)

theorem expAt_le (plan : ℕ) : ∀ (cs : List Cl) (c k : ℕ) (hk : k < cs.length),
    expAt plan (c + k) cs[k] ≤ wTop plan c cs
  | [], _, _, hk => absurd hk (by simp)
  | cl :: cls, c, 0, _ => by simp [wTop]
  | cl :: cls, c, k + 1, hk => by
    have := expAt_le plan cls (c + 1) k (by simp at hk; omega)
    rw [show c + 1 + k = c + (k + 1) by omega] at this
    simp only [wTop, List.getElem_cons_succ]
    exact le_max_of_le_right this

theorem read_wAt (θ : E) (plan c : ℕ) (cl : Cl) :
    readE (wAt θ plan c cl) = readE θ ^ expAt plan c cl := by
  unfold wAt expAt
  cases cl.eqFirst <;> simp [readE_pow]

/-- The powers: a `Mul` chain from 1 at a cell reading `chi`, up to the list's largest exponent. -/
def Weights (f : Fk) (cs : List Cl) : Prop :=
  ∃ (θc : Ext (F P)) (W : ℕ → Ext (F P)), E3.toE θc = readE f.theta ∧ E3.toE (W 0) = 1 ∧
    ∀ i < wTop f.planClaimsF f.nClaim cs, mulSpec ⟨W i, θc⟩ (W (i + 1))

/-- The run factors: one `Mul` row per run of claim `k`, at cells reading its weight and `coef`. -/
def RunRows (f : Fk) (cs : List Cl) : Prop :=
  ∀ (k : ℕ) (hk : k < cs.length), ∀ r ∈ cs[k].runs.toList, ∃ (a b o : Ext (F P)),
    mulSpec ⟨a, b⟩ o ∧ E3.toE a = readE (wAt f.theta f.planClaimsF (f.nClaim + k) cs[k]) ∧
      E3.toE b = readE r.coef

/-! ## 4. `Adds` -/

/-- **The ordered, routed dense update** of Lookup's `BatchRows`: guards, state effect (words),
the `MAdd` chain over the routed terms, the powers' `Mul` chain, the run factors' `Mul` rows. -/
structure Adds (f : Fk) (cs : List Cl) (g : Fk) : Prop where
  fits : cs ≠ [] → ListFits f cs
  words : g = listWords f cs
  rows : Rows f cs g
  weights : Weights f cs
  runs : RunRows f cs

/-- **Sound**: `Adds` ⇒ upstream's `addList` returns `g`. -/
theorem adds_sound {f : Fk} {cs : List Cl} {g : Fk} (h : Adds f cs g) :
    VerifiableInference.Desc.K9.addList f cs = .ok g := by
  rw [h.words]
  cases cs with
  | nil => rfl
  | cons cl cls =>
    obtain ⟨g', hg'⟩ := addList_ok_of_fits _ f (h.fits (List.cons_ne_nil _ _))
    rw [hg']
    exact congrArg _ (addList_word _ f g' hg')

/-- **Complete**: upstream's `addList` returns `g` ⇒ `Adds` (every row and cell exists). -/
theorem adds_complete {f : Fk} {cs : List Cl} {g : Fk}
    (h : VerifiableInference.Desc.K9.addList f cs = .ok g) : Adds f cs g where
  fits := listFits_of_addList cs f g h
  words := addList_word cs f g h
  rows := fun hs => by
    obtain ⟨A, io, h0, hr, hl⟩ :=
      rows_exist (listTerms (l0Of f.trees) f.theta f.planClaimsF f.nClaim cs) (readFork f)
    exact ⟨A, io, h0, hr, hl.trans (addList_reads cs f g h hs).1.symm⟩
  weights := ⟨cell (readE f.theta), fun i => cell (readE f.theta ^ i), rfl,
    show readE f.theta ^ 0 = 1 from pow_zero _,
    fun i _ => show readE f.theta ^ (i + 1) = readE f.theta ^ i * readE f.theta from pow_succ _ _⟩
  runs := fun k _ r _ =>
    ⟨cell (readE (wAt f.theta f.planClaimsF (f.nClaim + k) _)), cell (readE r.coef),
      cell (readE (wAt f.theta f.planClaimsF (f.nClaim + k) _) * readE r.coef), rfl, rfl, rfl⟩

/-- **The three fields of Lookup's `BatchRows`**, ready for the anonymous constructor:
`⟨batchRows_fields.1, batchRows_fields.2.1, batchRows_fields.2.2⟩`. -/
def batchRows_fields : PSigma fun (R : Fk → List Cl → Fk → Prop) =>
    (∀ {f cs g}, R f cs g → VerifiableInference.Desc.K9.addList f cs = .ok g) ∧
      (∀ {f cs g}, VerifiableInference.Desc.K9.addList f cs = .ok g → R f cs g) :=
  ⟨Adds, adds_sound, adds_complete⟩

/-! ## 5. Composition and what is kept -/

theorem addList_append (f : Fk) (xs ys : List Cl) :
    VerifiableInference.Desc.K9.addList f (xs ++ ys) =
      (VerifiableInference.Desc.K9.addList f xs).bind
        (fun p => VerifiableInference.Desc.K9.addList p ys) := by
  unfold VerifiableInference.Desc.K9.addList
  rw [List.foldlM_append]
  rfl

/-- **Adds compose** (any start record). -/
theorem adds_append {f p g : Fk} {xs ys : List Cl} (hx : Adds f xs p) (hy : Adds p ys g) :
    Adds f (xs ++ ys) g := by
  apply adds_complete
  rw [addList_append, adds_sound hx]
  exact adds_sound hy

/-- **And split**: an adding of `xs ++ ys` passes a record between the two. -/
theorem adds_split {f g : Fk} {xs ys : List Cl} (h : Adds f (xs ++ ys) g) :
    ∃ p, Adds f xs p ∧ Adds p ys g := by
  have h' := adds_sound h
  rw [addList_append] at h'
  cases hp : VerifiableInference.Desc.K9.addList f xs with
  | error e => simp [hp, Except.bind] at h'
  | ok p =>
    have hs : VerifiableInference.Desc.K9.addList p ys = .ok g := by
      simpa only [hp, Except.bind] using h'
    exact ⟨p, adds_complete hp, adds_complete hs⟩

/-- **The rows' premise is kept**: slots as many as `ns` before ⇒ after. -/
theorem adds_slots {f g : Fk} {cs : List Cl} (h : Adds f cs g) (hs : f.LS.size = f.ns) :
    g.LS.size = g.ns :=
  (addList_reads cs f g (adds_sound h) hs).2.2.1

/-- What the adding moves: the count by the list's length; `ns`, `chi`, the plan kept. -/
theorem adds_moves {f g : Fk} {cs : List Cl} (h : Adds f cs g) :
    g.nClaim = f.nClaim + cs.length ∧ g.ns = f.ns ∧ g.theta = f.theta ∧
      g.planClaimsF = f.planClaimsF := by
  rw [h.words]
  exact listWords_moves cs f

/-- **The weights from the powers' chain**: claim `k`'s weight reads as `W (expAt …)`. -/
theorem adds_weight {f g : Fk} {cs : List Cl} (h : Adds f cs g) :
    ∃ (θc : Ext (F P)) (W : ℕ → Ext (F P)), E3.toE θc = readE f.theta ∧
      ∀ (k : ℕ) (hk : k < cs.length),
        E3.toE (W (expAt f.planClaimsF (f.nClaim + k) cs[k])) =
          readE (wAt f.theta f.planClaimsF (f.nClaim + k) cs[k]) := by
  obtain ⟨θc, W, hθ, h0, hs⟩ := h.weights
  refine ⟨θc, W, hθ, fun k hk => ?_⟩
  have hle := expAt_le f.planClaimsF cs f.nClaim k hk
  rw [read_wAt, ← hθ]
  exact pow_chain _ _ (fun i => E3.toE (W i)) h0 (fun i hi => hs i (by omega))

end FlashVerify.Lane.Batch.K9AddRows
