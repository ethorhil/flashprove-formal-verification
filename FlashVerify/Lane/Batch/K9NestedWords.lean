import FlashVerify.Lane.Batch.K9WordEffects
import FlashVerify.Lane.Batch.K9GuardAdds
import FlashVerify.Lane.Batch.K9SourceViews
import FlashVerify.Lane.Batch.K9RunZero

/-!
Physical word-row programs. Each step decodes its output from constrained word cells and
reuses the input's metadata. Intermediate arrays are outputs of the preceding step, not
equalities to an upstream semantic trace. Source equalities below are exact word readings;
`K9PhysicalSources` supplies their authenticated reader interface.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9NestedWords

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext)
open OnBytes (E addE mulE zeroE isZeroE)
open OnBytes.Model
open VerifiableInference.Desc (Claim)
open K9WordRows

/-- A physical dense update, including all unchanged coordinates. Empty arrays have an
empty family of constraints; a nonempty array is exactly `updateC n`. -/
structure Update (old : Array E) (address : Nat) (weight coefficient : E) where
  n : Nat
  bound : n ≤ P
  input : UpdateIn n (F P)
  output : Vector (Ext (F P)) n
  source : words input.words = old
  address_source : input.address.val = address
  weight_source : K9Batch.eOf input.weight = weight
  coefficient_source : K9Batch.eOf input.coefficient = coefficient
  spec : UpdateSpec input output

def Update.result {old : Array E} {a : Nat} {w c : E} (u : Update old a w c) : Array E :=
  words u.output

theorem Update.exact {old : Array E} {a : Nat} {w c : E} (u : Update old a w c) :
    u.result = old.modify a (fun v => addE v (mulE w c)) := by
  rw [Update.result, update_words u.bound u.spec, u.source, u.address_source,
    u.weight_source, u.coefficient_source]

/-- Replacing a selected object depends only on the object actually stored there. -/
theorem modify_at {A : Type} {xs : Array A} {i : Nat} {a : A}
    (ha : xs[i]? = some a) (f g : A → A) (h : f a = g a) :
    xs.modify i f = xs.modify i g := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 ha
  apply Array.ext
  · simp
  · intro j hj hj'
    simp only [Array.getElem_modify]
    split
    · rename_i he
      subst j
      exact h
    · rfl

structure Entry (trees : Array HTree) (w : E) (a : Ent) where
  tree : HTree
  row : HRow
  tree_source : trees[a.tree]? = some tree
  row_source : tree.rows[a.row]? = some row
  update : Update row.L (a.idx - row.L0) w a.coef

def Entry.result {trees : Array HTree} {w : E} {a : Ent} (r : Entry trees w a) : Array HTree :=
  trees.modify a.tree fun X =>
    { X with rows := X.rows.modify a.row fun R => { R with L := r.update.result } }

theorem Entry.exact {trees : Array HTree} {w : E} {a : Ent} (r : Entry trees w a) :
    r.result = K9AddRows.entWord w trees a := by
  apply modify_at r.tree_source
  apply congrArg (fun rows : Array HRow => ({ r.tree with rows := rows } : HTree))
  apply modify_at r.row_source
  exact congrArg (fun L : Array E => ({ r.row with L := L } : HRow)) r.update.exact

/-- Ordered entry outputs, with nested tree/row metadata forwarded by construction. -/
inductive Entries (w : E) : Array HTree → List Ent → Type
  | nil (trees) : Entries w trees []
  | cons {trees a as} (row : Entry trees w a)
      (rest : Entries w row.result as) : Entries w trees (a :: as)

def Entries.result {w : E} {trees : Array HTree} {as : List Ent} :
    Entries w trees as → Array HTree
  | .nil trees => trees
  | .cons _ rest => rest.result

theorem Entries.exact {w : E} {trees : Array HTree} {as : List Ent} (r : Entries w trees as) :
    r.result = as.foldl (K9AddRows.entWord w) trees := by
  induction r with
  | nil => rfl
  | cons row rest ih =>
    change rest.result = _
    rw [ih, List.foldl_cons, row.exact]

/-- The run loop's actual zero-word branch is kept, rather than silently canonicalizing an
unchanged word. A skipped word is an authenticated source value; all other steps use updateC. -/
inductive RunLoop (kc : E) (weights : Array E) (w0 first : Nat) :
    Nat → Nat → Array E → Type
  | nil (i L) : RunLoop kc weights w0 first 0 i L
  | skip {count i L} (zero : K9RunZero.Checked (weights.getD (w0 + i) zeroE) true)
      (rest : RunLoop kc weights w0 first count (i + 1) L) :
      RunLoop kc weights w0 first (count + 1) i L
  | step {count i L} (nonzero : K9RunZero.Checked (weights.getD (w0 + i) zeroE) false)
      (row : Update L (first + i) kc (weights.getD (w0 + i) zeroE))
      (rest : RunLoop kc weights w0 first count (i + 1) row.result) :
      RunLoop kc weights w0 first (count + 1) i L

def RunLoop.result {kc : E} {weights : Array E} {w0 first count i : Nat} {L : Array E} :
    RunLoop kc weights w0 first count i L → Array E
  | .nil _ L => L
  | .skip _ rest => rest.result
  | .step _ _ rest => rest.result

theorem RunLoop.exact {kc : E} {weights : Array E} {w0 first count i : Nat} {L : Array E}
    (r : RunLoop kc weights w0 first count i L) :
    r.result = OnBytes.Model.runLoop kc weights w0 first count i L := by
  induction r with
  | nil => rfl
  | skip hz rest ih =>
    simpa only [RunLoop.result, OnBytes.Model.runLoop, hz.exact, ↓reduceIte] using ih
  | step hn row rest ih =>
    simpa only [RunLoop.result, OnBytes.Model.runLoop, hn.exact, Bool.false_eq_true,
      ↓reduceIte, row.exact] using ih

structure Run (trees : Array HTree) (w : E) (a : Run2) where
  tree : HTree
  row : HRow
  tree_source : trees[a.tree]? = some tree
  row_source : tree.rows[a.row]? = some row
  factor_input : E3.Pair (F P)
  factor : Ext (F P)
  weight_source : K9Batch.eOf factor_input.a = w
  coefficient_source : K9Batch.eOf factor_input.b = a.coef
  factor_spec : E3.mulSpec factor_input factor
  loop : RunLoop (K9Batch.eOf factor) a.w a.w0 (a.first - row.L0) a.n 0 row.L

def Run.result {trees : Array HTree} {w : E} {a : Run2} (r : Run trees w a) : Array HTree :=
  trees.modify a.tree fun X =>
    { X with rows := X.rows.modify a.row fun R => { R with L := r.loop.result } }

theorem Run.exact {trees : Array HTree} {w : E} {a : Run2} (r : Run trees w a) :
    r.result = K9AddRows.runWord w trees a := by
  have hf := K9WordEffects.run_factor_words r.factor_spec r.weight_source r.coefficient_source
  apply modify_at r.tree_source
  apply congrArg (fun rows : Array HRow => ({ r.tree with rows := rows } : HTree))
  apply modify_at r.row_source
  apply congrArg (fun L : Array E => ({ r.row with L := L } : HRow))
  rw [RunLoop.exact, hf]

inductive Runs (w : E) : Array HTree → List Run2 → Type
  | nil (trees) : Runs w trees []
  | cons {trees a as} (row : Run trees w a)
      (rest : Runs w row.result as) : Runs w trees (a :: as)

def Runs.result {w : E} {trees : Array HTree} {as : List Run2} : Runs w trees as → Array HTree
  | .nil trees => trees
  | .cons _ rest => rest.result

theorem Runs.exact {w : E} {trees : Array HTree} {as : List Run2} (r : Runs w trees as) :
    r.result = as.foldl (K9AddRows.runWord w) trees := by
  induction r with
  | nil => rfl
  | cons row rest ih =>
    change rest.result = _
    rw [ih, List.foldl_cons, row.exact]

inductive Slots (w : E) : Array E → List (Nat × E) → Type
  | nil (L) : Slots w L []
  | cons {L a as} (row : Update L a.1 w a.2)
      (rest : Slots w row.result as) : Slots w L (a :: as)

def Slots.result {w : E} {L : Array E} {as : List (Nat × E)} : Slots w L as → Array E
  | .nil L => L
  | .cons _ rest => rest.result

theorem Slots.exact {w : E} {L : Array E} {as : List (Nat × E)} (r : Slots w L as) :
    r.result = as.foldl (K9AddRows.slotWord w) L := by
  induction r with
  | nil => rfl
  | cons row rest ih =>
    change rest.result = _
    rw [ih, List.foldl_cons, row.exact]
    rfl

/-- One claim's cells and row Specs. The output fork is reconstructed below, so the full
unchanged frame is not a proposition supplied by the prover. `guards` uses the exact same
input fork; `weight_spec` is the physical power chain. -/
structure One (f : Fork) (cl : Claim) where
  guards : K9GuardAdds.ClaimRows f cl
  theta : Ext (F P)
  powers : Nat → Ext (F P)
  theta_source : E3.toE theta = OnBytes.Slice.readE f.theta
  power_zero : E3.toE (powers 0) = 1
  power_spec : ∀ i < K9Sums.expOf f cl, E3.mulSpec ⟨powers i, theta⟩ (powers (i + 1))
  entries : Entries (K9Batch.eOf (powers (K9Sums.expOf f cl))) f.trees cl.form.ents.toList
  runs : Runs (K9Batch.eOf (powers (K9Sums.expOf f cl))) entries.result cl.runs.toList
  slots : Slots (K9Batch.eOf (powers (K9Sums.expOf f cl))) f.LS cl.form.slots.toList
  constant_input : CellIn (F P)
  constant_output : Ext (F P)
  constant_source : K9Batch.eOf constant_input.old = f.c0
  constant_weight : constant_input.weight = powers (K9Sums.expOf f cl)
  constant_coef : K9Batch.eOf constant_input.coefficient = cl.form.const
  constant_address : constant_input.address = constant_input.key
  constant_spec : CellSpec constant_input constant_output
  next : K9GuardRows.NextCells (F P)
  next_source : K9GuardRows.NextTie next f
  next_spec : K9GuardRows.NextSpec next
  marks : Update (f.kapMapF.map K9WordEffects.markWord) f.nClaim OnBytes.oneE OnBytes.oneE

def decodeMarks (words : Array E) : Array Bool := words.map fun e => !isZeroE e

def One.result {f : Fork} {cl : Claim} (r : One f cl) : Fork :=
  { f with
    trees := r.runs.result
    LS := r.slots.result
    c0 := K9Batch.eOf r.constant_output
    nClaim := (r.next.number + 1).val
    kapMapF := decodeMarks r.marks.result }

/-- Every fork field outside the five mutable fields is copied, without a frame premise. -/
def frame (f : Fork) : Fork :=
  { f with
    trees := #[]
    LS := #[]
    c0 := zeroE
    nClaim := 0
    kapMapF := #[] }

theorem One.frame {f : Fork} {cl : Claim} (r : One f cl) : frame r.result = frame f := rfl

theorem decode_markWord (b : Bool) : (!isZeroE (K9WordEffects.markWord b)) = b := by
  cases b <;> rfl

theorem One.exact {f : Fork} {cl : Claim} (r : One f cl) :
    r.result = K9AddRows.oneWords f cl := by
  have hw := K9WordEffects.weight_words f cl r.powers r.theta r.theta_source
    r.power_zero r.power_spec
  have he := r.entries.exact
  have hr := r.runs.exact
  have hs := r.slots.exact
  simp only [he, hw] at hr
  simp only [hw] at hs
  have hc := K9WordEffects.constant_words r.constant_spec r.constant_address
    r.constant_source (r.constant_weight ▸ hw) r.constant_coef
  have hn := K9WordEffects.counter_next r.next_source r.next_spec
  have hm : decodeMarks r.marks.result = f.kapMapF.set! f.nClaim true := by
    rw [r.marks.exact,
      K9WordEffects.marks_modify f (K9GuardRows.next_of_spec r.next_source r.next_spec)]
    unfold decodeMarks
    rw [Array.map_map]
    have hd : (fun e => !isZeroE e) ∘ K9WordEffects.markWord = id := by
      funext b
      exact decode_markWord b
    rw [hd, Array.map_id]
  simp only [One.result, K9AddRows.oneWords, K9Sums.nextFork,
    hr, hs, hc, hn, hm, Array.foldl_toList]

inductive Program : Fork → List Claim → Type
  | nil (f) : Program f []
  | cons {f cl cls} (row : One f cl) (rest : Program row.result cls) : Program f (cl :: cls)

def Program.result {f : Fork} {cs : List Claim} : Program f cs → Fork
  | .nil f => f
  | .cons _ rest => rest.result

theorem Program.exact {f : Fork} {cs : List Claim} (r : Program f cs) :
    r.result = K9AddRows.listWords f cs := by
  induction r with
  | nil => rfl
  | cons row rest ih =>
    change rest.result = _
    rw [ih]
    simp only [K9AddRows.listWords, List.foldl_cons, row.exact]

/-- Physical word outputs at every ordered full fork, with checked refusal guards, give
both the upstream return and Lookup's Adds interface. There is no Adds.words premise. -/
theorem Program.sound {f : Fork} {cs : List Claim} (r : Program f cs) :
    VerifiableInference.Desc.K9.addList f cs = .ok r.result ∧
      K9AddRows.Adds f cs r.result := by
  have h : VerifiableInference.Desc.K9.addList f cs = .ok r.result := by
    induction r with
    | nil => rfl
    | cons row rest ih =>
      change (VerifiableInference.Desc.K9.addOne _ _).bind _ = _
      rw [K9GuardAdds.addOne row.guards, ← row.exact]
      exact ih
  exact ⟨h, K9AddRows.adds_complete h⟩

theorem Program.sound_words {f : Fork} {cs : List Claim} (r : Program f cs) :
    VerifiableInference.Desc.K9.addList f cs = .ok (K9AddRows.listWords f cs) ∧
      K9AddRows.Adds f cs r.result ∧ r.result = K9AddRows.listWords f cs := by
  obtain ⟨h, ha⟩ := r.sound
  exact ⟨r.exact ▸ h, ha, r.exact⟩

theorem Program.frame {f : Fork} {cs : List Claim} (r : Program f cs) :
    frame r.result = frame f := by
  induction r with
  | nil => rfl
  | cons row rest ih => exact ih.trans row.frame

end FlashVerify.Lane.Batch.K9NestedWords
