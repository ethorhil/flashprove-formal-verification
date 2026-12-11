import FlashVerify.Lane.Lookup.K8Arith

/-! Symbolic execution of the exact upstream EqRun prefix iterator. This
does not replace the iterator with a mathematically equal, but unproved,
eqPlainF loop. Every prefix multiply is an arithmetic expression compiled by
K8Arith; its indices and overwrite order are the upstream ones. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Arith
open FlashVerify.E3 OnBytes OnBytes.Model
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

def Term.rename {n m : Nat} (f : Fin n → Fin m) : Term n → Term m
  | .source j => .source (f j)
  | .literal x => .literal x
  | .add a b => .add (a.rename f) (b.rename f)
  | .sub a b => .sub (a.rename f) (b.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)
theorem value_rename {n m : Nat} (f : Fin n → Fin m) (t : Term n)
    (xs : Vector (Ext (ZMod Code.pGold)) m) :
    (t.rename f).value xs = t.value (Vector.ofFn fun j => xs[f j]) := by
  induction t <;> simp_all [Term.rename, Term.value]

theorem literal_zero_word {n : Nat} (xs : Vector E n) :
    (Term.literal (n := n) 0).word xs = zeroE := by rfl
theorem literal_one_word {n : Nat} (xs : Vector E n) :
    (Term.literal (n := n) 1).word xs = oneE := by rfl

def termsWord {n : Nat} (xs : Vector E n) (ts : Array (Term n)) : Array E :=
  ts.map (Term.word xs)
theorem termsWord_size {n : Nat} (xs : Vector E n) (ts : Array (Term n)) :
    (termsWord xs ts).size = ts.size := Array.size_map

theorem termsWord_getD {n : Nat} (xs : Vector E n) (ts : Array (Term n)) (j : Nat) :
    (termsWord xs ts).getD j zeroE = (ts.getD j (.literal 0)).word xs := by
  by_cases hj : j < ts.size
  · simp [termsWord, Array.getD, hj]
  · simp [termsWord, Array.getD, hj, literal_zero_word]
theorem termsWord_set {n : Nat} (xs : Vector E n) (ts : Array (Term n))
    (j : Nat) (t : Term n) :
    termsWord xs (ts.set! j t) = (termsWord xs ts).set! j (t.word xs) := by
  simp [termsWord, Array.set!]

structure SymbolicRun (n : Nat) where
  z : Array (Term n)
  idx : Nat
  pre : Array (Term n)

def SymbolicRun.word {n : Nat} (xs : Vector E n) (r : SymbolicRun n) : EqRun :=
  ⟨termsWord xs r.z, r.idx, termsWord xs r.pre⟩

def fillTerms {n : Nat} (z : Array (Term n)) (idx : Nat) :
    (count v : Nat) → Array (Term n) → Array (Term n)
  | 0, _, pre => pre
  | count+1, v, pre =>
    let x := z.getD v (.literal 0)
    let factor := if idx.testBit (z.size-1-v) then x else .sub (.literal 1) x
    fillTerms z idx count (v+1)
      (pre.set! (v+1) (.mul (pre.getD v (.literal 0)) factor))

theorem fillTerms_word {n : Nat} (xs : Vector E n) (z : Array (Term n))
    (idx count v : Nat) (pre : Array (Term n)) :
    termsWord xs (fillTerms z idx count v pre) =
      EqRun.fill (termsWord xs z) idx count v (termsWord xs pre) := by
  induction count generalizing v pre with
  | zero => rfl
  | succ count ih =>
    rw [fillTerms, EqRun.fill, ih]
    simp only [termsWord_size, termsWord_set, termsWord_getD, Term.word]
    split <;> rfl

def startTerms {n : Nat} (z : Array (Term n)) (idx : Nat) : SymbolicRun n :=
  ⟨z,idx,fillTerms z idx z.size 0 (Array.replicate (z.size+1) (.literal 1))⟩
def valueTerms {n : Nat} (r : SymbolicRun n) : Term n :=
  r.pre.getD r.z.size (.literal 0)
def nextTerms {n : Nat} (r : SymbolicRun n) : SymbolicRun n :=
  let top := Nat.log2 (r.idx ^^^ (r.idx+1))
  let v := if top ≥ r.z.size then 0 else r.z.size-1-top
  ⟨r.z,r.idx+1,fillTerms r.z (r.idx+1) (r.z.size-v) v r.pre⟩

theorem startTerms_word {n : Nat} (xs : Vector E n) (z : Array (Term n)) (idx : Nat) :
    (startTerms z idx).word xs = EqRun.start (termsWord xs z) idx := by
  simp only [startTerms, SymbolicRun.word, EqRun.start, fillTerms_word, termsWord_size]
  congr 2
  simp [termsWord, literal_one_word]
theorem valueTerms_word {n : Nat} (xs : Vector E n) (r : SymbolicRun n) :
    (valueTerms r).word xs = (r.word xs).value := by
  simp only [valueTerms, EqRun.value, SymbolicRun.word, termsWord,
    Array.size_map, ← termsWord_getD]
theorem nextTerms_word {n : Nat} (xs : Vector E n) (r : SymbolicRun n) :
    (nextTerms r).word xs = (r.word xs).next := by
  simp only [nextTerms, SymbolicRun.word, EqRun.next, fillTerms_word, termsWord_size]

def valuesLoop {n : Nat} : (count : Nat) → SymbolicRun n → List (Term n)
  | 0, _ => []
  | count+1, r => valueTerms r :: valuesLoop count (nextTerms r)

theorem valuesLoop_all {n : Nat} (xs : Vector E n) (test : Nat → E → Bool)
    (count done : Nat) (r : SymbolicRun n) :
    EqRun.allLoop test count done (r.word xs) =
      ((valuesLoop count r).zipIdx done).all (fun x => test x.2 (x.1.word xs)) := by
  induction count generalizing done r with
  | zero => rfl
  | succ count ih =>
    simp [EqRun.allLoop, valuesLoop, List.zipIdx_cons, valueTerms_word,
      ← nextTerms_word, ih]

def kappaTerm {n : Nat} (theta : Term n) (k : Nat) : Term n :=
  (List.range k).foldl (fun a _ => .mul a theta) (.literal 1)
theorem fold_word {α : Type} {n : Nat} (xs : Vector E n) (ts : List α)
    (f : Term n → α → Term n) (g : E → α → E)
    (h : ∀ a j, (f a j).word xs = g (a.word xs) j) (a : Term n) :
    (ts.foldl f a).word xs = ts.foldl g (a.word xs) := by
  induction ts generalizing a with
  | nil => rfl
  | cons j ts ih => simp only [List.foldl_cons, ih, h]
theorem kappaTerm_word {n : Nat} (xs : Vector E n) (theta : Term n) (k : Nat) :
    (kappaTerm theta k).word xs = t2fKappaByText (theta.word xs) k := by
  unfold kappaTerm t2fKappaByText
  exact fold_word xs (List.range k) (fun a _ => .mul a theta)
    (fun a _ => mulE a (theta.word xs)) (fun _ _ => rfl) (.literal 1)

def eqPlainTerm {n : Nat} (z : Array (Term n)) (idx : Nat) : Term n :=
  (List.range z.size).foldl (fun a j => .mul a
    (if idx.testBit (z.size-1-j) then z.getD j (.literal 0)
      else .sub (.literal 1) (z.getD j (.literal 0)))) (.literal 1)
theorem eqPlainTerm_word {n : Nat} (xs : Vector E n) (z : Array (Term n)) (idx : Nat) :
    (eqPlainTerm z idx).word xs = eqPlainF (termsWord xs z) idx := by
  unfold eqPlainTerm eqPlainF
  simp only [termsWord_size]
  apply fold_word xs (List.range z.size)
    (fun a j => .mul a (if idx.testBit (z.size-1-j) then z.getD j (.literal 0)
      else .sub (.literal 1) (z.getD j (.literal 0))))
    (fun a j => mulE a (if idx.testBit (z.size-1-j) then (termsWord xs z).getD j zeroE
      else subE oneE ((termsWord xs z).getD j zeroE)))
    (fun a j => ?_) (.literal 1)
  simp only [Term.word, termsWord_getD]
  split <;> rfl

end FlashVerify.Lane.Lookup.K8Claims.Arith
