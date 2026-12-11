import FlashVerify.Lane.Lookup.K8Pieces

/-! The second read computation, symbolically executed over source cells.
The order is matrix, unit 0 then 2, function, segment, entry. Destination
updates preserve Array.modify's out-of-bounds behavior. No expected weight
or successful read guard is an input to the arithmetic circuit. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem mprod_ext {α β : Type} {a b : MProd α β}
    (h : a.fst = b.fst) (k : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h; cases k; rfl

def powLoopTerm {n : Nat} : Nat → Term n → Nat → Term n → Term n
  | 0, _, _, r => r
  | k+1, x, e, r => if e = 0 then r else
      powLoopTerm k (.mul x x) (e/2) (if e%2 = 1 then .mul r x else r)
def powTerm {n : Nat} (a : Term n) (e : Nat) : Term n :=
  powLoopTerm e a e (.literal 1)
theorem powLoopTerm_word {n : Nat} (xs : Vector E n)
    (k : Nat) (x : Term n) (e : Nat) (r : Term n) :
    (powLoopTerm k x e r).word xs = powLoopE k (x.word xs) e (r.word xs) := by
  induction k generalizing x e r with
  | zero => rfl
  | succ k ih =>
    simp only [powLoopTerm, powLoopE]
    split
    · rfl
    · rw [ih]
      split <;> rfl
theorem powTerm_word {n : Nat} (xs : Vector E n) (a : Term n) (e : Nat) :
    (powTerm a e).word xs = powE (a.word xs) e :=
  powLoopTerm_word xs e a e (.literal 1)

theorem termsWord_modify {n : Nat} (xs : Vector E n) (a : Array (Term n))
    (j : Nat) (f : Term n → Term n) (g : E → E)
    (h : ∀ t, (f t).word xs = g (t.word xs)) :
    termsWord xs (a.modify j f) = (termsWord xs a).modify j g := by
  simp only [Array.modify, Array.modifyM, Id.run, pure, bind]
  split <;> rename_i hj
  · simp only [termsWord, Array.map_set, h, Array.getElem_map, Array.size_map, hj, dite_true]
  · simp only [termsWord, Array.size_map, hj, dite_false]

/-- Public function routing; only phi contains field data. -/
@[ext] structure ReadFunction (α : Type) where
  mat : Nat
  tree : Nat
  len : Nat
  phi : Array α
deriving BEq

def ReadFunction.word {n : Nat} (xs : Vector E n) (f : ReadFunction (Term n)) : ReadFunction E :=
  ⟨f.mat,f.tree,f.len,termsWord xs f.phi⟩
def readFunction (f : HFun) : ReadFunction E := ⟨f.mat,f.tree,f.len,f.phi⟩

def readEntry {n : Nat} (mz before sg len : Nat) (phi : Array (Term n))
    (kr : Term n) (want : Array (Term n)) (j : Nat) : Array (Term n) :=
  let v := Term.mul kr (phi.getD j (.literal 0))
  let x := before+sg*len+j
  (want.modify x (fun a => .add a v)).modify (mz+x)
    (fun a => .add a (scaleTerm v (2^t2D0)))
def readEntryWord (mz before sg len : Nat) (phi : Array E)
    (kr : E) (want : Array E) (j : Nat) : Array E :=
  let v := mulE kr (phi.getD j zeroE)
  let x := before+sg*len+j
  (want.modify x (addE · v)).modify (mz+x) (addE · (scaleNat v (2^t2D0)))
theorem readEntry_word {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (mz before sg len : Nat) (phi : Array (Term n)) (kr : Term n)
    (want : Array (Term n)) (j : Nat) :
    termsWord xs (readEntry mz before sg len phi kr want j) =
      readEntryWord mz before sg len (termsWord xs phi) (kr.word xs) (termsWord xs want) j := by
  unfold readEntry readEntryWord
  rw [termsWord_modify xs _ _ _ (fun a => addE a
    (scaleNat (mulE (kr.word xs) ((termsWord xs phi).getD j zeroE)) (2^t2D0))) (fun t => by
    simp only [Term.word, scaleTerm_word xs hx, termsWord_getD])]
  rw [termsWord_modify xs _ _ _ (fun a => addE a
    (mulE (kr.word xs) ((termsWord xs phi).getD j zeroE))) (fun t => by
    simp only [Term.word, termsWord_getD])]

def readSegments {n : Nat} (mz before len : Nat) (phi : Array (Term n))
    (step : Term n) (state : Term n × Array (Term n)) (sg : Nat) : Term n × Array (Term n) :=
  ⟨.mul state.1 step,
    (List.range len).foldl (readEntry mz before sg len phi state.1) state.2⟩
def readSegmentsWord (mz before len : Nat) (phi : Array E)
    (step : E) (state : MProd E (Array E)) (sg : Nat) : MProd E (Array E) :=
  ⟨mulE state.fst step,
    (List.range len).foldl (readEntryWord mz before sg len phi state.fst) state.snd⟩
def readPairWord {n : Nat} (xs : Vector E n) (s : Term n × Array (Term n)) : MProd E (Array E) :=
  ⟨s.1.word xs,termsWord xs s.2⟩
theorem readSegments_word {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (mz before len : Nat) (phi : Array (Term n)) (step : Term n)
    (state : Term n × Array (Term n)) (sg : Nat) :
    readPairWord xs (readSegments mz before len phi step state sg) =
      readSegmentsWord mz before len (termsWord xs phi) (step.word xs) (readPairWord xs state) sg := by
  apply mprod_ext
  · rfl
  · dsimp only [readPairWord, readSegments, readSegmentsWord]
    symm
    exact List.foldl_hom (termsWord xs)
      (fun a j => (readEntry_word xs hx mz before sg len phi state.1 a j).symm)

def readFunctionStep {n : Nat} (mz before m np2 exponent : Nat) (theta : Term n)
    (mu un : Nat) (s : Nat × Array (Term n)) (f : ReadFunction (Term n)) :
    Nat × Array (Term n) :=
  if f.mat == mu && f.tree == un then
    let kr := powTerm theta (exponent+s.1*np2)
    let out := (List.range (m/f.len)).foldl
      (readSegments mz before f.len f.phi (powTerm theta np2)) (kr,s.2)
    (s.1+m/f.len,out.2)
  else s
def readFunctionStepWord (mz before m np2 exponent : Nat) (theta : E)
    (mu un : Nat) (s : MProd Nat (Array E)) (f : ReadFunction E) : MProd Nat (Array E) :=
  if f.mat == mu && f.tree == un then
    let kr := powE theta (exponent+s.fst*np2)
    let out := (List.range (m/f.len)).foldl
      (readSegmentsWord mz before f.len f.phi (powE theta np2)) ⟨kr,s.snd⟩
    ⟨s.fst+m/f.len,out.snd⟩
  else s
def readStateWord {n : Nat} (xs : Vector E n) (s : Nat × Array (Term n)) : MProd Nat (Array E) :=
  ⟨s.1,termsWord xs s.2⟩
theorem readFunctionStep_word {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true)
    (mz before m np2 exponent : Nat) (theta : Term n) (mu un : Nat)
    (s : Nat × Array (Term n)) (f : ReadFunction (Term n)) :
    readStateWord xs (readFunctionStep mz before m np2 exponent theta mu un s f) =
      readFunctionStepWord mz before m np2 exponent (theta.word xs) mu un
        (readStateWord xs s) (f.word xs) := by
  unfold readFunctionStep readFunctionStepWord ReadFunction.word
  split
  · simp only [readStateWord]
    congr 1
    have h := congrArg MProd.snd (List.foldl_hom (readPairWord xs)
      (fun a j => (readSegments_word xs hx mz before f.len f.phi (powTerm theta np2) a j).symm)
      (l := List.range (m/f.len)) (init := (powTerm theta (exponent+s.1*np2),s.2)))
    simpa only [readPairWord, powTerm_word] using h.symm
  · rfl

def readMatrixStepWord (tl : HTailF2) (theta : E) (planClaims : Nat)
    (fs : List (ReadFunction E))
    (s : MProd Nat (MProd Nat (Array E))) (mu : Nat) : MProd Nat (MProd Nat (Array E)) :=
  let m := (tl.mats.getD mu {}).m
  let out := [0,2].foldl (fun a un => fs.foldl
    (readFunctionStepWord tl.mz s.fst m (pow2Again tl.tau)
      (planClaims + tl.firstAgain tl.NM) theta mu un) a) s.snd
  ⟨s.fst+m,out⟩

def readMatrixTerms {n : Nat} (tl : HTailF2) (theta : Term n) (planClaims : Nat)
    (fs : List (ReadFunction (Term n)))
    (s : Nat × Nat × Array (Term n)) (mu : Nat) : Nat × Nat × Array (Term n) :=
  let m := (tl.mats.getD mu {}).m
  let out := [0,2].foldl (fun a un => fs.foldl
    (readFunctionStep tl.mz s.1 m (pow2Again tl.tau)
      (planClaims + tl.firstAgain tl.NM) theta mu un) a) s.2
  (s.1+m,out)
def readMatrixStateWord {n : Nat} (xs : Vector E n)
    (s : Nat × Nat × Array (Term n)) : MProd Nat (MProd Nat (Array E)) :=
  ⟨s.1,readStateWord xs s.2⟩
theorem readMatrixTerms_word {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (tl : HTailF2) (theta : Term n) (planClaims : Nat)
    (fs : List (ReadFunction (Term n))) (s : Nat × Nat × Array (Term n)) (mu : Nat) :
    readMatrixStateWord xs (readMatrixTerms tl theta planClaims fs s mu) =
      readMatrixStepWord tl (theta.word xs) planClaims (fs.map (ReadFunction.word xs))
        (readMatrixStateWord xs s) mu := by
  apply mprod_ext
  · rfl
  · dsimp only [readMatrixTerms, readMatrixStateWord, readMatrixStepWord]
    symm
    apply List.foldl_hom (readStateWord xs)
    intro a un
    rw [List.foldl_map]
    exact List.foldl_hom (readStateWord xs)
      (fun b f => (readFunctionStep_word xs hx _ _ _ _ _ _ _ _ b f).symm)

def readWeightsTerms {n : Nat} (tl : HTailF2) (theta : Term n) (planClaims : Nat)
    (fs : List (ReadFunction (Term n))) : Array (Term n) :=
  ((List.range tl.NM).foldl (readMatrixTerms tl theta planClaims fs)
    (0,0,Array.replicate (2*tl.mz) (.literal 0))).2.2
def readWeightsWord (tl : HTailF2) (theta : E) (planClaims : Nat)
    (fs : List (ReadFunction E)) : Array E :=
  ((List.range tl.NM).foldl (readMatrixStepWord tl theta planClaims fs)
    ⟨0,0,Array.replicate (2*tl.mz) zeroE⟩).snd.snd
theorem readWeightsTerms_word {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (tl : HTailF2) (theta : Term n) (planClaims : Nat)
    (fs : List (ReadFunction (Term n))) :
    termsWord xs (readWeightsTerms tl theta planClaims fs) =
      readWeightsWord tl (theta.word xs) planClaims (fs.map (ReadFunction.word xs)) := by
  have h := congrArg (fun s : MProd Nat (MProd Nat (Array E)) => s.snd.snd)
    (List.foldl_hom (readMatrixStateWord xs)
      (fun s mu => (readMatrixTerms_word xs hx tl theta planClaims fs s mu).symm)
      (l := List.range tl.NM)
      (init := (0,0,Array.replicate (2*tl.mz) (.literal 0))))
  simpa only [readWeightsTerms, readWeightsWord, readMatrixStateWord, readStateWord,
    termsWord, Array.map_replicate, literal_zero_word] using h.symm

theorem yield_ite {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then pure (.yield a) else pure (.yield b) : Id (ForInStep α)) =
      pure (.yield (if p then a else b)) := by split <;> rfl

theorem readWeightsWord_upstream (tl : HTailF2) (F : Fork) :
    readWeightsWord tl F.theta F.planClaimsF (tl.funs.toList.map readFunction) =
      tl.readWeightsAgain F := by
  unfold readWeightsAgain
  simp only [List.forIn_pure_yield_eq_foldl, Array.forIn_pure_yield_eq_foldl,
    Id.run_pure, pure_bind, yield_ite]
  unfold readWeightsWord readMatrixStepWord
  simp only [List.foldl_map, ← Array.foldl_toList]
  unfold readFunctionStepWord readSegmentsWord readEntryWord readFunction
  rfl

def arrayEqualRules {n : Nat} (count : Nat) (a b : Array (Term n)) : List (Rule n) :=
  (List.range count).flatMap fun j =>
    [Checks.equal (a.getD j (.literal 0)) (b.getD j (.literal 0))]
theorem arrayEqualRules_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (count : Nat) (a b : Array (Term n)) :
    Holds (arrayEqualRules count a b) (xs.map Self.readExt) ↔
      allBelow count (fun j => (termsWord xs a).getD j zeroE ==
        (termsWord xs b).getD j zeroE) = true := by
  simp only [arrayEqualRules, holds_flatMap, List.mem_range, allBelow,
    Self.allFrom_iff, Nat.zero_add]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  rw [equal_words _ _ xs (word_ok xs hx _) (word_ok xs hx _), termsWord_getD, termsWord_getD]

def readRules {n : Nat} (tl : HTailF2) (theta : Term n) (planClaims : Nat)
    (fs : List (ReadFunction (Term n))) (L : Array (Term n)) : List (Rule n) :=
  arrayEqualRules (2*tl.mz) L (readWeightsTerms tl theta planClaims fs)
theorem read_rows_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (tl : HTailF2) (F : Fork) (L4 : Array E)
    (theta : Term n) (fs : List (ReadFunction (Term n))) (L : Array (Term n))
    (ht : theta.word xs = F.theta)
    (hf : fs.map (ReadFunction.word xs) = tl.funs.toList.map readFunction)
    (hL : termsWord xs L = L4) :
    Holds (readRules tl theta F.planClaimsF fs L) (xs.map Self.readExt) ↔
      tl.readWeightsHeld F L4 = true := by
  rw [readRules, arrayEqualRules_iff xs hx, readWeightsTerms_word xs hx,
    ht, hf, hL, readWeightsWord_upstream]
  rfl

def readCircuit {n : Nat} (tl : HTailF2) (theta : Term n) (planClaims : Nat)
    (fs : List (ReadFunction (Term n))) (L : Array (Term n)) :=
  Checks.circuit (readRules tl theta planClaims fs L)
theorem read_soundness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (tl : HTailF2) (F : Fork) (L4 : Array E)
    (theta : Term n) (fs : List (ReadFunction (Term n))) (L : Array (Term n))
    (ht : theta.word xs = F.theta)
    (hf : fs.map (ReadFunction.word xs) = tl.funs.toList.map readFunction)
    (hL : termsWord xs L = L4) {o : Ext (ZMod Code.pGold)} {d : ProverData (ZMod Code.pGold)}
    (h : (readCircuit tl theta F.planClaimsF fs L).Spec (xs.map Self.readExt) o d) :
    tl.readWeightsHeld F L4 = true :=
  (read_rows_iff xs hx tl F L4 theta fs L ht hf hL).1 (Checks.circuit_spec _ h)
theorem read_completeness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (tl : HTailF2) (F : Fork) (L4 : Array E)
    (theta : Term n) (fs : List (ReadFunction (Term n))) (L : Array (Term n))
    (ht : theta.word xs = F.theta)
    (hf : fs.map (ReadFunction.word xs) = tl.funs.toList.map readFunction)
    (hL : termsWord xs L = L4) (d : ProverData (ZMod Code.pGold))
    (hint : ProverHint (ZMod Code.pGold)) (h : tl.readWeightsHeld F L4 = true) :
    (readCircuit tl theta F.planClaimsF fs L).ProverAssumptions (xs.map Self.readExt) d hint :=
  Checks.circuit_assumptions _ _ d hint ((read_rows_iff xs hx tl F L4 theta fs L ht hf hL).2 h)

end FlashVerify.Lane.Lookup.K8Claims.Weights
