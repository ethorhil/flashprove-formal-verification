import FlashVerify.Lane.Lookup.K8Read

/-! Tie-weight checks over the shared source cells. Distinctness is enforced
on every pair of row coefficients; its equivalence with the upstream sorted
neighbor check is proved below. This quadratic reference layout is not a
claim that the full-size tie layout is economical. Column sums are bound to
the already authenticated K8 consumer outputs at composition. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem lex_trans (a b c : E) (h : leE a b = true) (k : leE b c = true) : leE a c = true := by
  simp only [leE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at *
  omega
theorem lex_total (a b : E) : (leE a b || leE b a) = true := by
  simp only [leE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  omega
theorem lex_antisymm (a b : E) (h : leE a b = true) (k : leE b a = true) : a = b := by
  simp only [leE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h k
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at h k
  apply E.ext3 <;> apply UInt64.toNat_inj.mp <;> omega

theorem differ_of_nodup : ∀ as : List E, as.Nodup → neighboursDiffer as = true
  | [], _ => rfl
  | [_], _ => rfl
  | a::b::as, h => by
    have hab : a ≠ b := fun e => (List.nodup_cons.mp h).1 (e ▸ List.mem_cons_self)
    simpa only [neighboursDiffer, Bool.and_eq_true, bne_iff_ne] using
      And.intro hab (differ_of_nodup (b::as) (List.nodup_cons.mp h).2)

theorem nodup_of_sorted_differ : ∀ as : List E,
    as.Pairwise (fun a b => leE a b = true) → neighboursDiffer as = true → as.Nodup
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a::b::as, hs, hd => by
    have hs' := (List.pairwise_cons.mp hs).2
    have hd' : a ≠ b ∧ neighboursDiffer (b::as) = true := by
      simpa only [neighboursDiffer, Bool.and_eq_true, bne_iff_ne] using hd
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_sorted_differ (b::as) hs' hd'.2⟩
    intro ha
    rcases List.mem_cons.mp ha with hab | ha
    · exact hd'.1 hab
    have hba : leE b a = true := (List.pairwise_cons.mp hs').1 a ha
    exact hd'.1 (lex_antisymm a b ((List.pairwise_cons.mp hs).1 b (by simp)) hba)

theorem sorted_differ_iff (as : List E) :
    neighboursDiffer (as.mergeSort leE) = true ↔ as.Nodup := by
  constructor
  · intro h
    exact (List.mergeSort_perm as leE).nodup_iff.mp
      (nodup_of_sorted_differ _ (List.pairwise_mergeSort lex_trans lex_total as) h)
  · intro h
    exact differ_of_nodup _ ((List.mergeSort_perm as leE).nodup_iff.mpr h)

def distinctRules {n : Nat} : List (Term n) → List (Rule n)
  | [] => []
  | a::as => as.flatMap (fun b => [Checks.nonzero (.sub a b)]) ++ distinctRules as
theorem distinctRules_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (as : List (Term n)) :
    Holds (distinctRules as) (xs.map Self.readExt) ↔ (as.map (Term.word xs)).Nodup := by
  induction as with
  | nil => simp [distinctRules, Holds]
  | cons a as ih =>
    rw [distinctRules, holds_append, holds_flatMap, ih, List.map_cons, List.nodup_cons]
    apply and_congr_left
    intro _
    simp only [List.mem_map, not_exists, not_and]
    apply forall_congr'
    intro b
    apply imp_congr_right
    intro _
    rw [holds_nonzero]
    simp only [Term.value, sub_ne_zero, ← word_value]
    exact not_congr (eq_comm.trans
      ((OnBytes.Slice.beq_iff_readE _ _ (word_ok xs hx b) (word_ok xs hx a)).symm.trans beq_iff_eq))

def powersAgainTerms {n : Nat} (theta : Term n) (np2 count : Nat) : Array (Term n) :=
  let low := (Array.range 128).map fun i => powTerm theta (np2*i)
  let high := (Array.range ((count+127)/128)).map fun j => powTerm theta (np2*128*j)
  (Array.range count).map fun R => .mul (high.getD (R/128) (.literal 0))
    (low.getD (R%128) (.literal 0))
theorem powersAgainTerms_word {n : Nat} (xs : Vector E n)
    (theta : Term n) (np2 count : Nat) :
    termsWord xs (powersAgainTerms theta np2 count) = powersAgain (theta.word xs) np2 count := by
  unfold powersAgainTerms powersAgain
  apply Array.ext
  · simp [termsWord]
  · intro j _ hj
    simp only [termsWord, Array.getElem_map, Array.getElem_range, Term.word]
    have atIndex (count : Nat) (f : Nat → Nat) (i : Nat) :
        (((Array.range count).map (fun j => powTerm theta (f j))).getD i (.literal 0)).word xs =
          ((Array.range count).map (fun j => powE (theta.word xs) (f j))).getD i zeroE := by
      by_cases hi : i < count <;> simp [Array.getD, hi, powTerm_word, literal_zero_word]
    rw [atIndex, atIndex]

@[ext] structure TieValues (α : Type) where
  theta : α
  lo0 : α
  coef : Array α
  L : Array α
  gx : Array α
  gv : Array α
  gamma : Array α
  L5 : Array α
deriving BEq
def TieValues.word {n : Nat} (xs : Vector E n) (p : TieValues (Term n)) : TieValues E :=
  ⟨p.theta.word xs,p.lo0.word xs,termsWord xs p.coef,termsWord xs p.L,
    termsWord xs p.gx,termsWord xs p.gv,termsWord xs p.gamma,termsWord xs p.L5⟩

def staticRules {n : Nat} (b : Bool) : List (Rule n) :=
  if b then [] else [Checks.equal (.literal 0) (.literal 1)]
theorem staticRules_iff {n : Nat} (xs : Inputs n (ZMod Code.pGold)) (b : Bool) :
    Holds (staticRules b) xs ↔ b = true := by
  cases b <;> simp [staticRules, Holds, Checks.equal, Test, Term.value]

def digitValue {n : Nat} (ka hi : Term n) (i : Nat) : Term n :=
  let x := Term.mul ka hi
  let xB := scaleTerm x radb
  let xBB := scaleTerm xB radb
  if i%3 == 0 then x else if i%3 == 1 then xB else xBB
def digitValueWord (ka hi : E) (i : Nat) : E :=
  let x := mulE ka hi
  let xB := scaleE (fOfNat radb) x
  let xBB := scaleE (fOfNat radb) xB
  if i%3 == 0 then x else if i%3 == 1 then xB else xBB
theorem digitValue_word {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (ka hi : Term n) (i : Nat) :
    (digitValue ka hi i).word xs = digitValueWord (ka.word xs) (hi.word xs) i := by
  simp only [digitValue, digitValueWord]
  split
  · rfl
  · split <;> simp only [scaleTerm_word xs hx, Term.word, scaleNat]

def tieRules {n : Nat} (p : TieValues (Term n))
    (tau exponent R m mS k c0 mz : Nat) : List (Rule n) :=
  let ka := powTerm p.theta exponent
  let hi := powersAgainTerms p.theta (pow2Again tau) mS
  [Checks.equal p.lo0 (.literal 1)] ++
  (List.range R).flatMap (fun r =>
    [Checks.equal (p.coef.getD r (.literal 0)) (hi.getD r (.literal 0))] ++
    [Checks.nonzero (p.coef.getD r (.literal 0))]) ++
  distinctRules p.coef.toList ++ staticRules (decide (m ≤ 3*mS)) ++
  (List.range mS).flatMap (fun r =>
    (List.range (min 3 (m-3*r))).flatMap fun j =>
      let i := 3*r+j
      let v := digitValue ka (hi.getD r (.literal 0)) i
      [Checks.nonzero v] ++ [Checks.equal (p.L5.getD (c0+i) (.literal 0)) v] ++
      [Checks.equal (p.L5.getD (mz+c0+i) (.literal 0)) (scaleTerm v (2^t2D0))]) ++
  (List.range k).flatMap (fun c =>
    let gam := p.gamma.getD c (.literal 0)
    [Checks.equal (p.gx.getD c (.literal 0)) gam] ++
    [Checks.equal (p.gv.getD c (.literal 0)) gam] ++
    [Checks.equal (p.L.getD c (.literal 0)) (.mul (.sub (.literal 0) ka) gam)])

def tieHeld (p : TieValues E) (tau exponent R m mS k c0 mz : Nat) : Bool :=
  let ka := powE p.theta exponent
  let hi := powersAgain p.theta (pow2Again tau) mS
  p.lo0 == oneE &&
  (allBelow R fun r => p.coef.getD r zeroE == hi.getD r zeroE &&
    !isZeroE (p.coef.getD r zeroE)) &&
  neighboursDiffer (p.coef.toList.mergeSort leE) && decide (m ≤ 3*mS) &&
  (allBelow mS fun r => allFrom (fun i =>
    let v := digitValueWord ka (hi.getD r zeroE) i
    !isZeroE v && p.L5.getD (c0+i) zeroE == v &&
      p.L5.getD (mz+c0+i) zeroE == scaleNat v (2^t2D0)) (min 3 (m-3*r)) (3*r)) &&
  (allBelow k fun c =>
    let gam := p.gamma.getD c zeroE
    p.gx.getD c zeroE == gam && p.gv.getD c zeroE == gam &&
      p.L.getD c zeroE == mulE (subE zeroE ka) gam)

theorem tieRules_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : TieValues (Term n))
    (tau exponent R m mS k c0 mz : Nat) :
    Holds (tieRules p tau exponent R m mS k c0 mz) (xs.map Self.readExt) ↔
      tieHeld (p.word xs) tau exponent R m mS k c0 mz = true := by
  have hn := fun a => nonzero_words a xs (word_ok xs hx a)
  have he := fun a b => equal_words a b xs (word_ok xs hx a) (word_ok xs hx b)
  simp only [tieRules, holds_append, holds_flatMap, hn, he, distinctRules_iff xs hx,
    staticRules_iff]
  simp only [tieHeld, TieValues.word, Bool.and_eq_true, allBelow, Self.allFrom_iff,
    Nat.zero_add, List.mem_range,
    digitValue_word xs hx, powTerm_word, scaleTerm_word xs hx, Term.word,
    sorted_differ_iff]
  have hz : E.ofTriple (Slice.ofE (0 : Cb.Gl.E)) = zeroE := rfl
  have ho : E.ofTriple (Slice.ofE (1 : Cb.Gl.E)) = oneE := rfl
  have ht (ts : Array (Term n)) : (termsWord xs ts).toList = ts.toList.map (Term.word xs) :=
    Array.toList_map
  simp only [hz, ho, ← termsWord_getD, powersAgainTerms_word, ht,
    Nat.add_assoc, and_assoc]

def tieData (tl : HTailF2) (F : Fork) (L5 : Array E) (mu : Nat) : TieValues E :=
  let s := tl.shp.getD mu {}
  let row := (F.trees.getD (tl.gtTree.getD mu 0) {}).rows.getD 0 {}
  let before := (List.range mu).foldl (fun n nu => n+(tl.mats.getD nu {}).k) 0
  let xi := (Array.range tl.tau).map fun u => powE F.theta u
  ⟨F.theta,(tl.loX.getD mu #[]).getD 0 zeroE,row.coef,row.L,
    tl.gamX.getD mu #[],tl.gamV.getD mu #[],
    (Array.range s.k).map (fun c => sumAgain tl.cfF ((before+c)*tl.tau) xi tl.tau 0 zeroE),L5⟩

theorem tieHeld_upstream (tl : HTailF2) (F : Fork) (L5 : Array E) (mu : Nat) :
    tieHeld (tieData tl F L5 mu) tl.tau (F.planClaimsF+tl.firstAgain mu)
      (tl.shp.getD mu {}).R (tl.shp.getD mu {}).m (tl.shp.getD mu {}).mS
      (tl.shp.getD mu {}).k (tl.off.getD mu 0) tl.mz = true ↔
      tl.tieWeightsHeld F L5 mu = true := by
  simp only [tieHeld, tieData, tieWeightsHeld, digitValueWord, Bool.and_eq_true,
    allBelow, Self.allFrom_iff, Nat.zero_add, Nat.add_assoc]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro hc
  have atIndex (k c : Nat) (f : Nat → E) (hc : c < k) :
      ((Array.range k).map f).getD c zeroE = f c := by simp [Array.getD, hc]
  simp only [atIndex _ _ _ hc, and_assoc]

theorem tie_rows_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : TieValues (Term n))
    (tl : HTailF2) (F : Fork) (L5 : Array E) (mu : Nat)
    (binds : p.word xs = tieData tl F L5 mu) :
    Holds (tieRules p tl.tau (F.planClaimsF+tl.firstAgain mu)
      (tl.shp.getD mu {}).R (tl.shp.getD mu {}).m (tl.shp.getD mu {}).mS
      (tl.shp.getD mu {}).k (tl.off.getD mu 0) tl.mz) (xs.map Self.readExt) ↔
      tl.tieWeightsHeld F L5 mu = true := by
  rw [tieRules_iff xs hx, binds, tieHeld_upstream]

def tieCircuit {n : Nat} (p : TieValues (Term n))
    (tau exponent R m mS k c0 mz : Nat) :=
  Checks.circuit (tieRules p tau exponent R m mS k c0 mz)
theorem tie_soundness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : TieValues (Term n))
    (tl : HTailF2) (F : Fork) (L5 : Array E) (mu : Nat)
    (binds : p.word xs = tieData tl F L5 mu)
    {o : Ext (ZMod Code.pGold)} {d : ProverData (ZMod Code.pGold)}
    (h : (tieCircuit p tl.tau (F.planClaimsF+tl.firstAgain mu)
      (tl.shp.getD mu {}).R (tl.shp.getD mu {}).m (tl.shp.getD mu {}).mS
      (tl.shp.getD mu {}).k (tl.off.getD mu 0) tl.mz).Spec (xs.map Self.readExt) o d) :
    tl.tieWeightsHeld F L5 mu = true :=
  (tie_rows_iff xs hx p tl F L5 mu binds).1 (Checks.circuit_spec _ h)
theorem tie_completeness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : TieValues (Term n))
    (tl : HTailF2) (F : Fork) (L5 : Array E) (mu : Nat)
    (binds : p.word xs = tieData tl F L5 mu)
    (d : ProverData (ZMod Code.pGold)) (hint : ProverHint (ZMod Code.pGold))
    (h : tl.tieWeightsHeld F L5 mu = true) :
    (tieCircuit p tl.tau (F.planClaimsF+tl.firstAgain mu)
      (tl.shp.getD mu {}).R (tl.shp.getD mu {}).m (tl.shp.getD mu {}).mS
      (tl.shp.getD mu {}).k (tl.off.getD mu 0) tl.mz).ProverAssumptions (xs.map Self.readExt) d hint :=
  Checks.circuit_assumptions _ _ d hint ((tie_rows_iff xs hx p tl F L5 mu binds).2 h)

def TieValues.pack (p : TieValues E) : Array E :=
  #[p.theta,p.lo0]++p.coef++p.L++p.gx++p.gv++p.gamma++p.L5
def TieValues.routes (p : TieValues E) : TieValues (Term p.pack.size) :=
  let n := p.pack.size
  ⟨coord n 0,coord n 1,route n 2 p.coef.size,route n (2+p.coef.size) p.L.size,
    route n (2+p.coef.size+p.L.size) p.gx.size,
    route n (2+p.coef.size+p.L.size+p.gx.size) p.gv.size,
    route n (2+p.coef.size+p.L.size+p.gx.size+p.gv.size) p.gamma.size,
    route n (2+p.coef.size+p.L.size+p.gx.size+p.gv.size+p.gamma.size) p.L5.size⟩

end FlashVerify.Lane.Lookup.K8Claims.Weights
