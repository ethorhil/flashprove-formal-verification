import FlashVerify.Lane.Prox.K12Settle
import FlashVerify.Lane.Prox.K12Instances

/-!
The settle accumulator invariant and the final BASE value binding. This file does
not assume that an accumulator is the completed claim: the equality follows from
initialization, one-link updates, and exhaustion of the link cursor.
-/

namespace FlashVerify.Lane.Prox.K12Settle

open FlashVerify.E3
open VerifiableInference.Desc
open FlashVerify.Contract hiding P
open OnBytes hiding F

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

def Accumulator {k n : Nat} (internal : Fin n → Cb.Gl.E) (s : State k n) : Prop :=
  s.cursor ≤ k ∧ ∀ j, s.sum j = internal j +
    ∑ i : Fin k, if i.val < s.cursor then contribution s i j else 0

theorem contribution_advance {k n : Nat} (s : State k n) (p i : Fin k) (j : Fin n) :
    contribution (advance s p) i j = contribution s i j := rfl

theorem accumulator_start {k n : Nat} (s : State k n) (internal : Fin n → Cb.Gl.E)
    (hcursor : s.cursor = 0) (hsum : s.sum = internal) : Accumulator internal s := by
  refine ⟨by omega, ?_⟩
  intro j
  simp only [hsum, hcursor, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, add_zero]

theorem accumulator_step {k n : Nat} (s : State k n) (internal : Fin n → Cb.Gl.E)
    (p : Fin k) (hc : s.cursor = p.val) (hs : Accumulator internal s) :
    Accumulator internal (advance s p) := by
  refine ⟨by change s.cursor + 1 ≤ k; omega, ?_⟩
  intro j
  have hsplit : ∀ i : Fin k,
      (if i.val < p.val + 1 then contribution s i j else 0) =
      (if i.val < p.val then contribution s i j else 0) +
      (if i = p then contribution s p j else 0) := by
    intro i
    by_cases he : i = p
    · subst i; simp
    · have hi : i.val ≠ p.val := fun h => he (Fin.ext h)
      by_cases hl : i.val < p.val
      · simp [he, hl, show i.val < p.val + 1 by omega]
      · simp [he, hl, show ¬i.val < p.val + 1 by omega]
  change s.sum j + contribution s p j = internal j +
    ∑ i : Fin k, if i.val < s.cursor + 1 then contribution s i j else 0
  rw [hc]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs.2 j, hc]
  ring

theorem accumulator_done {k n : Nat} (s : State k n) (internal : Fin n → Cb.Gl.E)
    (hs : Accumulator internal s) (hc : s.cursor = k) (j : Fin n) :
    s.sum j = internal j + ∑ i : Fin k, contribution s i j := by
  simpa only [hc, Fin.is_lt, ite_true] using hs.2 j

theorem accumulator_seq_step {k n : Nat} (internal : Fin n → Cb.Gl.E)
    (s t : State k n) (p : Nat) (w : Unit) (hs : Accumulator internal s)
    (h : (seq k n).step p s w = some t) :
    Accumulator internal t ∧ t.cursor = p + 1 := by
  by_cases hp : p < k
  · by_cases hc : s.cursor = p
    · have ht : advance s ⟨p, hp⟩ = t := by simpa [seq, hp, hc] using h
      subst t
      exact ⟨accumulator_step s internal ⟨p, hp⟩ hc hs, by simp [advance, hc]⟩
    · simp [seq, hp, hc] at h
  · simp [seq, hp] at h

theorem accumulator_runFrom {k n : Nat} (internal : Fin n → Cb.Gl.E)
    (ws : ∀ j, (seq k n).ω j) (p count : Nat) (s t : State k n)
    (hs : Accumulator internal s) (hc : s.cursor = p)
    (hr : (seq k n).runFrom ws p count s = some t) :
    Accumulator internal t ∧ t.cursor = p + count := by
  induction count generalizing p s with
  | zero =>
    have ht : s = t := Option.some.inj hr
    subst t
    exact ⟨hs, by simpa using hc⟩
  | succ count ih =>
    cases he : (seq k n).step p s (ws p) with
    | none => simp [SeqSpec.runFrom, he] at hr
    | some u =>
      have hu := accumulator_seq_step internal s u p (ws p) hs he
      have hr' : (seq k n).runFrom ws (p + 1) count u = some t := by
        simpa only [SeqSpec.runFrom, he, Option.bind_some] using hr
      obtain ⟨ht, hcursor⟩ := ih (p + 1) u hu.1 hu.2 hr'
      exact ⟨ht, by omega⟩

/-- The invariant survives the exact Segment used by G2's soundness theorem. -/
theorem accumulator_segment {k n : Nat} (internal : Fin n → Cb.Gl.E)
    (s t : State k n) (a b : Nat) (hs : Accumulator internal s) (hc : s.cursor = a)
    (hr : (seq k n).Segment a b s t) :
    Accumulator internal t ∧ t.cursor = a + (b - a) := by
  obtain ⟨ws, hr⟩ := hr
  exact accumulator_runFrom internal ws a (b - a) s t hs hc hr

def actualClaim (row : GroupRow) (code : Code) : Prox.BaseClaim :=
  ⟨K12.dense (row.c.fixLow [OnBytes.zeroE]) (ceilLog2 code.ell),
    row.d.map (·.triple), row.target.triple⟩

/-- Compute the claimAt option from its real guards; no claimAt result is assumed. -/
theorem claimAt_actual (K : Codes) (cur : OnBytes.Params.IoppStage)
    (row : GroupRow) (code : Code) (hcode : K.base[cur.code]? = some code)
    (hk : cur.k = 0) (hkept : row.kept.isEmpty = true) :
    K12.claimAt K cur row = some (actualClaim row code) := by
  simp [K12.claimAt, hcode, hk, hkept, actualClaim]

def CanonArray (a : Array OnBytes.E) : Prop :=
  ∀ i (hi : i < a.size), FlashVerify.Log.canonE a[i]

theorem canonArray_modify (a : Array OnBytes.E) (pos : Nat) (v : OnBytes.E)
    (ha : CanonArray a) : CanonArray (a.modify pos fun x => OnBytes.addE x v) := by
  intro i hi
  rw [Array.getElem_modify hi]
  split
  · exact FlashVerify.Lane.Batch.canonE_addE _ _
  · exact ha i (by simpa using hi)

theorem canonArray_spread (v : Tensor) (ps : List (OnBytes.E × OnBytes.E))
    (w off : Nat) (s : OnBytes.E) (out : Array OnBytes.E) (ho : CanonArray out) :
    CanonArray (v.spreadTo ps w off s out) := by
  induction ps generalizing w off s out with
  | nil => exact canonArray_modify out off _ ho
  | cons p ps ih =>
    have hfirst : CanonArray (if OnBytes.isZeroE p.1 then out else
        v.spreadTo ps (w / 2) off (OnBytes.timesOne s p.1) out) := by
      split
      · exact ho
      · exact ih _ _ _ _ ho
    change CanonArray (if OnBytes.isZeroE p.2 then _ else _)
    split
    · exact hfirst
    · exact ih _ _ _ _ hfirst

theorem canonArray_tensor (v : Tensor) (out : Array OnBytes.E) (ho : CanonArray out) :
    CanonArray (v.addTo out) := by
  unfold Tensor.addTo
  split
  · exact ho
  · exact canonArray_spread _ _ _ _ _ _ ho

theorem canonArray_fold {α : Type} (as : List α)
    (f : Array OnBytes.E → α → Array OnBytes.E)
    (hf : ∀ x a, CanonArray x → CanonArray (f x a))
    (out : Array OnBytes.E) (ho : CanonArray out) : CanonArray (as.foldl f out) := by
  induction as generalizing out with
  | nil => exact ho
  | cons a as ih => exact ih _ (hf out a ho)

theorem canonArray_form (f : Form) (out : Array OnBytes.E) (ho : CanonArray out) :
    CanonArray (f.addTo out) := by
  apply canonArray_fold
  · intro x a hx
    exact canonArray_modify x a.1 a.2 hx
  · exact canonArray_fold f.tensors (fun o v => v.addTo o)
      (fun o v h => canonArray_tensor v o h) out ho

theorem writeOut_canonical (f : Form) (r : Nat) : CanonArray (f.writeOut r) := by
  apply canonArray_form
  intro i hi
  simp only [Array.getElem_replicate]
  exact FlashVerify.Lane.Batch.canonE_zeroE

theorem triple_canonical (e : OnBytes.E) (he : FlashVerify.Log.canonE e) :
    Fmt.Fld.two.okE e.triple = true := by
  simpa only [Fmt.Fld.okE, Fmt.Fld.ok, Fmt.Fld.p, Bool.and_eq_true,
    decide_eq_true_eq, OnBytes.E.triple, FlashVerify.Log.canonE,
    Code.pGold_eq, and_assoc] using he

theorem actualClaim_canonical (row : GroupRow) (code : Code)
    (j : Nat) (hj : j < (actualClaim row code).c.size) :
    Fmt.Fld.two.okE ((actualClaim row code).c[j]) = true := by
  simp only [actualClaim, K12.dense, Array.getElem_map]
  apply triple_canonical
  exact writeOut_canonical _ _ j (by simpa only [actualClaim, K12.dense, Array.size_map] using hj)

/-- Bind the exhausted accumulator to BASE's actual claim, by field value. The
per-link equalities are the producer/plan propagation obligations, never computed
partial-result cells. K12's internal term initializes the sum exactly once. -/
theorem accumulator_claimAt {k n : Nat} (s : State k n)
    (internalValue : Fin n → Cb.Gl.E) (hs : Accumulator internalValue s)
    (hc : s.cursor = k) (K : Codes) (cur : OnBytes.Params.IoppStage)
    (row : GroupRow) (code : Code) (cl : Prox.BaseClaim)
    (hcode : K.base[cur.code]? = some code) (hcl : K12.claimAt K cur row = some cl)
    (links : Fin k → Form) (internal : Form)
    (decomposition : ∀ j, readE (row.c.entry j) =
      ((List.finRange k).map fun i => readE ((links i).entry j)).sum +
      readE (internal.entry j))
    (hg : FoldGuards [baseFold] row.c)
    (hv : ∀ v ∈ (row.c.fixLow [OnBytes.zeroE]).tensors,
      v.vars = ceilLog2 code.ell)
    (hp : ∀ i j, contribution s i j =
      settleValue [baseFold] (fun q => readE ((links i).entry q)) j.val)
    (hi : ∀ j, internalValue j =
      settleValue [baseFold] (fun q => readE (internal.entry q)) j.val)
    (j : Fin n) (hj : j.val < 2 ^ ceilLog2 code.ell) :
    s.sum j = OnBytes.Slice.toE (cl.c.getD j.val Fmt.Fld.zeroE) := by
  have hd := claimAt_sum K cur row code cl hcode hcl
    ((List.finRange k).map links) internal
    (by simpa only [List.map_map, Function.comp_apply] using decomposition) hg hv j.val hj
  rw [accumulator_done s internalValue hs hc j, hi]
  rw [hd]
  simp only [List.finRange, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  simp_rw [hp]
  ring

/-- Canonical words of a native output vector replace the raw BASE c-claim. -/
theorem accumulator_words {k n : Nat} (s : State k n)
    (out : Vector (Ext (F P)) n) (cl : Prox.BaseClaim)
    (hlen : cl.c.size = n)
    (hs : ∀ j : Fin n, toE out[j] = s.sum j)
    (hclaim : ∀ j : Fin n, s.sum j = OnBytes.Slice.toE (cl.c[j.val]'(by omega)))
    (hcanonical : ∀ j : Fin n, Fmt.Fld.two.okE (cl.c[j.val]'(by omega)) = true) :
    (out.map K12Base.words).toArray = cl.c := by
  apply Array.ext
  · simpa using hlen.symm
  · intro j hj hj'
    have hjn : j < n := by simpa using hj
    simp only [Vector.getElem_toArray, Vector.getElem_map]
    exact words_eq_of_value out[j] _ (hcanonical ⟨j, hjn⟩)
      ((hs ⟨j, hjn⟩).trans (hclaim ⟨j, hjn⟩))

/-- Canonicality of upstream's dense output is proved above; no output-word
canonicality assumption remains when the target is the actual BASE claim. -/
theorem accumulator_words_actual {k n : Nat} (s : State k n)
    (out : Vector (Ext (F P)) n) (row : GroupRow) (code : Code)
    (hlen : (actualClaim row code).c.size = n)
    (hs : ∀ j : Fin n, toE out[j] = s.sum j)
    (hclaim : ∀ j : Fin n, s.sum j =
      OnBytes.Slice.toE ((actualClaim row code).c[j.val]'(by omega))) :
    (out.map K12Base.words).toArray = (actualClaim row code).c :=
  accumulator_words s out (actualClaim row code) hlen hs hclaim
    (fun j => actualClaim_canonical row code j.val (by omega))

/-- The final raw c-array replacement used by K12Base.Guards.claimAt. The d-array
and target are upstream's existing row values. -/
theorem claimAt_replace_c (K : Codes) (cur : OnBytes.Params.IoppStage)
    (row : GroupRow) (code : Code) (hcode : K.base[cur.code]? = some code)
    (hk : cur.k = 0) (hkept : row.kept.isEmpty = true)
    (c : Array Fmt.M1.E) (hc : c = (actualClaim row code).c) :
    K12.claimAt K cur row = some
      (⟨c, row.d.map (·.triple), row.target.triple⟩ : Prox.BaseClaim) := by
  rw [claimAt_actual K cur row code hcode hk hkept, hc]
  rfl

def storedStages := K12Instances.proof_1_2

theorem stored_stage_folds : (storedStages.map (·.k)).sum = 15 := by decide +kernel

theorem stored_base_cells : 3 * ((storedStages.getLast!).C.l) = 768 := by decide +kernel

end FlashVerify.Lane.Prox.K12Settle
