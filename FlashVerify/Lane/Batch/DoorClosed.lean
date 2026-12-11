import FlashVerify.Tables.TokenRead
import OnBytes.Model.Tail

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Closed forms of the BZ and ZZ door rows (Δ dropped, lead decision 13 Nov)

Each chunk that lays door rows adds each row's share Ψ to BASE's running claim by arithmetic
(`docs/reviews/fable52-delta-format.md` §4, §6; `docs/lane-notes/K10-delta.md` §9). For a block of
2^n columns, Ψ is the inner product of the row's column weights with a product vector
`prodW n ψ` (one pair `(ψ t false, ψ t true)` per column bit t). This file gives the closed forms
the circuit evaluates, as lemmas on upstream's own functions:

* §1 generic: `prodW`, `prodW_split`, `sum_prodW`, `sum_mul_prodW_split`, `sum_rank1`;
* §2 weight shapes: `eqW_eq_prodW`, `eqW_split`, `pow_eq_prodW`, `two_pow_mod32_eq_prodW`;
* §3 upstream reads: `eqTab_entry_prod` (from `TokenRead.readV_eqTab`), `readV_powers`,
  `readE_ofNat`, `readE_scaleNat`, `readV_runLoop` (`Trees.runLoop`), `leadF_weight`,
  `tieLeft_entry`;
* §4 rows: `eqRun_piece`/`eqRun_window` (ZZ rows 0,1: cut and shifted `eqTab`),
  `bzEq_window` (BZ rows 0,1), `bzOnes_window` (BZ row 2), `reads_window`/`reads_window_full`
  (ZZ row 2, `phi ⊗ powers`), `tie_entry_running` (ZZ row 3, entry by entry).

Notes for the circuit writer: `docs/lane-notes/door-closed.md`.
-/

namespace FlashVerify.Lane.Batch.DoorClosed

open OnBytes.Slice (readE readV readL eqW eqW_def readE_mul readE_one readE_zero readE_add
  readE_scale readE_pow readE_ofF readE_of_isZeroE)

/-! ## 1. Products over the bits of an index -/

section Generic
variable {K : Type*} [CommRing K]

/-- The product over the n low bits of i of `f t (bit t of i)`. A Ψ push-forward on a block of
2^n columns is such a product; so are `eqW`, `x^i` and `2^(i mod 32)` (§2). -/
def prodW (n : ℕ) (f : ℕ → Bool → K) (i : ℕ) : K := ∏ t : Fin n, f t.val (i.testBit t.val)

/-- Low a bits and high b bits. -/
theorem prodW_split (a b : ℕ) (f : ℕ → Bool → K) (h c : ℕ) (hc : c < 2 ^ a) :
    prodW (a + b) f (h * 2 ^ a + c) = prodW a f c * prodW b (fun t => f (a + t)) h := by
  unfold prodW
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    simp only [Fin.val_castAdd]
    congr 1
    have e : (h * 2 ^ a + c) % 2 ^ a = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have e2 := congrArg (fun x => Nat.testBit x t.val) e
    simp only at e2
    rw [← e2, Nat.testBit_mod_two_pow]
    simp [t.isLt]
  · refine Finset.prod_congr rfl fun t _ => ?_
    simp only [Fin.val_natAdd]
    congr 1
    have e : (h * 2 ^ a + c) / 2 ^ a = h := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hc,
        Nat.zero_add]
    have e2 := congrArg (fun x => Nat.testBit x t.val) e
    simp only at e2
    -- name the occurrence: a bare `Nat.add_comm` rewrites `c + h * 2 ^ a` instead of the index.
    rw [← e2, Nat.testBit_div_two_pow, Nat.add_comm a t.val]

theorem prodW_mul (n : ℕ) (f g : ℕ → Bool → K) (i : ℕ) :
    prodW n f i * prodW n g i = prodW n (fun t b => f t b * g t b) i := by
  unfold prodW
  rw [← Finset.prod_mul_distrib]

theorem sum_range_mul (m N : ℕ) (v : ℕ → K) :
    ∑ i ∈ Finset.range (m * N), v i =
      ∑ h ∈ Finset.range m, ∑ c ∈ Finset.range N, v (h * N + c) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **The split of a Ψ inner product** into 2^b pieces of 2^a columns: no structure assumed. -/
theorem sum_mul_prodW_split (a b : ℕ) (ψ : ℕ → Bool → K) (v : ℕ → K) :
    ∑ i ∈ Finset.range (2 ^ (a + b)), v i * prodW (a + b) ψ i =
      ∑ h ∈ Finset.range (2 ^ b), prodW b (fun t => ψ (a + t)) h *
        ∑ c ∈ Finset.range (2 ^ a), v (h * 2 ^ a + c) * prodW a ψ c := by
  rw [show 2 ^ (a + b) = 2 ^ b * 2 ^ a by rw [pow_add, Nat.mul_comm], sum_range_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [prodW_split a b ψ h c (Finset.mem_range.mp hc)]
  ring

/-- **Aligned rank-1 pieces**: if entry `h·2^a + c` is `K' h · g c`, the inner product is
(Σ_h K' h · Ψ_high h) · (Σ_c g c · Ψ_low c). -/
theorem sum_rank1 (a b : ℕ) (ψ : ℕ → Bool → K) (v K' g : ℕ → K)
    (hv : ∀ h c, h < 2 ^ b → c < 2 ^ a → v (h * 2 ^ a + c) = K' h * g c) :
    ∑ i ∈ Finset.range (2 ^ (a + b)), v i * prodW (a + b) ψ i =
      (∑ h ∈ Finset.range (2 ^ b), K' h * prodW b (fun t => ψ (a + t)) h) *
        ∑ c ∈ Finset.range (2 ^ a), g c * prodW a ψ c := by
  rw [sum_mul_prodW_split, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h hh => ?_
  have e : ∑ c ∈ Finset.range (2 ^ a), v (h * 2 ^ a + c) * prodW a ψ c =
      K' h * ∑ c ∈ Finset.range (2 ^ a), g c * prodW a ψ c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hv h c (Finset.mem_range.mp hh) (Finset.mem_range.mp hc)]
    ring
  rw [e]
  ring

/-- **A product over the bits sums to a product of pair sums** (O(n) work). -/
theorem sum_prodW (n : ℕ) (f : ℕ → Bool → K) :
    ∑ i ∈ Finset.range (2 ^ n), prodW n f i = ∏ t : Fin n, (f t.val false + f t.val true) := by
  induction n with
  | zero => simp [prodW]
  | succ n ih =>
    have h := sum_mul_prodW_split n 1 f (fun _ => 1)
    simp only [one_mul] at h
    rw [h, ih, Fin.prod_univ_castSucc]
    simp [prodW, Finset.sum_range_succ, Fin.val_last]
    ring

/-- Two products over the same bits: the sum is O(n). -/
theorem sum_prodW_mul (n : ℕ) (f g : ℕ → Bool → K) :
    ∑ i ∈ Finset.range (2 ^ n), prodW n f i * prodW n g i =
      ∏ t : Fin n, (f t.val false * g t.val false + f t.val true * g t.val true) := by
  simp only [prodW_mul]
  exact sum_prodW n _

/-! ## 2. Weight shapes as products over bits -/

/-- The eq pair of coordinate t: `(1 - z t, z t)`. -/
def eqPair (z : ℕ → K) (t : ℕ) (b : Bool) : K := if b then z t else 1 - z t

/-- The power pair of bit t: `(1, x^(2^t))`. -/
def powPair (x : K) (t : ℕ) (b : Bool) : K := if b then x ^ 2 ^ t else 1

/-- BZ row 2's pair of bit t: `(1, 2^(2^t))` for t < 5, `(1, 1)` above. -/
def onesPair (t : ℕ) (b : Bool) : K := if b = true ∧ t < 5 then 2 ^ 2 ^ t else 1

theorem pow_eq_prodW (b : ℕ) : ∀ (x : K) (h : ℕ), h < 2 ^ b → x ^ h = prodW b (powPair x) h := by
  induction b with
  | zero =>
    intro x h hh
    have : h = 0 := by simpa using hh
    subst this
    simp [prodW]
  | succ b ih =>
    intro x h hh
    have hs := prodW_split 1 b (powPair x) (h / 2) (h % 2) (by simpa using Nat.mod_lt h two_pos)
    have hh' : h / 2 * 2 ^ 1 + h % 2 = h := by omega
    rw [hh', Nat.add_comm 1 b] at hs
    rw [hs]
    have hp : (fun t => powPair x (1 + t)) = powPair (x ^ 2) := by
      funext t bit
      simp only [powPair]
      rw [← pow_mul, ← pow_succ', Nat.add_comm]
    rw [hp, ← ih (x ^ 2) (h / 2) (by rw [pow_succ] at hh; omega)]
    have h1 : prodW 1 (powPair x) (h % 2) = x ^ (h % 2) := by
      rcases Nat.mod_two_eq_zero_or_one h with e | e <;> rw [e] <;> simp [prodW, powPair]
    rw [h1, ← pow_mul, ← pow_add]
    congr 1
    omega

theorem eqW_split (n a : ℕ) (ha : a ≤ n) (z : ℕ → Cb.Gl.E) (d c : ℕ) (hc : c < 2 ^ a) :
    eqW n z (d * 2 ^ a + c) = eqW a z c * eqW (n - a) (fun t => z (a + t)) d := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left]
  exact prodW_split a b (eqPair z) d c hc

theorem eqW_eq_prodW (n : ℕ) (z : ℕ → Cb.Gl.E) (i : ℕ) : eqW n z i = prodW n (eqPair z) i := rfl

theorem two_pow_mod32_eq_prodW (m u : ℕ) (hu : u < 2 ^ m) :
    (2 : K) ^ (u % 32) = prodW m onesPair u := by
  by_cases hm : m ≤ 5
  · have h32 : u < 32 := lt_of_lt_of_le hu
      (le_trans (Nat.pow_le_pow_right two_pos hm) (by norm_num))
    rw [Nat.mod_eq_of_lt h32, pow_eq_prodW m (2 : K) u hu]
    unfold prodW
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht : t.val < 5 := by have := t.isLt; omega
    simp [onesPair, powPair, ht]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ m by omega)
    have hlt : u % 32 < 2 ^ 5 := by have := Nat.mod_lt u (show 32 > 0 by norm_num); norm_num; omega
    have hs := prodW_split (K := K) 5 b onesPair (u / 32) (u % 32) hlt
    have hu' : u / 32 * 2 ^ 5 + u % 32 = u := by norm_num; omega
    rw [hu'] at hs
    rw [hs]
    have h1 : prodW b (fun t => (onesPair (5 + t) : Bool → K)) (u / 32) = 1 := by
      unfold prodW
      exact Finset.prod_eq_one fun t _ => by simp [onesPair]
    rw [h1, mul_one, pow_eq_prodW 5 (2 : K) _ hlt]
    unfold prodW
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [onesPair, powPair, t.isLt]

/-- The geometric part: Σ_{h<2^b} x^h Ψ h = ∏_t (ψ t 0 + x^(2^t) ψ t 1). -/
theorem sum_pow_mul_prodW (b : ℕ) (x : K) (ψ : ℕ → Bool → K) :
    ∑ h ∈ Finset.range (2 ^ b), x ^ h * prodW b ψ h =
      ∏ t : Fin b, (ψ t.val false + x ^ 2 ^ t.val * ψ t.val true) := by
  rw [Finset.sum_congr rfl fun h hh => by rw [pow_eq_prodW b x h (Finset.mem_range.mp hh)],
    sum_prodW_mul]
  simp [powPair]

end Generic

/-! ## 3. Upstream functions, read in E -/

/-- Coordinate t of an `eqTab` point, lowest bit first (upstream gives coordinate 0 to the top
bit, so the point is reversed). -/
def zRev (z : Array OnBytes.E) (t : ℕ) : Cb.Gl.E := readL z.toList.reverse t

/-- **Entry j of upstream's `eqTab z`** (`OnBytes/Model/Frame.lean:112`) is the product over the
bits of j (reuses `TokenRead.readV_eqTab`). -/
theorem eqTab_entry_prod (z : Array OnBytes.E) (j : ℕ) (hj : j < 2 ^ z.size) :
    readV (OnBytes.Model.eqTab z) j = prodW z.size (eqPair (zRev z)) j :=
  FlashVerify.Tables.TokenRead.readV_eqTab z j hj

theorem powersLoop_size (x : OnBytes.E) : ∀ (n : ℕ) (c : OnBytes.E) (a : Array OnBytes.E),
    (OnBytes.Model.powersLoop x n c a).size = a.size + n
  | 0, _, _ => rfl
  | n + 1, c, a => by
    rw [OnBytes.Model.powersLoop, powersLoop_size x n, Array.size_push]
    omega

theorem powersLoop_old (x : OnBytes.E) : ∀ (n : ℕ) (c : OnBytes.E) (a : Array OnBytes.E) (j : ℕ),
    j < a.size → (OnBytes.Model.powersLoop x n c a).getD j OnBytes.zeroE = a.getD j OnBytes.zeroE
  | 0, _, _, _, _ => rfl
  | n + 1, c, a, j, h => by
    rw [OnBytes.Model.powersLoop, powersLoop_old x n _ _ j (by rw [Array.size_push]; omega)]
    simp [Array.getD, Array.getElem_push, h, Nat.lt_succ_of_lt h]

theorem powersLoop_val (x : OnBytes.E) : ∀ (n : ℕ) (c : OnBytes.E) (a : Array OnBytes.E) (i : ℕ),
    i < n → readE ((OnBytes.Model.powersLoop x n c a).getD (a.size + i) OnBytes.zeroE) =
      readE c * readE x ^ i
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, a, 0, _ => by
    rw [OnBytes.Model.powersLoop, Nat.add_zero,
      powersLoop_old x n _ _ a.size (by rw [Array.size_push]; omega)]
    simp [Array.getD]
  | n + 1, c, a, i + 1, h => by
    have e : a.size + (i + 1) = (a.push c).size + i := by rw [Array.size_push]; omega
    rw [OnBytes.Model.powersLoop, e, powersLoop_val x n _ _ i (by omega), readE_mul, pow_succ]
    ring

theorem powers_size (x : OnBytes.E) (n : ℕ) : (OnBytes.Model.powers x n).size = n := by
  have := powersLoop_size x n OnBytes.oneE (Array.emptyWithCapacity n)
  simpa using this

/-- **Upstream's `powers x n`** (`Frame.lean:84`): entry i is x^i. -/
theorem readV_powers (x : OnBytes.E) (n i : ℕ) (hi : i < n) :
    readV (OnBytes.Model.powers x n) i = readE x ^ i := by
  have := powersLoop_val x n OnBytes.oneE (Array.emptyWithCapacity n) i hi
  have e0 : (Array.emptyWithCapacity n : Array OnBytes.E).size = 0 := rfl
  rw [e0, Nat.zero_add, readE_one, one_mul] at this
  exact this

theorem pW_toNat : OnBytes.pW.toNat = 18446744069414584321 := rfl

theorem toF_fOfNat (v : ℕ) (hv : v < OnBytes.pW.toNat) :
    OnBytes.Slice.toF (OnBytes.Model.fOfNat v) = (v : Cb.Gl.F) := by
  unfold OnBytes.Model.fOfNat OnBytes.Slice.toF
  rw [Nat.mod_eq_of_lt hv]
  rw [pW_toNat] at hv
  congr 1
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- Upstream's `ofNat v` (`Frame.lean:70`) reads as v, for v below p. -/
theorem readE_ofNat (v : ℕ) (hv : v < OnBytes.pW.toNat) :
    readE (OnBytes.Model.ofNat v) = (v : Cb.Gl.E) := by
  unfold OnBytes.Model.ofNat
  rw [readE_ofF, toF_fOfNat v hv, map_natCast]

/-- Upstream's `scaleNat x v` (`Frame.lean:76`) reads as v · x, for v below p. -/
theorem readE_scaleNat (x : OnBytes.E) (v : ℕ) (hv : v < OnBytes.pW.toNat) :
    readE (OnBytes.Model.scaleNat x v) = (v : Cb.Gl.E) * readE x := by
  unfold OnBytes.Model.scaleNat
  rw [readE_scale, toF_fOfNat v hv, Algebra.smul_def, map_natCast]

/-- `highDigit x = 2^10 · x` (`Tail.lean:924`), the high plane's factor. -/
theorem readE_highDigit (x : OnBytes.E) :
    readE (OnBytes.Model.HTailF2.highDigit x) = (2 ^ 10 : Cb.Gl.E) * readE x := by
  unfold OnBytes.Model.HTailF2.highDigit
  rw [readE_scaleNat x _ (by rw [pW_toNat]; unfold OnBytes.Model.t2D0; norm_num)]
  unfold OnBytes.Model.t2D0
  norm_num

/-- **A claim's weight on a reads/ties run**: the claim's own θ^(index) times `leadF`'s factor
is θ^(planClaims + first) (`Tail.lean:757`). -/
theorem leadF_weight (F : OnBytes.Model.Fork) (first : ℕ) (lead : OnBytes.E)
    (h : OnBytes.Model.HTailF2.leadF F first = some lead) :
    readE (OnBytes.powE F.theta F.nClaim) * readE lead =
      readE F.theta ^ (F.planClaimsF + first) := by
  unfold OnBytes.Model.HTailF2.leadF at h
  split_ifs at h with hc
  cases h
  rw [readE_pow, readE_pow, ← pow_add]
  congr 1
  omega

/-! ### Runs (`Trees.runLoop`) -/

/-- The value a run puts on column x: `k · w(x - first)` on `[first, first + n)`, else 0. -/
def runVal (k : Cb.Gl.E) (wv : ℕ → Cb.Gl.E) (first n x : ℕ) : Cb.Gl.E :=
  if first ≤ x ∧ x < first + n then k * wv (x - first) else 0

theorem readV_step (L : Array OnBytes.E) (j : ℕ) (hj : j < L.size) (kc y : OnBytes.E) (x : ℕ) :
    readV (if OnBytes.isZeroE y then L else L.modify j fun v => OnBytes.addE v (OnBytes.mulE kc y)) x =
      readV L x + (if x = j then readE kc * readE y else 0) := by
  split
  · rename_i hz
    rw [readE_of_isZeroE y hz]
    split <;> simp
  · unfold readV
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases hx : x = j
    · subst hx
      simp [hj, readE_add, readE_mul]
    · rw [if_neg (Ne.symm hx), if_neg hx, add_zero]

/-- **Upstream's run loop** (`OnBytes/Model/Trees.lean:297`): after it, column x of L has gained
`runVal kc w` (with the weights read from `w0` on), when the run fits in L. -/
theorem readV_runLoop (kc : OnBytes.E) (w : Array OnBytes.E) (w0 first : ℕ) :
    ∀ (count i : ℕ) (L : Array OnBytes.E), first + i + count ≤ L.size → ∀ x,
      readV (OnBytes.Model.runLoop kc w w0 first count i L) x =
        readV L x + (if first + i ≤ x ∧ x < first + i + count then
          readE kc * readV w (w0 + (x - first)) else 0)
  | 0, i, L, _, x => by
    rw [OnBytes.Model.runLoop, if_neg (by omega), add_zero]
  | count + 1, i, L, hL, x => by
    rw [OnBytes.Model.runLoop]
    have hsz : (if OnBytes.isZeroE (w.getD (w0 + i) OnBytes.zeroE) then L else
        L.modify (first + i) fun v => OnBytes.addE v
          (OnBytes.mulE kc (w.getD (w0 + i) OnBytes.zeroE))).size = L.size := by
      split <;> simp
    rw [readV_runLoop kc w w0 first count (i + 1) _ (by rw [hsz]; omega) x,
      readV_step L (first + i) (by omega)]
    by_cases hx : x = first + i
    · subst hx
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
      have : w0 + (first + i - first) = w0 + i := by omega
      rw [this, add_zero]
      rfl
    · rw [if_neg hx, add_zero]
      congr 1
      by_cases hr : first + (i + 1) ≤ x ∧ x < first + (i + 1) + count
      · rw [if_pos hr, if_pos (by omega)]
      · rw [if_neg hr, if_neg (by omega)]

/-- With `w0 = 0` the run loop adds exactly `runVal`. -/
theorem readV_runLoop0 (kc : OnBytes.E) (w : Array OnBytes.E) (first count : ℕ)
    (L : Array OnBytes.E) (hL : first + count ≤ L.size) (x : ℕ) :
    readV (OnBytes.Model.runLoop kc w 0 first count 0 L) x =
      readV L x + runVal (readE kc) (readV w) first count x := by
  rw [readV_runLoop kc w 0 first count 0 L (by omega) x]
  simp [runVal]

/-! ### The tie weights (`FormF.tieLeft`) -/

theorem toF_radixPower (l : ℕ) (hl : l < 3) :
    OnBytes.Slice.toF (OnBytes.Model.radixPower l) = ((OnBytes.Model.radb ^ l : ℕ) : Cb.Gl.F) := by
  unfold OnBytes.Model.radixPower OnBytes.Slice.toF
  congr 1
  rw [UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  unfold OnBytes.Model.radb OnBytes.Model.lrad
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> norm_num

/-- **Entry i of the ties row's left weights** (`tieLeft`, `OnBytes/Model/FormF.lean:197`, with
`rows = powers λ Rr` and `lo = #[1]`, J = 1, as `powersF` sets them, `Tail.lean:738-754`):
`B^(i mod 3) · λ^⌊i/3⌋`, B = radb = 2^20. -/
theorem tieLeft_entry (s : OnBytes.Model.ShP) (lam : OnBytes.E) (hJ : s.J = 1)
    (w : Array OnBytes.E)
    (hw : OnBytes.Model.tieLeft s (OnBytes.Model.powers lam s.Rr) #[OnBytes.oneE] = some w)
    (i : ℕ) (hi : i < s.m) (hr : i / 3 < s.Rr) :
    readV w i = ((OnBytes.Model.radb ^ (i % 3) : ℕ) : Cb.Gl.E) * readE lam ^ (i / 3) := by
  unfold OnBytes.Model.tieLeft at hw
  simp only [powers_size, hJ, List.size_toArray, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
  subst hw
  have hl : OnBytes.Model.lanes = 3 := rfl
  unfold readV
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hi]
  simp only [Option.map_some, Option.getD_some, hl, Nat.div_one, Nat.mod_one]
  rw [readE_scale, readE_mul, toF_radixPower _ (Nat.mod_lt _ (by norm_num)), Algebra.smul_def,
    map_natCast]
  have h1 : readE (#[OnBytes.oneE].getD 0 OnBytes.zeroE) = 1 := readE_one
  have h2 : readE ((OnBytes.Model.powers lam s.Rr).getD (i / 3) OnBytes.zeroE) = readE lam ^ (i / 3) :=
    readV_powers lam s.Rr (i / 3) hr
  rw [h1, h2, mul_one]

/-! ## 4. The rows' closed forms -/

/-! ### ZZ rows 0, 1 (pieces) and BZ rows 0, 1: a cut and shifted `eqTab` -/

/-- The factor of aligned piece g (columns `[g·2^a, (g+1)·2^a)`) of a run `coef · eqTab z` laid
at `first = f'·2^a` with `n = n'·2^a` columns: zero outside the run, else
`k · eq(high coordinates, g - f')`. -/
def eqPieceK (k : Cb.Gl.E) (z : Array OnBytes.E) (a f' n' g : ℕ) : Cb.Gl.E :=
  if f' ≤ g ∧ g < f' + n' then k * eqW (z.size - a) (fun t => zRev z (a + t)) (g - f') else 0

theorem le_iff_mul_add {A f g c : ℕ} (hc : c < A) : f * A ≤ g * A + c ↔ f ≤ g := by
  constructor
  · intro h
    by_contra hfg
    have : (g + 1) * A ≤ f * A := Nat.mul_le_mul_right A (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · intro h
    have := Nat.mul_le_mul_right A h
    omega

theorem lt_iff_mul_add {A g c m : ℕ} (hc : c < A) : g * A + c < m * A ↔ g < m := by
  constructor
  · intro h
    by_contra hgm
    have : m * A ≤ g * A := Nat.mul_le_mul_right A (by omega)
    omega
  · intro h
    have : (g + 1) * A ≤ m * A := Nat.mul_le_mul_right A h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- **A cut and shifted eq table splits into aligned product pieces** (item 2). The run's
start, length and the column are counted in pieces of 2^a; the offset need not be aligned to the
block, only to 2^a (on ZZ: c0 ∈ {0, mz}, mz a multiple of 2^13). -/
theorem eqRun_piece (k : Cb.Gl.E) (z : Array OnBytes.E) (a f' n' g c : ℕ) (ha : a ≤ z.size)
    (hn : n' * 2 ^ a ≤ 2 ^ z.size) (hc : c < 2 ^ a) :
    runVal k (readV (OnBytes.Model.eqTab z)) (f' * 2 ^ a) (n' * 2 ^ a) (g * 2 ^ a + c) =
      eqPieceK k z a f' n' g * eqW a (zRev z) c := by
  unfold runVal eqPieceK
  have e : (f' + n') * 2 ^ a = f' * 2 ^ a + n' * 2 ^ a := Nat.add_mul _ _ _
  by_cases hin : f' ≤ g ∧ g < f' + n'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hin.1
    have h1 : f' * 2 ^ a ≤ (f' + d) * 2 ^ a + c ∧ (f' + d) * 2 ^ a + c < f' * 2 ^ a + n' * 2 ^ a := by
      rw [← e]
      exact ⟨(le_iff_mul_add hc).2 hin.1, (lt_iff_mul_add hc).2 hin.2⟩
    rw [if_pos h1, if_pos hin, Nat.add_sub_cancel_left]
    have hx : (f' + d) * 2 ^ a + c - f' * 2 ^ a = d * 2 ^ a + c := by
      rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_cancel_left]
    have hd : d * 2 ^ a + c < 2 ^ z.size :=
      lt_of_lt_of_le ((lt_iff_mul_add hc).2 (by omega)) hn
    rw [hx, eqTab_entry_prod z _ hd, ← eqW_eq_prodW, eqW_split z.size a ha _ d c hc]
    ring
  · rw [if_neg hin, zero_mul, if_neg]
    rw [← e]
    intro h
    exact hin ⟨(le_iff_mul_add hc).1 h.1, (lt_iff_mul_add hc).1 h.2⟩

/-- **ZZ rows 0, 1 on a block** (items 2 and 4): a block of 2^(a+b) columns from `F'·2^a`, Ψ a
product over the block's bits. The inner product is a sum over the 2^b aligned pieces of
(piece factor · high Ψ) times one product over the a low bits: O(2^b·(#vars)) work. -/
theorem eqRun_window (k : Cb.Gl.E) (z : Array OnBytes.E) (a b f' n' F' : ℕ) (ha : a ≤ z.size)
    (hn : n' * 2 ^ a ≤ 2 ^ z.size) (ψ : ℕ → Bool → Cb.Gl.E) :
    ∑ i ∈ Finset.range (2 ^ (a + b)),
        runVal k (readV (OnBytes.Model.eqTab z)) (f' * 2 ^ a) (n' * 2 ^ a) (F' * 2 ^ a + i) *
          prodW (a + b) ψ i =
      (∑ h ∈ Finset.range (2 ^ b), eqPieceK k z a f' n' (F' + h) * prodW b (fun t => ψ (a + t)) h) *
        ∏ t : Fin a, ((1 - zRev z t.val) * ψ t.val false + zRev z t.val * ψ t.val true) := by
  rw [sum_rank1 a b ψ _ (fun h => eqPieceK k z a f' n' (F' + h)) (fun c => eqW a (zRev z) c)]
  · congr 1
    simp only [eqW_eq_prodW]
    rw [sum_prodW_mul]
    simp [eqPair]
  · intro h c _ hc
    rw [show F' * 2 ^ a + (h * 2 ^ a + c) = (F' + h) * 2 ^ a + c by ring]
    exact eqRun_piece k z a f' n' (F' + h) c ha hn hc

/-- **BZ rows 0, 1** (`linBits9`, `Tail.lean:882-899`): the run starts at 0 and covers all 2^m
columns of `eqTab z`; on an aligned block of 2^a columns (block number F') the inner product is one
product: `k · eq(high coordinates, F') · ∏_{t<a} ((1 - z_t) ψ_t(0) + z_t ψ_t(1))`, O(m) work. -/
theorem bzEq_window (k : Cb.Gl.E) (z : Array OnBytes.E) (a F' : ℕ) (ha : a ≤ z.size)
    (hF : F' < 2 ^ (z.size - a)) (ψ : ℕ → Bool → Cb.Gl.E) :
    ∑ i ∈ Finset.range (2 ^ a),
        runVal k (readV (OnBytes.Model.eqTab z)) 0 (2 ^ z.size) (F' * 2 ^ a + i) * prodW a ψ i =
      k * eqW (z.size - a) (fun t => zRev z (a + t)) F' *
        ∏ t : Fin a, ((1 - zRev z t.val) * ψ t.val false + zRev z t.val * ψ t.val true) := by
  have hm : 2 ^ (z.size - a) * 2 ^ a = 2 ^ z.size := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  have := eqRun_window k z a 0 0 (2 ^ (z.size - a)) F' ha (by rw [hm]) ψ
  rw [Nat.zero_mul, hm] at this
  simp only [Nat.add_zero, pow_zero, Finset.range_one, Finset.sum_singleton] at this
  rw [this]
  unfold eqPieceK prodW
  rw [if_pos ⟨Nat.zero_le _, by omega⟩]
  simp

/-- **BZ row 2** (`linBits9`, `Tail.lean:897`): the weights `ofNat (2^(u mod 32))`; entry u. -/
theorem bzOnes_entry (KB u : ℕ) (hu : u < KB) :
    readV ((Array.range KB).map fun u => OnBytes.Model.ofNat (2 ^ (u % 32))) u = 2 ^ (u % 32) := by
  unfold readV
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hu]
  simp only [Option.map_some, Option.getD_some]
  rw [readE_ofNat _ (by
    rw [pW_toNat]
    have : 2 ^ (u % 32) < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))
    omega)]
  push_cast
  rfl

/-- **BZ row 2 on an aligned block** of 2^a columns (block number F') of the 2^m columns: one
product, O(m) work. -/
theorem bzOnes_window (k : Cb.Gl.E) (m a F' : ℕ) (ha : a ≤ m) (hF : F' < 2 ^ (m - a))
    (ψ : ℕ → Bool → Cb.Gl.E) :
    ∑ i ∈ Finset.range (2 ^ a),
        runVal k (readV ((Array.range (2 ^ m)).map fun u => OnBytes.Model.ofNat (2 ^ (u % 32))))
          0 (2 ^ m) (F' * 2 ^ a + i) * prodW a ψ i =
      k * prodW (m - a) (fun t => onesPair (a + t)) F' *
        ∏ t : Fin a, (ψ t.val false + (if t.val < 5 then (2 : Cb.Gl.E) ^ 2 ^ t.val else 1) *
          ψ t.val true) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left] at hF ⊢
  have hlt : ∀ i, i < 2 ^ a → F' * 2 ^ a + i < 2 ^ (a + b) := by
    intro i hi
    have : F' * 2 ^ a + i < 2 ^ b * 2 ^ a := (lt_iff_mul_add hi).2 hF
    rw [pow_add, Nat.mul_comm (2 ^ a)]
    exact this
  have e : ∀ i ∈ Finset.range (2 ^ a),
      runVal k (readV ((Array.range (2 ^ (a + b))).map fun u => OnBytes.Model.ofNat (2 ^ (u % 32))))
          0 (2 ^ (a + b)) (F' * 2 ^ a + i) * prodW a ψ i =
        k * prodW b (fun t => onesPair (a + t)) F' * (prodW a onesPair i * prodW a ψ i) := by
    intro i hi
    have hi' := hlt i (Finset.mem_range.mp hi)
    unfold runVal
    rw [if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero, bzOnes_entry _ _ hi',
      two_pow_mod32_eq_prodW (a + b) _ hi', prodW_split a b _ F' i (Finset.mem_range.mp hi)]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_prodW_mul]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t.val < 5 <;> simp [onesPair, ht]

/-! ### ZZ row 2 (reads): `phi ⊗ powers` -/

/-- Runs laid back to back (segment sg at `base + sg·len`, `len` columns): column
`base + h·len + j` gets only segment h's value. -/
theorem sum_runVal_segments (k : ℕ → Cb.Gl.E) (wv : ℕ → Cb.Gl.E) (base len S h j : ℕ)
    (hj : j < len) :
    ∑ sg ∈ Finset.range S, runVal (k sg) wv (base + sg * len) len (base + h * len + j) =
      if h < S then k h * wv j else 0 := by
  have hoff : ∀ sg, sg ≠ h → runVal (k sg) wv (base + sg * len) len (base + h * len + j) = 0 := by
    intro sg hne
    unfold runVal
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have h1' : sg * len ≤ h * len + j := by omega
    have h2' : h * len + j < (sg + 1) * len := by rw [Nat.add_mul, Nat.one_mul]; omega
    have a1 : sg ≤ h := (le_iff_mul_add hj).1 h1'
    have a2 : h < sg + 1 := (lt_iff_mul_add hj).1 h2'
    omega
  by_cases hS : h < S
  · rw [if_pos hS, Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr hS)
      (fun sg _ hne => hoff sg hne)]
    unfold runVal
    rw [if_pos ⟨by omega, by omega⟩]
    congr 2
    omega
  · rw [if_neg hS]
    exact Finset.sum_eq_zero fun sg hsg => hoff sg (by
      intro e; subst e; exact hS (Finset.mem_range.mp hsg))

/-- **ZZ row 2 (reads) on a block** (items 3 and 4): segments of `len = 2^l` columns from `base`,
segment sg with factor `C·λ^sg` and weights `phi` (`linRead`, `Tail.lean:977-998`: coef `lead`,
`w = Fn.phi`, `n = Fn.len`; `laid` rises by one per segment, so by `leadF_weight` the claim's
factor is `θ^(planClaims + eqFirst[NM] + laid0·stepF) · (θ^stepF)^sg`). A block that starts at
segment g0 and spans 2^b segments: (geometric factor sum) · (one dense phi sum). -/
theorem reads_window (C lam : Cb.Gl.E) (phiV : ℕ → Cb.Gl.E) (base l b S g0 : ℕ)
    (ψ : ℕ → Bool → Cb.Gl.E) :
    ∑ i ∈ Finset.range (2 ^ (l + b)),
        (∑ sg ∈ Finset.range S, runVal (C * lam ^ sg) phiV (base + sg * 2 ^ l) (2 ^ l)
          (base + g0 * 2 ^ l + i)) * prodW (l + b) ψ i =
      (∑ h ∈ Finset.range (2 ^ b), (if g0 + h < S then C * lam ^ (g0 + h) else 0) *
          prodW b (fun t => ψ (l + t)) h) *
        ∑ j ∈ Finset.range (2 ^ l), phiV j * prodW l ψ j := by
  apply sum_rank1
  intro h c _ hc
  rw [show base + g0 * 2 ^ l + (h * 2 ^ l + c) = base + (g0 + h) * 2 ^ l + c by ring,
    sum_runVal_segments (fun sg => C * lam ^ sg) phiV base (2 ^ l) S (g0 + h) c hc]
  split <;> simp

/-- **ZZ row 2, block inside the segments**: the factor sum is a product, O(b) work, plus the
dense phi sum (the table's own phi, `len` cells). -/
theorem reads_window_full (C lam : Cb.Gl.E) (phiV : ℕ → Cb.Gl.E) (base l b S g0 : ℕ)
    (hS : g0 + 2 ^ b ≤ S) (ψ : ℕ → Bool → Cb.Gl.E) :
    ∑ i ∈ Finset.range (2 ^ (l + b)),
        (∑ sg ∈ Finset.range S, runVal (C * lam ^ sg) phiV (base + sg * 2 ^ l) (2 ^ l)
          (base + g0 * 2 ^ l + i)) * prodW (l + b) ψ i =
      C * lam ^ g0 * (∏ t : Fin b, (ψ (l + t.val) false + lam ^ 2 ^ t.val * ψ (l + t.val) true)) *
        ∑ j ∈ Finset.range (2 ^ l), phiV j * prodW l ψ j := by
  rw [reads_window]
  congr 1
  have e : ∀ h ∈ Finset.range (2 ^ b), (if g0 + h < S then C * lam ^ (g0 + h) else 0) *
      prodW b (fun t => ψ (l + t)) h = C * lam ^ g0 * (lam ^ h * prodW b (fun t => ψ (l + t)) h) := by
    intro h hh
    rw [if_pos (by have := Finset.mem_range.mp hh; omega), pow_add]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_pow_mul_prodW]

/-! ### ZZ row 3 (ties): entry by entry -/

/-- The running product: `a_0 = 1`, `a_{i+1} = a_i · λ` after every third entry. -/
def tieAcc {K : Type*} [CommRing K] (lam : K) : ℕ → K
  | 0 => 1
  | i + 1 => if i % 3 = 2 then tieAcc lam i * lam else tieAcc lam i

theorem tieAcc_eq {K : Type*} [CommRing K] (lam : K) (i : ℕ) : tieAcc lam i = lam ^ (i / 3) := by
  induction i with
  | zero => simp [tieAcc]
  | succ i ih =>
    unfold tieAcc
    rw [ih]
    split
    · rw [show (i + 1) / 3 = i / 3 + 1 by omega, pow_succ]
    · rw [show (i + 1) / 3 = i / 3 by omega]

/-- **ZZ row 3, entry i** (item 5): `tieLeft`'s weight is `B^(i mod 3)` times the running product
`tieAcc λ i = λ^⌊i/3⌋`. -/
theorem tie_entry_running (s : OnBytes.Model.ShP) (lam : OnBytes.E) (hJ : s.J = 1)
    (w : Array OnBytes.E)
    (hw : OnBytes.Model.tieLeft s (OnBytes.Model.powers lam s.Rr) #[OnBytes.oneE] = some w)
    (i : ℕ) (hi : i < s.m) (hr : i / 3 < s.Rr) :
    readV w i = ((OnBytes.Model.radb ^ (i % 3) : ℕ) : Cb.Gl.E) * tieAcc (readE lam) i := by
  rw [tieLeft_entry s lam hJ w hw i hi hr, tieAcc_eq]

end FlashVerify.Lane.Batch.DoorClosed

