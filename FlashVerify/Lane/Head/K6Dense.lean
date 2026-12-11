import FlashVerify.Tables.HeadDense
import FlashVerify.Tables.TokenRead
import FlashVerify.Contract.Blob
import OnBytes.Model.Calls

/-!
# K6-1: the dense head

The head's logits claim pairs the vocabulary factor `AV[v] = wx·psi[v] − sR·ew0[v]`
(`OnBytes/Model/Head.lean:56-77`) with the column eq table eqW(X, v). Its value is

  wx · (token sum) − sR · (dense sum)

* the **token sum** is the specialised token path of `TokenRead.readE_dot_psi_eqTab`:
  Σ_t et[t] · eqW(X, tok t), one bit product per token (never a V-long table);
* the **dense sum** Σ_{v<V} eqW(zj, pos v) · eqW(X, v) over the columns `pos` of segment HD0
  (`HeadForms.ewOf`). It is `Dense.denseRec` (O(bits²) products) once the column map is aligned.

§1 closes the gap left in `Tables/HeadDense.lean`: the columns that upstream's `place` gives a
segment (`OnBytes/Model/Calls.lean`, `columnsOf (piecesBelow …)`) satisfy `BlockAt` at every level
(`columnsOf_blockAt`), so `Aligned` holds for every level (`columnsOf_aligned`).

§2 is the value: `logits_value` (the AV pairing splits) and `logits_dense` (with the dense sum
unrolled at the placed columns).

§3 carries the claim by its digest only: the token data (tokens and the covered flags) enters as a
blob whose handle is a parameter (`CutHashI`, hash as parameter); `logits_of_digest` gives the
value for the bound claim, or a collision of the hash.
-/

namespace FlashVerify.Lane.Head.K6Dense
open OnBytes.Slice FlashVerify.Tables FlashVerify.Tables.Dense

/-! ## 1. The placed columns are aligned at every level -/

/-- The entries that a list of pieces (segment, b, first column) lays out, in order. -/
def laid : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => (List.range (2 ^ p.2.1)).map (· + p.2.2) ++ laid ps

theorem foldl_laid (ps : List (ℕ × ℕ × ℕ)) (a : Array ℕ) :
    (ps.foldl (fun a p => a ++ (Array.range (2 ^ p.2.1)).map (· + p.2.2)) a).toList =
      a.toList ++ laid ps := by
  induction ps generalizing a with
  | nil => simp [laid]
  | cons p ps ih => rw [List.foldl_cons, ih]; simp [laid, Array.toList_range]

/-- Pieces of strictly decreasing sizes, each at a column that is a multiple of its size. -/
def Dec (ps : List (ℕ × ℕ × ℕ)) : Prop :=
  ps.Pairwise (fun p q => q.2.1 < p.2.1) ∧ ∀ p ∈ ps, p.2.2 % 2 ^ p.2.1 = 0

theorem length_laid (ps : List (ℕ × ℕ × ℕ)) : (laid ps).length = (ps.map fun p => 2 ^ p.2.1).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [laid, ih]

theorem length_laid_lt : ∀ (ps : List (ℕ × ℕ × ℕ)) (B : ℕ),
    ps.Pairwise (fun p q => q.2.1 < p.2.1) → (∀ p ∈ ps, p.2.1 < B) → (laid ps).length < 2 ^ B
  | [], B, _, _ => by simp [laid]
  | p :: ps, B, hp, hb => by
    rw [List.pairwise_cons] at hp
    have h1 := length_laid_lt ps p.2.1 hp.2 hp.1
    have h2 : p.2.1 < B := hb p (by simp)
    have h3 : 2 ^ (p.2.1 + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) h2
    simp only [laid, List.length_append, List.length_map, List.length_range]
    rw [pow_succ] at h3
    omega

theorem pow_dvd_of_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b := Nat.pow_dvd_pow 2 h

/-- **Blocks inside laid pieces**: an aligned block of 2^(k+1) entries that fits starts at a column
that is a multiple of 2^(k+1), and its second half starts 2^k columns later. -/
theorem laid_block : ∀ (ps : List (ℕ × ℕ × ℕ)), Dec ps → ∀ (k i : ℕ), i % 2 ^ (k + 1) = 0 →
    i + 2 ^ (k + 1) ≤ (laid ps).length →
    (laid ps).getD i 0 % 2 ^ (k + 1) = 0 ∧ (laid ps).getD (i + 2 ^ k) 0 = (laid ps).getD i 0 + 2 ^ k
  | [], _, k, i, _, hl => by simp [laid] at hl
  | p :: ps, ⟨hp, ho⟩, k, i, hi, hl => by
    rw [List.pairwise_cons] at hp
    have hrest := length_laid_lt ps p.2.1 hp.2 hp.1
    have hlen : (laid (p :: ps)).length = 2 ^ p.2.1 + (laid ps).length := by simp [laid]
    -- the block is at least as small as the first piece
    have hkb : k + 1 ≤ p.2.1 := by
      by_contra hc
      have : 2 ^ (p.2.1 + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ] at this
      omega
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ p.2.1 := pow_dvd_of_le hkb
    have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hoff : p.2.2 % 2 ^ (k + 1) = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans hdvd (Nat.dvd_of_mod_eq_zero (ho p (by simp))))
    by_cases hlt : i < 2 ^ p.2.1
    · -- inside the first piece
      have hi2 : i + 2 ^ (k + 1) ≤ 2 ^ p.2.1 := by
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hi
        rw [hj, hc] at hlt ⊢
        have hpos : 0 < 2 ^ (k + 1) := by positivity
        have : j < c := (Nat.mul_lt_mul_left hpos).1 hlt
        nlinarith
      have g1 : (laid (p :: ps)).getD i 0 = i + p.2.2 := by
        simp only [laid, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa using hlt)]
        simp [List.getElem?_range hlt]
      have g2 : (laid (p :: ps)).getD (i + 2 ^ k) 0 = i + 2 ^ k + p.2.2 := by
        have h' : i + 2 ^ k < 2 ^ p.2.1 := by omega
        simp only [laid, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa using h')]
        simp [List.getElem?_range h']
      rw [g1, g2]
      refine ⟨?_, by ring⟩
      rw [Nat.add_mod, hi, hoff]; simp
    · -- in the rest
      have hge : 2 ^ p.2.1 ≤ i := by omega
      have hi' : (i - 2 ^ p.2.1) % 2 ^ (k + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hi) hdvd)
      have ih := laid_block ps ⟨hp.2, fun q hq => ho q (by simp [hq])⟩ k (i - 2 ^ p.2.1) hi'
        (by omega)
      have g1 : (laid (p :: ps)).getD i 0 = (laid ps).getD (i - 2 ^ p.2.1) 0 := by
        simp only [laid, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simpa using hge)]
        simp
      have g2 : (laid (p :: ps)).getD (i + 2 ^ k) 0 = (laid ps).getD (i - 2 ^ p.2.1 + 2 ^ k) 0 := by
        simp only [laid, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        congr 2
        omega
      rw [g1, g2]
      exact ih

/-! ### The pieces of one segment, from `piecesBelow` -/

open OnBytes.Model in
/-- The pieces of segment s0 among the pieces of size 2^b. -/
theorem piecesOfSize_filter (b s0 : ℕ) : ∀ (ns : List ℕ) (s off : ℕ),
    (∀ p ∈ (piecesOfSize b ns s off).1, p.2.1 = b) ∧
    (off % 2 ^ b = 0 → (∀ p ∈ (piecesOfSize b ns s off).1, p.2.2 % 2 ^ b = 0) ∧
      (piecesOfSize b ns s off).2 % 2 ^ b = 0) ∧
    ((piecesOfSize b ns s off).1.filter (fun p => p.1 == s0)).length =
      if s ≤ s0 ∧ (ns.getD (s0 - s) 0).testBit b then 1 else 0
  | [], s, off => by simp [piecesOfSize]
  | n :: ns, s, off => by
    obtain ⟨ih1, ih2, ih3⟩ := piecesOfSize_filter b s0 ns (s + 1) (off + 2 ^ b)
    obtain ⟨jh1, jh2, jh3⟩ := piecesOfSize_filter b s0 ns (s + 1) off
    have hcond : (s + 1 ≤ s0 ∧ (ns.getD (s0 - (s + 1)) 0).testBit b = true) ↔
        (s ≤ s0 ∧ s ≠ s0 ∧ ((n :: ns).getD (s0 - s) 0).testBit b = true) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [show s0 - s = (s0 - (s + 1)) + 1 by omega]
        simpa using h2
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, ?_⟩
        rw [show s0 - s = (s0 - (s + 1)) + 1 by omega] at h3
        simpa using h3
    by_cases hb : n.testBit b
    · simp only [piecesOfSize, hb, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact ih1 p hp
      · intro ho
        have ho' : (off + 2 ^ b) % 2 ^ b = 0 := by simp [ho]
        obtain ⟨g1, g2⟩ := ih2 ho'
        refine ⟨fun p hp => ?_, g2⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ho
        · exact g1 p hp
      · rw [List.filter_cons]
        by_cases hs : s = s0
        · subst hs
          simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, ih3]
          simp [hb]
        · have hs' : (s == s0) = false := by simpa using hs
          simp only [hs', Bool.false_eq_true, ↓reduceIte]
          rw [ih3]
          by_cases hc : s + 1 ≤ s0 ∧ (ns.getD (s0 - (s + 1)) 0).testBit b = true
          · rw [if_pos hc, if_pos (by have := hcond.1 hc; exact ⟨this.1, this.2.2⟩)]
          · rw [if_neg hc, if_neg (fun h => hc (hcond.2 ⟨h.1, hs, h.2⟩))]
    · simp only [piecesOfSize, hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨jh1, jh2, ?_⟩
      rw [jh3]
      by_cases hs : s = s0
      · subst hs
        have : ¬ (s + 1 ≤ s) := by omega
        simp [this, hb]
      · by_cases hc : s + 1 ≤ s0 ∧ (ns.getD (s0 - (s + 1)) 0).testBit b = true
        · rw [if_pos hc, if_pos (by have := hcond.1 hc; exact ⟨this.1, this.2.2⟩)]
        · rw [if_neg hc, if_neg (fun h => hc (hcond.2 ⟨h.1, hs, h.2⟩))]

theorem laid_append (a b : List (ℕ × ℕ × ℕ)) : laid (a ++ b) = laid a ++ laid b := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [laid, ih]

theorem pairwise_of_length_le_one {α : Type} {R : α → α → Prop} :
    ∀ l : List α, l.length ≤ 1 → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | _ :: _ :: _, h => by simp at h

theorem mod_pow_succ_bit (n k : ℕ) :
    n % 2 ^ (k + 1) = (if n.testBit k then 2 ^ k else 0) + n % 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h] <;> ring

open OnBytes.Model in
/-- **The pieces of segment s0 below 2^K**: decreasing sizes below 2^K, aligned columns, and as
many entries as the low K bits of its length. -/
theorem piecesBelow_filter (L : List ℕ) (s0 : ℕ) : ∀ (K off : ℕ), off % 2 ^ K = 0 →
    Dec ((piecesBelow L K off).1.filter (fun p => p.1 == s0)) ∧
    (∀ p ∈ (piecesBelow L K off).1.filter (fun p => p.1 == s0), p.2.1 < K) ∧
    (laid ((piecesBelow L K off).1.filter (fun p => p.1 == s0))).length = L.getD s0 0 % 2 ^ K
  | 0, off, _ => by simp [piecesBelow, Dec, laid, Nat.mod_one]
  | k + 1, off, ho => by
    have hok : off % 2 ^ k = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_of_le (by omega)) (Nat.dvd_of_mod_eq_zero ho))
    obtain ⟨a1, a2, a3⟩ := piecesOfSize_filter k s0 L 0 off
    obtain ⟨a2o, a2n⟩ := a2 hok
    obtain ⟨r1, r2, r3⟩ := piecesBelow_filter L s0 k _ a2n
    simp only [piecesBelow, List.filter_append]
    set A := (piecesOfSize k L 0 off).1.filter (fun p => p.1 == s0)
    set R := (piecesBelow L k (piecesOfSize k L 0 off).2).1.filter (fun p => p.1 == s0)
    have hA : ∀ p ∈ A, p.2.1 = k := fun p hp => a1 p (List.mem_of_mem_filter hp)
    have hAl : A.length ≤ 1 := by rw [a3]; split <;> omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨pairwise_of_length_le_one A hAl, r1.1, fun x hx y hy => ?_⟩
      rw [hA x hx]; exact r2 y hy
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · rw [hA p hp]; exact a2o p (List.mem_of_mem_filter hp)
      · exact r1.2 p hp
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · rw [hA p hp]; omega
      · have := r2 p hp; omega
    · rw [laid_append, List.length_append, r3, length_laid, mod_pow_succ_bit]
      have hsum : (A.map fun p => 2 ^ p.2.1).sum = A.length * 2 ^ k := by
        rw [List.map_congr_left (fun p hp => by rw [hA p hp]), List.map_const', List.sum_replicate,
          smul_eq_mul]
      rw [hsum, a3]
      simp only [Nat.zero_le, true_and, Nat.sub_zero]
      split <;> simp_all

open OnBytes.Model in
/-- The placed columns of segment s, as a list: its laid pieces, then padding. -/
theorem columnsOf_toList (L : List ℕ) (s n : ℕ) :
    (columnsOf (piecesBelow L (topBit + 1) 0).1 s n).toList =
      laid ((piecesBelow L (topBit + 1) 0).1.filter (fun p => p.1 == s)) ++
        List.replicate (n - (laid ((piecesBelow L (topBit + 1) 0).1.filter
          (fun p => p.1 == s))).length) 0 := by
  unfold columnsOf
  simp only [Array.toList_append, foldl_laid, List.nil_append,
    Array.toList_replicate, Array.size_eq_length_toList]

open OnBytes.Model in
/-- **The gap of `Tables/HeadDense.lean`, closed**: the columns that `place` gives segment s
(length n = L[s], n < 2^41) have aligned blocks at every level, for any V ≤ n. -/
theorem columnsOf_blockAt (L : List ℕ) (s n V : ℕ) (hn : L.getD s 0 = n) (hbig : n < 2 ^ (topBit + 1))
    (hV : V ≤ n) (k : ℕ) :
    BlockAt (fun i => (columnsOf (piecesBelow L (topBit + 1) 0).1 s n).getD i 0) V k := by
  obtain ⟨hd, -, hl⟩ := piecesBelow_filter L s (topBit + 1) 0 (by simp)
  rw [hn, Nat.mod_eq_of_lt hbig] at hl
  set F := (piecesBelow L (topBit + 1) 0).1.filter (fun p => p.1 == s)
  have hget : ∀ i, i < n →
      (columnsOf (piecesBelow L (topBit + 1) 0).1 s n).getD i 0 = (laid F).getD i 0 := by
    intro i hi
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, columnsOf_toList,
      List.getElem?_append_left (by rw [hl]; exact hi), List.getD_eq_getElem?_getD]
  intro w hw
  have hpos : 0 < 2 ^ (k + 1) := by positivity
  have hfit : 2 ^ (k + 1) * w + 2 ^ (k + 1) ≤ n := by
    have : (w + 1) * 2 ^ (k + 1) ≤ V := (Nat.le_div_iff_mul_le hpos).1 hw
    nlinarith
  have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  obtain ⟨b1, b2⟩ := laid_block F hd k (2 ^ (k + 1) * w) (by simp) (by rw [hl]; exact hfit)
  dsimp only
  rw [hget _ (by omega), hget _ (by omega)]
  exact ⟨b1, b2⟩

open OnBytes.Model in
/-- **The placed columns are aligned for every number of levels.** -/
theorem columnsOf_aligned (L : List ℕ) (s n V : ℕ) (hn : L.getD s 0 = n)
    (hbig : n < 2 ^ (topBit + 1)) (hV : V ≤ n) (lv : ℕ) :
    Aligned lv (fun i => (columnsOf (piecesBelow L (topBit + 1) 0).1 s n).getD i 0) V :=
  aligned_of_blocks lv _ V fun k _ => columnsOf_blockAt L s n V hn hbig hV k

/-! ## 2. The logits value -/

section Value
open OnBytes TokenRead

/-- The column point of the eq table `eqTab z`, as `eqW` reads it (coordinate 0 of z is the top
bit). -/
def colPt (z : Array E) : ℕ → Cb.Gl.E := fun j => readL z.toList.reverse j

/-- **The AV pairing splits**: Σ_{v<V} (wx·psi[v] − sR·ew[v])·L[v] with L = `eqTab z` is wx times
the token path (one bit product per token, `readE_dot_psi_eqTab`) minus sR times the weights'
pairing. -/
theorem logits_value (V T : ℕ) (tokv : Array ℕ) (et z : Array E) (ew : ℕ → Cb.Gl.E)
    (wx sR : Cb.Gl.E) (htok : ∀ t, t < T → tokv.getD t 0 < V) (hV : V ≤ 2 ^ z.size) :
    ∑ v ∈ Finset.range V,
        (wx * readV (psiBody V T tokv et) v - sR * ew v) * readV (OnBytes.Model.eqTab z) v =
      wx * ∑ t ∈ Finset.range T, readV et t * eqW z.size (colPt z) (tokv.getD t 0) -
        sR * ∑ v ∈ Finset.range V, ew v * eqW z.size (colPt z) v := by
  have htokSum := readE_dot_psi_eqTab V T tokv et z htok hV
  rw [readE_dotBody] at htokSum
  have hL : ∀ v ∈ Finset.range V, readV (OnBytes.Model.eqTab z) v = eqW z.size (colPt z) v :=
    fun v hv => readV_eqTab z v (lt_of_lt_of_le (Finset.mem_range.1 hv) hV)
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  unfold colPt
  rw [← htokSum]
  congr 2
  exact Finset.sum_congr rfl fun v hv => by rw [hL v hv]; rfl

/-- **The weights' pairing at the placed columns is the dense recursion**: with
ew[v] = `eqTab zj`[pos v] (`HeadForms.ewOf`) and pos the columns that `place` gives the segment, the
pairing is `denseRec` for any number of levels up to both point lengths. -/
theorem weights_dense (L : List ℕ) (s n V : ℕ) (hn : L.getD s 0 = n)
    (hbig : n < 2 ^ (OnBytes.Model.topBit + 1)) (hVn : V ≤ n) (zj z : Array E)
    (hpos : ∀ v, v < V →
      (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L (OnBytes.Model.topBit + 1) 0).1 s n).getD
        v 0 < 2 ^ zj.size)
    (lv : ℕ) (hl1 : lv ≤ zj.size) (hl2 : lv ≤ z.size) :
    ∑ v ∈ Finset.range V,
        readV (OnBytes.Model.eqTab zj)
          ((OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L (OnBytes.Model.topBit + 1) 0).1
            s n).getD v 0) * eqW z.size (colPt z) v =
      denseRec lv zj.size z.size (colPt zj) (colPt z)
        (fun i => (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L
          (OnBytes.Model.topBit + 1) 0).1 s n).getD i 0) V := by
  rw [← dense_eq_rec lv _ _ _ _ _ V hl1 hl2 (columnsOf_aligned L s n V hn hbig hVn lv)]
  unfold dense
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [readV_eqTab zj _ (hpos v (Finset.mem_range.1 hv))]
  rfl

/-- **The dense head's logits value** at the placed columns of segment HD0: wx times the
specialised token sum, minus sR times the dense recursion. -/
theorem logits_dense (L : List ℕ) (s n V T : ℕ) (hn : L.getD s 0 = n)
    (hbig : n < 2 ^ (OnBytes.Model.topBit + 1)) (hVn : V ≤ n) (tokv : Array ℕ) (et zj z : Array E)
    (wx sR : Cb.Gl.E) (htok : ∀ t, t < T → tokv.getD t 0 < V) (hV : V ≤ 2 ^ z.size)
    (hpos : ∀ v, v < V →
      (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L (OnBytes.Model.topBit + 1) 0).1 s n).getD
        v 0 < 2 ^ zj.size)
    (lv : ℕ) (hl1 : lv ≤ zj.size) (hl2 : lv ≤ z.size) :
    ∑ v ∈ Finset.range V,
        (wx * readV (psiBody V T tokv et) v -
          sR * readV (OnBytes.Model.eqTab zj)
            ((OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L (OnBytes.Model.topBit + 1) 0).1
              s n).getD v 0)) * readV (OnBytes.Model.eqTab z) v =
      wx * ∑ t ∈ Finset.range T, readV et t * eqW z.size (colPt z) (tokv.getD t 0) -
        sR * denseRec lv zj.size z.size (colPt zj) (colPt z)
          (fun i => (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L
            (OnBytes.Model.topBit + 1) 0).1 s n).getD i 0) V := by
  rw [logits_value V T tokv et z _ wx sR htok hV, weights_dense L s n V hn hbig hVn zj z hpos lv hl1 hl2]

end Value

/-! ## 3. The claim by its digest

The token data of the claim (checked tokens, covered flags) is one blob of cells; only its handle
under a cut hash `H` (a parameter, `CutHashI`) is carried. `tokOf` and `etOf` read the tokens and
the token weights from the cells (`etOf` may use the challenges). A chunk that holds cells with the
carried handle computes the value of the bound claim, or the hash has a collision. -/

section Digest
open OnBytes TokenRead FlashVerify.Contract FlashVerify.Contract.Ledger

/-- The token path's value for claim cells `c`. -/
noncomputable def tokenSum (tokOf : List (F P) → Array ℕ) (etOf : List (F P) → Array E) (T : ℕ)
    (z : Array E) (c : List (F P)) : Cb.Gl.E :=
  ∑ t ∈ Finset.range T, readV (etOf c) t * eqW z.size (colPt z) ((tokOf c).getD t 0)

/-- **Digest only**: cells `c'` whose handle is the bound claim's handle `H.hash` of `c` give the
bound claim's logits value (`logits_dense` at `c`), or a collision of `H`. -/
theorem logits_of_digest (H : CutHashI) (tokOf : List (F P) → Array ℕ) (etOf : List (F P) → Array E)
    (c c' : List (F P)) (hd : BlobFor.cellList.handle H c' = BlobFor.cellList.handle H c)
    (L : List ℕ) (s n V T : ℕ) (hn : L.getD s 0 = n)
    (hbig : n < 2 ^ (OnBytes.Model.topBit + 1)) (hVn : V ≤ n) (zj z : Array E)
    (wx sR : Cb.Gl.E) (htok : ∀ t, t < T → (tokOf c).getD t 0 < V) (hV : V ≤ 2 ^ z.size)
    (hpos : ∀ v, v < V →
      (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L (OnBytes.Model.topBit + 1) 0).1 s n).getD
        v 0 < 2 ^ zj.size)
    (lv : ℕ) (hl1 : lv ≤ zj.size) (hl2 : lv ≤ z.size) :
    (∑ v ∈ Finset.range V,
        (wx * readV (psiBody V T (tokOf c') (etOf c')) v -
          sR * readV (OnBytes.Model.eqTab zj)
            ((OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L (OnBytes.Model.topBit + 1) 0).1
              s n).getD v 0)) * readV (OnBytes.Model.eqTab z) v =
      wx * tokenSum tokOf etOf T z c -
        sR * denseRec lv zj.size z.size (colPt zj) (colPt z)
          (fun i => (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow L
            (OnBytes.Model.topBit + 1) 0).1 s n).getD i 0) V) ∨ H.Collision := by
  rcases BlobFor.cellList.eq_or_collision H hd with rfl | hc
  · exact Or.inl (logits_dense L s n V T hn hbig hVn _ _ zj z wx sR htok hV hpos lv hl1 hl2)
  · exact Or.inr hc

end Digest

/-! ## 4. The weights claim's vocabulary factor (closes K6-2's `hAV`)

`OnBytes/Model/Head.lean:61-77` (`weightsClaim`, group "x"): AV starts at `0 − sR·ew0[v]` for
v < V; then, for each position t < T that is covered (`hOn`), the checked token v = `win[t]` (the
loop refuses unless v < V) gets `wx0·eH[t]` added. `avBody` is that loop written out, as
`TokenRead.psiBody` is `claimE`'s (`OnBytes.Model.Head` is not imported here: its closure is not
built; the link is by `unfold` once it is). `ew0` is `ewOf R "HD0"`: `g.pos.map (eqTab zj).getD`,
with `g.pos` the columns `place` gives HD0 (§1, `place_seg`).

* `sum_av`: the AV pairing against any weights `b` is wx0 times the covered tokens' sum minus sR
  times the weights' pairing.
* `av_split`: the same as Σ_v (wx·psi[v] − sR·ew0[v])·b(v), psi = `psiBody` of the covered tokens.
* **`logits_claim`**: `wsDot V AV (eqTab z)` (`dotBody`), read in E, is the token path's sum minus sR
  times `denseRec` at HD0's columns: `logits_dense` with no premise on the claimed value (K6-2's
  `hAV` is this theorem).
* `place_seg`, `place_pos_lt`: a segment of upstream's `place` has `pos = columnsOf … s n` with
  `n` the ask's length, and every column is below `2 ^ lJ` (the call's column count), so K6-1's
  `hn` and `hpos` hold at every placed call (`hpos` at `zj.size = lJ`). -/

section AV
open OnBytes TokenRead

/-- AV before the tokens: `0 − sR·ew0[v]` for v < V. -/
def avInit (V : ℕ) (sR : E) (ew0 : Array E) : Array E :=
  (Array.range V).map fun v => subE zeroE (mulE sR (ew0.getD v zeroE))

/-- One position of the loop: a covered position adds `wx0·eH[t]` at its checked token. -/
def avStep (wx0 : E) (eH : Array E) (hOn : Array Bool) (win : Array ℕ) (AV : Array E) (t : ℕ) :
    Array E :=
  if hOn.getD t false then AV.modify (win.getD t 0) fun a => addE a (mulE wx0 (eH.getD t zeroE))
  else AV

/-- **`weightsClaim`'s factor AV** (`OnBytes/Model/Head.lean:71-76`), written out. -/
def avBody (V T : ℕ) (sR wx0 : E) (ew0 eH : Array E) (hOn : Array Bool) (win : Array ℕ) :
    Array E :=
  (List.range T).foldl (avStep wx0 eH hOn win) (avInit V sR ew0)

/-- The covered positions' tokens (0 at an uncovered one). -/
def tokM (T : ℕ) (hOn : Array Bool) (win : Array ℕ) : Array ℕ :=
  (Array.range T).map fun t => if hOn.getD t false then win.getD t 0 else 0

/-- The covered positions' weights (0 at an uncovered one). -/
def etM (T : ℕ) (hOn : Array Bool) (eH : Array E) : Array E :=
  (Array.range T).map fun t => if hOn.getD t false then eH.getD t zeroE else zeroE

theorem avStep_def (wx0 : E) (eH : Array E) (hOn : Array Bool) (win : Array ℕ) (AV : Array E)
    (t : ℕ) : avStep wx0 eH hOn win AV t = if hOn.getD t false then
      AV.modify (win.getD t 0) (fun a => addE a (mulE wx0 (eH.getD t zeroE))) else AV := rfl

theorem getD_map_range {α : Type} (T : ℕ) (f : ℕ → α) (d : α) (t : ℕ) (ht : t < T) :
    ((Array.range T).map f).getD t d = f t := by
  simp [Array.getD_eq_getD_getElem?, ht]

theorem size_avFold (wx0 : E) (eH : Array E) (hOn : Array Bool) (win : Array ℕ) :
    ∀ (T : ℕ) (a : Array E), ((List.range T).foldl (avStep wx0 eH hOn win) a).size = a.size
  | 0, _ => rfl
  | T + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, avStep_def]
    split
    · rw [Array.size_modify, size_avFold wx0 eH hOn win T a]
    · exact size_avFold wx0 eH hOn win T a

/-- **The AV pairing**: Σ_{v<V} AV[v]·b(v) = wx0·Σ_{covered t} eH[t]·b(win t) − sR·Σ_v ew0[v]·b(v). -/
theorem sum_av (V T : ℕ) (sR wx0 : E) (ew0 eH : Array E) (hOn : Array Bool) (win : Array ℕ)
    (b : ℕ → Cb.Gl.E) (hwin : ∀ t, t < T → hOn.getD t false = true → win.getD t 0 < V) :
    ∑ v ∈ Finset.range V, readV (avBody V T sR wx0 ew0 eH hOn win) v * b v =
      readE wx0 * ∑ t ∈ Finset.range T,
          (if hOn.getD t false = true then readV eH t * b (win.getD t 0) else 0) -
        readE sR * ∑ v ∈ Finset.range V, readV ew0 v * b v := by
  unfold avBody
  induction T with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, mul_zero,
      zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : v < V := Finset.mem_range.mp hv
    simp only [avInit, readV, getD_map_range V _ _ v hv', readE_sub, readE_zero, readE_mul]
    ring
  | succ T ih =>
    have hs := size_avFold wx0 eH hOn win T (avInit V sR ew0)
    rw [show (avInit V sR ew0).size = V by simp [avInit]] at hs
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      avStep_def]
    by_cases hc : hOn.getD T false = true
    · rw [if_pos hc, if_pos hc, sum_modify V b _ _ (by rw [hs]; exact hwin T (by omega) hc),
        ih (fun t ht => hwin t (by omega)), if_pos (hwin T (by omega) hc), readE_mul]
      unfold readV
      ring
    · rw [if_neg hc, if_neg hc, ih (fun t ht => hwin t (by omega)), add_zero]

/-- **The AV pairing in K6-1's form**: Σ_v (wx·psi[v] − sR·ew0[v])·b(v), psi the covered tokens'
`psiBody`. -/
theorem av_split (V T : ℕ) (sR wx0 : E) (ew0 eH : Array E) (hOn : Array Bool) (win : Array ℕ)
    (b : ℕ → Cb.Gl.E) (hV0 : 0 < V)
    (hwin : ∀ t, t < T → hOn.getD t false = true → win.getD t 0 < V) :
    ∑ v ∈ Finset.range V, readV (avBody V T sR wx0 ew0 eH hOn win) v * b v =
      ∑ v ∈ Finset.range V,
        (readE wx0 * readV (psiBody V T (tokM T hOn win) (etM T hOn eH)) v - readE sR * readV ew0 v) *
          b v := by
  have htok : ∀ t, t < T → (tokM T hOn win).getD t 0 < V := by
    intro t ht
    rw [tokM, getD_map_range T _ _ t ht]
    split
    · exact hwin t ht (by assumption)
    · exact hV0
  rw [sum_av V T sR wx0 ew0 eH hOn win b hwin]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_psi V T _ _ b htok]
  congr 2
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < T := Finset.mem_range.mp ht
  simp only [readV, tokM, etM, getD_map_range T _ _ t ht']
  split <;> simp [readE_zero]

open OnBytes.Model in
/-- The placed columns of a segment: as many as its length (laid pieces, then padding). -/
theorem columnsOf_size (L : List ℕ) (s n : ℕ) :
    n ≤ (columnsOf (piecesBelow L (topBit + 1) 0).1 s n).size := by
  rw [Array.size_eq_length_toList, columnsOf_toList]
  simp only [List.length_append, List.length_replicate]
  omega

open OnBytes.Model in
/-- **The weights claim's value** (K6-2's `hAV`, closed): `wsDot V AV (eqTab z)` with AV
`weightsClaim`'s factor at ew0 = `eqTab zj` at HD0's placed columns is wx0 times the specialised
token sum minus sR times the dense recursion. -/
theorem logits_claim (Lp : List ℕ) (s n V T : ℕ) (hn : Lp.getD s 0 = n)
    (hbig : n < 2 ^ (topBit + 1)) (hVn : V ≤ n) (zj z : Array E) (sR wx0 : E) (eH : Array E)
    (hOn : Array Bool) (win : Array ℕ) (hV0 : 0 < V)
    (hwin : ∀ t, t < T → hOn.getD t false = true → win.getD t 0 < V) (hV : V ≤ 2 ^ z.size)
    (hpos : ∀ v, v < V →
      (columnsOf (piecesBelow Lp (topBit + 1) 0).1 s n).getD v 0 < 2 ^ zj.size)
    (lv : ℕ) (hl1 : lv ≤ zj.size) (hl2 : lv ≤ z.size) :
    readE (dotBody V (avBody V T sR wx0
        ((columnsOf (piecesBelow Lp (topBit + 1) 0).1 s n).map fun p => (eqTab zj).getD p zeroE)
        eH hOn win) (eqTab z)) =
      readE wx0 * ∑ t ∈ Finset.range T,
          readV (etM T hOn eH) t * eqW z.size (colPt z) ((tokM T hOn win).getD t 0) -
        readE sR * denseRec lv zj.size z.size (colPt zj) (colPt z)
          (fun i => (columnsOf (piecesBelow Lp (topBit + 1) 0).1 s n).getD i 0) V := by
  have htok : ∀ t, t < T → (tokM T hOn win).getD t 0 < V := by
    intro t ht
    rw [tokM, getD_map_range T _ _ t ht]
    split
    · exact hwin t ht (by assumption)
    · exact hV0
  rw [readE_dotBody, av_split V T sR wx0 _ eH hOn win _ hV0 hwin]
  rw [← logits_dense Lp s n V T hn hbig hVn _ _ zj z _ _ htok hV hpos lv hl1 hl2]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : v < V := Finset.mem_range.mp hv
  have hsz := columnsOf_size Lp s n
  congr 3
  simp only [readV, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem (show v < (columnsOf (piecesBelow Lp (topBit + 1) 0).1 s n).size by omega),
    Option.map_some, Option.getD_some]

/-- `n ≤ 2 ^ ceilLog2 n`. -/
theorem le_two_pow_ceilLog2 (n : ℕ) : n ≤ 2 ^ OnBytes.ceilLog2 n := by
  unfold OnBytes.ceilLog2
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

open OnBytes.Model in
theorem piecesOfSize_end (b : ℕ) : ∀ (ns : List ℕ) (s off : ℕ),
    off ≤ (piecesOfSize b ns s off).2 ∧ ∀ p ∈ (piecesOfSize b ns s off).1,
      p.2.1 = b ∧ p.2.2 + 2 ^ b ≤ (piecesOfSize b ns s off).2
  | [], s, off => by simp [piecesOfSize]
  | n :: ns, s, off => by
    by_cases hb : n.testBit b
    · simp only [piecesOfSize, hb, ↓reduceIte]
      obtain ⟨h1, h2⟩ := piecesOfSize_end b ns (s + 1) (off + 2 ^ b)
      refine ⟨le_trans (Nat.le_add_right _ _) h1, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨rfl, h1⟩
      · exact h2 p hp
    · simp only [piecesOfSize, hb, Bool.false_eq_true, ↓reduceIte]
      exact piecesOfSize_end b ns (s + 1) off

open OnBytes.Model in
/-- Every piece ends at or before the first free column `piecesBelow` returns. -/
theorem piecesBelow_end (L : List ℕ) : ∀ (K off : ℕ),
    off ≤ (piecesBelow L K off).2 ∧
      ∀ p ∈ (piecesBelow L K off).1, p.2.2 + 2 ^ p.2.1 ≤ (piecesBelow L K off).2
  | 0, off => by simp [piecesBelow]
  | k + 1, off => by
    obtain ⟨a1, a2⟩ := piecesOfSize_end k L 0 off
    obtain ⟨r1, r2⟩ := piecesBelow_end L k (piecesOfSize k L 0 off).2
    simp only [piecesBelow]
    refine ⟨by omega, fun p hp => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨e, h⟩ := a2 p hp
      rw [e]
      omega
    · exact r2 p hp

theorem laid_lt (M : ℕ) : ∀ (ps : List (ℕ × ℕ × ℕ)), (∀ p ∈ ps, p.2.2 + 2 ^ p.2.1 ≤ M) →
    ∀ x ∈ laid ps, x < M
  | [], _, x, hx => by simp [laid] at hx
  | p :: ps, h, x, hx => by
    simp only [laid, List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | hx
    · have := h p List.mem_cons_self
      omega
    · exact laid_lt M ps (fun q hq => h q (List.mem_cons_of_mem p hq)) x hx

open OnBytes.Model in
/-- **Every placed column is below any bound on the first free column.** -/
theorem columnsOf_lt (L : List ℕ) (s n M : ℕ) (hM : (piecesBelow L (topBit + 1) 0).2 ≤ M)
    (h0 : 0 < M) (v : ℕ) : (columnsOf (piecesBelow L (topBit + 1) 0).1 s n).getD v 0 < M := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, columnsOf_toList]
  cases hx : (laid ((piecesBelow L (topBit + 1) 0).1.filter (fun p => p.1 == s)) ++
      List.replicate _ 0)[v]? with
  | none => exact h0
  | some x =>
    have hm := List.mem_of_getElem? hx
    rcases List.mem_append.1 hm with hm | hm
    · exact laid_lt M _ (fun p hp => le_trans ((piecesBelow_end L _ 0).2 p
        (List.mem_of_mem_filter hp)) hM) x hm
    · rw [List.eq_of_mem_replicate hm]
      exact h0

open OnBytes.Model in
/-- **A segment of upstream's `place`**: its columns are `columnsOf` at its number, and its length
is its ask's (K6-1's `hn`). -/
theorem place_seg (name kind : String) (asks : List SegAsk) (fl : ℕ) (g : Seg)
    (hg : g ∈ (place name kind asks fl).segs) :
    ∃ s, g.pos = columnsOf (piecesBelow (asks.map (·.2.1)) (topBit + 1) 0).1 s g.n ∧
      (asks.map (·.2.1)).getD s 0 = g.n := by
  simp only [place, List.mem_map] at hg
  obtain ⟨⟨a, s⟩, hm, rfl⟩ := hg
  have hs : asks[s]? = some a := List.mem_zipIdx_iff_getElem?.1 hm
  refine ⟨s, rfl, ?_⟩
  simp [List.getD_eq_getElem?_getD, hs]

open OnBytes.Model in
/-- **Every column of a placed segment is below the call's column count** `2 ^ lJ` (K6-1's `hpos`
at `zj.size = lJ`). -/
theorem place_pos_lt (name kind : String) (asks : List SegAsk) (fl : ℕ) (g : Seg)
    (hg : g ∈ (place name kind asks fl).segs) (v : ℕ) :
    g.pos.getD v 0 < 2 ^ (place name kind asks fl).lJ := by
  obtain ⟨s, hp, -⟩ := place_seg name kind asks fl g hg
  rw [hp]
  refine columnsOf_lt _ s g.n _ ?_ (by positivity) v
  show _ ≤ 2 ^ max (OnBytes.ceilLog2 _) fl
  exact le_trans (le_two_pow_ceilLog2 _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

end AV

end FlashVerify.Lane.Head.K6Dense

