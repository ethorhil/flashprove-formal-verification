import FlashVerify.Lane.Batch.FormRecipe

/-!
# FV-2: "`Form` by value" (D-L)

Contract 16.3 (iii). FV-1 (`FormRecipe.lean`) carries the form `c` as a recipe `RF` tied to
upstream's `Form` by `Reads`, which speaks of values only. Here the recipe's tensors carry a public
**key** (in K10-C: the link and the opened position) and, after each `fixLow`, tensors with the same
key are **merged** into one (scalars added, pairs kept). Upstream's `Form` is not touched: it keeps
all its tensors; only the circuit's recipe shrinks.

**Why it is sound.** Once the choice bits are fixed, the members' tensors at one position have the
same pairs (the premise `KeyOkAbove`, or `KeyOk` after the fix: equal keys give equal pairs), so
`s₁ · w(j) + s₂ · w(j) = (s₁ + s₂) · w(j)`: the merge keeps every entry (`val_mergeK`) and every
tensor's number of variables (`vars_mergeK`), hence `Reads` (`reads_mergeK`) and the shapes FV-1's
laws need. Every later use is on the value:

* `fixLow` (the next closing): `reads_fixMerge` (fix, then merge), by `Form.fixLow_val` through
  FV-1's `reads_fixLow`; the closing as a whole: `reads_closeMerge` (FV-1's `reads_close`, merged).
* `writeOut`: `writeOutR_mergeK` (the recipe's written-out vector is the same after the merge) and
  `writeOut_reads` (upstream's `Form.writeOut`, read, is the recipe's, by `Form.writeOut_val`).
* `dot`: `dot_mergeK` (by `Form.dot_val` through FV-1's `dot_of_reads`).
* `entry`: `entry_mergeK`.
* the switch's public moves (`insertChoice`, `switchLift`) and `scale`: `mapKR`, `keyOk_mapKR`;
  keys move with their tensors.

**Size** (proved): the merged recipe has pairwise different keys (`mergeK_nodup`), so at most as
many tensors as there are keys (`length_mergeK_le`, `length_mergeK_le_self`), and with keys
`(link, position)` below `L × P` at most `L · P` (`length_mergeK_grid`).

**Counts** (section 3, computed by `decide` from the written BAT row counts copied from
`Prep.Carried.batch_rows_written`, and the 219 opened positions per link of `SW-0`/contract 16;
see the section's note for what is estimated).

Not here: the premise `KeyOkAbove` for the concrete rows of a link (that the opened positions'
generator tensors of all members agree above the fixed bits; K10-C), the chunk kind.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.FormByValue

open OnBytes
open OnBytes.Model (Reading)
open FlashVerify.Lane.Batch.FormRecipe

/-! ## 1. Keyed recipes and the merge -/

section Merge

variable {K : Type} [CommRing K] {κ : Type} [DecidableEq κ]

/-- **A keyed recipe**: the recipe's tensors, each with a public key (K10-C: link and position). -/
abbrev KR (κ K : Type) : Type := List (κ × RT K)

/-- The recipe form, keys forgotten. -/
def toRF (l : KR κ K) : RF K := ⟨l.map (·.2)⟩

/-- **Equal keys give equal pairs.** -/
def KeyOk (l : KR κ K) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2.pairs = b.2.pairs

/-- Equal keys give equal pairs above the lowest `m` (the ones the next `fixLow` fixes). -/
def KeyOkAbove (m : Nat) (l : KR κ K) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2.pairs.drop m = b.2.pairs.drop m

/-- Puts one tensor in: added to the first tensor with its key (scalars added, that tensor's pairs
kept), or put last. -/
def insertK (a : κ × RT K) : KR κ K → KR κ K
  | [] => [a]
  | b :: l => if b.1 = a.1 then (b.1, ⟨b.2.scalar + a.2.scalar, b.2.pairs⟩) :: l
      else b :: insertK a l

/-- **The merge**: one tensor per key. -/
def mergeK : KR κ K → KR κ K
  | [] => []
  | a :: l => insertK a (mergeK l)

omit [CommRing K] in
theorem mem_cons_cons {α : Type} {x a b : α} {l : List α} (h : x ∈ a :: l) : x ∈ a :: b :: l := by
  rcases List.mem_cons.1 h with rfl | h
  · simp
  · simp [h]

/-- Every tensor of `insertK a l` has the key and the pairs of a tensor of `a :: l`. -/
theorem insertK_from (a : κ × RT K) : ∀ (l : KR κ K), ∀ c ∈ insertK a l,
    ∃ d ∈ a :: l, c.1 = d.1 ∧ c.2.pairs = d.2.pairs
  | [], c, hc => by
    simp only [insertK, List.mem_singleton] at hc
    subst hc
    exact ⟨c, by simp, rfl, rfl⟩
  | b :: l, c, hc => by
    unfold insertK at hc
    split_ifs at hc with h
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨b, by simp, rfl, rfl⟩
      · exact ⟨c, by simp [hc], rfl, rfl⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨c, by simp, rfl, rfl⟩
      · obtain ⟨d, hd, e1, e2⟩ := insertK_from a l c hc
        exact ⟨d, mem_cons_cons hd, e1, e2⟩

/-- **Every merged tensor has the key and the pairs of an original one.** -/
theorem mergeK_from : ∀ (l : KR κ K), ∀ c ∈ mergeK l, ∃ d ∈ l, c.1 = d.1 ∧ c.2.pairs = d.2.pairs
  | [], c, hc => by simp [mergeK] at hc
  | a :: l, c, hc => by
    obtain ⟨d, hd, e1, e2⟩ := insertK_from a (mergeK l) c hc
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨d, by simp, e1, e2⟩
    · obtain ⟨d', hd', e1', e2'⟩ := mergeK_from l d hd
      exact ⟨d', List.mem_cons_of_mem _ hd', e1.trans e1', e2.trans e2'⟩

omit [CommRing K] [DecidableEq κ] in
theorem keyOk_tail {a : κ × RT K} {l : KR κ K} (h : KeyOk (a :: l)) : KeyOk l :=
  fun x hx y hy e => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) e

/-- The merge keeps `KeyOk`. -/
theorem keyOk_mergeK {l : KR κ K} (h : KeyOk l) : KeyOk (mergeK l) := fun c hc c' hc' e => by
  obtain ⟨d, hd, e1, e2⟩ := mergeK_from l c hc
  obtain ⟨d', hd', e1', e2'⟩ := mergeK_from l c' hc'
  rw [e2, e2']
  exact h d hd d' hd' (e1.symm.trans (e.trans e1'))

/-- Putting a tensor in adds its entry, if the tensors with its key have its pairs. -/
theorem insertK_val (a : κ × RT K) (j : Nat) : ∀ (l : KR κ K),
    (∀ b ∈ l, b.1 = a.1 → b.2.pairs = a.2.pairs) →
    ((insertK a l).map fun c => c.2.val j).sum = a.2.val j + (l.map fun c => c.2.val j).sum
  | [], _ => by simp [insertK]
  | b :: l, h => by
    unfold insertK
    split_ifs with hb
    · simp only [List.map_cons, List.sum_cons, RT.val]
      rw [h b (by simp) hb]
      ring
    · simp only [List.map_cons, List.sum_cons]
      rw [insertK_val a j l (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]
      ring

theorem mergeK_val (j : Nat) : ∀ (l : KR κ K), KeyOk l →
    ((mergeK l).map fun c => c.2.val j).sum = (l.map fun c => c.2.val j).sum
  | [], _ => rfl
  | a :: l, h => by
    show ((insertK a (mergeK l)).map fun c => c.2.val j).sum = _
    rw [insertK_val a j (mergeK l), mergeK_val j l (keyOk_tail h)]
    · simp
    · intro b hb e
      obtain ⟨d, hd, e1, e2⟩ := mergeK_from l b hb
      rw [e2]
      exact h d (List.mem_cons_of_mem _ hd) a (by simp) (e1.symm.trans e)

omit [DecidableEq κ] in
theorem val_toRF (l : KR κ K) (j : Nat) : (toRF l).val j = (l.map fun c => c.2.val j).sum := by
  simp [toRF, RF.val, List.map_map, Function.comp_def]

/-- **The merge keeps every entry.** -/
theorem val_mergeK {l : KR κ K} (h : KeyOk l) (j : Nat) : (toRF (mergeK l)).val j = (toRF l).val j := by
  rw [val_toRF, val_toRF, mergeK_val j l h]

/-- **The merge keeps the number of variables.** -/
theorem vars_mergeK {l : KR κ K} {n : Nat} (h : (toRF l).Vars n) : (toRF (mergeK l)).Vars n := by
  intro r hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  obtain ⟨d, hd, -, e2⟩ := mergeK_from l c hc
  have := h d.2 (List.mem_map.2 ⟨d, hd, rfl⟩)
  unfold RT.vars at this ⊢
  rw [e2, this]

/-! ### The size -/

/-- The keys after putting one tensor in. -/
theorem insertK_keys (a : κ × RT K) : ∀ l : KR κ K, (insertK a l).map (·.1) =
    if a.1 ∈ l.map (·.1) then l.map (·.1) else l.map (·.1) ++ [a.1]
  | [] => by simp [insertK]
  | b :: l => by
    unfold insertK
    by_cases hb : b.1 = a.1
    · rw [if_pos hb, if_pos (List.mem_map.2 ⟨b, by simp, hb⟩)]
      rfl
    · rw [if_neg hb, List.map_cons, List.map_cons, insertK_keys a l]
      by_cases ha : a.1 ∈ l.map (·.1)
      · rw [if_pos ha, if_pos (List.mem_cons_of_mem _ ha)]
      · have hn : a.1 ∉ b.1 :: l.map (·.1) := by
          intro hm
          rcases List.mem_cons.1 hm with e | hm
          · exact hb e.symm
          · exact ha hm
        rw [if_neg ha, if_neg hn]
        rfl

/-- **The merged keys are pairwise different.** -/
theorem mergeK_nodup : ∀ l : KR κ K, ((mergeK l).map (·.1)).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    show ((insertK a (mergeK l)).map (·.1)).Nodup
    rw [insertK_keys]
    split_ifs with h
    · exact mergeK_nodup l
    · rw [List.nodup_append]
      refine ⟨mergeK_nodup l, List.nodup_singleton _, ?_⟩
      intro x hx y hy e
      rw [List.mem_singleton] at hy
      subst hy
      exact h (e ▸ hx)

theorem mergeK_keys_sub (l : KR κ K) : ∀ k ∈ (mergeK l).map (·.1), k ∈ l.map (·.1) := by
  intro k hk
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
  obtain ⟨d, hd, e1, -⟩ := mergeK_from l c hc
  exact List.mem_map.2 ⟨d, hd, e1.symm⟩

/-- **The size bound**: at most one tensor per key the original tensors use. -/
theorem length_mergeK_le (l : KR κ K) (Ps : List κ) (h : ∀ a ∈ l, a.1 ∈ Ps) :
    (mergeK l).length ≤ Ps.length := by
  have hs : (mergeK l).map (·.1) ⊆ Ps := fun k hk => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (mergeK_keys_sub l k hk)
    exact h d hd
  have := ((mergeK_nodup l).subperm hs).length_le
  simpa using this

theorem length_mergeK_le_self (l : KR κ K) : (mergeK l).length ≤ l.length := by
  have := length_mergeK_le l (l.map (·.1)) fun a ha => List.mem_map.2 ⟨a, ha, rfl⟩
  simpa using this

/-- **Keys `(link, position)` below `L × P`: at most `L · P` tensors after the merge.** -/
theorem length_mergeK_grid (l : KR (Nat × Nat) K) (L P : Nat)
    (h : ∀ a ∈ l, a.1.1 < L ∧ a.1.2 < P) : (mergeK l).length ≤ L * P := by
  have e : ((mergeK l).map (·.1)).toFinset.card = (mergeK l).length := by
    rw [List.toFinset_card_of_nodup (mergeK_nodup l), List.length_map]
  rw [← e]
  calc ((mergeK l).map (·.1)).toFinset.card ≤ (Finset.range L ×ˢ Finset.range P).card := by
        apply Finset.card_le_card
        intro k hk
        rw [List.mem_toFinset] at hk
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (mergeK_keys_sub l k hk)
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact h d hd
    _ = L * P := by simp

/-! ### Keyed moves: keys travel with their tensors -/

/-- A move applied to every tensor, keys kept. -/
def mapKR (F : RT K → RT K) (l : KR κ K) : KR κ K := l.map fun a => (a.1, F a.2)

omit [CommRing K] [DecidableEq κ] in
theorem toRF_mapKR (F : RT K → RT K) (l : KR κ K) :
    toRF (mapKR F l) = ⟨(toRF l).tensors.map F⟩ := by
  simp [toRF, mapKR, List.map_map, Function.comp_def]

omit [CommRing K] [DecidableEq κ] in
/-- A move whose new pairs depend only on the old pairs keeps `KeyOk` (`scale`, `insertChoice`). -/
theorem keyOk_mapKR (F : RT K → RT K) (hF : ∀ r r' : RT K, r.pairs = r'.pairs → (F r).pairs = (F r').pairs)
    {l : KR κ K} (h : KeyOk l) : KeyOk (mapKR F l) := by
  intro a ha b hb e
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
  exact hF _ _ (h a0 ha0 b0 hb0 e)

omit [DecidableEq κ] in
theorem toRF_scale (l : KR κ K) (x : K) : toRF (mapKR (·.scale x) l) = (toRF l).scale x := by
  rw [toRF_mapKR]
  rfl

omit [DecidableEq κ] in
theorem toRF_insertChoice (l : KR κ K) (pos count value : Nat) :
    toRF (mapKR (·.insertChoice pos count value) l) = (toRF l).insertChoice pos count value := by
  rw [toRF_mapKR]
  rfl

omit [DecidableEq κ] in
theorem toRF_fixLow (l : KR κ K) (g : List K) (t : K) :
    toRF (mapKR (·.fixLow g t) l) = (toRF l).fixLow g t := by
  rw [toRF_mapKR]
  rfl

omit [DecidableEq κ] in
/-- After the fix, `KeyOkAbove` is `KeyOk`: the fix keeps the pairs above the fixed ones. -/
theorem keyOk_fix {l : KR κ K} (g : List K) (t : K) (h : KeyOkAbove g.length l) :
    KeyOk (mapKR (·.fixLow g t) l) := by
  intro a ha b hb e
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
  exact h a0 ha0 b0 hb0 e

/-- **Fix, then merge** (contract 16.3 (iii)): the recipe's step at each closing. -/
def fixMerge (l : KR κ K) (g : List K) (t : K) : KR κ K := mergeK (mapKR (·.fixLow g t) l)

theorem val_fixMerge {l : KR κ K} (g : List K) (t : K) (h : KeyOkAbove g.length l) (j : Nat) :
    (toRF (fixMerge l g t)).val j = ((toRF l).fixLow g t).val j := by
  rw [fixMerge, val_mergeK (keyOk_fix g t h), toRF_fixLow]

theorem vars_fixMerge {l : KR κ K} {n : Nat} (h : (toRF l).Vars n) (g : List K) (t : K) :
    (toRF (fixMerge l g t)).Vars (n - g.length) := by
  unfold fixMerge
  apply vars_mergeK
  rw [toRF_fixLow]
  exact RF.vars_fixLow h g t

theorem keyOk_fixMerge {l : KR κ K} (g : List K) (t : K) (h : KeyOkAbove g.length l) :
    KeyOk (fixMerge l g t) := keyOk_mergeK (keyOk_fix g t h)

/-- Keys given to a recipe's tensors in order (a public list, at least as long). -/
def keyed (ks : List κ) (R : RF K) : KR κ K := ks.zip R.tensors

omit [CommRing K] [DecidableEq κ] in
theorem toRF_keyed (ks : List κ) (R : RF K) (h : R.tensors.length ≤ ks.length) :
    toRF (keyed ks R) = R := by
  simp only [toRF, keyed]
  rw [List.map_snd_zip h]

/-! ### The written-out vector -/

/-- The recipe written out on `n` variables: entries `0 … 2^n − 1`. -/
def writeOutR (R : RF K) (n : Nat) : List K := (List.range (2 ^ n)).map R.val

/-- **The merge keeps the written-out vector.** -/
theorem writeOutR_mergeK {l : KR κ K} (h : KeyOk l) (n : Nat) :
    writeOutR (toRF (mergeK l)) n = writeOutR (toRF l) n :=
  List.map_congr_left fun j _ => val_mergeK h j

end Merge

/-! ## 2. The tie: every later use is on the value -/

section Tie

variable {K : Type} [CommRing K] (ρ : Reading K) {κ : Type} [DecidableEq κ]

/-- **The merge keeps the tie** (`Reads` is on values). -/
theorem reads_mergeK {l : KR κ K} {f : Form} (hR : Reads ρ (toRF l) f) (hk : KeyOk l) :
    Reads ρ (toRF (mergeK l)) f := fun j => by rw [val_mergeK hk, hR j]

/-- **`entry`**: upstream's entry reads as the merged recipe's. -/
theorem entry_mergeK {l : KR κ K} {f : Form} (hR : Reads ρ (toRF l) f) (hk : KeyOk l) (j : Nat) :
    ρ.val (f.entry j) = (toRF (mergeK l)).val j := (reads_mergeK ρ hR hk j).symm

/-- **`writeOut`**: upstream's written-out form (`Form.writeOut`, by `Form.writeOut_val`) has
`2^n` entries, and entry `J` reads as the recipe's entry `J`. -/
theorem writeOut_reads {R : RF K} {f : Form} {n : Nat} (hR : Reads ρ R f)
    (hv : ∀ v ∈ f.tensors, v.vars = n) :
    (f.writeOut n).size = 2 ^ n ∧ ∀ J < 2 ^ n, ρ.val ((f.writeOut n).getD J zeroE) = R.val J :=
  ⟨(Form.writeOut_val ρ f n hv 0 (Nat.two_pow_pos n)).1,
   fun J hJ => by rw [(Form.writeOut_val ρ f n hv J hJ).2, hR J]⟩

/-- `writeOut` with the merged recipe. -/
theorem writeOut_mergeK {l : KR κ K} {f : Form} {n : Nat} (hR : Reads ρ (toRF l) f) (hk : KeyOk l)
    (hv : ∀ v ∈ f.tensors, v.vars = n) :
    (f.writeOut n).size = 2 ^ n ∧
      ∀ J < 2 ^ n, ρ.val ((f.writeOut n).getD J zeroE) = (toRF (mergeK l)).val J :=
  writeOut_reads ρ (reads_mergeK ρ hR hk) hv

/-- **`dot`** (the last K12 test's BASE positions) with the merged recipe, by `Form.dot_val`. -/
theorem dot_mergeK {l : KR κ K} {f : Form} {n : Nat} (hR : Reads ρ (toRF l) f) (hk : KeyOk l)
    (hp : Plain f n) (a : Array E) :
    ρ.val (f.dot n a) =
      ∑ j ∈ Finset.range (2 ^ n), (toRF (mergeK l)).val j * ρ.val (a.getD j zeroE) :=
  dot_of_reads ρ (reads_mergeK ρ hR hk) hp a

/-- **`fixLow`, then merge, keeps the tie** (by `Form.fixLow_val` through FV-1's
`reads_fixLow`): the recipe needs the point and the factor read, and `KeyOkAbove` at the number of
fixed variables. -/
theorem reads_fixMerge {l : KR κ K} {f : Form} {n : Nat} (hR : Reads ρ (toRF l) f) (hp : Plain f n)
    (hr : (toRF l).Vars n) (g : List E) (times : E) (hg : g.length ≤ n)
    (hk : KeyOkAbove g.length l) :
    Reads ρ (toRF (fixMerge l (g.map ρ.val) (ρ.val times))) (f.fixLow g times) := by
  have h1 := reads_fixLow ρ hR g times (hp.le hg) (fun r hr' => by rw [hr r hr']; exact hg)
  have hk' : KeyOkAbove (g.map ρ.val).length l := by rwa [List.length_map]
  exact reads_congr ρ h1 fun j => val_fixMerge _ _ hk' j

/-- **The merged closing**: the batch at χ (keys `ks`, given in order to the batch's tensors), fixed
at γ with ε, then merged. -/
def closeMerge (h : Closing K) (ks : List κ) (Qs : List (RF K)) : KR κ K :=
  fixMerge (keyed ks (batchRecipe h.chi Qs)) h.gamma h.eps

/-- **The closing's `c` reads as the merged closing recipe** (FV-1's `reads_close`, merged after the
`fixLow`). -/
theorem reads_closeMerge {Qs : List (RF K)} {row : GroupRow} {n : Nat} (x : E)
    (hR : Reads ρ (batchRecipe (ρ.val x) Qs) row.c) (hp : Plain row.c n)
    (hq : ∀ Q ∈ Qs, Q.Vars n) (S : Statement) (Fs : FoldShape) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) (hg : gamma.length ≤ n) (ks : List κ)
    (hks : (batchRecipe (ρ.val x) Qs).tensors.length ≤ ks.length)
    (hk : KeyOkAbove gamma.length (keyed ks (batchRecipe (ρ.val x) Qs))) :
    Reads ρ (toRF (closeMerge (Closing.read ρ x eps gamma) ks Qs))
      (foldOutput S Fs row fresh eps gamma claim).c := by
  rw [foldOutput_c]
  show Reads ρ (toRF (fixMerge (keyed ks (batchRecipe (ρ.val x) Qs)) (gamma.map ρ.val) (ρ.val eps)))
    (row.c.fixLow gamma eps)
  have e := toRF_keyed ks (batchRecipe (ρ.val x) Qs) hks
  exact reads_fixMerge ρ (by rw [e]; exact hR) hp (by rw [e]; exact vars_batchRecipe _ Qs hq)
    gamma eps hg hk

theorem vars_closeMerge {Qs : List (RF K)} {n : Nat} (h : Closing K) (hq : ∀ Q ∈ Qs, Q.Vars n)
    (ks : List κ) (hks : (batchRecipe h.chi Qs).tensors.length ≤ ks.length) :
    (toRF (closeMerge h ks Qs)).Vars (n - h.gamma.length) := by
  unfold closeMerge
  apply vars_fixMerge
  rw [toRF_keyed ks _ hks]
  exact vars_batchRecipe _ Qs hq

end Tie

/-! ## 3. Counts (computed; see the note for what is estimated)

`batRows`: the BAT row counts of the proof's first file, link by link, copied from
`FlashVerify.Lane.Prep.Carried.batch_rows_written` (not imported: that module loads the full dry
proof). `nPos = 219`: opened positions per link (K2's LOC, `SW-0` `posFits`, contract 16).

**Computed** (`decide`, below): every link after the head has `rows = m · 219 + e` with
`m ∈ {15, 6, 3}` members and `e ≤ 10`; unmerged, `c` holds 55,432 tensors at the last closing and
56,091 after the last link; merged per link to `219 + e` (the head's 6 rows kept), at most 5,500 at
the last closing (5,721 after the last link); the tensor count summed over all closings drops from
760,915 to 74,569 (9.8 %).

**Estimated**, not proved here: (a) that the `m · 219` rows of a link are its generator rows, one per
member and opened position, and that they agree above the fixed bits (`KeyOkAbove`; K10-C proves
it for the concrete rows); the other `e` rows are counted as unmerged tensors; (b) that the
cost of `fixLow` per closing is proportional to the number of tensors: then contract 16.3's
1.14G cells (3.8–5.0 % of 23–30B) become ≈ 0.11G (0.37–0.49 %), and upstream's BASE evaluation
(55.4k × 50 ≈ 2.8M tensor evaluations) ≈ 0.28M. -/

/-- BAT rows per link, proof file 1 (`Prep.Carried.batch_rows_written`, copied). -/
def batRows : List Nat :=
  [6, 3295, 1324, 3295, 1324, 3295, 1324, 3295, 1324, 3295, 1324, 3295, 1324,
   3295, 1324, 3295, 1324, 3295, 1324, 3295, 1324, 3295, 1324, 3295, 1322, 659]

/-- Opened positions per link. -/
def nPos : Nat := 219

/-- New tensors of a link after the merge: one per opened position, plus the rows beyond the
members' generator rows, unmerged. -/
def mergedNew (r : Nat) : Nat := if r < nPos then r else nPos + r % nPos

/-- Tensors in `c` after each link (prefix sums). -/
def prefixSums : List Nat → List Nat
  | [] => []
  | r :: rs => r :: (prefixSums rs).map (r + ·)

theorem rows_split :
    (batRows.tail.map fun r => (r / nPos, r % nPos)) =
      [(15, 10), (6, 10), (15, 10), (6, 10), (15, 10), (6, 10), (15, 10), (6, 10), (15, 10),
       (6, 10), (15, 10), (6, 10), (15, 10), (6, 10), (15, 10), (6, 10), (15, 10), (6, 10),
       (15, 10), (6, 10), (15, 10), (6, 10), (15, 10), (6, 8), (3, 2)] := by decide

theorem counts_unmerged :
    batRows.length = 26 ∧ batRows.dropLast.sum = 55432 ∧ batRows.sum = 56091 := by decide

theorem counts_merged :
    (batRows.map mergedNew).dropLast.sum = 5500 ∧ (batRows.map mergedNew).sum = 5721 := by decide

/-- Tensor count summed over the closings: unmerged 760,915, merged 74,569 (under 10 %). -/
theorem counts_over_closings :
    (prefixSums batRows).sum = 760915 ∧ (prefixSums (batRows.map mergedNew)).sum = 74569 ∧
      100 * (prefixSums (batRows.map mergedNew)).sum < 10 * (prefixSums batRows).sum := by decide

end FlashVerify.Lane.Batch.FormByValue
