/-
FlashVerify/Merkle/Grid.lean: the ancestor grid of docs/merkle-design.md, at the level of values.

N slots hold the drawn positions `ys`, sorted, with repeats. Level t (depth a - t) holds, for every
slot k, the value of the slot's ancestor at that level. One row per level checks `LevelRel`: a slot
whose place repeats the previous slot's copies its parent value; a first slot of a place hashes its
value with its sibling's (the value of the slot that holds the sibling, or a free digest if no slot
does).

The walk channel's guarantee is `WalkOK t ys lf v`: SOME valuation V of the vertices is consistent
on the first t levels above the slots, gives the leaves `lf`, and gives the values `v` at level t.
It is existential, so it is stated message by message and needs no prover data: the free sibling
digests are absorbed into V. The given list of the opening is then `(sibs a xs).map V`, a function of
V; the circuit never orders it.

Main theorems:
  `walkOK_zero`: the slot row's facts give `WalkOK 0`.
  `walkOK_succ`: `WalkOK t` and one level row (`LevelRel t`) give `WalkOK (t + 1)`.
  `cons_of_walkOK`: `WalkOK a` gives FlashProve's `Cons … V a xs` with `xs` the slots without repeats.
  `readOpeningW_of_walkOK`: `WalkOK a`, leaves hashed by the reader's own leaf hash, and all values
    equal to root ⇒ there is a given list with which `Fmt.readOpeningW` returns that root.
  `listOf_eq_of_mem`: sorted slots with the drawn positions' members give `Fmt.listOf`.
  `pcons_subset`, `walkOK_comp`, `walkOK_shared`: the guarantee on a grid restricts to any subset of
    its slots, with the one valuation (R7.14 by one grid per root).
-/
import FlashVerify.Merkle.Walk

namespace FlashVerify.Merkle
open Octopus Run.WalkTie

section
variable {D : Type} [Inhabited D] (hN : D → D → D) (a : ℕ) {N : ℕ}

/-- The vertex at place i, t levels above the leaves, lies above a slot. -/
def OnPath (ys : Fin N → ℕ) (t i : ℕ) : Prop := ∃ k, ys k / 2 ^ t = i

/-- V is consistent on the first t levels above the slots (depths a down to a - t). -/
def PCons (ys : Fin N → ℕ) (V : ℕ → ℕ → D) (t : ℕ) : Prop :=
  ∀ s < t, ∀ i, OnPath ys (s + 1) i →
    V (a - (s + 1)) i = hN (V (a - s) (2 * i)) (V (a - s) (2 * i + 1))

/-- The guarantee of the walk channel at level t: slots ys, leaf digests lf, values v. -/
def WalkOK (t : ℕ) (ys : Fin N → ℕ) (lf v : Fin N → D) : Prop :=
  ∃ V : ℕ → ℕ → D, PCons hN a ys V t ∧ (∀ k, V a (ys k) = lf k) ∧
    ∀ k, v k = V (a - t) (ys k / 2 ^ t)

/-- Slot k is the first slot of its place at level t. -/
def Rep (t : ℕ) (ys : Fin N → ℕ) (k : Fin N) : Prop :=
  ∀ j : Fin N, j.val + 1 = k.val → ys j / 2 ^ t ≠ ys k / 2 ^ t

/-- One level row, as values: copies within a place, and for the first slot of a place the hash of
its value with its sibling's (the value of a slot at the sibling's place, if there is one). -/
def LevelRel (t : ℕ) (ys : Fin N → ℕ) (v P : Fin N → D) : Prop :=
  (∀ j k : Fin N, j.val + 1 = k.val → ys j / 2 ^ t = ys k / 2 ^ t → P k = P j) ∧
  ∀ k, Rep t ys k → ∃ σ : D,
    ((∃ j, ys j / 2 ^ t = sibOf (ys k / 2 ^ t) ∧ σ = v j) ∨
      (∀ j, ys j / 2 ^ t ≠ sibOf (ys k / 2 ^ t))) ∧
    P k = loneF hN (ys k / 2 ^ t) (v k) σ

omit [Inhabited D] in
/-- Along a monotone f, a function g that is copied between neighbours of equal f is constant on
each value of f. -/
theorem copy_chain (f : Fin N → ℕ) (g : Fin N → D) (hm : Monotone f)
    (hc : ∀ j k : Fin N, j.val + 1 = k.val → f j = f k → g k = g j) :
    ∀ (n : ℕ) (k k' : Fin N), k'.val = k.val + n → f k = f k' → g k' = g k
  | 0, k, k', he, _ => by rw [show k' = k from Fin.ext (by omega)]
  | n + 1, k, k', he, hf => by
    let m : Fin N := ⟨k.val + n, by omega⟩
    have h1 : f k ≤ f m := hm (show k ≤ m from Fin.mk_le_mk.2 (by simp))
    have h2 : f m ≤ f k' := hm (show m ≤ k' from Fin.mk_le_mk.2 (by omega))
    have ih := copy_chain f g hm hc n k m rfl (by omega)
    rw [hc m k' (by simp [m]; omega) (by omega), ih]

theorem sibOf_inj {i j : ℕ} (h : sibOf i = sibOf j) : i = j := by
  unfold sibOf at h; split at h <;> split at h <;> omega

/-- Two first slots of one place are one slot. -/
theorem rep_inj {t : ℕ} {ys : Fin N → ℕ} (hm : Monotone ys) {k k' : Fin N}
    (hk : Rep t ys k) (hk' : Rep t ys k') (he : ys k / 2 ^ t = ys k' / 2 ^ t) : k = k' := by
  have hpm : Monotone fun k => ys k / 2 ^ t := fun _ _ h => Nat.div_le_div_right (hm h)
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
  · let j : Fin N := ⟨k'.val - 1, by omega⟩
    have h1 := hpm (show k ≤ j by rw [Fin.le_def]; show k.val ≤ k'.val - 1; omega)
    have h2 := hpm (show j ≤ k' by rw [Fin.le_def]; show k'.val - 1 ≤ k'.val; omega)
    exact hk' j (by show k'.val - 1 + 1 = k'.val; omega) (by simp only at h1 h2; omega)
  · let j : Fin N := ⟨k.val - 1, by omega⟩
    have h1 := hpm (show k' ≤ j by rw [Fin.le_def]; show k'.val ≤ k.val - 1; omega)
    have h2 := hpm (show j ≤ k by rw [Fin.le_def]; show k.val - 1 ≤ k.val; omega)
    exact hk j (by show k.val - 1 + 1 = k.val; omega) (by simp only at h1 h2; omega)

/-- The slot row: sorted slots whose leaf digests agree on equal positions satisfy the guarantee at
level 0, with the leaf digests as values. -/
theorem walkOK_zero (ys : Fin N → ℕ) (lf : Fin N → D)
    (hc : ∀ k k', ys k = ys k' → lf k = lf k') : WalkOK hN a 0 ys lf lf := by
  classical
  refine ⟨fun e i => if h : e = a ∧ ∃ k, ys k = i then lf (Classical.choose h.2) else default,
    fun s hs => absurd hs (Nat.not_lt_zero s), fun k => ?_, fun k => ?_⟩
  · have h : a = a ∧ ∃ k', ys k' = ys k := ⟨rfl, k, rfl⟩
    dsimp only
    rw [dif_pos h]
    exact hc _ _ (Classical.choose_spec h.2)
  · have h : a - 0 = a ∧ ∃ k', ys k' = ys k / 2 ^ 0 := ⟨by omega, k, by simp⟩
    show lf k = dite _ _ _
    rw [dif_pos h]
    exact hc _ _ ((Classical.choose_spec h.2).trans (by simp)).symm

/-- One level row carries the guarantee from level t to level t + 1. -/
theorem walkOK_succ {t : ℕ} (ht : t < a) {ys : Fin N → ℕ} (hm : Monotone ys) {lf v P : Fin N → D}
    (hw : WalkOK hN a t ys lf v) (hl : LevelRel hN t ys v P) : WalkOK hN a (t + 1) ys lf P := by
  classical
  obtain ⟨V, hp, hlf, hv⟩ := hw
  set d := a - t with hd
  set pl : Fin N → ℕ := fun k => ys k / 2 ^ t with hpl
  have hd1 : 1 ≤ d := by omega
  -- the sibling values the row chose
  let σ : Fin N → D := fun k => if h : Rep t ys k then Classical.choose (hl.2 k h) else default
  -- places of depth d whose value no slot holds and some first slot takes as its sibling
  let Ab : ℕ → Prop := fun i => ∃ k, Rep t ys k ∧ sibOf (pl k) = i ∧ ∀ j, pl j ≠ i
  let V1 : ℕ → ℕ → D := fun e i =>
    if e = d then (if h : Ab i then σ (Classical.choose h) else V e i) else V e i
  have hV1 : ∀ e i, (e ≠ d ∨ OnPath ys t i) → V1 e i = V e i := by
    intro e i h
    by_cases he : e = d
    · have hna : ¬ Ab i := by
        rintro ⟨k, -, -, hk⟩
        rcases h with h | ⟨j, hj⟩
        · exact h he
        · exact hk j hj
      simp only [V1, if_pos he, dif_neg hna]
    · simp only [V1, if_neg he]
  have hon : ∀ k, V1 d (pl k) = v k := fun k => by
    rw [hV1 d (pl k) (Or.inr ⟨k, rfl⟩), hv k]
  have hσ : ∀ k, Rep t ys k → σ k = V1 d (sibOf (pl k)) ∧ P k = loneF hN (pl k) (v k) (σ k) := by
    intro k hk
    have hs := Classical.choose_spec (hl.2 k hk)
    have e1 : σ k = Classical.choose (hl.2 k hk) := dif_pos hk
    rw [e1]
    refine ⟨?_, hs.2⟩
    rcases hs.1 with ⟨j, hj, hjv⟩ | habs
    · rw [hjv, ← hon j]
      exact congrArg (V1 d) hj
    · have hab : Ab (sibOf (pl k)) := ⟨k, hk, rfl, habs⟩
      have hc := Classical.choose_spec hab
      have e2 : V1 d (sibOf (pl k)) = σ (Classical.choose hab) := by
        simp only [V1, if_pos rfl, dif_pos hab]
      rw [e2, rep_inj hm hc.1 hk (sibOf_inj hc.2.1)]
      exact e1.symm
  have hP : ∀ (n : ℕ) (k : Fin N), k.val = n →
      P k = hN (V1 d (2 * (pl k / 2))) (V1 d (2 * (pl k / 2) + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hkn
      by_cases hk : Rep t ys k
      · obtain ⟨h1, h2⟩ := hσ k hk
        rw [h2, h1, ← hon k]
        exact lone_honest hN (V1 d) (pl k)
      · simp only [Rep, not_forall, not_not] at hk
        obtain ⟨j, hj, he⟩ := hk
        rw [hl.1 j k hj he, ih j.val (by omega) j rfl]
        show hN (V1 d (2 * (pl j / 2))) _ = hN (V1 d (2 * (pl k / 2))) _
        rw [show pl j = pl k from he]
  have hP' : ∀ k, P k = hN (V1 d (2 * (pl k / 2))) (V1 d (2 * (pl k / 2) + 1)) :=
    fun k => hP k.val k rfl
  have hdiv : ∀ k, ys k / 2 ^ (t + 1) = pl k / 2 := fun k => by
    simp only [hpl, Nat.div_div_eq_div_mul, pow_succ]
  let V2 : ℕ → ℕ → D := fun e i =>
    if e = d - 1 then (if h : ∃ k, pl k / 2 = i then P (Classical.choose h) else V1 e i)
    else V1 e i
  have hV2 : ∀ e i, e ≠ d - 1 → V2 e i = V1 e i := fun e i he => by simp only [V2, if_neg he]
  have hpar : ∀ k, V2 (d - 1) (pl k / 2) = P k := by
    intro k
    have h : ∃ k', pl k' / 2 = pl k / 2 := ⟨k, rfl⟩
    simp only [V2, if_pos rfl, dif_pos h]
    rw [hP' (Classical.choose h), hP' k, Classical.choose_spec h]
  refine ⟨V2, ?_, ?_, ?_⟩
  · intro s hs i hi
    by_cases hst : s = t
    · subst hst
      obtain ⟨k, rfl⟩ := hi
      rw [show a - (s + 1) = d - 1 by omega, show a - s = d by omega, hdiv k, hpar k,
        hV2 _ _ (by omega), hV2 _ _ (by omega), hP' k]
    · have hs' : s < t := by omega
      have hq := hp s hs' i hi
      have e1 : V2 (a - (s + 1)) i = V (a - (s + 1)) i := by
        rw [hV2 (a - (s + 1)) i (by omega)]
        by_cases hst1 : s + 1 = t
        · obtain ⟨k, hk⟩ := hi
          exact hV1 _ i (Or.inr ⟨k, by rw [← hst1]; exact hk⟩)
        · exact hV1 _ i (Or.inl (by omega))
      rw [e1, hV2 (a - s) (2 * i) (by omega), hV2 (a - s) (2 * i + 1) (by omega),
        hV1 (a - s) (2 * i) (Or.inl (by omega)), hV1 (a - s) (2 * i + 1) (Or.inl (by omega))]
      exact hq
  · intro k
    rw [hV2 _ _ (by omega), hV1 _ _ ?_, hlf k]
    by_cases h0 : t = 0
    · exact Or.inr ⟨k, by simp [h0]⟩
    · exact Or.inl (by omega)
  · intro k
    rw [show a - (t + 1) = d - 1 by omega, hdiv k, hpar k]

omit [Inhabited D] in
/-- **PCons on a subset.** V consistent above a set of slots is consistent above any slots whose
positions are among them (R7.14 by one grid per root: each opening's slots are a subset of the
root's grid). -/
theorem pcons_subset {M : ℕ} {ys : Fin N → ℕ} {zs : Fin M → ℕ} (hz : ∀ j, ∃ k, zs j = ys k)
    {V : ℕ → ℕ → D} {t : ℕ} (h : PCons hN a ys V t) : PCons hN a zs V t := by
  intro s hs i ⟨j, hj⟩
  obtain ⟨k, hk⟩ := hz j
  exact h s hs i ⟨k, hk ▸ hj⟩

omit [Inhabited D] in
/-- The walk guarantee restricted to some of the slots (any map f of slot indices, e.g. the slots
of one opening in a grid shared by several openings of one root). -/
theorem walkOK_comp {M : ℕ} (f : Fin M → Fin N) {t : ℕ} {ys : Fin N → ℕ} {lf v : Fin N → D}
    (h : WalkOK hN a t ys lf v) : WalkOK hN a t (ys ∘ f) (lf ∘ f) (v ∘ f) := by
  obtain ⟨V, hp, hlf, hv⟩ := h
  exact ⟨V, pcons_subset hN a (fun j => ⟨f j, rfl⟩) hp, fun j => hlf (f j), fun j => hv (f j)⟩

omit [Inhabited D] in
/-- One valuation for all openings of a root: the walk guarantee on a shared grid gives each
opening (a map f of its slots into the grid) the same valuation V, so a vertex met by two openings
has one value. -/
theorem walkOK_shared {M M' : ℕ} (f : Fin M → Fin N) (f' : Fin M' → Fin N) {t : ℕ}
    {ys : Fin N → ℕ} {lf v : Fin N → D} (h : WalkOK hN a t ys lf v) :
    ∃ V : ℕ → ℕ → D, (PCons hN a (ys ∘ f) V t ∧ (∀ k, V a ((ys ∘ f) k) = (lf ∘ f) k) ∧
        ∀ k, (v ∘ f) k = V (a - t) ((ys ∘ f) k / 2 ^ t)) ∧
      (PCons hN a (ys ∘ f') V t ∧ (∀ k, V a ((ys ∘ f') k) = (lf ∘ f') k) ∧
        ∀ k, (v ∘ f') k = V (a - t) ((ys ∘ f') k / 2 ^ t)) := by
  obtain ⟨V, hp, hlf, hv⟩ := h
  exact ⟨V, ⟨pcons_subset hN a (fun j => ⟨f j, rfl⟩) hp, fun j => hlf (f j), fun j => hv (f j)⟩,
    ⟨pcons_subset hN a (fun j => ⟨f' j, rfl⟩) hp, fun j => hlf (f' j), fun j => hv (f' j)⟩⟩

theorem monotone_comp_of {M : ℕ} {ys : Fin N → ℕ} (hm : Monotone ys) {f : Fin M → Fin N}
    (hf : Monotone f) : Monotone (ys ∘ f) := hm.comp hf

end

/-! ### From the root level to FlashProve's walk -/

section
variable {D : Type} [Inhabited D] (hN : D → D → D)

theorem upN_up : ∀ (s : ℕ) (js : List ℕ), upN (s + 1) js = up (upN s js)
  | 0, _ => rfl
  | s + 1, js => upN_up s (up js)

theorem pairwise_ofFn_mono {N : ℕ} {ys : Fin N → ℕ} (hm : Monotone ys) :
    (List.ofFn ys).Pairwise (· ≤ ·) :=
  List.pairwise_ofFn.2 fun _ _ h => hm h.le

/-- The walk's level s above the slots, as a set: the slots' ancestors. -/
theorem mem_upN_iff {N : ℕ} {ys : Fin N → ℕ} (hm : Monotone ys) (s i : ℕ) :
    i ∈ upN s ((List.ofFn ys).destutter (· ≠ ·)) ↔ ∃ k, ys k / 2 ^ s = i := by
  have hp := pairwise_ofFn_mono hm
  have hq : ((List.ofFn ys).map (· / 2 ^ s)).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (hp.imp fun h => Nat.div_le_div_right h)
  rw [upN_destutter s hp, hq.destutter_eq_dedup, List.mem_dedup, List.mem_map]
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨ys k, ⟨k, rfl⟩, rfl⟩

omit [Inhabited D] in
theorem cons_of_pcons {a N : ℕ} {ys : Fin N → ℕ} (hm : Monotone ys) {V : ℕ → ℕ → D}
    (hp : PCons hN a ys V a) :
    ∀ (u s : ℕ), s + u = a → Cons hN V u (upN s ((List.ofFn ys).destutter (· ≠ ·)))
  | 0, _, _ => trivial
  | u + 1, s, hsu => by
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← upN_up, mem_upN_iff hm] at hi
      have h := hp s (by omega) i hi
      rwa [show a - (s + 1) = u by omega, show a - s = u + 1 by omega] at h
    · rw [← upN_up]
      exact cons_of_pcons hm hp u (s + 1) (by omega)

omit [Inhabited D] in
/-- `WalkOK` at the root level: FlashProve's consistency on the walk of the slots without repeats,
the leaves, and the root as the value of every slot. -/
theorem cons_of_walkOK {a N : ℕ} {ys : Fin N → ℕ} (hm : Monotone ys) (hlt : ∀ k, ys k < 2 ^ a)
    {lf v : Fin N → D} (hw : WalkOK hN a a ys lf v) :
    ∃ V : ℕ → ℕ → D, Cons hN V a ((List.ofFn ys).destutter (· ≠ ·)) ∧
      (∀ k, V a (ys k) = lf k) ∧ ∀ k, v k = V 0 0 := by
  obtain ⟨V, hp, hlf, hv⟩ := hw
  refine ⟨V, cons_of_pcons hN hm hp a 0 (by omega), hlf, fun k => ?_⟩
  rw [hv k, Nat.sub_self, Nat.div_eq_of_lt (hlt k)]

end

theorem listOK_of (a : ℕ) : ∀ xs : List ℕ, xs ≠ [] → xs.Pairwise (· < ·) →
    (∀ x ∈ xs, x < 2 ^ a) → Fmt.listOK a xs = true
  | [], h, _, _ => absurd rfl h
  | [x], _, _, hb => by simpa [Fmt.listOK] using hb x (by simp)
  | x :: y :: tl, _, hp, hb => by
    have hxy : x < y := (List.pairwise_cons.1 hp).1 y (by simp)
    simp only [Fmt.listOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hxy, listOK_of a (y :: tl) (by simp) (List.pairwise_cons.1 hp).2
      (fun z hz => hb z (List.mem_cons_of_mem _ hz))⟩

/-- T3a with members in place of a permutation: sorted slots that hold exactly the drawn positions
give the verifier's list. -/
theorem listOf_eq_of_mem {ys l : List ℕ} (hs : ys.Pairwise (· ≤ ·)) (hm : ∀ x, x ∈ ys ↔ x ∈ l) :
    Fmt.listOf l = ys.destutter (· ≠ ·) := by
  rw [hs.destutter_eq_dedup]
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (Fmt.listOf_incr l) (pairwise_lt_dedup hs)
    fun x => ?_
  rw [Fmt.listOf_mem, List.mem_dedup, hm x]

section
variable (h : ℕ → ℕ → ℕ → ByteArray → ByteArray → ByteArray)

/-- The reader's own leaf hash of a column and salt at position x (the body of `leafV`). -/
def leafHash (sh : Fmt.Shape) (start : ByteArray) (x : ℕ) (c : List UInt64 × ByteArray) :
    ByteArray :=
  h (Fmt.leafNo sh.stored) (Fmt.leafPlace sh.tree c.1.length (c.2.size / 8)) (2 ^ sh.a + x) start
    (Fmt.leafBytes c.1 c.2)

theorem leafV_map (sh : Fmt.Shape) (start : ByteArray) (col : ℕ → List UInt64 × ByteArray) :
    ∀ xs : List ℕ, leafV h sh start xs (xs.map col) = xs.map fun x => leafHash h sh start x (col x)
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (leafV_map sh start col xs)

/-- **From the grid to the reader.** If the root level of the walk channel holds (`WalkOK` at level
a), the leaf digests are the reader's leaf hashes of the columns `col` at the slots' positions, and
every slot's value is root, then there is a given list of `need` digests such that, wherever the
bytes read as these columns and digests, `Fmt.readOpeningW` returns these columns and salts, that
given list and the root. Generic in the hash h (in the verifier: `Fmt.HO Fmt.oracle`). -/
theorem readOpeningW_of_walkOK (cfg : ByteArray) (f : Fmt.Fld) (salt : ℕ) (sh : Fmt.Shape)
    (start : ByteArray) (hsl : Fmt.saltLenOK salt = true) {N : ℕ} (ys : Fin N → ℕ) (hN0 : 0 < N)
    (hm : Monotone ys) (hlt : ∀ k, ys k < 2 ^ sh.a) (col : ℕ → List UInt64 × ByteArray)
    (lf v : Fin N → ByteArray) (root : ByteArray)
    (hw : WalkOK (fun l r => h 166 0 0 cfg (l ++ r)) sh.a sh.a ys lf v)
    (hlf : ∀ k, lf k = leafHash h sh start (ys k) (col (ys k))) (hroot : ∀ k, v k = root) :
    ∃ given : List ByteArray,
      given.length = need sh.a ((List.ofFn ys).destutter (· ≠ ·)) ∧
      ∀ (b : ByteArray) (i next : ℕ),
        Fmt.rdOpening f salt sh ((List.ofFn ys).destutter (· ≠ ·)) b i =
          some ((((List.ofFn ys).destutter (· ≠ ·)).map col, given), next) →
        ∃ seen, Fmt.readOpeningW (m := Id) h cfg f salt sh start
            ((List.ofFn ys).destutter (· ≠ ·)) b i =
          some ⟨(((List.ofFn ys).destutter (· ≠ ·)).map col).map (·.1),
            (((List.ofFn ys).destutter (· ≠ ·)).map col).map (·.2), given, root, seen, next⟩ := by
  obtain ⟨V, hc, hl, hv⟩ := cons_of_walkOK _ hm hlt hw
  set xs := (List.ofFn ys).destutter (· ≠ ·) with hxs
  have hp := pairwise_ofFn_mono hm
  have hmem : ∀ x, x ∈ xs ↔ ∃ k, ys k = x := fun x => by
    rw [hxs, hp.destutter_eq_dedup, List.mem_dedup, List.mem_ofFn]
  have hok : Fmt.listOK sh.a xs = true := by
    refine listOK_of sh.a xs ?_ ?_ ?_
    · intro he
      have := (hmem (ys ⟨0, hN0⟩)).2 ⟨_, rfl⟩
      rw [he] at this; simp at this
    · rw [hxs, hp.destutter_eq_dedup]; exact pairwise_lt_dedup hp
    · intro x hx
      obtain ⟨k, rfl⟩ := (hmem x).1 hx
      exact hlt k
  refine ⟨(sibs sh.a xs).map fun p => V p.1 p.2, by rw [List.length_map, length_sibs],
    fun b i next hrd => ?_⟩
  have hleaf : xs.map (V sh.a) = leafV h sh start xs (xs.map col) := by
    rw [leafV_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨k, rfl⟩ := (hmem x).1 hx
    rw [hl k, hlf k]
  rw [readOpeningW_of_cons h cfg f salt sh start xs (xs.map col) V b i next hok hsl
    (List.length_map _) hleaf hc hrd, ← hv ⟨0, hN0⟩, hroot]
  exact ⟨_, rfl⟩

end

end FlashVerify.Merkle
