import FlashVerify.Transcript.Draws
import Clean.Gadgets.Bits

/-!
# The remaining draw kinds: matrix entries, seals, seeds (on limb words)

FlashProve's draws (Fmt/Rules6.lean, Rules6Round.lean) when every try succeeds, and the gadgets.

Values:
* `drawWords_eq`, `drawTrits_eq` (`n` entries from the next `(n + 31) / 32` words),
  `tritsOf_eq` (entry `t` is `tritAt` of word `t / 32` at `t % 32`), `drawSeal_eq` (the next four
  words as bytes, `wordsBA`), `drawSeedL_eq`, `timesSeedL_eq`, `drawSeeds_eq` (seeds: `v + 1`
  elements, three words each, the factor not 0).
* `drawRound_full`: `drawRound .two e k` for every kind but seeds, now with matrix entries
  (`tritWords`) and the seal (`sealOf`): it extends `Draws.drawRound_eq` (which needs no entries,
  no seal). `drawRound_seeds`: a round of seeds (`seedV e` coordinates per seed, `seedA e` plain
  elements after them; `seed_count`).

Gadgets:
* `Trits32`: the 32 entries of a limb word (`Fmt.tritAt`, cast to the field), from a bit
  decomposition of both limbs (64 bit cells, CLean's `ToBits`), each entry `b0 − 2 b0 b1`.
  Sound for any witness; complete for `Ok` limbs. `trits_of_specs`: entry `t` of a round's list is
  entry `t % 32` of the gadget on word `t / 32`.
* A seal needs no gadget: its digest is the four row words themselves (`drawSeal_eq`).
* Seeds use `Draws.DrawE` and `Draws.NonZero` (on each factor): `drawRound_seeds_of_specs`;
  every other kind: `drawRound_full_of_specs`.
-/

namespace FlashVerify.Transcript.DrawKinds
open FlashVerify.Narrow FlashVerify.Transcript.Call
open FlashVerify.Transcript.Draws (Below elemAt timesE_eq timesNZ_eq drawPoss_eq)
open FlashVerify.Draw (P P_eq)

/-! ## FlashProve's draws when every try succeeds: words, trits, seals, seeds -/

section Values
open Fmt

theorem drawWords_eq (r : Row) : ∀ (n c : ℕ),
    drawWords n r c = (List.ofFn (n := n) fun i => r (c + i), c + n)
  | 0, c => rfl
  | n + 1, c => by
    have ih := drawWords_eq r n (c + 1)
    unfold drawWords at ih ⊢
    simp only [Dr.times, Dr.bind, Dr.pure, Dr.word, ih, List.ofFn_succ, Prod.mk.injEq,
      List.cons.injEq, Fin.val_zero, Nat.add_zero, Fin.val_succ]
    refine ⟨⟨trivial, ?_⟩, by omega⟩
    congr 1
    funext i
    rw [Nat.add_assoc, Nat.add_comm 1]

/-- **Matrix entries**: `n` entries from the next `(n + 31) / 32` words. -/
theorem drawTrits_eq (n : ℕ) (r : Row) (c : ℕ) :
    drawTrits n r c =
      (tritsOf (List.ofFn (n := (n + 31) / 32) fun i => r (c + i)) n, c + (n + 31) / 32) := by
  unfold drawTrits
  simp only [Dr.bind, Dr.pure, drawWords_eq]

theorem cat_map_u64 (l : List UInt64) : cat (l.map u64) = wordsBA l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Fmt.cat_cons, ih]; rfl

/-- **A seal** is the next four words as bytes. -/
theorem drawSeal_eq (r : Row) (c : ℕ) :
    drawSeal r c = (wordsBA [r c, r (c + 1), r (c + 2), r (c + 3)], c + 4) := by
  unfold drawSeal
  simp only [Dr.bind, Dr.pure, drawWords_eq, cat_map_u64]
  rfl

/-- **A seed** of `v` coordinates when every try succeeds and its factor is not 0: the `v + 1`
elements at `c, c + 3, …`. -/
theorem drawSeedL_eq (v : ℕ) (r : Row) (c : ℕ) (hb : Below r c (3 * (v + 1)))
    (hz : elemAt r (c + 3 * v) ≠ (0, 0, 0)) :
    drawSeedL .two v r c = (List.ofFn (n := v + 1) fun j => elemAt r (c + 3 * j), c + 3 * (v + 1)) := by
  unfold drawSeedL drawSeed
  simp only [Dr.bind, Dr.pure]
  rw [timesE_eq r v c (fun i hi => hb i (by omega))]
  dsimp only
  rw [Draw.drawNZ_first r (c + 3 * v) (by simpa using hb (3 * v) (by omega))
    (by rw [Nat.add_assoc]; exact hb _ (by omega)) (by rw [Nat.add_assoc]; exact hb _ (by omega))
    (by simpa [elemAt] using hz)]
  simp only [List.ofFn_succ_last, Fin.val_last, Fin.val_castSucc, Prod.mk.injEq]
  refine ⟨by simp [elemAt], by omega⟩

/-- `s` seeds one after the other. -/
theorem timesSeedL_eq (v : ℕ) (r : Row) : ∀ (s c : ℕ), Below r c (3 * ((v + 1) * s)) →
    (∀ i, i < s → elemAt r (c + 3 * ((v + 1) * i + v)) ≠ (0, 0, 0)) →
    (drawSeedL .two v).times s r c =
      (List.ofFn (n := s) fun i => List.ofFn (n := v + 1) fun j =>
        elemAt r (c + 3 * ((v + 1) * i + j)), c + 3 * ((v + 1) * s))
  | 0, c, _, _ => rfl
  | s + 1, c, hb, hz => by
    have hm : (v + 1) * (s + 1) = (v + 1) * s + (v + 1) := by ring
    simp only [Dr.times, Dr.bind, Dr.pure]
    rw [drawSeedL_eq v r c (fun i hi => hb i (by rw [hm]; omega))
      (by simpa using hz 0 (by omega))]
    have ih := timesSeedL_eq v r s (c + 3 * (v + 1)) (fun i hi => by
        rw [show c + 3 * (v + 1) + i = c + (3 * (v + 1) + i) by omega]
        exact hb _ (by rw [hm]; omega))
      (fun i hi => by
        rw [show c + 3 * (v + 1) + 3 * ((v + 1) * i + v) = c + 3 * ((v + 1) * (i + 1) + v) by ring]
        exact hz _ (by omega))
    simp only [ih, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Prod.mk.injEq, List.cons.injEq]
    refine ⟨⟨by simp, ?_⟩, by ring⟩
    congr 1
    funext i
    simp only [List.cons.injEq]
    refine ⟨by congr 1; ring, ?_⟩
    congr 1
    funext j
    congr 1
    ring

/-- **The elements of a round of seeds** when every try succeeds and every factor is not 0: `s`
seeds of `v + 1` elements, then `a` plain elements, all three words each, from `c` on. -/
theorem drawSeeds_eq (s v a : ℕ) (r : Row) (c : ℕ) (hb : Below r c (3 * ((v + 1) * s + a)))
    (hz : ∀ i, i < s → elemAt r (c + 3 * ((v + 1) * i + v)) ≠ (0, 0, 0)) :
    drawSeeds .two s v a r c =
      ((List.ofFn (n := s) fun i => List.ofFn (n := v + 1) fun j =>
          elemAt r (c + 3 * ((v + 1) * i + j))).flatten ++
        List.ofFn (n := a) (fun j => elemAt r (c + 3 * ((v + 1) * s) + 3 * j)),
        c + 3 * ((v + 1) * s + a)) := by
  unfold drawSeeds
  simp only [Dr.bind, Dr.pure]
  rw [timesSeedL_eq v r s c (fun i hi => hb i (by omega)) hz]
  dsimp only
  rw [timesE_eq r a _ (fun i hi => by
    rw [show c + 3 * ((v + 1) * s) + i = c + (3 * ((v + 1) * s) + i) by omega]
    exact hb _ (by omega))]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- The seal's first word: after positions, elements and matrix entries. -/
def sealAt (e : Entry) : ℕ := e.poss + 3 * e.drawE + (e.trits + 31) / 32

/-- The words of the matrix entries. -/
def tritWords (e : Entry) (r : Row) : List UInt64 :=
  List.ofFn (n := (e.trits + 31) / 32) fun i => r (e.poss + 3 * e.drawE + i)

/-- The seal's digest, in a round of that kind. -/
def sealOf (e : Entry) (k : Kind) (r : Row) : Option ByteArray :=
  if k = .sealed then
    some (wordsBA [r (sealAt e), r (sealAt e + 1), r (sealAt e + 2), r (sealAt e + 3)])
  else none

theorem drawTail_eq (e : Entry) (k : Kind) (r : Row) :
    ((drawTrits e.trits).bind fun ts => (drawDigest k).bind fun d =>
        Dr.pure (ts, d)) r (e.poss + 3 * e.drawE) =
      ((tritsOf (tritWords e r) e.trits, sealOf e k r),
        sealAt e + (if k = .sealed then 4 else 0)) := by
  simp only [Dr.bind, Dr.pure, drawTrits_eq]
  unfold drawDigest sealOf
  by_cases h : k = .sealed
  · simp only [h, ↓reduceIte, Dr.bind, Dr.pure, drawSeal_eq]
    rfl
  · simp only [h, ↓reduceIte, Dr.pure]
    rfl

/-- **A round's draws when every try succeeds**, for every kind but seeds: positions, the plain
elements and those that must not be 0, then the matrix entries from the next words, then (in a
sealed round) the seal's four words. -/
theorem drawRound_full (e : Entry) (k : Kind) (r : Row) (hs : k ≠ .seeds)
    (hb : Below r e.poss (3 * e.drawE)) (hle : e.drawNZ ≤ e.drawE)
    (hz : ∀ i, e.drawE - e.drawNZ ≤ i → i < e.drawE → elemAt r (e.poss + 3 * i) ≠ (0, 0, 0)) :
    drawRound .two e k r =
      ⟨List.ofFn (n := e.drawE - e.drawNZ) (fun i => elemAt r (e.poss + 3 * i)) ++
        List.ofFn (n := e.drawNZ) (fun i => elemAt r (e.poss + 3 * (e.drawE - e.drawNZ) + 3 * i)),
        List.ofFn (n := e.poss) (fun i => (r i).toNat % 2 ^ e.logN),
        tritsOf (tritWords e r) e.trits, sealOf e k r⟩ := by
  have ht := drawTail_eq e k r
  unfold drawRound drawRoundD
  simp only [Dr.bind] at ht ⊢
  have hp := drawPoss_eq e.logN r e.poss 0
  simp only [Nat.zero_add] at hp
  rw [hp]
  dsimp only
  unfold drawElems drawPlainNZ
  rw [if_neg hs]
  simp only [Dr.bind]
  rw [timesE_eq r _ _ (fun i hi => hb i (by omega))]
  dsimp only
  rw [timesNZ_eq r _ _ (fun i hi => by
      rw [show e.poss + 3 * (e.drawE - e.drawNZ) + i = e.poss + (3 * (e.drawE - e.drawNZ) + i)
        by omega]; exact hb _ (by omega))
    (fun i hi => by
      rw [show e.poss + 3 * (e.drawE - e.drawNZ) + 3 * i = e.poss + 3 * (e.drawE - e.drawNZ + i)
        by ring]; exact hz _ (by omega) (by omega))]
  dsimp only
  rw [show e.poss + 3 * (e.drawE - e.drawNZ) + 3 * e.drawNZ = e.poss + 3 * e.drawE by omega]
  simp only [Dr.pure] at ht ⊢
  rw [Prod.mk.injEq] at ht
  obtain ⟨ht1, -⟩ := ht
  rw [Prod.mk.injEq] at ht1
  obtain ⟨e1, e2⟩ := ht1
  simp only [e1, e2]

/-- The seeds' coordinates and the plain elements left over, in a round of seeds. -/
def seedV (e : Entry) : ℕ := (e.drawE - e.drawNZ) / e.drawNZ
def seedA (e : Entry) : ℕ := (e.drawE - e.drawNZ) % e.drawNZ

theorem seed_count (e : Entry) (hle : e.drawNZ ≤ e.drawE) :
    (seedV e + 1) * e.drawNZ + seedA e = e.drawE := by
  have h := Nat.div_add_mod (e.drawE - e.drawNZ) e.drawNZ
  unfold seedV seedA
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

/-- **A round of seeds when every try succeeds** and every seed's factor is not 0: positions, the
`drawNZ` seeds (`seedV e` coordinates, then the factor), the plain elements left over, then the
matrix entries; no seal. -/
theorem drawRound_seeds (e : Entry) (r : Row) (hb : Below r e.poss (3 * e.drawE))
    (hle : e.drawNZ ≤ e.drawE)
    (hz : ∀ i, i < e.drawNZ → elemAt r (e.poss + 3 * ((seedV e + 1) * i + seedV e)) ≠ (0, 0, 0)) :
    drawRound .two e .seeds r =
      ⟨(List.ofFn (n := e.drawNZ) fun i => List.ofFn (n := seedV e + 1) fun j =>
          elemAt r (e.poss + 3 * ((seedV e + 1) * i + j))).flatten ++
        List.ofFn (n := seedA e) (fun j => elemAt r (e.poss + 3 * ((seedV e + 1) * e.drawNZ) + 3 * j)),
        List.ofFn (n := e.poss) (fun i => (r i).toNat % 2 ^ e.logN),
        tritsOf (tritWords e r) e.trits, none⟩ := by
  have hc := seed_count e hle
  have ht := drawTail_eq e .seeds r
  unfold drawRound drawRoundD
  simp only [Dr.bind] at ht ⊢
  have hp := drawPoss_eq e.logN r e.poss 0
  simp only [Nat.zero_add] at hp
  rw [hp]
  dsimp only
  unfold drawElems
  rw [if_pos rfl]
  rw [show (e.drawE - e.drawNZ) / e.drawNZ = seedV e from rfl,
    show (e.drawE - e.drawNZ) % e.drawNZ = seedA e from rfl,
    drawSeeds_eq _ _ _ r _ (by rw [hc]; exact hb) hz]
  dsimp only
  rw [hc]
  simp only [Dr.pure] at ht ⊢
  rw [Prod.mk.injEq] at ht
  obtain ⟨ht1, -⟩ := ht
  rw [Prod.mk.injEq] at ht1
  obtain ⟨e1, e2⟩ := ht1
  simp only [e1, e2]
  rfl

theorem tritsOf_zero : ∀ ws : List UInt64, tritsOf ws 0 = []
  | [] => rfl
  | w :: ws => by simp [tritsOf, tritsOf_zero ws]

/-- **The entries, one by one**: entry `t` is entry `t % 32` of word `t / 32`. -/
theorem tritsOf_eq : ∀ (ws : List UInt64) (n : ℕ), n ≤ 32 * ws.length →
    tritsOf ws n = (List.range n).map fun t => tritAt (ws.getD (t / 32) 0) (t % 32)
  | [], n, h => by
    have : n = 0 := by simpa using h
    subst this; rfl
  | w :: ws, n, h => by
    simp only [List.length_cons] at h
    unfold tritsOf
    by_cases hn : n ≤ 32
    · rw [Nat.min_eq_left hn, show n - 32 = 0 by omega, tritsOf_zero, List.append_nil]
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      rw [show t / 32 = 0 by omega, show t % 32 = t by omega]
      rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = 32 + m := ⟨n - 32, by omega⟩
      rw [Nat.min_eq_right (by omega), Nat.add_sub_cancel_left, tritsOf_eq ws m (by omega),
        List.range_add, List.map_append, List.map_map]
      congr 1
      all_goals
        apply List.map_congr_left
        intro t ht
        simp only [List.mem_range, Function.comp] at ht ⊢
      all_goals
        rw [show (32 + t) / 32 = t / 32 + 1 by omega, show (32 + t) % 32 = t % 32 by omega]
        rfl

theorem tritWords_length (e : Entry) (r : Row) : (tritWords e r).length = (e.trits + 31) / 32 := by
  simp [tritWords]

end Values

/-! ## Matrix entries from a limb word -/

section Circuits
open Utils.Bits

instance factP2 : Fact (P > 2) := ⟨by rw [P_eq]; norm_num⟩

theorem two32_lt_P : 2 ^ 32 < P := by rw [P_eq]; norm_num

/-- Entry `b0 (1 − 2 b1)`: 0 if the low bit is 0, else 1 or −1 by the high bit. -/
def tritE (b0 b1 : Expression (F P)) : Expression (F P) := b0 - (2 : Expression (F P)) * b0 * b1

def tritsMain (x : Var Word (F P)) : Circuit (F P) (Var (fields 32) (F P)) := do
  let lb ← Gadgets.ToBits.toBits 32 two32_lt_P x.lo
  let hb ← Gadgets.ToBits.toBits 32 two32_lt_P x.hi
  let bs : Vector (Expression (F P)) 64 :=
    Vector.append (α := Expression (F P)) (n := 32) (m := 32) lb hb
  return Vector.ofFn fun j : Fin 32 =>
    tritE (bs[2 * j.val]'(by omega)) (bs[2 * j.val + 1]'(by omega))

instance tritsElaborated : ElaboratedCircuit (F P) Word (fields 32) tritsMain := by
  elaborate_circuit

/-- The 32 entries of a word, as FlashProve's `tritAt` (cast to the field). -/
def TritsSpec (x : Word (F P)) (y : Vector (F P) 32) : Prop :=
  x.Ok ∧ ∀ j : Fin 32, y[j] = ((Fmt.tritAt x.toU j.val : ℤ) : F P)

theorem bit_word {lo hi : F P} (hl : lo.val < 2 ^ 32) (hh : hi.val < 2 ^ 32) (i : ℕ) (hi64 : i < 64) :
    (fieldToBits 32 lo ++ fieldToBits 32 hi)[i] =
      (((if (⟨lo, hi⟩ : Word (F P)).toU.toNat.testBit i then 1 else 0 : ℕ)) : F P) := by
  rw [Query.toU_toNat_word ⟨hl, hh⟩, show lo.val + 2 ^ 32 * hi.val = 2 ^ 32 * hi.val + lo.val by
    ring, Nat.testBit_two_pow_mul_add _ hl, Vector.getElem_append]
  simp only [fieldToBits, toBits, Vector.getElem_map, Vector.getElem_mapRange]
  split <;> rfl

theorem trit_eq (w : UInt64) (j : ℕ) :
    ((((if w.toNat.testBit (2 * j) then 1 else 0 : ℕ)) : F P) -
        2 * (((if w.toNat.testBit (2 * j) then 1 else 0 : ℕ)) : F P) *
          (((if w.toNat.testBit (2 * j + 1) then 1 else 0 : ℕ)) : F P)) =
      ((Fmt.tritAt w j : ℤ) : F P) := by
  unfold Fmt.tritAt
  by_cases h0 : w.toNat.testBit (2 * j) <;> by_cases h1 : w.toNat.testBit (2 * j + 1) <;>
    norm_num [h0, h1]

theorem trits_math {lo hi : F P} (hl : lo.val < 2 ^ 32) (hh : hi.val < 2 ^ 32) (j : ℕ)
    (hj : j < 32) :
    (fieldToBits 32 lo ++ fieldToBits 32 hi)[2 * j]'(by omega) -
        2 * (fieldToBits 32 lo ++ fieldToBits 32 hi)[2 * j]'(by omega) *
          (fieldToBits 32 lo ++ fieldToBits 32 hi)[2 * j + 1]'(by omega) =
      ((Fmt.tritAt (⟨lo, hi⟩ : Word (F P)).toU j : ℤ) : F P) := by
  rw [bit_word hl hh _ (by omega), bit_word hl hh _ (by omega), trit_eq]

theorem trits_soundness : GeneralFormalCircuit.Soundness (Input := Word) (Output := fields 32) (F P)
    tritsMain (fun _ _ => True) (fun x y _ => TritsSpec x y) := by
  circuit_proof_start [tritsMain, Gadgets.ToBits.toBits, tritE]
  obtain ⟨⟨hl, eL⟩, hh, eH⟩ := h_holds
  refine ⟨⟨hl, hh⟩, fun j => ?_⟩
  have hA : ∀ i (h : i < 64), Expression.eval env
      ((Vector.append (Vector.mapRange 32 fun i => var ⟨i₀ + i⟩ : Vector (Expression (F P)) 32)
        (Vector.mapRange 32 fun i => var ⟨i₀ + 32 + i⟩))[i]) =
      (fieldToBits 32 input_lo ++ fieldToBits 32 input_hi)[i] := by
    intro i h
    rw [← eL, ← eH, ← Vector.map_append, Vector.getElem_map]
    rfl
  simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, circuit_norm, hA]
  exact trits_math hl hh j j.isLt

theorem trits_completeness : GeneralFormalCircuit.Completeness (Input := Word) (Output := fields 32)
    (F P) tritsMain (fun x _ _ => x.Ok) (fun _ _ _ => True) := by
  circuit_proof_start [tritsMain, Gadgets.ToBits.toBits, tritE]
  exact h_assumptions

/-- **32 matrix entries from a limb word** (`Fmt.tritAt`): 64 bit cells, no lookup. Sound for any
witness (the bit decomposition bounds both limbs); complete for `Ok` limbs. -/
def Trits32 : GeneralFormalCircuit (F P) Word (fields 32) where
  main := tritsMain
  elaborated := tritsElaborated
  Spec x y _ := TritsSpec x y
  ProverAssumptions x _ _ := x.Ok
  soundness := trits_soundness
  completeness := trits_completeness

/-- **A round's matrix entries from the gadgets' specs**: if word `k` of the entries is the input
of a `Trits32` with output `ys k`, entry `t` of FlashProve's list is entry `t % 32` of `ys (t / 32)`. -/
theorem trits_of_specs (e : Fmt.Entry) (r : Fmt.Row) (xs : Fin ((e.trits + 31) / 32) → Word (F P))
    (ys : Fin ((e.trits + 31) / 32) → Vector (F P) 32)
    (hx : ∀ k : Fin ((e.trits + 31) / 32), (xs k).toU = r (e.poss + 3 * e.drawE + k))
    (hy : ∀ k, TritsSpec (xs k) (ys k)) (t : ℕ) (ht : t < e.trits) :
    (((Fmt.tritsOf (tritWords e r) e.trits)[t]'(by
        rw [tritsOf_eq _ _ (by rw [tritWords_length]; omega)]; simpa using ht) : ℤ) : F P) =
      (ys ⟨t / 32, by omega⟩)[t % 32]'(Nat.mod_lt _ (by norm_num)) := by
  have hk : t / 32 < (e.trits + 31) / 32 := by omega
  have h1 := (hy ⟨t / 32, hk⟩).2 ⟨t % 32, Nat.mod_lt _ (by norm_num)⟩
  rw [Fin.getElem_fin] at h1
  rw [h1, hx ⟨t / 32, hk⟩]
  simp only [tritsOf_eq _ _ (show e.trits ≤ 32 * (tritWords e r).length by
    rw [tritWords_length]; omega), List.getElem_map, List.getElem_range]
  congr 2
  simp [tritWords, List.getD_eq_getElem?_getD, hk]

open FlashVerify.Transcript.Draws (DrawESpec words_ne_zero)
open FlashVerify.E3 (toE)

/-- `n` drawn elements whose words are row words `c, c + 1, …` are below p there. -/
theorem below_of_specs (r : Fmt.Row) (c n : ℕ) (xs : Fin n → Draws.W3 (F P))
    (ys : Fin n → E3.Ext (F P))
    (hx : ∀ i : Fin n, (xs i).a.toU = r (c + 3 * i) ∧
      (xs i).b.toU = r (c + 3 * i + 1) ∧ (xs i).c.toU = r (c + 3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i)) : Below r c (3 * n) := by
  intro j hj
  obtain ⟨⟨la, -⟩, ⟨lb, -⟩, ⟨lc, -⟩⟩ := hy ⟨j / 3, by omega⟩
  obtain ⟨a, b, c'⟩ := hx ⟨j / 3, by omega⟩
  simp only at a b c' la lb lc
  have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases this with h | h | h
  · rw [show c + j = c + 3 * (j / 3) by omega, ← a]; exact la
  · rw [show c + j = c + 3 * (j / 3) + 1 by omega, ← b]; exact lb
  · rw [show c + j = c + 3 * (j / 3) + 2 by omega, ← c']; exact lc

theorem elem_ne_of_specs (r : Fmt.Row) (c n : ℕ) (xs : Fin n → Draws.W3 (F P))
    (ys : Fin n → E3.Ext (F P))
    (hx : ∀ i : Fin n, (xs i).a.toU = r (c + 3 * i) ∧
      (xs i).b.toU = r (c + 3 * i + 1) ∧ (xs i).c.toU = r (c + 3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i)) (i : Fin n) (hz : toE (ys i) ≠ 0) :
    elemAt r (c + 3 * i) ≠ (0, 0, 0) := by
  have := words_ne_zero (hy i) hz
  obtain ⟨a, b, c'⟩ := hx i
  rw [a, b, c'] at this
  simpa [elemAt] using this

/-- **Any round but seeds from the gadgets' specs**: element `i` is a `DrawE` of row words
`poss + 3 i, +1, +2`, the last `drawNZ` pass `NonZero`; then FlashProve's `drawRound` is
`drawRound_full`'s value (positions, elements, matrix entries, seal). -/
theorem drawRound_full_of_specs (e : Fmt.Entry) (k : Fmt.Kind) (r : Fmt.Row) (hs : k ≠ .seeds)
    (hle : e.drawNZ ≤ e.drawE) (xs : Fin e.drawE → Draws.W3 (F P)) (ys : Fin e.drawE → E3.Ext (F P))
    (hx : ∀ i : Fin e.drawE, (xs i).a.toU = r (e.poss + 3 * i) ∧
      (xs i).b.toU = r (e.poss + 3 * i + 1) ∧ (xs i).c.toU = r (e.poss + 3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i))
    (hz : ∀ i : Fin e.drawE, e.drawE - e.drawNZ ≤ i → toE (ys i) ≠ 0) :
    Fmt.drawRound .two e k r =
      ⟨List.ofFn (n := e.drawE - e.drawNZ) (fun i => elemAt r (e.poss + 3 * i)) ++
        List.ofFn (n := e.drawNZ) (fun i => elemAt r (e.poss + 3 * (e.drawE - e.drawNZ) + 3 * i)),
        List.ofFn (n := e.poss) (fun i => (r i).toNat % 2 ^ e.logN),
        Fmt.tritsOf (tritWords e r) e.trits, sealOf e k r⟩ :=
  drawRound_full e k r hs (below_of_specs r _ _ xs ys hx hy) hle (fun i h1 h2 =>
    elem_ne_of_specs r _ _ xs ys hx hy ⟨i, h2⟩ (hz ⟨i, h2⟩ h1))

theorem factor_lt (e : Fmt.Entry) (hle : e.drawNZ ≤ e.drawE) (i : ℕ) (hi : i < e.drawNZ) :
    (seedV e + 1) * i + seedV e < e.drawE := by
  have hc := seed_count e hle
  have h1 : (seedV e + 1) * (i + 1) ≤ (seedV e + 1) * e.drawNZ := Nat.mul_le_mul_left _ hi
  have h2 : (seedV e + 1) * (i + 1) = (seedV e + 1) * i + seedV e + 1 := by ring
  omega

/-- **A round of seeds from the gadgets' specs**: every element a `DrawE` of its three row words,
every seed's factor (element `(v + 1) i + v`) passing `NonZero`. -/
theorem drawRound_seeds_of_specs (e : Fmt.Entry) (r : Fmt.Row) (hle : e.drawNZ ≤ e.drawE)
    (xs : Fin e.drawE → Draws.W3 (F P)) (ys : Fin e.drawE → E3.Ext (F P))
    (hx : ∀ i : Fin e.drawE, (xs i).a.toU = r (e.poss + 3 * i) ∧
      (xs i).b.toU = r (e.poss + 3 * i + 1) ∧ (xs i).c.toU = r (e.poss + 3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i))
    (hz : ∀ (i : ℕ) (hi : i < e.drawNZ),
      toE (ys ⟨(seedV e + 1) * i + seedV e, factor_lt e hle i hi⟩) ≠ 0) :
    Fmt.drawRound .two e .seeds r =
      ⟨(List.ofFn (n := e.drawNZ) fun i => List.ofFn (n := seedV e + 1) fun j =>
          elemAt r (e.poss + 3 * ((seedV e + 1) * i + j))).flatten ++
        List.ofFn (n := seedA e) (fun j => elemAt r (e.poss + 3 * ((seedV e + 1) * e.drawNZ) + 3 * j)),
        List.ofFn (n := e.poss) (fun i => (r i).toNat % 2 ^ e.logN),
        Fmt.tritsOf (tritWords e r) e.trits, none⟩ :=
  drawRound_seeds e r (below_of_specs r _ _ xs ys hx hy) hle (fun i hi =>
    elem_ne_of_specs r _ _ xs ys hx hy ⟨_, factor_lt e hle i hi⟩ (hz i hi))

end Circuits

end FlashVerify.Transcript.DrawKinds
