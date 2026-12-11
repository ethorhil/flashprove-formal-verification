import FlashVerify.Log.Split
import OnBytes.Field.WordEq
import OnBytes.Field.MulEq

/-!
# A self-delimiting cell codec (CL-1 review item (e); shared by the claim ledger and K13's pile)

A value's cells, a reader that takes a value from the front of a stream, and the two laws that make
the stream a faithful carrier:

* `Codec α`: `enc`, `dec`, `canon`, **`dec_enc`** (a canonical value decodes from the front of any
  stream), **`dec_canon`** (whatever decodes is canonical and the stream starts with its cells; so
  canonicity is proved once, by decoding), `enc_ne` (no value has zero cells).
* Lists: `encL`, `decL n` (`n` values), `decL_enc`, `decL_dec`, `encL_append`, `prefix_inj`, `encL_inj`;
  `decAll` (decode to the end of the stream, no count needed): `decAll_enc`, `decAll_dec`.
* Readers: `rdN` (one number, below `P`), `rdE` (an element as three cells), `rdList`, with their
  laws (`rdN_cons`/`rdN_dec`, `rdE_cellsE`/`rdE_dec`, `rdList_enc`/`rdList_dec`); `Codec.e`.
* Canonical elements from upstream's field operations: `canonE_addE`, `canonE_subE`,
  `canonE_negE`, `canonE_mulE`, `canonE_scaleE`, `canonE_powE`, `canonE_zeroE`, `canonE_oneE`
  (every word an operation returns is below `P`; `OnBytes.toNat_addF` etc.).
-/

namespace FlashVerify.Lane.Batch

open FlashVerify.Contract
open FlashVerify.Log (canonE cellsE)
open OnBytes (E)

theorem P_eq : P = 18446744069414584321 := Code.pGold_eq

/-! ## 1. Readers -/

/-- A reader: a value from the front of a stream, and the rest. -/
abbrev Rd (α : Type) : Type := List (F P) → Option (α × List (F P))

def rdN : Rd ℕ
  | c :: r => some (c.val, r)
  | [] => none

def rdE : Rd E
  | a :: b :: c :: r => some (⟨UInt64.ofNat a.val, UInt64.ofNat b.val, UInt64.ofNat c.val⟩, r)
  | _ => none

/-- `n` values one after the other. -/
def rdList {α : Type} (rd : Rd α) : ℕ → Rd (List α)
  | 0, l => some ([], l)
  | n + 1, l => (rd l).bind fun p => (rdList rd n p.2).map fun q => (p.1 :: q.1, q.2)

theorem size_mk' {α : Type} (l : List α) : (Array.mk l).size = l.length := rfl

theorem rdN_cons {n : ℕ} (h : n < P) (r : List (F P)) : rdN ((n : F P) :: r) = some (n, r) := by
  simp only [rdN, ZMod.val_natCast_of_lt h]

theorem rdN_dec {l : List (F P)} {n : ℕ} {r : List (F P)} (h : rdN l = some (n, r)) :
    n < P ∧ l = (n : F P) :: r := by
  cases l with
  | nil => cases h
  | cons c t =>
    simp only [rdN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ZMod.val_lt c, by rw [ZMod.natCast_zmod_val]⟩

theorem rdE_cellsE {e : E} (h : canonE e) (r : List (F P)) : rdE (cellsE e ++ r) = some (e, r) := by
  obtain ⟨c0, c1, c2⟩ := e
  obtain ⟨h0, h1, h2⟩ := h
  simp only [cellsE, List.cons_append, List.nil_append, rdE, ZMod.val_natCast_of_lt h0,
    ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2, UInt64.ofNat_toNat]

theorem toNat_ofNat_val (a : F P) : (UInt64.ofNat a.val).toNat = a.val :=
  UInt64.toNat_ofNat_of_lt' (lt_trans (ZMod.val_lt a) Compose.P_lt)

theorem rdE_dec {l : List (F P)} {e : E} {r : List (F P)} (h : rdE l = some (e, r)) :
    canonE e ∧ l = cellsE e ++ r := by
  match l, h with
  | a :: b :: c :: t, h =>
    simp only [rdE, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show (UInt64.ofNat a.val).toNat < P
      rw [toNat_ofNat_val]; exact ZMod.val_lt a
    · show (UInt64.ofNat b.val).toNat < P
      rw [toNat_ofNat_val]; exact ZMod.val_lt b
    · show (UInt64.ofNat c.val).toNat < P
      rw [toNat_ofNat_val]; exact ZMod.val_lt c
    · show a :: b :: c :: t = [((UInt64.ofNat a.val).toNat : F P), ((UInt64.ofNat b.val).toNat : F P),
        ((UInt64.ofNat c.val).toNat : F P)] ++ t
      simp only [toNat_ofNat_val, ZMod.natCast_zmod_val, List.cons_append, List.nil_append]

theorem rdList_enc {α : Type} (rd : Rd α) (enc : α → List (F P)) :
    ∀ (as : List α), (∀ a ∈ as, ∀ r, rd (enc a ++ r) = some (a, r)) →
      ∀ r, rdList rd as.length (as.flatMap enc ++ r) = some (as, r)
  | [], _, _ => rfl
  | a :: as, h, r => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, rdList,
      h a List.mem_cons_self, Option.bind_some,
      rdList_enc rd enc as (fun b hb => h b (List.mem_cons_of_mem a hb)), Option.map_some]

theorem rdList_dec {α : Type} (rd : Rd α) (enc : α → List (F P)) (canon : α → Prop)
    (hd : ∀ l a r, rd l = some (a, r) → canon a ∧ l = enc a ++ r) :
    ∀ (n : ℕ) (l : List (F P)) (as : List α) (r : List (F P)), rdList rd n l = some (as, r) →
      (∀ a ∈ as, canon a) ∧ l = as.flatMap enc ++ r ∧ as.length = n
  | 0, l, as, r, h => by
    simp only [rdList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  | n + 1, l, as, r, h => by
    simp only [rdList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨a, l1, h1, as', r', h2, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨c1, e1⟩ := hd _ _ _ h1
    obtain ⟨c2, e2, n2⟩ := rdList_dec rd enc canon hd n l1 as' _ h2
    refine ⟨fun x hx => ?_, ?_, by simp [n2]⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact c1
      · exact c2 x hx
    · rw [e1, e2, List.flatMap_cons, List.append_assoc]

/-! ## 2. The codec -/

/-- **A self-delimiting cell codec.** -/
structure Codec (α : Type) where
  enc : α → List (F P)
  dec : Rd α
  canon : α → Prop
  /-- a canonical value decodes from the front of any stream -/
  dec_enc : ∀ a, canon a → ∀ r, dec (enc a ++ r) = some (a, r)
  /-- what decodes is canonical, and the stream starts with its cells -/
  dec_canon : ∀ l a r, dec l = some (a, r) → canon a ∧ l = enc a ++ r
  /-- every value has cells -/
  enc_ne : ∀ a, enc a ≠ []

namespace Codec

variable {α : Type} (c : Codec α)

/-- A list of values, one after the other. -/
def encL (xs : List α) : List (F P) := xs.flatMap c.enc

/-- `n` values. -/
def decL (n : ℕ) : Rd (List α) := rdList c.dec n

def canonL (xs : List α) : Prop := ∀ a ∈ xs, c.canon a

theorem encL_append (xs ys : List α) : c.encL (xs ++ ys) = c.encL xs ++ c.encL ys :=
  List.flatMap_append

theorem canonL_append {xs ys : List α} (h1 : c.canonL xs) (h2 : c.canonL ys) :
    c.canonL (xs ++ ys) := fun a ha => (List.mem_append.1 ha).elim (h1 a) (h2 a)

theorem decL_enc {xs : List α} (h : c.canonL xs) (r : List (F P)) :
    c.decL xs.length (c.encL xs ++ r) = some (xs, r) :=
  rdList_enc c.dec c.enc xs (fun a ha r => c.dec_enc a (h a ha) r) r

theorem decL_dec {n : ℕ} {l : List (F P)} {xs : List α} {r : List (F P)}
    (h : c.decL n l = some (xs, r)) : c.canonL xs ∧ l = c.encL xs ++ r ∧ xs.length = n :=
  rdList_dec c.dec c.enc c.canon c.dec_canon n l xs r h

/-- One value's cells fix the value and the rest. -/
theorem prefix_inj {a a' : α} (h : c.canon a) (h' : c.canon a') {r r' : List (F P)}
    (he : c.enc a ++ r = c.enc a' ++ r') : a = a' ∧ r = r' := by
  have := (c.dec_enc a h r).symm.trans ((congrArg c.dec he).trans (c.dec_enc a' h' r'))
  simpa only [Option.some.injEq, Prod.mk.injEq] using this

/-- **The stream fixes the list** (canonical lists). -/
theorem encL_inj : ∀ (xs ys : List α), c.canonL xs → c.canonL ys → c.encL xs = c.encL ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], a :: _, _, _, h => by
    simp only [encL, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h.symm).1 (c.enc_ne a)
  | a :: _, [], _, _, h => by
    simp only [encL, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h).1 (c.enc_ne a)
  | a :: xs, a' :: ys, h1, h2, h => by
    simp only [encL, List.flatMap_cons] at h
    obtain ⟨e1, e2⟩ := c.prefix_inj (h1 a List.mem_cons_self) (h2 a' List.mem_cons_self) h
    rw [e1, encL_inj xs ys (fun x hx => h1 x (List.mem_cons_of_mem a hx))
      (fun x hx => h2 x (List.mem_cons_of_mem a' hx)) e2]

/-- Decode to the end of the stream (at most `n` values). -/
def decAll : ℕ → List (F P) → Option (List α)
  | 0, l => if l.isEmpty then some [] else none
  | n + 1, l => if l.isEmpty then some [] else
      (c.dec l).bind fun p => (decAll n p.2).map (p.1 :: ·)

theorem length_le_encL : ∀ xs : List α, xs.length ≤ (c.encL xs).length
  | [] => le_rfl
  | a :: xs => by
    simp only [encL, List.flatMap_cons, List.length_append, List.length_cons]
    have := length_le_encL xs
    have := List.length_pos_iff.2 (c.enc_ne a)
    unfold encL at *
    omega

theorem decAll_enc : ∀ (xs : List α), c.canonL xs → ∀ n, xs.length ≤ n →
    c.decAll n (c.encL xs) = some xs
  | [], _, n, _ => by cases n <;> rfl
  | a :: xs, h, n + 1, hn => by
    have hne : (c.encL (a :: xs)).isEmpty = false := by
      simp only [encL, List.flatMap_cons, List.isEmpty_eq_false_iff]
      exact fun he => c.enc_ne a (List.append_eq_nil_iff.1 he).1
    show (if (c.encL (a :: xs)).isEmpty then _ else _) = _
    rw [hne, if_neg Bool.false_ne_true]
    show (c.dec (c.enc a ++ c.encL xs)).bind _ = _
    rw [c.dec_enc a (h a List.mem_cons_self), Option.bind_some]
    dsimp only
    rw [decAll_enc xs (fun x hx => h x (List.mem_cons_of_mem a hx)) n
        (by simp only [List.length_cons] at hn; omega)]
    rfl

/-- **The whole stream decodes**, with no count. -/
theorem decAll_self {xs : List α} (h : c.canonL xs) :
    c.decAll (c.encL xs).length (c.encL xs) = some xs :=
  c.decAll_enc xs h _ (c.length_le_encL xs)

theorem decAll_dec : ∀ (n : ℕ) (l : List (F P)) (xs : List α), c.decAll n l = some xs →
    c.canonL xs ∧ l = c.encL xs
  | 0, l, xs, h => by
    unfold decAll at h
    split at h
    · rename_i he
      cases h
      exact ⟨fun _ h => absurd h List.not_mem_nil, List.isEmpty_iff.1 he⟩
    · cases h
  | n + 1, l, xs, h => by
    unfold decAll at h
    split at h
    · rename_i he
      cases h
      exact ⟨fun _ h => absurd h List.not_mem_nil, List.isEmpty_iff.1 he⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨a, l1, h1, ys, h2, rfl⟩ := h
      obtain ⟨c1, e1⟩ := c.dec_canon _ _ _ h1
      obtain ⟨c2, e2⟩ := decAll_dec n l1 ys h2
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact c1
        · exact c2 x hx
      · rw [e1, e2]; rfl

end Codec

/-- An element as three cells. -/
def Codec.e : Codec E where
  enc := cellsE
  dec := rdE
  canon := canonE
  dec_enc := fun _ h r => rdE_cellsE h r
  dec_canon := fun _ _ _ h => rdE_dec h
  enc_ne := fun _ => by simp [cellsE]

/-! ## 3. Canonical elements from upstream's field operations -/

open OnBytes

theorem mod_p_lt (n : ℕ) : n % 18446744069414584321 < P := by
  rw [P_eq]; exact Nat.mod_lt _ (by norm_num)

theorem lt_addF (a b : UInt64) : (addF a b).toNat < P := by
  rw [toNat_addF]; exact mod_p_lt _

theorem lt_subF (a b : UInt64) : (subF a b).toNat < P := by
  rw [toNat_subF]; exact mod_p_lt _

theorem lt_negF (a : UInt64) : (negF a).toNat < P := by
  rw [toNat_negF]; exact mod_p_lt _

theorem lt_mulF (a b : UInt64) : (mulF a b).toNat < P := by
  rw [toNat_mulF]; exact mod_p_lt _

theorem canonE_addE (a b : E) : canonE (addE a b) := by
  simp only [canonE, addE, E.mk3]
  exact ⟨lt_addF _ _, lt_addF _ _, lt_addF _ _⟩

theorem canonE_subE (a b : E) : canonE (subE a b) := by
  simp only [canonE, subE, E.mk3]
  exact ⟨lt_subF _ _, lt_subF _ _, lt_subF _ _⟩

theorem canonE_negE (a : E) : canonE (negE a) := by
  simp only [canonE, negE, E.mk3]
  exact ⟨lt_negF _, lt_negF _, lt_negF _⟩

theorem canonE_scaleE (s : UInt64) (a : E) : canonE (scaleE s a) := by
  simp only [canonE, scaleE, E.mk3]
  exact ⟨lt_mulF _ _, lt_mulF _ _, lt_mulF _ _⟩

theorem canonE_mulE (a b : E) : canonE (mulE a b) := by
  simp only [canonE, mulE, E.mk3, mulE0, mulE1, mulE2, mulW0, mulW1, mulW2]
  exact ⟨lt_addF _ _, lt_addF _ _, lt_addF _ _⟩

theorem one_lt_P : 1 < P := by rw [P_eq]; norm_num

theorem canonE_zeroE : canonE zeroE := by
  have := one_lt_P
  refine ⟨?_, ?_, ?_⟩ <;> (show (0 : UInt64).toNat < P; simp only [UInt64.toNat_zero]; omega)

theorem canonE_oneE : canonE oneE := by
  have := one_lt_P
  refine ⟨?_, ?_, ?_⟩
  · show (1 : UInt64).toNat < P; simp only [UInt64.toNat_one]; omega
  · show (0 : UInt64).toNat < P; simp only [UInt64.toNat_zero]; omega
  · show (0 : UInt64).toNat < P; simp only [UInt64.toNat_zero]; omega

theorem canonE_powLoopE : ∀ (k : ℕ) (x : E) (e : ℕ) (r : E), canonE r → canonE (powLoopE k x e r)
  | 0, _, _, _, h => h
  | k + 1, x, e, r, h => by
    unfold powLoopE
    split
    · exact h
    · apply canonE_powLoopE k
      split
      · exact canonE_mulE r x
      · exact h

theorem canonE_powE (a : E) (e : ℕ) : canonE (powE a e) := by
  rw [powE]
  exact canonE_powLoopE e a e oneE canonE_oneE

end FlashVerify.Lane.Batch
