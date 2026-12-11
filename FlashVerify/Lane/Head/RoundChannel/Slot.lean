import FlashVerify.Lane.Head.RoundChannel.Reader
import FlashVerify.Leaf.Hash
import FlashVerify.Narrow.Vertex
import FlashVerify.Compose.StateBytes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1, stage 2b (2a): the tree reader's slot row and its value facts

Card RC-1 stage 2b (Head lane). The pieces of `TreeReader` (`RoundChannel/Tree.lean`) that do not
need a circuit proof, and the slot row's circuit body:

* value facts: `onehot` (0/1 cells summing to 1 pick one entry), `plN_add`, `plN_mod` (the low `a`
  bits of a number spelled by `nb` bits), `val_plF`, `wordsBA_inj`, `digest_dBytes` (four
  range-checked byte words are their words' bytes), `toU_of_pack`;
* the slot row `slotMain` (`SlotIn`): the position is its bits' number, the key is the tree's, the
  `present` equations (an inverse cell), `Leaf.circuit` at index `2^a + pos`, and the slot's four
  leaf byte words range-checked and packed to the leaf's words; its value spec `SlotSpec`, with
  `slot_leaf` (the leaf digest) and `pack_of`.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open FlashVerify.Narrow (Word lo hi packV packV_ok checkNormalized constW)
open FlashVerify.Narrow.NVertex (dBytes)
open FlashVerify.Transcript.Call (wordsBA wordsBA_append size_wordsBA vec4_toList)
open FlashVerify.Merkle (exprSumL eval_exprSumL)
open FlashVerify.Merkle.GridRow (plN plF plE posN BitsN eval_plE plF_eq plN_lt posN_lt castN_inj prev)
open FlashVerify.Merkle.Proto (bool_of)

/-! ## Value facts -/

theorem P_eq : P = 18446744069414584321 := Code.pGold_eq

instance factP16 : Fact (P > 2 ^ 16 + 2 ^ 8) := ⟨by rw [P_eq]; norm_num⟩
instance factP32 : Fact (P > 2 ^ 32) := ⟨by rw [P_eq]; norm_num⟩

theorem one_lt_P : 1 < P := by rw [P_eq]; norm_num

/-- **One-hot.** 0/1 entries summing to 1 (fewer than `P` of them) pick one entry. -/
theorem onehot {N : ℕ} (hN : N < P) (v : Fin N → F P) (hb : ∀ k, v k = 0 ∨ v k = 1)
    (hs : ∑ k, v k = 1) : ∃ k0 : Fin N, ∀ x : Fin N → F P, ∑ k, v k * x k = x k0 := by
  classical
  have hv : ∀ k, v k = if v k = 1 then 1 else 0 := fun k => by
    rcases hb k with h | h <;> simp [h]
  have hsum : ∑ k, v k = (((Finset.univ.filter fun k => v k = 1).card : ℕ) : F P) := by
    rw [Finset.sum_congr rfl (fun k _ => hv k), Finset.sum_boole]
  have hc : (((Finset.univ.filter fun k => v k = 1).card : ℕ) : F P) = ((1 : ℕ) : F P) := by
    rw [← hsum, hs, Nat.cast_one]
  have hle : (Finset.univ.filter fun k => v k = 1).card ≤ N :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h1 := (castN_inj (by omega) one_lt_P).1 hc
  obtain ⟨k0, hk0⟩ := Finset.card_eq_one.1 h1
  refine ⟨k0, fun x => ?_⟩
  have hv' : ∀ k, v k = if k = k0 then 1 else 0 := fun k => by
    have := Finset.ext_iff.1 hk0 k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
    by_cases h : k = k0
    · rw [if_pos h]; exact this.2 h
    · rw [if_neg h]
      rcases hb k with h' | h'
      · exact h'
      · exact absurd (this.1 h') h
  simp only [hv', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem plN_add {nb : ℕ} (b : Vector (F P) nb) :
    ∀ (m n t : ℕ), plN b (m + n) t = plN b m t + 2 ^ m * plN b n (t + m)
  | 0, n, t => by simp [plN]
  | m + 1, n, t => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [plN]
    rw [plN_add b m n (t + 1), show t + 1 + m = t + (m + 1) by omega, pow_succ]
    ring

theorem plN_mod {a nb : ℕ} (b : Vector (F P) nb) (hb : BitsN b) (ha : a ≤ nb) :
    plN b nb 0 % 2 ^ a = plN b a 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, nb = a + n := ⟨nb - a, by omega⟩
  rw [plN_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (plN_lt hb a 0)]

/-- A number spelled by `n` bits, as a cell, has that value (`2^n < P`). -/
theorem val_plF {nb : ℕ} {b : Vector (F P) nb} (hb : BitsN b) (n : ℕ) (hn : 2 ^ n < P) :
    (plF b n 0).val = plN b n 0 := by
  rw [plF_eq hb, ZMod.val_natCast_of_lt (lt_trans (plN_lt hb n 0) hn)]

theorem ba_append_inj {x y x' y' : ByteArray} (e : x ++ y = x' ++ y') (hs : x.size = x'.size) :
    x = x' ∧ y = y' := by
  have := congrArg ByteArray.data e
  simp only [ByteArray.data_append] at this
  obtain ⟨h1, h2⟩ := Array.append_inj this hs
  exact ⟨ByteArray.ext h1, ByteArray.ext h2⟩

theorem wordsBA_inj : ∀ l l' : List UInt64, l.length = l'.length → wordsBA l = wordsBA l' → l = l'
  | [], [], _, _ => rfl
  | a :: l, a' :: l', h, e => by
    simp only [wordsBA] at e
    have hs : (Fmt.u64 a).size = (Fmt.u64 a').size := by
      rw [← wordsBA_one, ← wordsBA_one, size_wordsBA, size_wordsBA]; rfl
    obtain ⟨e1, e2⟩ := ba_append_inj e hs
    rw [Compose.u64_inj e1, wordsBA_inj l l' (by simpa using h) e2]

/-- Four range-checked byte words packed to the words `o`: the 32 bytes are `o`'s bytes. -/
theorem digest_dBytes {a0 a1 a2 a3 : U64 (F P)} (h0 : a0.Normalized) (h1 : a1.Normalized)
    (h2 : a2.Normalized) (h3 : a3.Normalized) :
    digestOf (dBytes a0 a1 a2 a3) =
      wordsBA [FlashVerify.G.toU a0, FlashVerify.G.toU a1, FlashVerify.G.toU a2,
        FlashVerify.G.toU a3] := by
  unfold digestOf dBytes
  rw [← Bytes.bytes32_toBA h0 h1 h2 h3 0 0 0 0, Leaf.bytes32_eq]

theorem toU_of_pack {c : U64 (F P)} {w : Word (F P)} (hn : c.Normalized) (h : packV c = w) :
    FlashVerify.G.toU c = w.toU := by
  rw [← (packV_ok hn).2, h]

/-! ## One slot -/

/-- Byte word `q` of a 32-byte digest. -/
def u0 {α : Type} (v : Vector α 32) : U64 α := ⟨v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]⟩
def u1 {α : Type} (v : Vector α 32) : U64 α := ⟨v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15]⟩
def u2 {α : Type} (v : Vector α 32) : U64 α := ⟨v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23]⟩
def u3 {α : Type} (v : Vector α 32) : U64 α := ⟨v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31]⟩

theorem dBytes_u {α : Type} (v : Vector α 32) : dBytes (u0 v) (u1 v) (u2 v) (u3 v) = v := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31], _ => rfl

theorem eval_u0 (env : Environment (F P)) (v : Vector (Expression (F P)) 32) :
    eval env (u0 v) = u0 (v.map (Expression.eval env)) := by
  simp [u0, circuit_norm, explicit_provable_type]

theorem eval_u1 (env : Environment (F P)) (v : Vector (Expression (F P)) 32) :
    eval env (u1 v) = u1 (v.map (Expression.eval env)) := by
  simp [u1, circuit_norm, explicit_provable_type]

theorem eval_u2 (env : Environment (F P)) (v : Vector (Expression (F P)) 32) :
    eval env (u2 v) = u2 (v.map (Expression.eval env)) := by
  simp [u2, circuit_norm, explicit_provable_type]

theorem eval_u3 (env : Environment (F P)) (v : Vector (Expression (F P)) 32) :
    eval env (u3 v) = u3 (v.map (Expression.eval env)) := by
  simp [u3, circuit_norm, explicit_provable_type]

/-- One slot's cells: the slot, its salt, its position bits (the forest message's), its leaf digest
as 4 byte words, the previous slot's position, the inverse cell, and whether it is slot 0. -/
structure SlotIn (W s8 a : ℕ) (F : Type) where
  c : ColCells W F
  salt : Vector (Word F) s8
  b : Vector F a
  lf : Vector F 32
  prv : F
  inv : F
  first : F
deriving ProvableStruct

section Slot

variable (sh : Fmt.Shape) (s8 key : ℕ) (sw : Vector UInt64 4) (h4 : 4 ≤ Leaf.L sh.W s8)
  (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64)

/-- The leaf's inputs: the start words (constants), the column, the salt, the index `2^a + pos`. -/
def leafIn (x : Var (SlotIn sh.W s8 sh.a) (F P)) : Var (Leaf.Inputs sh.W s8) (F P) :=
  ⟨sw.map constW, x.c.words, x.salt, ⟨Expression.const ((2 ^ sh.a : ℕ) : F P) + x.c.pos, 0⟩⟩

def slotMain (x : Var (SlotIn sh.W s8 sh.a) (F P)) : Circuit (F P) Unit := do
  assertZero (x.c.pos - plE x.b sh.a 0)
  assertZero (x.c.key - Expression.const ((key : ℕ) : F P))
  assertZero (x.first * (x.c.present - 1))
  assertZero ((1 - x.first) * ((x.c.pos - x.prv) * x.inv - x.c.present))
  assertZero ((1 - x.first) * ((x.c.pos - x.prv) * (1 - x.c.present)))
  let o ← Leaf.circuit sh sh.W s8 h4 h64 (leafIn sh s8 sw x)
  checkNormalized (u0 x.lf)
  assertZero (lo (u0 x.lf) - o[0].lo)
  assertZero (hi (u0 x.lf) - o[0].hi)
  checkNormalized (u1 x.lf)
  assertZero (lo (u1 x.lf) - o[1].lo)
  assertZero (hi (u1 x.lf) - o[1].hi)
  checkNormalized (u2 x.lf)
  assertZero (lo (u2 x.lf) - o[2].lo)
  assertZero (hi (u2 x.lf) - o[2].hi)
  checkNormalized (u3 x.lf)
  assertZero (lo (u3 x.lf) - o[3].lo)
  assertZero (hi (u3 x.lf) - o[3].hi)

instance slotElaborated : ElaboratedCircuit (F P) (SlotIn sh.W s8 sh.a) unit
    (slotMain sh s8 key sw h4 h64) := by
  elaborate_circuit

/-- The slot's leaf: its digest bytes are the reader's leaf hash at position `xp`. -/
def LeafAt (x : SlotIn sh.W s8 sh.a (F P)) (xp : ℕ) : Prop :=
  digestOf x.lf =
    Merkle.leafHash Fmt.formatHash sh (wordsBA sw.toList) xp
      (x.c.words.toList.map wordOf, wordsBA (x.salt.toList.map wordOf))

/-- **One slot on values**: position = its bits, key, the `present` equations, and the leaf. -/
def SlotSpec (x : SlotIn sh.W s8 sh.a (F P)) : Prop :=
  x.c.pos = plF x.b sh.a 0 ∧ x.c.key = ((key : ℕ) : F P) ∧ x.first * (x.c.present - 1) = 0 ∧
  (1 - x.first) * ((x.c.pos - x.prv) * x.inv - x.c.present) = 0 ∧
  (1 - x.first) * ((x.c.pos - x.prv) * (1 - x.c.present)) = 0 ∧
  ∀ xp : ℕ, (((2 ^ sh.a : ℕ) : F P) + x.c.pos).val = 2 ^ sh.a + xp → LeafAt sh s8 sw x xp

theorem eval_start (env : Environment (F P)) :
    ((eval env (sw.map constW : Vector (Word (Expression (F P))) 4) :
      Vector (Word (F P)) 4).toList.map Word.toU) = sw.toList := by
  have e : ∀ (q : ℕ) (hq : q < 4), ((eval env (sw.map constW : Vector (Word (Expression (F P))) 4) :
      Vector (Word (F P)) 4)[q]).toU = sw[q] := fun q hq => by
    rw [← getElem_eval_vector, Vector.getElem_map]
    exact Transcript.Call.toU_constW' env _
  rw [vec4_toList, vec4_toList sw]
  simp only [List.map_cons, List.map_nil]
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]

theorem pack_of {c : U64 (F P)} {w : Word (F P)} (h1 : (packV c).lo - w.lo = 0)
    (h2 : (packV c).hi - w.hi = 0) : packV c = w := by
  obtain ⟨wl, wh⟩ := w
  unfold packV at h1 h2 ⊢
  simp only [sub_eq_zero] at h1 h2
  rw [← h1, ← h2]

end Slot

end FlashVerify.Lane.Head.RoundChannel
