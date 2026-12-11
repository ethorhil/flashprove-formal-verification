import FlashVerify.Lane.Head.RoundChannel.Tree
import FlashVerify.Lane.Head.MerkleGrid.ReaderB

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1: slot and tree rows with the leaf start read from cells

`slotC`/`treeC` (`RoundChannel/Slot.lean`, `Tree.lean`) bake the 32-byte leaf start `sw` into the
constraints as constant words. That is right for a stored tree (the configuration digest), but a
sent (own) tree's start is the chain's run value, chosen per proof. These variants take the start
from four word cells `st` instead:

* `SlotInS` (`SlotIn` plus `st`), `leafInS`, `LeafAtS`, `SlotSpecS`, `SlotPAS` (also `Ok` start
  words, for the leaf's completeness), `slotSMain`, `slotSC`;
* `TInS` (`TIn` plus one `st` per row, shared by the row's slots), `slotInS`, `treeSMain`,
  `TreeSpecS`, `TreePAS`, `treeSC`;
* bridges: when `st` holds the constant words `sw`, `slotSpecS_iff`/`slotPAS_iff` and
  `treeSpecS_iff`/`treePAS_iff` give back `SlotSpec`/`SlotPA`/`TreeSpec`/`TreePA`.

No range check on `st` is needed for soundness: `Leaf.circuit` is sound for any witness.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open FlashVerify.Narrow (Word lo hi packV packV_ok checkNormalized constW)
open FlashVerify.Narrow.NVertex (dBytes)
open FlashVerify.Transcript.Call (wordsBA wordsBA_append size_wordsBA vec4_toList)
open FlashVerify.Merkle.GridRow (plN plF plE posN BitsN eval_plE plF_eq plN_lt posN_lt castN_inj prev)

/-! ## Leaf facts with any start value -/

/-- The leaf facts of the slot row (soundness), on values, for any start words `stv`. -/
theorem leaf_ofS (env : Environment (F P)) (sh : Fmt.Shape) (s8 : ℕ) (stv : Vector (Word (F P)) 4)
    (pos : F P) (words : Vector (Word (F P)) sh.W) (salt : Vector (Word (F P)) s8)
    (lfv : Vector (Expression (F P)) 32) (lf : Vector (F P) 32)
    (hlf : Vector.map (Expression.eval env) lfv = lf) (X : Vector (Word (Expression (F P))) 8)
    (hL : Leaf.Spec sh (⟨stv, words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
      Leaf.Inputs sh.W s8 (F P)) (eval env (#v[X[0], X[1], X[2], X[3]] : Vector (Word (Expression (F P))) 4)))
    (n0 : (eval env (u0 lfv)).Normalized)
    (l0 : Expression.eval env (lo (u0 lfv)) - (ProvableStruct.eval env X[0]).lo = 0)
    (i0 : Expression.eval env (hi (u0 lfv)) - (ProvableStruct.eval env X[0]).hi = 0)
    (n1 : (eval env (u1 lfv)).Normalized)
    (l1 : Expression.eval env (lo (u1 lfv)) - (ProvableStruct.eval env X[1]).lo = 0)
    (i1 : Expression.eval env (hi (u1 lfv)) - (ProvableStruct.eval env X[1]).hi = 0)
    (n2 : (eval env (u2 lfv)).Normalized)
    (l2 : Expression.eval env (lo (u2 lfv)) - (ProvableStruct.eval env X[2]).lo = 0)
    (i2 : Expression.eval env (hi (u2 lfv)) - (ProvableStruct.eval env X[2]).hi = 0)
    (n3 : (eval env (u3 lfv)).Normalized)
    (l3 : Expression.eval env (lo (u3 lfv)) - (ProvableStruct.eval env X[3]).lo = 0)
    (i3 : Expression.eval env (hi (u3 lfv)) - (ProvableStruct.eval env X[3]).hi = 0)
    (xp : ℕ) (hxp : (((2 ^ sh.a : ℕ) : F P) + pos).val = 2 ^ sh.a + xp) :
    digestOf lf = Merkle.leafHash Fmt.formatHash sh (wordsBA (stv.toList.map wordOf)) xp
      (words.toList.map wordOf, wordsBA (salt.toList.map wordOf)) := by
  obtain ⟨-, hS⟩ := hL
  have h := hS xp (by simp only [Word.value, ZMod.val_zero, mul_zero, add_zero]; exact hxp)
  rw [vec4_toList] at h
  simp only [List.map_cons, List.map_nil] at h
  rw [eval_o env X 0 (by norm_num), eval_o env X 1 (by norm_num), eval_o env X 2 (by norm_num),
    eval_o env X 3 (by norm_num)] at h
  have m0 : (u0 lf).Normalized := by rw [← hlf, ← eval_u0]; exact n0
  have m1 : (u1 lf).Normalized := by rw [← hlf, ← eval_u1]; exact n1
  have m2 : (u2 lf).Normalized := by rw [← hlf, ← eval_u2]; exact n2
  have m3 : (u3 lf).Normalized := by rw [← hlf, ← eval_u3]; exact n3
  have p0 : packV (u0 lf) = ProvableStruct.eval env X[0] := by rw [← hlf, ← eval_u0]; exact pack_eval l0 i0
  have p1 : packV (u1 lf) = ProvableStruct.eval env X[1] := by rw [← hlf, ← eval_u1]; exact pack_eval l1 i1
  have p2 : packV (u2 lf) = ProvableStruct.eval env X[2] := by rw [← hlf, ← eval_u2]; exact pack_eval l2 i2
  have p3 : packV (u3 lf) = ProvableStruct.eval env X[3] := by rw [← hlf, ← eval_u3]; exact pack_eval l3 i3
  rw [← dBytes_u lf, digest_dBytes m0 m1 m2 m3, toU_of_pack m0 p0, toU_of_pack m1 p1,
    toU_of_pack m2 p2, toU_of_pack m3 p3]
  exact h

/-- The leaf facts of the slot row (completeness), on values, for any `Ok` start words `stv`. -/
theorem leaf_cmpS (env : Environment (F P)) (sh : Fmt.Shape) (s8 : ℕ)
    (ha : sh.a < 32) (stv : Vector (Word (F P)) 4) (pos : F P) (words : Vector (Word (F P)) sh.W)
    (salt : Vector (Word (F P)) s8)
    (lfv : Vector (Expression (F P)) 32) (lf : Vector (F P) 32)
    (hlf : Vector.map (Expression.eval env) lfv = lf) (X : Vector (Word (Expression (F P))) 8)
    (hw : ∀ k : Fin sh.W, words[k].Ok) (hs : ∀ k : Fin s8, salt[k].Ok) (hp : pos.val < 2 ^ sh.a)
    (hn : (u0 lf).Normalized ∧ (u1 lf).Normalized ∧ (u2 lf).Normalized ∧ (u3 lf).Normalized)
    (hd : digestOf lf = Merkle.leafHash Fmt.formatHash sh (wordsBA (stv.toList.map wordOf)) pos.val
      (words.toList.map wordOf, wordsBA (salt.toList.map wordOf)))
    (hst : ∀ k : Fin 4, stv[k].Ok)
    (hE : Leaf.Assumptions (⟨stv, words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
        Leaf.Inputs sh.W s8 (F P)) →
      Leaf.Spec sh (⟨stv, words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
        Leaf.Inputs sh.W s8 (F P)) (eval env (#v[X[0], X[1], X[2], X[3]] : Vector (Word (Expression (F P))) 4))) :
    Leaf.Assumptions (⟨stv, words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
        Leaf.Inputs sh.W s8 (F P)) ∧
      (eval env (u0 lfv)).Normalized ∧
      Expression.eval env (lo (u0 lfv)) - (ProvableStruct.eval env X[0]).lo = 0 ∧
      Expression.eval env (hi (u0 lfv)) - (ProvableStruct.eval env X[0]).hi = 0 ∧
      (eval env (u1 lfv)).Normalized ∧
      Expression.eval env (lo (u1 lfv)) - (ProvableStruct.eval env X[1]).lo = 0 ∧
      Expression.eval env (hi (u1 lfv)) - (ProvableStruct.eval env X[1]).hi = 0 ∧
      (eval env (u2 lfv)).Normalized ∧
      Expression.eval env (lo (u2 lfv)) - (ProvableStruct.eval env X[2]).lo = 0 ∧
      Expression.eval env (hi (u2 lfv)) - (ProvableStruct.eval env X[2]).hi = 0 ∧
      (eval env (u3 lfv)).Normalized ∧
      Expression.eval env (lo (u3 lfv)) - (ProvableStruct.eval env X[3]).lo = 0 ∧
      Expression.eval env (hi (u3 lfv)) - (ProvableStruct.eval env X[3]).hi = 0 := by
  have hA2 : 2 ^ (sh.a + 1) < P := by
    have : 2 ^ (sh.a + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [P_eq]; omega
  have hval := idx_val hA2 hp
  have hA : Leaf.Assumptions (⟨stv, words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
      Leaf.Inputs sh.W s8 (F P)) := by
    refine ⟨hst, hw, hs, ?_⟩
    refine ⟨?_, ?_⟩
    · show (((2 ^ sh.a : ℕ) : F P) + pos).val < 2 ^ 32
      rw [hval]
      have : 2 ^ (sh.a + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (sh.a + 1) = 2 * 2 ^ sh.a := by rw [pow_succ]; ring
      omega
    · show (0 : F P).val < 2 ^ 32
      rw [ZMod.val_zero]; norm_num
  obtain ⟨hok, hS⟩ := hE hA
  have h := hS pos.val (by simp only [Word.value, ZMod.val_zero, mul_zero, add_zero]; exact hval)
  obtain ⟨m0, m1, m2, m3⟩ := hn
  have h' := h.trans (hd.symm.trans ((congrArg digestOf (dBytes_u lf)).symm.trans
    (digest_dBytes m0 m1 m2 m3)))
  rw [vec4_toList] at h'
  simp only [List.map_cons, List.map_nil] at h'
  rw [eval_o env X 0 (by norm_num), eval_o env X 1 (by norm_num), eval_o env X 2 (by norm_num),
    eval_o env X 3 (by norm_num)] at h'
  have hl := wordsBA_inj _ _ (by simp) h'
  simp only [List.cons.injEq] at hl
  obtain ⟨e0, e1, e2, e3, -⟩ := hl
  have ok : ∀ (q : ℕ) (hq : q < 4), (ProvableStruct.eval env (X[q]'(by omega))).Ok := fun q hq => by
    rw [← eval_o env X q hq]; exact hok ⟨q, hq⟩
  have P0 : packV (u0 lf) = ProvableStruct.eval env X[0] :=
    Narrow.DWord.word_eq (packV_ok m0).1 (ok 0 (by norm_num)) (by rw [(packV_ok m0).2, e0])
  have P1 : packV (u1 lf) = ProvableStruct.eval env X[1] :=
    Narrow.DWord.word_eq (packV_ok m1).1 (ok 1 (by norm_num)) (by rw [(packV_ok m1).2, e1])
  have P2 : packV (u2 lf) = ProvableStruct.eval env X[2] :=
    Narrow.DWord.word_eq (packV_ok m2).1 (ok 2 (by norm_num)) (by rw [(packV_ok m2).2, e2])
  have P3 : packV (u3 lf) = ProvableStruct.eval env X[3] :=
    Narrow.DWord.word_eq (packV_ok m3).1 (ok 3 (by norm_num)) (by rw [(packV_ok m3).2, e3])
  simp only [Narrow.DWord.eval_lo, Narrow.DWord.eval_hi, eval_u0, eval_u1, eval_u2, eval_u3, hlf]
  rw [P0, P1, P2, P3]
  simp only [sub_self, and_true, true_and]
  exact ⟨hA, m0, m1, m2, m3⟩

/-! ## One slot, start from cells -/

/-- One slot's cells plus the leaf start as four word cells. -/
structure SlotInS (W s8 a : ℕ) (F : Type) where
  sl : SlotIn W s8 a F
  st : Vector (Word F) 4
deriving ProvableStruct

section SlotS

variable (sh : Fmt.Shape) (s8 key : ℕ) (h4 : 4 ≤ Leaf.L sh.W s8)
  (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64)

/-- The leaf's inputs: the start cells, the column, the salt, the index `2^a + pos`. -/
def leafInS (x : Var (SlotInS sh.W s8 sh.a) (F P)) : Var (Leaf.Inputs sh.W s8) (F P) :=
  ⟨x.st, x.sl.c.words, x.sl.salt, ⟨Expression.const ((2 ^ sh.a : ℕ) : F P) + x.sl.c.pos, 0⟩⟩

def slotSMain (x : Var (SlotInS sh.W s8 sh.a) (F P)) : Circuit (F P) Unit := do
  assertZero (x.sl.c.pos - plE x.sl.b sh.a 0)
  assertZero (x.sl.c.key - Expression.const ((key : ℕ) : F P))
  assertZero (x.sl.first * (x.sl.c.present - 1))
  assertZero ((1 - x.sl.first) * ((x.sl.c.pos - x.sl.prv) * x.sl.inv - x.sl.c.present))
  assertZero ((1 - x.sl.first) * ((x.sl.c.pos - x.sl.prv) * (1 - x.sl.c.present)))
  let o ← Leaf.circuit sh sh.W s8 h4 h64 (leafInS sh s8 x)
  checkNormalized (u0 x.sl.lf)
  assertZero (lo (u0 x.sl.lf) - o[0].lo)
  assertZero (hi (u0 x.sl.lf) - o[0].hi)
  checkNormalized (u1 x.sl.lf)
  assertZero (lo (u1 x.sl.lf) - o[1].lo)
  assertZero (hi (u1 x.sl.lf) - o[1].hi)
  checkNormalized (u2 x.sl.lf)
  assertZero (lo (u2 x.sl.lf) - o[2].lo)
  assertZero (hi (u2 x.sl.lf) - o[2].hi)
  checkNormalized (u3 x.sl.lf)
  assertZero (lo (u3 x.sl.lf) - o[3].lo)
  assertZero (hi (u3 x.sl.lf) - o[3].hi)

instance slotSElaborated : ElaboratedCircuit (F P) (SlotInS sh.W s8 sh.a) unit
    (slotSMain sh s8 key h4 h64) := by
  elaborate_circuit

/-- The slot's leaf, with the start bytes read from the start cells. -/
def LeafAtS (x : SlotInS sh.W s8 sh.a (F P)) (xp : ℕ) : Prop :=
  digestOf x.sl.lf =
    Merkle.leafHash Fmt.formatHash sh (wordsBA (x.st.toList.map wordOf)) xp
      (x.sl.c.words.toList.map wordOf, wordsBA (x.sl.salt.toList.map wordOf))

/-- **One slot on values** (start from cells): as `SlotSpec`, with `LeafAtS`. -/
def SlotSpecS (x : SlotInS sh.W s8 sh.a (F P)) : Prop :=
  x.sl.c.pos = plF x.sl.b sh.a 0 ∧ x.sl.c.key = ((key : ℕ) : F P) ∧
  x.sl.first * (x.sl.c.present - 1) = 0 ∧
  (1 - x.sl.first) * ((x.sl.c.pos - x.sl.prv) * x.sl.inv - x.sl.c.present) = 0 ∧
  (1 - x.sl.first) * ((x.sl.c.pos - x.sl.prv) * (1 - x.sl.c.present)) = 0 ∧
  ∀ xp : ℕ, (((2 ^ sh.a : ℕ) : F P) + x.sl.c.pos).val = 2 ^ sh.a + xp → LeafAtS sh s8 x xp

/-- What an honest slot satisfies (start from cells): as `SlotPA`, with `LeafAtS`, plus `Ok` start
words. -/
def SlotPAS (x : SlotInS sh.W s8 sh.a (F P)) : Prop :=
  x.sl.c.pos = plF x.sl.b sh.a 0 ∧ x.sl.c.key = ((key : ℕ) : F P) ∧
  x.sl.first * (x.sl.c.present - 1) = 0 ∧
  (1 - x.sl.first) * ((x.sl.c.pos - x.sl.prv) * x.sl.inv - x.sl.c.present) = 0 ∧
  (1 - x.sl.first) * ((x.sl.c.pos - x.sl.prv) * (1 - x.sl.c.present)) = 0 ∧
  (∀ k : Fin sh.W, x.sl.c.words[k].Ok) ∧ (∀ k : Fin s8, x.sl.salt[k].Ok) ∧
  x.sl.c.pos.val < 2 ^ sh.a ∧
  ((u0 x.sl.lf).Normalized ∧ (u1 x.sl.lf).Normalized ∧ (u2 x.sl.lf).Normalized ∧
    (u3 x.sl.lf).Normalized) ∧
  LeafAtS sh s8 x x.sl.c.pos.val ∧ (∀ k : Fin 4, x.st[k].Ok)

set_option maxHeartbeats 4000000 in
theorem slotSSoundness :
    GeneralFormalCircuit.Soundness (Input := SlotInS sh.W s8 sh.a) (Output := unit) (F P)
      (slotSMain sh s8 key h4 h64) (fun _ _ => True) (fun x _ _ => SlotSpecS sh s8 key x) := by
  circuit_proof_start [slotSMain, Leaf.circuit, checkNormalized, leafInS, SlotSpecS, LeafAtS]
  obtain ⟨⟨⟨-, -, -, -⟩, -, hb, hlf, -, -, -⟩, -⟩ := h_input
  obtain ⟨e0, e1, e2, e3, e4, hL, n0, l0, i0, n1, l1, i1, n2, l2, i2, n3, l3, i3⟩ := h_holds
  rw [eval_plE, hb] at e0
  exact ⟨sub_eq_zero.1 e0, sub_eq_zero.1 e1, e2, e3, e4, fun xp hxp =>
    leaf_ofS env sh s8 _ _ _ _ _ _ hlf _ hL n0 l0 i0 n1 l1 i1 n2 l2 i2 n3 l3 i3 xp hxp⟩

set_option maxHeartbeats 4000000 in
theorem slotSCompleteness (ha : sh.a < 32) :
    GeneralFormalCircuit.Completeness (Input := SlotInS sh.W s8 sh.a) (Output := unit) (F P)
      (slotSMain sh s8 key h4 h64) (fun x _ _ => SlotPAS sh s8 key x) (fun _ _ _ => True) := by
  circuit_proof_start [slotSMain, Leaf.circuit, checkNormalized, leafInS, SlotPAS, LeafAtS]
  obtain ⟨⟨⟨-, -, -, -⟩, -, hb, hlf, -, -, -⟩, -⟩ := h_input
  obtain ⟨a0, a1, a2, a3, a4, hw, hs, hp, hn, hd, hst⟩ := h_assumptions
  refine ⟨by rw [eval_plE, hb, a0, sub_self], by rw [a1, sub_self], a2, a3, a4, ?_⟩
  exact leaf_cmpS env.toEnvironment sh s8 ha _ _ _ _ _ _ hlf _ hw hs hp hn hd hst h_env

/-- **One slot, start from cells**: sound for any witness (`SlotSpecS`), complete for an honest
slot (`SlotPAS`). -/
def slotSC (ha : sh.a < 32) : GeneralFormalCircuit (F P) (SlotInS sh.W s8 sh.a) unit where
  main := slotSMain sh s8 key h4 h64
  elaborated := slotSElaborated sh s8 key h4 h64
  Spec x _ _ := SlotSpecS sh s8 key x
  ProverAssumptions x _ _ := SlotPAS sh s8 key x
  soundness := slotSSoundness sh s8 key h4 h64
  completeness := slotSCompleteness sh s8 key h4 h64 ha

/-- **Bridge**: with the start cells holding the constant words `sw`, `SlotSpecS` is `SlotSpec`.
For reusing existing proofs where the constant form is legitimate (STORED trees, whose leaves
hash under the configuration's digest). NEVER use it to discharge a SENT tree's start obligation by
instantiating `st` to constants: a sent tree's start is the chain's per-proof run value (FORMAT.md
R4.5 case (a)) and must be tied at the cut. -/
theorem slotSpecS_iff (sw : Vector UInt64 4) (x : SlotIn sh.W s8 sh.a (F P))
    (st : Vector (Word (F P)) 4) (h : st.toList.map wordOf = sw.toList) :
    SlotSpecS sh s8 key ⟨x, st⟩ ↔ SlotSpec sh s8 key sw x := by
  simp only [SlotSpecS, SlotSpec, LeafAtS, LeafAt, h]

/-- **Bridge**: with the start cells holding `sw`, `SlotPAS` is `SlotPA` plus `Ok` start words.
For reusing existing proofs where the constant form is legitimate (STORED trees, whose leaves
hash under the configuration's digest). NEVER use it to discharge a SENT tree's start obligation by
instantiating `st` to constants: a sent tree's start is the chain's per-proof run value (FORMAT.md
R4.5 case (a)) and must be tied at the cut. -/
theorem slotPAS_iff (sw : Vector UInt64 4) (x : SlotIn sh.W s8 sh.a (F P))
    (st : Vector (Word (F P)) 4) (h : st.toList.map wordOf = sw.toList) :
    SlotPAS sh s8 key ⟨x, st⟩ ↔ SlotPA sh s8 key sw x ∧ ∀ k : Fin 4, st[k].Ok := by
  simp only [SlotPAS, SlotPA, LeafAtS, LeafAt, h, and_assoc]

end SlotS

/-! ## The tree reader, start from cells -/

/-- **The tree reader's cells**, plus one start (four word cells) shared by the row's slots. -/
structure TInS (W s8 a nb N : ℕ) (F : Type) where
  t : TIn W s8 a nb N F
  st : Vector (Word F) 4
deriving ProvableStruct

section TreeRS

variable {W s8 a nb N : ℕ}

/-- Slot `j`'s cells, with the row's start. -/
def slotInS {F : Type} [Zero F] [One F] (r : TInS W s8 a nb N F) (j : Fin N) : SlotInS W s8 a F :=
  ⟨slotIn r.t j, r.st⟩

theorem eval_slotInS (env : Environment (F P)) (r : Var (TInS W s8 a nb N) (F P)) (j : Fin N) :
    ProvableStruct.eval env (slotInS r j) = slotInS (ProvableStruct.eval env r) j := by
  obtain ⟨t, st⟩ := r
  simp only [slotInS, circuit_norm, eval_slotIn]

end TreeRS

/-- `N ≠ 0` slots sharing one start: all `SlotPAS` iff all `SlotPA` plus `Ok` start words. -/
theorem slotsPAS_iff (sh : Fmt.Shape) (s8 key N : ℕ) [NeZero N] (sw : Vector UInt64 4)
    (st : Vector (Word (F P)) 4) (x : Fin N → SlotIn sh.W s8 sh.a (F P))
    (h : st.toList.map wordOf = sw.toList) :
    (∀ j : Fin N, SlotPAS sh s8 key ⟨x j, st⟩) ↔
      (∀ j : Fin N, SlotPA sh s8 key sw (x j)) ∧ ∀ k : Fin 4, st[k].Ok := by
  constructor
  · intro hx
    exact ⟨fun j => ((slotPAS_iff sh s8 key sw (x j) st h).1 (hx j)).1,
      ((slotPAS_iff sh s8 key sw _ st h).1 (hx ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)).2⟩
  · rintro ⟨h1, h2⟩ j
    exact (slotPAS_iff sh s8 key sw (x j) st h).2 ⟨h1 j, h2⟩

section TreeCS

variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

def treeSMain (r : Var (TInS sh.W s8 sh.a nb N) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.finRange N) fun j => slotSC sh s8 key h4 h64 ha (slotInS r j)
  permC sh.W N sh.a nb (permIn r.t)
  (openChannelOf N sh.a).pull (omsg (cfgE cv) r.t)

instance treeSElaborated : ElaboratedCircuit (F P) (TInS sh.W s8 sh.a nb N) unit
    (treeSMain sh s8 key nb N cv h4 h64 ha) := by
  elaborate_circuit

/-- **The tree reader on values** (start from cells): every slot's facts, the set check, the
forest fact. -/
def TreeSpecS (r : TInS sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotSpecS sh s8 key (slotInS r j)) ∧ PermOK sh.W N sh.a nb (permIn r.t) ∧
    ForestGTP sh.a (omsg (cfgF cv) r.t)

/-- What an honest prover's cells satisfy (start from cells). -/
def TreePAS (r : TInS sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotPAS sh s8 key (slotInS r j)) ∧ PermOK sh.W N sh.a nb (permIn r.t) ∧
    ForestGTP sh.a (omsg (cfgF cv) r.t)

theorem treeSSoundness :
    GeneralFormalCircuit.Soundness (Input := TInS sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeSMain sh s8 key nb N cv h4 h64 ha) (fun _ _ => True)
      (fun r _ _ => TreeSpecS sh s8 key nb N cv r) := by
  circuit_proof_start [treeSMain, slotSC, permC, openChannelOf, forestChannelP, TreeSpecS]
  obtain ⟨⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩, hst⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS hst
  obtain ⟨hSl, hP, hF⟩ := h_holds
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have := hSl j
    rw [eval_slotInS] at this
    simpa [circuit_norm] using this
  · rw [eval_permIn] at hP
    simpa [circuit_norm] using hP
  · rw [eval_omsg] at hF
    simpa [circuit_norm] using hF

theorem treeSCompleteness :
    GeneralFormalCircuit.Completeness (Input := TInS sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeSMain sh s8 key nb N cv h4 h64 ha) (fun r _ _ => TreePAS sh s8 key nb N cv r)
      (fun _ _ _ => True) := by
  circuit_proof_start [treeSMain, slotSC, permC, openChannelOf, forestChannelP, TreePAS]
  obtain ⟨⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩, hst⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS hst
  obtain ⟨hSl, hP, hF⟩ := h_assumptions
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [eval_slotInS]
    simpa [circuit_norm] using hSl j
  · rw [eval_permIn]
    simpa [circuit_norm] using hP
  · rw [eval_omsg]
    simpa [circuit_norm] using hF

/-- **The tree-reader row, start from cells**. -/
def treeSC : GeneralFormalCircuit (F P) (TInS sh.W s8 sh.a nb N) unit where
  main := treeSMain sh s8 key nb N cv h4 h64 ha
  elaborated := treeSElaborated sh s8 key nb N cv h4 h64 ha
  Spec r _ _ := TreeSpecS sh s8 key nb N cv r
  ProverAssumptions r _ _ := TreePAS sh s8 key nb N cv r
  soundness := treeSSoundness sh s8 key nb N cv h4 h64 ha
  completeness := treeSCompleteness sh s8 key nb N cv h4 h64 ha

omit [NeZero N] in
/-- **Bridge**: with the start cells holding the constant words `sw`, `TreeSpecS` is `TreeSpec`.
For reusing existing proofs where the constant form is legitimate (STORED trees, whose leaves
hash under the configuration's digest). NEVER use it to discharge a SENT tree's start obligation by
instantiating `st` to constants: a sent tree's start is the chain's per-proof run value (FORMAT.md
R4.5 case (a)) and must be tied at the cut. -/
theorem treeSpecS_iff (sw : Vector UInt64 4) (r : TInS sh.W s8 sh.a nb N (F P))
    (h : r.st.toList.map wordOf = sw.toList) :
    TreeSpecS sh s8 key nb N cv r ↔ TreeSpec sh s8 key nb N sw cv r.t :=
  Iff.and (forall_congr' fun j => slotSpecS_iff sh s8 key sw (slotIn r.t j) r.st h) Iff.rfl

/-- **Bridge**: with the start cells holding `sw`, `TreePAS` is `TreePA` plus `Ok` start words.
For reusing existing proofs where the constant form is legitimate (STORED trees, whose leaves
hash under the configuration's digest). NEVER use it to discharge a SENT tree's start obligation by
instantiating `st` to constants: a sent tree's start is the chain's per-proof run value (FORMAT.md
R4.5 case (a)) and must be tied at the cut. -/
theorem treePAS_iff (sw : Vector UInt64 4) (r : TInS sh.W s8 sh.a nb N (F P))
    (h : r.st.toList.map wordOf = sw.toList) :
    TreePAS sh s8 key nb N cv r ↔ TreePA sh s8 key nb N sw cv r.t ∧ ∀ k : Fin 4, r.st[k].Ok := by
  have e := slotsPAS_iff sh s8 key N sw r.st (slotIn r.t) h
  unfold TreePAS TreePA
  rw [show (∀ j : Fin N, SlotPAS sh s8 key (slotInS r j)) ↔ _ from e]
  tauto

end TreeCS

/-! ## The route-B reader, start from cells -/

/-- **The route-B reader's cells** (`MerkleGrid.JIn`), plus one start shared by the row's slots. -/
structure JInS (W s8 a nb N : ℕ) (F : Type) where
  jb : MerkleGrid.JIn W s8 a nb N F
  st : Vector (Word F) 4
deriving ProvableStruct

section ReaderBS

variable {W s8 a nb N : ℕ}

/-- Slot `j`'s cells, with the row's start. -/
def slotInB {F : Type} [Zero F] [One F] (r : JInS W s8 a nb N F) (j : Fin N) : SlotInS W s8 a F :=
  ⟨slotIn r.jb.t j, r.st⟩

theorem eval_slotInB (env : Environment (F P)) (r : Var (JInS W s8 a nb N) (F P)) (j : Fin N) :
    ProvableStruct.eval env (slotInB r j) = slotInB (ProvableStruct.eval env r) j := by
  obtain ⟨⟨t, dl⟩, st⟩ := r
  simp only [slotInB, circuit_norm, eval_slotIn]

end ReaderBS

section TreeBS

variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

/-- The route-B reader's row, start from cells: `treeBMain` with `slotSC`. -/
def treeBSMain (r : Var (JInS sh.W s8 sh.a nb N) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.finRange N) fun j => slotSC sh s8 key h4 h64 ha (slotInB r j)
  permC sh.W N sh.a nb (permIn r.jb.t)
  Circuit.forEach (Vector.finRange N) fun j => MerkleGrid.ordC sh.a (MerkleGrid.ordIn r.jb j)
  Circuit.forEach (Vector.finRange N) fun j =>
    (MerkleGrid.slotChannelOf sh.a 1 sh.a).pull (MerkleGrid.oneMsg (cfgE cv) r.jb.t j)

instance treeBSElaborated : ElaboratedCircuit (F P) (JInS sh.W s8 sh.a nb N) unit
    (treeBSMain sh s8 key nb N cv h4 h64 ha) := by
  elaborate_circuit

/-- **The route-B reader on values** (start from cells). -/
def TreeBSpecS (r : JInS sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotSpecS sh s8 key (slotInB r j)) ∧
    PermOK sh.W N sh.a nb (permIn r.jb.t) ∧
    (∀ j : Fin N, MerkleGrid.OrdOK sh.a (MerkleGrid.ordIn r.jb j)) ∧
    ∀ j : Fin N, ForestGTP sh.a (MerkleGrid.oneMsg (cfgF cv) r.jb.t j)

/-- What an honest prover's cells satisfy (route B, start from cells). -/
def TreeBPAS (r : JInS sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotPAS sh s8 key (slotInB r j)) ∧
    PermOK sh.W N sh.a nb (permIn r.jb.t) ∧
    (∀ j : Fin N, MerkleGrid.OrdOK sh.a (MerkleGrid.ordIn r.jb j)) ∧
    ∀ j : Fin N, ForestGTP sh.a (MerkleGrid.oneMsg (cfgF cv) r.jb.t j)

theorem treeBSSoundness :
    GeneralFormalCircuit.Soundness (Input := JInS sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeBSMain sh s8 key nb N cv h4 h64 ha) (fun _ _ => True)
      (fun r _ _ => TreeBSpecS sh s8 key nb N cv r) := by
  circuit_proof_start [treeBSMain, slotSC, permC, MerkleGrid.ordC, MerkleGrid.slotChannelOf,
    forestChannelP, TreeBSpecS]
  obtain ⟨⟨⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩, hdl⟩, hst⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS hdl hst
  obtain ⟨hSl, hP, hO, hF⟩ := h_holds
  refine ⟨fun j => ?_, ?_, fun j => ?_, fun j => ?_⟩
  · have := hSl j
    rw [eval_slotInB] at this
    simpa [circuit_norm] using this
  · rw [eval_permIn] at hP
    simpa [circuit_norm] using hP
  · have := hO j
    rw [MerkleGrid.eval_ordIn] at this
    simpa [circuit_norm] using this
  · have := hF j
    rw [MerkleGrid.eval_oneMsg] at this
    simpa [circuit_norm] using this

theorem treeBSCompleteness :
    GeneralFormalCircuit.Completeness (Input := JInS sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeBSMain sh s8 key nb N cv h4 h64 ha) (fun r _ _ => TreeBPAS sh s8 key nb N cv r)
      (fun _ _ _ => True) := by
  circuit_proof_start [treeBSMain, slotSC, permC, MerkleGrid.ordC, MerkleGrid.slotChannelOf,
    forestChannelP, TreeBPAS]
  obtain ⟨⟨⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩, hdl⟩, hst⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS hdl hst
  obtain ⟨hSl, hP, hO, hF⟩ := h_assumptions
  refine ⟨fun j => ?_, ?_, fun j => ?_, fun j => ?_⟩
  · rw [eval_slotInB]
    simpa [circuit_norm] using hSl j
  · rw [eval_permIn]
    simpa [circuit_norm] using hP
  · rw [MerkleGrid.eval_ordIn]
    simpa [circuit_norm] using hO j
  · rw [MerkleGrid.eval_oneMsg]
    simpa [circuit_norm] using hF j

/-- **The route-B reader row, start from cells**. -/
def treeBSC : GeneralFormalCircuit (F P) (JInS sh.W s8 sh.a nb N) unit where
  name := "mgReaderS"
  main := treeBSMain sh s8 key nb N cv h4 h64 ha
  elaborated := treeBSElaborated sh s8 key nb N cv h4 h64 ha
  Spec r _ _ := TreeBSpecS sh s8 key nb N cv r
  ProverAssumptions r _ _ := TreeBPAS sh s8 key nb N cv r
  soundness := treeBSSoundness sh s8 key nb N cv h4 h64 ha
  completeness := treeBSCompleteness sh s8 key nb N cv h4 h64 ha

omit [NeZero N] in
/-- **Bridge**: with the start cells holding the constant words `sw`, `TreeBSpecS` is
`MerkleGrid.TreeBSpec`.
For reusing existing proofs where the constant form is legitimate (STORED trees, whose leaves
hash under the configuration's digest). NEVER use it to discharge a SENT tree's start obligation by
instantiating `st` to constants: a sent tree's start is the chain's per-proof run value (FORMAT.md
R4.5 case (a)) and must be tied at the cut. -/
theorem treeBSpecS_iff (sw : Vector UInt64 4) (r : JInS sh.W s8 sh.a nb N (F P))
    (h : r.st.toList.map wordOf = sw.toList) :
    TreeBSpecS sh s8 key nb N cv r ↔ MerkleGrid.TreeBSpec sh s8 key nb N sw cv r.jb :=
  Iff.and (forall_congr' fun j => slotSpecS_iff sh s8 key sw (slotIn r.jb.t j) r.st h) Iff.rfl

/-- **Bridge**: with the start cells holding `sw`, `TreeBPAS` is `MerkleGrid.TreeBPA` plus `Ok`
start words.
For reusing existing proofs where the constant form is legitimate (STORED trees, whose leaves
hash under the configuration's digest). NEVER use it to discharge a SENT tree's start obligation by
instantiating `st` to constants: a sent tree's start is the chain's per-proof run value (FORMAT.md
R4.5 case (a)) and must be tied at the cut. -/
theorem treeBPAS_iff (sw : Vector UInt64 4) (r : JInS sh.W s8 sh.a nb N (F P))
    (h : r.st.toList.map wordOf = sw.toList) :
    TreeBPAS sh s8 key nb N cv r ↔
      MerkleGrid.TreeBPA sh s8 key nb N sw cv r.jb ∧ ∀ k : Fin 4, r.st[k].Ok := by
  have e := slotsPAS_iff sh s8 key N sw r.st (slotIn r.jb.t) h
  unfold TreeBPAS MerkleGrid.TreeBPA
  rw [show (∀ j : Fin N, SlotPAS sh s8 key (slotInB r j)) ↔ _ from e]
  tauto

end TreeBS

/-! ## Meaning at the cell start -/

section MeaningS

variable {sh : Fmt.Shape} {s8 key nb N : ℕ} {cv : Vector UInt8 32}

theorem start_toU (st : Vector (Word (F P)) 4) :
    st.toList.map wordOf = (st.map Word.toU).toList := by
  rw [Vector.toList_map]; rfl

/-- **The tree reader's soundness, start from cells**: as `tree_sound`, with the start = the cells'
own words; the tie of those cells to the chain's run value is the cut-side obligation (`hrun`), not
discharged here. -/
theorem treeS_sound [NeZero N] (hN : N < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P)
    (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P) (r : TInS sh.W s8 sh.a nb N (F P))
    (h : TreeSpecS sh s8 key nb N cv r) :
    SlotsOK key sh.a (r.t.dp.toList.map posOf) r.t.slots.toList ∧
      TreeOpened (baOf cv) (wordsBA (r.st.toList.map wordOf)) (digestOf r.t.root) sh r.t.slots
        (fun j => wordsBA ((r.t.salts[j]).toList.map wordOf)) (omsg (cfgF cv) r.t) := by
  rw [start_toU]
  exact tree_sound hN han hnb hA hkey r.t
    ((treeSpecS_iff sh s8 key nb N cv (r.st.map Word.toU) r (start_toU r.st)).1 h)

/-- **The route-B reader's soundness, start from cells**: as `MerkleGrid.treeB_sound`, with the
start = the cells' own words; the tie of those cells to the chain's run value is the cut-side
obligation (`hrun`), not discharged here. -/
theorem treeBS_sound {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, MerkleGrid.VertexCollision c → Blake2bCollision) [NeZero N] (hN : N < P)
    (han : sh.a ≤ nb) (hnb : 2 ^ nb < P) (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P)
    (r : JInS sh.W s8 sh.a nb N (F P)) (h : TreeBSpecS sh s8 key nb N cv r) :
    (SlotsOK key sh.a (r.jb.t.dp.toList.map posOf) r.jb.t.slots.toList ∧
      TreeOpened (baOf cv) (wordsBA (r.st.toList.map wordOf)) (digestOf r.jb.t.root) sh
        r.jb.t.slots (fun j => wordsBA ((r.jb.t.salts[j]).toList.map wordOf))
        (omsg (cfgF cv) r.jb.t)) ∨
      Blake2bCollision := by
  rw [start_toU]
  exact MerkleGrid.treeB_sound hB hN han hnb hA hkey r.jb
    ((treeBSpecS_iff sh s8 key nb N cv (r.st.map Word.toU) r (start_toU r.st)).1 h)

end MeaningS

end FlashVerify.Lane.Head.RoundChannel
