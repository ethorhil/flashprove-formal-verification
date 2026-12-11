import FlashVerify.Lane.Head.RoundChannel.Slot

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1, stage 2b (2): the tree-reader circuit

Card RC-1 stage 2b (Head lane). `tree … : TreeReader cfg start sh key N` (`RoundChannel/Spec.lean`
§5): one opened tree of a round, `N` slots (`N = d.entry.poss`, one slot per drawn position, sorted
with repeats, Prox's Q2). Its cells (`TIn`): the slots (`ColCells`), their salts, the forest
message's own cells (position bits, paths, the root), the leaf digests as 4 byte words per slot, the
round's drawn positions with their bits, a permutation matrix and one inverse cell per slot.

* **Per slot** (`slotC`): the slot's position is its bits' number; its key is the tree's; its
  `present` flag is 1 on slot 0 and, after that, 1 just where the position differs from the previous
  slot's (an inverse cell); `Leaf.circuit` hashes the column and salt at index `2^a + pos`, and the
  leaf's four words are the slot's four leaf byte words (range-checked through `bytes`).
* **The set check** (`permC`): each drawn position is spelled by `nb` bits; the matrix `S` is 0/1
  with one 1 per row and per column; slot `j`'s position is the low `a` bits of the drawn position
  its row picks, and each drawn position's low bits are the position of the slot its column picks.
  So, as sets, the slot positions are the drawn positions mod `2^a` (both inclusions; `N²` cells).
* **The forest pull**: one `openChannelOf N sh.a` fact on the slots' bits, the leaf bytes, the root
  and the configuration (constants). Its guarantee gives that the bits are bits and sorted.

`tree_sound` gives `SlotsOK key sh.a (possOf i) slots ∧ TreeOpened cfg start root sh slots salts m`
(so `treeMatch`, `openedIdx`, `openedLeaf` apply). Sound for any witness; complete for an honest
prover (`SlotPA`, `PermOK`, the forest fact), as `GridRow.step`.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open FlashVerify.Narrow (Word lo hi packV packV_ok checkNormalized constW)
open FlashVerify.Narrow.NVertex (dBytes)
open FlashVerify.Transcript.Call (wordsBA wordsBA_append size_wordsBA vec4_toList)
open FlashVerify.Merkle (exprSumL eval_exprSumL)
open FlashVerify.Merkle.GridRow (plN plF plE posN BitsN eval_plE plF_eq plN_lt posN_lt castN_inj prev)
open FlashVerify.Merkle.Proto (bool_of)

theorem eval_o (env : Environment (F P)) (X : Vector (Word (Expression (F P))) 8) :
    ∀ (q : ℕ) (hq : q < 4), (eval env (#v[X[0], X[1], X[2], X[3]] : Vector (Word (Expression (F P))) 4) :
      Vector (Word (F P)) 4)[q] = ProvableStruct.eval env (X[q]'(by omega))
  | 0, _ => by rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval]; rfl
  | 1, _ => by rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval]; rfl
  | 2, _ => by rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval]; rfl
  | 3, _ => by rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval]; rfl

theorem pack_eval {env : Environment (F P)} {c : U64 (Expression (F P))} {w : Word (F P)}
    (h1 : Expression.eval env (lo c) - w.lo = 0) (h2 : Expression.eval env (hi c) - w.hi = 0) :
    packV (eval env c) = w := by
  rw [Narrow.DWord.eval_lo] at h1
  rw [Narrow.DWord.eval_hi] at h2
  exact pack_of h1 h2

/-- The leaf facts of the slot row (soundness), on values. -/
theorem leaf_of (env : Environment (F P)) (sh : Fmt.Shape) (s8 : ℕ) (sw : Vector UInt64 4)
    (pos : F P) (words : Vector (Word (F P)) sh.W) (salt : Vector (Word (F P)) s8)
    (lfv : Vector (Expression (F P)) 32) (lf : Vector (F P) 32)
    (hlf : Vector.map (Expression.eval env) lfv = lf) (X : Vector (Word (Expression (F P))) 8)
    (hL : Leaf.Spec sh (⟨eval env (sw.map (constW (p := P)) : Vector (Word (Expression (F P))) 4), words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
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
    digestOf lf = Merkle.leafHash Fmt.formatHash sh (wordsBA sw.toList) xp
      (words.toList.map wordOf, wordsBA (salt.toList.map wordOf)) := by
  obtain ⟨-, hS⟩ := hL
  have h := hS xp (by simp only [Word.value, ZMod.val_zero, mul_zero, add_zero]; exact hxp)
  rw [eval_start] at h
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

theorem idx_val {a : ℕ} {pos : F P} (hA : 2 ^ (a + 1) < P) (hp : pos.val < 2 ^ a) :
    (((2 ^ a : ℕ) : F P) + pos).val = 2 ^ a + pos.val := by
  rw [show ((2 ^ a : ℕ) : F P) + pos = ((2 ^ a + pos.val : ℕ) : F P) by
    push_cast; rw [ZMod.natCast_zmod_val]]
  apply ZMod.val_natCast_of_lt
  have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  omega

/-- The leaf facts of the slot row (completeness), on values. -/
theorem leaf_cmp (env : Environment (F P)) (sh : Fmt.Shape) (s8 : ℕ) (sw : Vector UInt64 4)
    (ha : sh.a < 32) (pos : F P) (words : Vector (Word (F P)) sh.W) (salt : Vector (Word (F P)) s8)
    (lfv : Vector (Expression (F P)) 32) (lf : Vector (F P) 32)
    (hlf : Vector.map (Expression.eval env) lfv = lf) (X : Vector (Word (Expression (F P))) 8)
    (hw : ∀ k : Fin sh.W, words[k].Ok) (hs : ∀ k : Fin s8, salt[k].Ok) (hp : pos.val < 2 ^ sh.a)
    (hn : (u0 lf).Normalized ∧ (u1 lf).Normalized ∧ (u2 lf).Normalized ∧ (u3 lf).Normalized)
    (hd : digestOf lf = Merkle.leafHash Fmt.formatHash sh (wordsBA sw.toList) pos.val
      (words.toList.map wordOf, wordsBA (salt.toList.map wordOf)))
    (hE : Leaf.Assumptions (⟨eval env (sw.map (constW (p := P)) : Vector (Word (Expression (F P))) 4), words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
        Leaf.Inputs sh.W s8 (F P)) →
      Leaf.Spec sh (⟨eval env (sw.map (constW (p := P)) : Vector (Word (Expression (F P))) 4), words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
        Leaf.Inputs sh.W s8 (F P)) (eval env (#v[X[0], X[1], X[2], X[3]] : Vector (Word (Expression (F P))) 4))) :
    Leaf.Assumptions (⟨eval env (sw.map (constW (p := P)) : Vector (Word (Expression (F P))) 4), words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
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
  have hA : Leaf.Assumptions (⟨eval env (sw.map (constW (p := P)) : Vector (Word (Expression (F P))) 4), words, salt, ⟨((2 ^ sh.a : ℕ) : F P) + pos, 0⟩⟩ :
      Leaf.Inputs sh.W s8 (F P)) := by
    refine ⟨fun k => ?_, hw, hs, ?_⟩
    · show (eval env (sw.map constW : Vector (Word (Expression (F P))) 4) : Vector (Word (F P)) 4)[k.val].Ok
      rw [← getElem_eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval]
      exact Transcript.Call.constW_ok env _
    · refine ⟨?_, ?_⟩
      · show (((2 ^ sh.a : ℕ) : F P) + pos).val < 2 ^ 32
        rw [hval]
        have : 2 ^ (sh.a + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ (sh.a + 1) = 2 * 2 ^ sh.a := by rw [pow_succ]; ring
        omega
      · show (0 : F P).val < 2 ^ 32
        rw [ZMod.val_zero]; norm_num
  obtain ⟨hok, hS⟩ := hE hA
  have h := hS pos.val (by simp only [Word.value, ZMod.val_zero, mul_zero, add_zero]; exact hval)
  rw [eval_start] at h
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


section Slot

variable (sh : Fmt.Shape) (s8 key : ℕ) (sw : Vector UInt64 4) (h4 : 4 ≤ Leaf.L sh.W s8)
  (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64)


set_option maxHeartbeats 4000000 in
theorem slotSoundness :
    GeneralFormalCircuit.Soundness (Input := SlotIn sh.W s8 sh.a) (Output := unit) (F P)
      (slotMain sh s8 key sw h4 h64) (fun _ _ => True) (fun x _ _ => SlotSpec sh s8 key sw x) := by
  circuit_proof_start [slotMain, Leaf.circuit, checkNormalized, leafIn, SlotSpec, LeafAt]
  obtain ⟨⟨-, -, -, -⟩, -, hb, hlf, -, -, -⟩ := h_input
  obtain ⟨e0, e1, e2, e3, e4, hL, n0, l0, i0, n1, l1, i1, n2, l2, i2, n3, l3, i3⟩ := h_holds
  rw [eval_plE, hb] at e0
  exact ⟨sub_eq_zero.1 e0, sub_eq_zero.1 e1, e2, e3, e4, fun xp hxp =>
    leaf_of env sh s8 sw _ _ _ _ _ hlf _ hL n0 l0 i0 n1 l1 i1 n2 l2 i2 n3 l3 i3 xp hxp⟩

/-- What an honest slot satisfies: the equations, `Ok` words and salt, a position below `2^a`,
range-checked leaf bytes that are the leaf hash at the slot's position. -/
def SlotPA (x : SlotIn sh.W s8 sh.a (F P)) : Prop :=
  x.c.pos = plF x.b sh.a 0 ∧ x.c.key = ((key : ℕ) : F P) ∧ x.first * (x.c.present - 1) = 0 ∧
  (1 - x.first) * ((x.c.pos - x.prv) * x.inv - x.c.present) = 0 ∧
  (1 - x.first) * ((x.c.pos - x.prv) * (1 - x.c.present)) = 0 ∧
  (∀ k : Fin sh.W, x.c.words[k].Ok) ∧ (∀ k : Fin s8, x.salt[k].Ok) ∧ x.c.pos.val < 2 ^ sh.a ∧
  ((u0 x.lf).Normalized ∧ (u1 x.lf).Normalized ∧ (u2 x.lf).Normalized ∧ (u3 x.lf).Normalized) ∧
  LeafAt sh s8 sw x x.c.pos.val

set_option maxHeartbeats 4000000 in
theorem slotCompleteness (ha : sh.a < 32) :
    GeneralFormalCircuit.Completeness (Input := SlotIn sh.W s8 sh.a) (Output := unit) (F P)
      (slotMain sh s8 key sw h4 h64) (fun x _ _ => SlotPA sh s8 key sw x) (fun _ _ _ => True) := by
  circuit_proof_start [slotMain, Leaf.circuit, checkNormalized, leafIn, SlotPA, LeafAt]
  obtain ⟨⟨-, -, -, -⟩, -, hb, hlf, -, -, -⟩ := h_input
  obtain ⟨a0, a1, a2, a3, a4, hw, hs, hp, hn, hd⟩ := h_assumptions
  refine ⟨by rw [eval_plE, hb, a0, sub_self], by rw [a1, sub_self], a2, a3, a4, ?_⟩
  exact leaf_cmp env.toEnvironment sh s8 sw ha _ _ _ _ _ hlf _ hw hs hp hn hd h_env

/-- **One slot**: sound for any witness (`SlotSpec`), complete for an honest slot (`SlotPA`).

**STORED TREES ONLY.** The leaf-hash start `sw` is a CONSTANT here, which is sound only for trees
whose leaves hash under the configuration's digest (STORED trees, FORMAT.md hash table entry 174).
A SENT (own) tree's start is its chain's run value, per-proof and prover-chosen (FORMAT.md R4.5 case
(a)), while `MainStatementB` fixes one circuit family for all proofs: **sent trees MUST use the
start-from-cells variants in `RoundChannel/SlotStart.lean`** (lead's ruling, 14 Nov). -/
def slotC (ha : sh.a < 32) : GeneralFormalCircuit (F P) (SlotIn sh.W s8 sh.a) unit where
  main := slotMain sh s8 key sw h4 h64
  elaborated := slotElaborated sh s8 key sw h4 h64
  Spec x _ _ := SlotSpec sh s8 key sw x
  ProverAssumptions x _ _ := SlotPA sh s8 key sw x
  soundness := slotSoundness sh s8 key sw h4 h64
  completeness := slotCompleteness sh s8 key sw h4 h64 ha

end Slot

/-! ## The set check -/

/-- The pair `(j, k)` of a flat index below `N * m`. -/
def jk {N : ℕ} (m : ℕ) (y : Fin (N * m)) : Fin N × Fin m := finProdFinEquiv.symm y

/-- The set check's cells: the slots' positions, the drawn positions, their bits, the matrix. -/
structure PIn (W N nb : ℕ) (F : Type) where
  slots : ProvableVector (ColCells W) N F
  dp : Vector F N
  db : ProvableVector (fields nb) N F
  S : ProvableVector (fields N) N F
deriving ProvableStruct

section Perm

variable (W N a nb : ℕ)

def permMain (x : Var (PIn W N nb) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.ofFn fun y : Fin (N * nb) =>
    x.db[(jk nb y).1][(jk nb y).2] * (x.db[(jk nb y).1][(jk nb y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N => x.dp[k] - plE x.db[k] nb 0) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * N) =>
    x.S[(jk N y).1][(jk N y).2] * (x.S[(jk N y).1][(jk N y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun j : Fin N =>
    exprSumL (List.ofFn fun k : Fin N => x.S[j][k]) - 1) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N =>
    exprSumL (List.ofFn fun j : Fin N => x.S[j][k]) - 1) assertZero
  Circuit.forEach (Vector.ofFn fun j : Fin N =>
    x.slots[j].pos - exprSumL (List.ofFn fun k : Fin N => x.S[j][k] * plE x.db[k] a 0)) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N =>
    plE x.db[k] a 0 - exprSumL (List.ofFn fun j : Fin N => x.S[j][k] * x.slots[j].pos)) assertZero

instance permElaborated : ElaboratedCircuit (F P) (PIn W N nb) unit (permMain W N a nb) := by
  elaborate_circuit

/-- **The set check on values** (and what an honest prover's cells satisfy). -/
def PermOK (x : PIn W N nb (F P)) : Prop :=
  (∀ y : Fin (N * nb), x.db[(jk nb y).1][(jk nb y).2] * (x.db[(jk nb y).1][(jk nb y).2] - 1) = 0) ∧
  (∀ k : Fin N, x.dp[k] - plF x.db[k] nb 0 = 0) ∧
  (∀ y : Fin (N * N), x.S[(jk N y).1][(jk N y).2] * (x.S[(jk N y).1][(jk N y).2] - 1) = 0) ∧
  (∀ j : Fin N, ∑ k : Fin N, x.S[j][k] - 1 = 0) ∧
  (∀ k : Fin N, ∑ j : Fin N, x.S[j][k] - 1 = 0) ∧
  (∀ j : Fin N, (x.slots[j]).pos - ∑ k : Fin N, x.S[j][k] * plF x.db[k] a 0 = 0) ∧
  (∀ k : Fin N, plF x.db[k] a 0 - ∑ j : Fin N, x.S[j][k] * (x.slots[j]).pos = 0)

theorem permSoundness :
    GeneralFormalCircuit.Soundness (Input := PIn W N nb) (Output := unit) (F P)
      (permMain W N a nb) (fun _ _ => True) (fun x _ _ => PermOK W N a nb x) := by
  circuit_proof_start [permMain, PermOK]
  obtain ⟨hsl, hdp, hdb, hS⟩ := h_input
  subst hsl hdp hdb hS
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h_holds
  have eDB : ∀ (j : ℕ) (hj : j < N),
      (eval env input_var_db)[j] = input_var_db[j].map (Expression.eval env) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  have eSl : ∀ (j : ℕ) (hj : j < N),
      ((eval env input_var_slots)[j]).pos = Expression.eval env (input_var_slots[j]).pos :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  have eS : ∀ (j : ℕ) (hj : j < N),
      (eval env input_var_S)[j] = input_var_S[j].map (Expression.eval env) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  simp only [eval_plE, eval_exprSumL, List.map_ofFn, List.sum_ofFn] at h1 h3 h4 h5 h6
  refine ⟨fun y => by simpa [eDB] using h0 y, fun k => by simpa [eDB] using h1 k,
    fun y => by simpa [eS] using h2 y, fun j => by simpa [eS] using h3 j,
    fun k => by simpa [eS] using h4 k, fun j => by simpa [eS, eDB, eSl, eval_plE, circuit_norm] using h5 j,
    fun k => by simpa [eS, eDB, eSl, eval_plE, circuit_norm] using h6 k⟩

theorem permCompleteness :
    GeneralFormalCircuit.Completeness (Input := PIn W N nb) (Output := unit) (F P)
      (permMain W N a nb) (fun x _ _ => PermOK W N a nb x) (fun _ _ _ => True) := by
  circuit_proof_start [permMain, PermOK]
  obtain ⟨hsl, hdp, hdb, hS⟩ := h_input
  subst hsl hdp hdb hS
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h_assumptions
  have eDB : ∀ (j : ℕ) (hj : j < N),
      (eval env.toEnvironment input_var_db)[j] =
        input_var_db[j].map (Expression.eval env.toEnvironment) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  have eSl : ∀ (j : ℕ) (hj : j < N),
      ((eval env.toEnvironment input_var_slots)[j]).pos =
        Expression.eval env.toEnvironment (input_var_slots[j]).pos :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  have eS : ∀ (j : ℕ) (hj : j < N),
      (eval env.toEnvironment input_var_S)[j] =
        input_var_S[j].map (Expression.eval env.toEnvironment) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  simp only [eval_plE, eval_exprSumL, List.map_ofFn, List.sum_ofFn]
  refine ⟨fun y => by simpa [eDB] using h0 y, fun k => by simpa [eDB] using h1 k,
    fun y => by simpa [eS] using h2 y, fun j => by simpa [eS] using h3 j,
    fun k => by simpa [eS] using h4 k, fun j => by simpa [eS, eDB, eSl, eval_plE, circuit_norm] using h5 j,
    fun k => by simpa [eS, eDB, eSl, eval_plE, circuit_norm] using h6 k⟩

/-- **The set check**: sound for any witness, complete for an honest matrix and bits. -/
def permC : GeneralFormalCircuit (F P) (PIn W N nb) unit where
  main := permMain W N a nb
  elaborated := permElaborated W N a nb
  Spec x _ _ := PermOK W N a nb x
  ProverAssumptions x _ _ := PermOK W N a nb x
  soundness := permSoundness W N a nb
  completeness := permCompleteness W N a nb

variable {W N a nb}

theorem bits_of {m : ℕ} {x : ProvableVector (fields m) N (F P)}
    (hx : ∀ y : Fin (N * m), x[(jk m y).1][(jk m y).2] * (x[(jk m y).1][(jk m y).2] - 1) = 0) :
    ∀ k : Fin N, BitsN x[k] := fun k i => by
  have := hx (finProdFinEquiv (k, i))
  simp only [jk, Equiv.symm_apply_apply] at this
  exact bool_of this

/-- **The set check's meaning**: every slot position is a drawn position mod `2^a`, and back. -/
theorem perm_mem (hN : N < P) (ha : a ≤ nb) (hnb : 2 ^ nb < P) (x : PIn W N nb (F P))
    (h : PermOK W N a nb x) :
    (∀ j : Fin N, ∃ k : Fin N, (x.slots[j]).pos.val = x.dp[k].val % 2 ^ a) ∧
      ∀ k : Fin N, ∃ j : Fin N, x.dp[k].val % 2 ^ a = (x.slots[j]).pos.val := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hb := bits_of h0
  have hS := bits_of h2
  have ha' : 2 ^ a < P := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) ha) hnb
  have hdp : ∀ k : Fin N, x.dp[k].val % 2 ^ a = (plF x.db[k] a 0).val := fun k => by
    rw [sub_eq_zero.1 (h1 k), val_plF (hb k) nb hnb, val_plF (hb k) a ha', plN_mod _ (hb k) ha]
  refine ⟨fun j => ?_, fun k => ?_⟩
  · obtain ⟨k0, hk0⟩ := onehot hN (fun k => x.S[j][k]) (fun k => hS j k) (sub_eq_zero.1 (h3 j))
    refine ⟨k0, ?_⟩
    rw [hdp k0, sub_eq_zero.1 (h5 j), hk0 (fun k => plF x.db[k] a 0)]
  · obtain ⟨j0, hj0⟩ := onehot hN (fun j => x.S[j][k]) (fun j => hS j k) (sub_eq_zero.1 (h4 k))
    refine ⟨j0, ?_⟩
    rw [hdp k, sub_eq_zero.1 (h6 k), hj0 (fun j => (x.slots[j]).pos)]

end Perm

/-! ## The tree reader -/

/-- **The tree reader's cells.** -/
structure TIn (W s8 a nb N : ℕ) (F : Type) where
  slots : ProvableVector (ColCells W) N F
  salts : ProvableVector (ProvableVector Word s8) N F
  b : ProvableVector (fields a) N F
  lf : ProvableVector (fields 32) N F
  inv : Vector F N
  paths : ProvableVector (ProvableVector (fields 32) a) N F
  root : Vector F 32
  dp : Vector F N
  db : ProvableVector (fields nb) N F
  S : ProvableVector (fields N) N F
deriving ProvableStruct

section TreeR

variable {W s8 a nb N : ℕ}

/-- Slot `j`'s cells. -/
def slotIn {F : Type} [Zero F] [One F] (r : TIn W s8 a nb N F) (j : Fin N) : SlotIn W s8 a F :=
  ⟨r.slots[j], r.salts[j], r.b[j], r.lf[j], (r.slots[prev j]).pos, r.inv[j],
    if j.val = 0 then 1 else 0⟩

/-- The set check's cells. -/
def permIn {F : Type} (r : TIn W s8 a nb N F) : PIn W N nb F := ⟨r.slots, r.dp, r.db, r.S⟩

/-- The pulled forest message (configuration cells `cf`). -/
def omsg {F : Type} (cf : Vector F 32) (r : TIn W s8 a nb N F) : OMsgP N a 1 a F :=
  ⟨⟨cf, r.b, r.lf, #v[r.root]⟩, r.paths⟩

/-- The configuration bytes as constant cells. -/
def cfgE (cv : Vector UInt8 32) : Vector (Expression (F P)) 32 :=
  cv.map fun u => Expression.const ((u.toNat : ℕ) : F P)

def cfgF (cv : Vector UInt8 32) : Vector (F P) 32 := cv.map fun u => ((u.toNat : ℕ) : F P)

/-- The configuration as bytes. -/
def baOf (cv : Vector UInt8 32) : ByteArray := ⟨cv.toArray⟩

theorem digest_cfgF (cv : Vector UInt8 32) : digestOf (cfgF cv) = baOf cv := by
  have hu : ∀ u : UInt8, Bytes.u8 (((u.toNat : ℕ) : F P)) = u := fun u => by
    unfold Bytes.u8
    rw [ZMod.val_natCast_of_lt (lt_trans u.toNat_lt (by rw [P_eq]; norm_num))]
    exact UInt8.ofNat_toNat
  unfold digestOf Bytes.toBA cfgF baOf
  rw [Vector.map_map]
  congr 1
  have : (cv.map (Bytes.u8 ∘ fun u : UInt8 => ((u.toNat : ℕ) : F P))) = cv := by
    ext i hi; simp [hu]
  rw [this]

theorem eval_slotIn (env : Environment (F P)) (r : Var (TIn W s8 a nb N) (F P)) (j : Fin N) :
    ProvableStruct.eval env (slotIn r j) = slotIn (ProvableStruct.eval env r) j := by
  obtain ⟨slots, salts, b, lf, inv, paths, root, dp, db, S⟩ := r
  by_cases hj : j.val = 0
  · simp [slotIn, hj, circuit_norm, eval_vector]
  · simp [slotIn, hj, circuit_norm, eval_vector]

theorem eval_permIn (env : Environment (F P)) (r : Var (TIn W s8 a nb N) (F P)) :
    ProvableStruct.eval env (permIn r) = permIn (ProvableStruct.eval env r) := by
  obtain ⟨slots, salts, b, lf, inv, paths, root, dp, db, S⟩ := r
  simp [permIn, circuit_norm, eval_vector]

theorem eval_omsg (env : Environment (F P)) (cv : Vector UInt8 32)
    (r : Var (TIn W s8 a nb N) (F P)) :
    ProvableStruct.eval env (omsg (cfgE cv) r) = omsg (cfgF cv) (ProvableStruct.eval env r) := by
  obtain ⟨slots, salts, b, lf, inv, paths, root, dp, db, S⟩ := r
  simp [omsg, cfgE, cfgF, circuit_norm, eval_vector, explicit_provable_type]

theorem eval_slotIn' (env : Environment (F P)) (r : Var (TIn W s8 a nb N) (F P)) (j : Fin N) :
    eval env (slotIn r j) = slotIn (eval env r) j := by
  simp only [ProvableStruct.eval_eq_eval]; exact eval_slotIn env r j

theorem eval_permIn' (env : Environment (F P)) (r : Var (TIn W s8 a nb N) (F P)) :
    eval env (permIn r) = permIn (eval env r) := by
  simp only [ProvableStruct.eval_eq_eval]; exact eval_permIn env r

theorem eval_omsg' (env : Environment (F P)) (cv : Vector UInt8 32)
    (r : Var (TIn W s8 a nb N) (F P)) :
    eval env (omsg (cfgE cv) r) = omsg (cfgF cv) (eval env r) := by
  simp only [ProvableStruct.eval_eq_eval]; exact eval_omsg env cv r

end TreeR


section TreeC

variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

def treeMain (r : Var (TIn sh.W s8 sh.a nb N) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.finRange N) fun j => slotC sh s8 key sw h4 h64 ha (slotIn r j)
  permC sh.W N sh.a nb (permIn r)
  (openChannelOf N sh.a).pull (omsg (cfgE cv) r)

instance treeElaborated : ElaboratedCircuit (F P) (TIn sh.W s8 sh.a nb N) unit
    (treeMain sh s8 key nb N sw cv h4 h64 ha) := by
  elaborate_circuit

/-- **The tree reader on values**: every slot's facts, the set check, the forest fact. -/
def TreeSpec (r : TIn sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotSpec sh s8 key sw (slotIn r j)) ∧ PermOK sh.W N sh.a nb (permIn r) ∧
    ForestGTP sh.a (omsg (cfgF cv) r)

/-- What an honest prover's cells satisfy. -/
def TreePA (r : TIn sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotPA sh s8 key sw (slotIn r j)) ∧ PermOK sh.W N sh.a nb (permIn r) ∧
    ForestGTP sh.a (omsg (cfgF cv) r)

theorem treeSoundness :
    GeneralFormalCircuit.Soundness (Input := TIn sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeMain sh s8 key nb N sw cv h4 h64 ha) (fun _ _ => True)
      (fun r _ _ => TreeSpec sh s8 key nb N sw cv r) := by
  circuit_proof_start [treeMain, slotC, permC, openChannelOf, forestChannelP, TreeSpec]
  obtain ⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS
  obtain ⟨hSl, hP, hF⟩ := h_holds
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have := hSl j
    rw [eval_slotIn] at this
    simpa [circuit_norm] using this
  · rw [eval_permIn] at hP
    simpa [circuit_norm] using hP
  · rw [eval_omsg] at hF
    simpa [circuit_norm] using hF

theorem treeCompleteness :
    GeneralFormalCircuit.Completeness (Input := TIn sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeMain sh s8 key nb N sw cv h4 h64 ha) (fun r _ _ => TreePA sh s8 key nb N sw cv r)
      (fun _ _ _ => True) := by
  circuit_proof_start [treeMain, slotC, permC, openChannelOf, forestChannelP, TreePA]
  obtain ⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS
  obtain ⟨hSl, hP, hF⟩ := h_assumptions
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [eval_slotIn]
    simpa [circuit_norm] using hSl j
  · rw [eval_permIn]
    simpa [circuit_norm] using hP
  · rw [eval_omsg]
    simpa [circuit_norm] using hF

/-- **The tree-reader row**.

**STORED TREES ONLY.** The leaf-hash start `sw` is a CONSTANT here, which is sound only for trees
whose leaves hash under the configuration's digest (STORED trees, FORMAT.md hash table entry 174).
A SENT (own) tree's start is its chain's run value, per-proof and prover-chosen (FORMAT.md R4.5 case
(a)), while `MainStatementB` fixes one circuit family for all proofs: **sent trees MUST use the
start-from-cells variants in `RoundChannel/SlotStart.lean`** (lead's ruling, 14 Nov). -/
def treeC : GeneralFormalCircuit (F P) (TIn sh.W s8 sh.a nb N) unit where
  main := treeMain sh s8 key nb N sw cv h4 h64 ha
  elaborated := treeElaborated sh s8 key nb N sw cv h4 h64 ha
  Spec r _ _ := TreeSpec sh s8 key nb N sw cv r
  ProverAssumptions r _ _ := TreePA sh s8 key nb N sw cv r
  soundness := treeSoundness sh s8 key nb N sw cv h4 h64 ha
  completeness := treeCompleteness sh s8 key nb N sw cv h4 h64 ha

end TreeC


/-! ## The tree reader's meaning -/

theorem flag_of {d i e : F P} (h1 : d * i - e = 0) (h2 : d * (1 - e) = 0) :
    (e = 0 ∨ e = 1) ∧ (e ≠ 0 ↔ d ≠ 0) := by
  by_cases hd : d = 0
  · rw [hd, zero_mul, zero_sub, neg_eq_zero] at h1
    exact ⟨Or.inl h1, by simp [h1, hd]⟩
  · have he : e = 1 := by
      have := (mul_eq_zero.1 h2).resolve_left hd
      rw [sub_eq_zero] at this; exact this.symm
    exact ⟨Or.inr he, by simp [he, hd]⟩

theorem flagOf_iff (x : F P) : flagOf x = true ↔ x ≠ 0 := by simp [flagOf]

section Meaning

variable {sh : Fmt.Shape} {s8 key nb N : ℕ} {sw : Vector UInt64 4} {cv : Vector UInt8 32}

theorem tree_sound [NeZero N] (hN : N < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P)
    (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P) (r : TIn sh.W s8 sh.a nb N (F P))
    (h : TreeSpec sh s8 key nb N sw cv r) :
    SlotsOK key sh.a (r.dp.toList.map posOf) r.slots.toList ∧
      TreeOpened (baOf cv) (wordsBA sw.toList) (digestOf r.root) sh r.slots
        (fun j => wordsBA ((r.salts[j]).toList.map wordOf)) (omsg (cfgF cv) r) := by
  obtain ⟨hS, hP, hF⟩ := h
  have hF' := hF
  obtain ⟨V, ⟨hbits, hmono, -⟩, -⟩ := hF'
  have hb : ∀ j : Fin N, BitsN r.b[j] := hbits
  have hA' : 2 ^ sh.a < P := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hA
  have hpos : ∀ j : Fin N, (r.slots[j]).pos.val = posN r.b[j] := fun j => by
    have := (hS j).1
    simp only [slotIn] at this
    rw [this, val_plF (hb j) sh.a hA']
    rfl
  have hpres : ∀ j : Fin N, IsFlag (r.slots[j]).present ∧
      (flagOf (r.slots[j]).present = true ↔
        (j.val = 0 ∨ (r.slots[prev j]).pos.val ≠ (r.slots[j]).pos.val)) := by
    intro j
    obtain ⟨-, -, h2, h3, h4, -⟩ := hS j
    simp only [slotIn] at h2 h3 h4
    by_cases hj : j.val = 0
    · simp only [hj, if_true, one_mul, sub_eq_zero] at h2
      refine ⟨Or.inr h2, ?_⟩
      rw [flagOf_iff, h2]
      simp [hj]
    · simp only [hj, if_false, sub_zero, one_mul] at h3 h4
      obtain ⟨hf, hiff⟩ := flag_of h3 h4
      refine ⟨hf, ?_⟩
      rw [flagOf_iff, hiff]
      constructor
      · intro hd
        right
        intro he
        apply hd
        rw [sub_eq_zero]
        exact (ZMod.val_injective _ he).symm
      · rintro (h0 | hne)
        · exact absurd h0 hj
        · intro hd
          rw [sub_eq_zero.1 hd] at hne
          exact hne rfl
  obtain ⟨m1, m2⟩ := perm_mem hN han hnb (permIn r) hP
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hF, digest_cfgF cv, rfl, fun j => (hpos j).symm, fun j => ?_⟩⟩
  · intro c hc
    obtain ⟨j, rfl⟩ := vec_mem.1 hc
    exact (hpres j).1
  · rw [List.pairwise_iff_getElem]
    intro i k hi hk hik
    simp only [List.length_map, Vector.length_toList] at hi hk
    simp only [List.getElem_map, Vector.getElem_toList]
    have e1 := hpos ⟨i, hi⟩
    have e2 := hpos ⟨k, hk⟩
    simp only [Fin.getElem_fin] at e1 e2
    rw [e1, e2]
    exact hmono (show (⟨i, hi⟩ : Fin N) ≤ ⟨k, hk⟩ from Fin.mk_le_mk.2 hik.le)
  · intro x
    simp only [List.mem_map, List.map_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨j, rfl⟩ := vec_mem.1 hc
      obtain ⟨k, hk⟩ := m1 j
      exact ⟨r.dp[k], vec_mem.2 ⟨k, rfl⟩, by simpa [permIn, posOf] using hk.symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, rfl⟩ := vec_mem.1 hq
      obtain ⟨j, hj⟩ := m2 k
      exact ⟨r.slots[j], vec_mem.2 ⟨j, rfl⟩, by simpa [permIn, posOf] using hj.symm⟩
  · intro j hj
    have hj' : j < N := by simpa using hj
    have := (hpres ⟨j, hj'⟩).2
    simpa [prev, Vector.getElem_toList, Fin.getElem_fin] using this
  · intro c hc
    obtain ⟨j, rfl⟩ := vec_mem.1 hc
    have := (hS j).2.1
    simp only [slotIn] at this
    rw [this, ZMod.val_natCast_of_lt hkey]
  · have hv : (r.slots[j]).pos.val < 2 ^ sh.a := by rw [hpos j]; exact posN_lt (hb j)
    have hval : (((2 ^ sh.a : ℕ) : F P) + (r.slots[j]).pos).val = 2 ^ sh.a + (r.slots[j]).pos.val := by
      rw [show ((2 ^ sh.a : ℕ) : F P) + (r.slots[j]).pos =
          ((2 ^ sh.a + (r.slots[j]).pos.val : ℕ) : F P) by
        push_cast; rw [ZMod.natCast_zmod_val]]
      apply ZMod.val_natCast_of_lt
      have : 2 ^ (sh.a + 1) = 2 * 2 ^ sh.a := by rw [pow_succ]; ring
      omega
    have := (hS j).2.2.2.2.2 _ hval
    simpa [omsg, LeafAt, slotIn] using this

end Meaning

/-- **The tree reader** for one tree of shape `sh` (`sh.a < 32`, `2^(a+1) < P`), key `key < P`, `N`
slots (`0 < N < P`), drawn positions of `nb ≥ a` bits (`2^nb < P`), salts of `s8` words, leaf start
`wordsBA sw`, vertex configuration `baOf cv`. -/
def tree (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
    (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)
    (hN : N < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P) (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P) :
    TreeReader (baOf cv) (wordsBA sw.toList) sh key N where
  In := TIn sh.W s8 sh.a nb N
  slotsOf i := i.slots
  possOf i := i.dp.toList.map posOf
  saltsOf i j := wordsBA ((i.salts[j]).toList.map wordOf)
  rootIn i := digestOf i.root
  msgOf i := omsg (cfgF cv) i
  circuit := treeC sh s8 key nb N sw cv h4 h64 ha
  assume _ _ := trivial
  sound i _ _ h := tree_sound hN han hnb hA hkey i h

end FlashVerify.Lane.Head.RoundChannel
