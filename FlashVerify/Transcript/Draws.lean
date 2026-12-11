import FlashVerify.Transcript.Query
import FlashVerify.Transcript.Draw
import FlashVerify.Field.E3

/-!
# Draws from a round's verifier message, on limb words

The verifier's message of a round is `msgA w bs`, which `Query.Spec` gives as `msgBlocks w K cs`
(the calls' words `cs`). Draws read its row of words `Fmt.rowOf` (word `t` is word `t % 4` of block
`t / 4`).

* `rowOf_msgBlocks`: word `t` of the row is limb word `rowCall w t`, `rowWord w t` of the calls.
* `drawRound_eq`: FlashProve's `Fmt.drawRound .two e k row` when every try succeeds (the words
  drawn as field elements are below p; the non-zero draws are not zero), for a round without
  trits, seeds or seal: positions are the low `logN` bits of the first `e.poss` words, then the
  elements are triples of the next words.
* Circuits on limb words (cheaper than the byte gadgets of `Draw.lean`, which need the 8 bytes of
  each word): `DrawL` (a word below p, as a field element: 1 cell, 1 constraint, no lookup),
  `DrawE` (three of them), `NonZero` (an element of E is not 0: 3 cells, 3 constraints).
-/

namespace FlashVerify.Transcript.Draws
open FlashVerify.Narrow FlashVerify.Transcript.Call FlashVerify.Transcript.Query
open FlashVerify.Draw (P P_eq)

/-! ## The row of a round's verifier message -/

/-- The verifier message's blocks, as `Query.Spec` gives them. -/
def msgBlocks {p : ℕ} {m : ℕ} (w K : ℕ) (cs : Vector (Vector (Word (F p)) 8) m) : Array ByteArray :=
  Array.ofFn (n := K) fun k =>
    wordsBA (half (csW cs ((Fmt.firstBlock w + k) / 2)) ((Fmt.firstBlock w + k) % 2))

/-- The call that holds word `t` of the row. -/
def rowCall (w t : ℕ) : ℕ := (Fmt.firstBlock w + t / 4) / 2

/-- The place of word `t` of the row in its call's eight words. -/
def rowWord (w t : ℕ) : ℕ := 4 * ((Fmt.firstBlock w + t / 4) % 2) + t % 4

theorem rowWord_lt (w t : ℕ) : rowWord w t < 8 := by unfold rowWord; omega

theorem wordAt_wordsBA (l : List UInt64) (j : ℕ) : Fmt.wordAt (wordsBA l) (8 * j) = l.getD j 0 := by
  rw [← load_eq_wordAt, load_wordsBA]

theorem half_getD (l : List UInt64) (h j : ℕ) (hj : j < 4) :
    (half l h).getD j 0 = l.getD (4 * h + j) 0 := by
  simp only [half, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]

/-- **Word `t` of the verifier's message**, for `t < 4 K`, is limb word `rowWord w t` of call
`rowCall w t`. -/
theorem rowOf_msgBlocks {p m : ℕ} (w K : ℕ) (cs : Vector (Vector (Word (F p)) 8) m) (t : ℕ)
    (ht : t < 4 * K) :
    Fmt.rowOf (msgBlocks w K cs) t = (csW cs (rowCall w t)).getD (rowWord w t) 0 := by
  unfold Fmt.rowOf msgBlocks
  have hk : t / 4 < K := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hk, Option.getD_some,
    wordAt_wordsBA, half_getD _ _ _ (Nat.mod_lt _ (by norm_num))]
  rfl

theorem rowOf_cs {p m : ℕ} [Fact p.Prime] (w K : ℕ) (cs : Vector (Vector (Word (F p)) 8) m) (t : ℕ)
    (ht : t < 4 * K) (hc : rowCall w t < m) :
    Fmt.rowOf (msgBlocks w K cs) t = ((cs[rowCall w t]'hc)[rowWord w t]'(rowWord_lt w t)).toU := by
  rw [rowOf_msgBlocks w K cs t ht, csW_getElem cs _ hc]
  simp [List.getD_eq_getElem?_getD, rowWord_lt]

/-! ## FlashProve's draws when every try succeeds -/

section Values
open Fmt

/-- The words `c … c + n - 1` of a row are below p. -/
def Below (r : Row) (c n : ℕ) : Prop := ∀ i, i < n → (r (c + i)).toNat < P

/-- The element at word `c`. -/
def elemAt (r : Row) (c : ℕ) : Fmt.Ext := (r c, r (c + 1), r (c + 2))

theorem drawPoss_eq (k : ℕ) (r : Row) : ∀ (n c : ℕ),
    drawPoss k n r c = (List.ofFn (n := n) fun i => (r (c + i)).toNat % 2 ^ k, c + n)
  | 0, c => rfl
  | n + 1, c => by
    have hpos : drawPos k r c = ((r c).toNat % 2 ^ k, c + 1) := rfl
    have ih := drawPoss_eq k r n (c + 1)
    unfold drawPoss at ih ⊢
    simp only [Dr.times, Dr.bind, Dr.pure, hpos, ih, List.ofFn_succ, Prod.mk.injEq,
      List.cons.injEq, Fin.val_zero, Nat.add_zero, Fin.val_succ]
    refine ⟨⟨trivial, ?_⟩, by omega⟩
    congr 1
    funext i
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem timesE_eq (r : Row) : ∀ (n c : ℕ), Below r c (3 * n) →
    (drawE .two).times n r c = (List.ofFn (n := n) fun i => elemAt r (c + 3 * i), c + 3 * n)
  | 0, c, _ => rfl
  | n + 1, c, h => by
    simp only [Dr.times, Dr.bind, Dr.pure]
    rw [Draw.drawE_first r c (by simpa using h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega))]
    have ih := timesE_eq r n (c + 3) (fun i hi => by
      rw [show c + 3 + i = c + (3 + i) by omega]; exact h _ (by omega))
    simp only [ih, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Prod.mk.injEq, List.cons.injEq]
    refine ⟨⟨by simp [elemAt], ?_⟩, by omega⟩
    congr 1
    funext i
    congr 1
    ring

theorem timesNZ_eq (r : Row) : ∀ (n c : ℕ), Below r c (3 * n) →
    (∀ i, i < n → elemAt r (c + 3 * i) ≠ (0, 0, 0)) →
    (drawNZ .two).times n r c = (List.ofFn (n := n) fun i => elemAt r (c + 3 * i), c + 3 * n)
  | 0, c, _, _ => rfl
  | n + 1, c, h, hz => by
    simp only [Dr.times, Dr.bind, Dr.pure]
    rw [Draw.drawNZ_first r c (by simpa using h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega))
      (by simpa [elemAt] using hz 0 (by omega))]
    have ih := timesNZ_eq r n (c + 3) (fun i hi => by
      rw [show c + 3 + i = c + (3 + i) by omega]; exact h _ (by omega))
      (fun i hi => by rw [show c + 3 + 3 * i = c + 3 * (i + 1) by ring]; exact hz _ (by omega))
    simp only [ih, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Prod.mk.injEq, List.cons.injEq]
    refine ⟨⟨by simp [elemAt], ?_⟩, by omega⟩
    congr 1
    funext i
    congr 1
    ring

/-- **A round's draws when every try succeeds** (no trits, no seeds, no seal): positions from
the first `e.poss` words, then `e.drawE - e.drawNZ` plain elements and `e.drawNZ` non-zero ones,
three words each. -/
theorem drawRound_eq (e : Entry) (k : Kind) (r : Row) (ht : e.trits = 0) (hs : k ≠ .seeds)
    (hd : k ≠ .sealed) (hb : Below r e.poss (3 * e.drawE)) (hle : e.drawNZ ≤ e.drawE)
    (hz : ∀ i, e.drawE - e.drawNZ ≤ i → i < e.drawE → elemAt r (e.poss + 3 * i) ≠ (0, 0, 0)) :
    drawRound .two e k r =
      ⟨List.ofFn (n := e.drawE - e.drawNZ) (fun i => elemAt r (e.poss + 3 * i)) ++
        List.ofFn (n := e.drawNZ) (fun i => elemAt r (e.poss + 3 * (e.drawE - e.drawNZ) + 3 * i)),
        List.ofFn (n := e.poss) (fun i => (r i).toNat % 2 ^ e.logN), [], none⟩ := by
  unfold drawRound drawRoundD
  simp only [Dr.bind]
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
  unfold drawDigest drawTrits drawWords
  rw [if_neg hd, ht]
  rfl

end Values

/-! ## Draw circuits on limb words (Goldilocks) -/

section Circuits
open FlashVerify.E3 (toE mulExpr adjExpr nrmExpr)

instance fact32 : Fact (P > 2 ^ 32) := ⟨by rw [P_eq]; norm_num⟩
instance fact48 : Fact (P > 2 ^ 48) := ⟨by rw [P_eq]; norm_num⟩

/-- `lo · (1 − (hi − (2³² − 1)) · z) = 0` with `z` witnessed as the inverse: the word is below
p = 2⁶⁴ − 2³² + 1. The output is `lo + 2³² hi`. -/
def drawLMain (x : Var Word (F P)) : Circuit (F P) (Expression (F P)) := do
  let d := x.hi - 4294967295
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr d) : field (Witgen.FExpr (F P)))
  assertZero (x.lo * (1 - d * z))
  return x.lo + x.hi * 4294967296

instance drawLElaborated : ElaboratedCircuit (F P) Word field drawLMain := by
  elaborate_circuit

/-- The word is below p and the output is that word. -/
def DrawLSpec (x : Word (F P)) (y : F P) : Prop := x.toU.toNat < P ∧ y.val = x.toU.toNat

theorem val_eq_of {a : F P} {n : ℕ} (h : a.val = n) : a = ((n : ℕ) : F P) := by
  rw [← h, ZMod.natCast_zmod_val]

theorem drawL_math {lo hi z : F P} (hl : lo.val < 2 ^ 32) (hh : hi.val < 2 ^ 32)
    (h : lo * (1 - (hi - 4294967295) * z) = 0) :
    DrawLSpec ⟨lo, hi⟩ (lo + hi * 4294967296) := by
  have hw := toU_toNat_word (p := P) (W := ⟨lo, hi⟩) ⟨hl, hh⟩
  simp only at hw
  have hP := P_eq
  have hlt : lo.val + 2 ^ 32 * hi.val < P := by
    rcases mul_eq_zero.mp h with hz | hz
    · rw [hz, ZMod.val_zero]; omega
    · have hne : hi.val ≠ 4294967295 := by
        intro hH
        have e : hi = 4294967295 := by rw [val_eq_of hH]; norm_num
        rw [e] at hz
        norm_num at hz
      omega
  refine ⟨hw ▸ hlt, ?_⟩
  rw [hw]
  have e : lo + hi * 4294967296 = ((lo.val + 2 ^ 32 * hi.val : ℕ) : F P) := by
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  rw [e, ZMod.val_natCast_of_lt hlt]

theorem drawL_complete_math {lo hi : F P} (hl : lo.val < 2 ^ 32) (hh : hi.val < 2 ^ 32)
    (hlt : (⟨lo, hi⟩ : Word (F P)).toU.toNat < P) :
    lo * (1 - (hi - 4294967295) * (hi - 4294967295)⁻¹) = 0 := by
  have hw := toU_toNat_word (p := P) (W := ⟨lo, hi⟩) ⟨hl, hh⟩
  simp only at hw
  rw [hw] at hlt
  have hP := P_eq
  by_cases hd : hi - 4294967295 = 0
  · have h4 : ((4294967295 : ℕ) : F P).val = 4294967295 := ZMod.val_natCast_of_lt (by omega)
    have hH : hi.val = 4294967295 := by
      rw [sub_eq_zero.mp hd]; exact_mod_cast h4
    have hL : lo.val = 0 := by omega
    rw [(ZMod.val_eq_zero lo).mp hL, zero_mul]
  · rw [mul_inv_cancel₀ hd, sub_self, mul_zero]

/-- **A base-field draw from a limb word**: one cell, one constraint, no lookup. Sound for `Ok`
limbs (the `Query` spec gives them); complete for a word below p. -/
def DrawL : GeneralFormalCircuit (F P) Word field where
  main := drawLMain
  elaborated := drawLElaborated
  Assumptions x _ := x.Ok
  Spec x y _ := DrawLSpec x y
  ProverAssumptions x _ _ := x.Ok ∧ x.toU.toNat < P
  ProverSpec x y _ := DrawLSpec x y
  soundness := by
    circuit_proof_start [drawLMain]
    obtain ⟨hl, hh⟩ := h_assumptions
    exact drawL_math hl hh h_holds
  completeness := by
    circuit_proof_start [drawLMain]
    obtain ⟨⟨hl, hh⟩, hlt⟩ := h_assumptions
    rw [h_env]
    have m := drawL_complete_math hl hh hlt
    exact ⟨m, drawL_math hl hh m⟩

/-- Three limb words. -/
structure W3 (F : Type) where
  a : Word F
  b : Word F
  c : Word F
deriving ProvableStruct

def drawEMain (x : Var W3 (F P)) : Circuit (F P) (Var E3.Ext (F P)) := do
  let c0 ← DrawL x.a
  let c1 ← DrawL x.b
  let c2 ← DrawL x.c
  return ⟨c0, c1, c2⟩

instance drawEElaborated : ElaboratedCircuit (F P) W3 E3.Ext drawEMain := by
  elaborate_circuit

def DrawESpec (x : W3 (F P)) (y : E3.Ext (F P)) : Prop :=
  DrawLSpec x.a y.c0 ∧ DrawLSpec x.b y.c1 ∧ DrawLSpec x.c y.c2

/-- **An element of E from three limb words** (three `DrawL`). -/
def DrawE : GeneralFormalCircuit (F P) W3 E3.Ext where
  main := drawEMain
  elaborated := drawEElaborated
  Assumptions x _ := x.a.Ok ∧ x.b.Ok ∧ x.c.Ok
  Spec x y _ := DrawESpec x y
  ProverAssumptions x _ _ := (x.a.Ok ∧ x.a.toU.toNat < P) ∧ (x.b.Ok ∧ x.b.toU.toNat < P) ∧
    (x.c.Ok ∧ x.c.toU.toNat < P)
  ProverSpec x y _ := DrawESpec x y
  soundness := by
    circuit_proof_start [drawEMain, DrawL]
    obtain ⟨ha, hb, hc⟩ := h_assumptions
    obtain ⟨A, B, C⟩ := h_holds
    exact ⟨A ha, B hb, C hc⟩
  completeness := by
    circuit_proof_start [drawEMain, DrawL]
    obtain ⟨a, b, c⟩ := h_assumptions
    obtain ⟨A, B, C⟩ := h_env
    exact ⟨⟨a, b, c⟩, (A a).2, (B b).2, (C c).2⟩

/-- Witness `a⁻¹` (as `E3.invMain`) and check `a · c = 1`: so `a ≠ 0`. -/
def nzMain (a : Var E3.Ext (F P)) : Circuit (F P) Unit := do
  let n : Witgen.FExpr (F P) := .inv (.expr (nrmExpr a))
  let c ← witness (⟨.mul (.expr (adjExpr a).c0) n, .mul (.expr (adjExpr a).c1) n,
    .mul (.expr (adjExpr a).c2) n⟩ : E3.Ext (Witgen.FExpr (F P)))
  let e := mulExpr a c
  e.c0 === 1
  e.c1 === 0
  e.c2 === 0

instance nzElaborated : ElaboratedCircuit (F P) E3.Ext unit nzMain := by
  elaborate_circuit

/-- **An element of E is not 0.** -/
def NonZero : FormalAssertion (F P) E3.Ext where
  main := nzMain
  Spec a := toE a ≠ 0
  soundness := by
    circuit_proof_start [nzMain, mulExpr]
    obtain ⟨h0, h1, h2⟩ := h_holds
    intro hz
    have hm : toE ⟨input_c0, input_c1, input_c2⟩ *
        toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ = 1 := by
      apply Code.Cubic.ext
      · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.one_c0]; exact h0
      · simp only [toE, Code.Cubic.mul_c1, Code.Cubic.one_c1]; exact h1
      · simp only [toE, Code.Cubic.mul_c2, Code.Cubic.one_c2]; exact h2
    rw [hz, zero_mul] at hm
    exact zero_ne_one hm
  completeness := by
    circuit_proof_start [nzMain, mulExpr, adjExpr, nrmExpr]
    obtain ⟨h0, h1, h2⟩ := h_env
    set x := toE ⟨input_c0, input_c1, input_c2⟩ with hx
    have hm : x * x⁻¹ = 1 := mul_inv_cancel₀ h_spec
    have e0 : (x⁻¹).c0 = env.get i₀ := by
      rw [h0]; show (Code.Cubic.adj x).c0 * (Code.Cubic.nrm x)⁻¹ = _
      simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
    have e1 : (x⁻¹).c1 = env.get (i₀ + 1) := by
      rw [h1]; show (Code.Cubic.adj x).c1 * (Code.Cubic.nrm x)⁻¹ = _
      simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
    have e2 : (x⁻¹).c2 = env.get (i₀ + 1 + 1) := by
      rw [h2]; show (Code.Cubic.adj x).c2 * (Code.Cubic.nrm x)⁻¹ = _
      simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
    have m0 := congrArg Code.Cubic.c0 hm
    have m1 := congrArg Code.Cubic.c1 hm
    have m2 := congrArg Code.Cubic.c2 hm
    simp only [Code.Cubic.mul_c0, Code.Cubic.mul_c1, Code.Cubic.mul_c2, Code.Cubic.one_c0,
      Code.Cubic.one_c1, Code.Cubic.one_c2] at m0 m1 m2
    rw [e0, e1, e2] at m0 m1 m2
    exact ⟨m0, m1, m2⟩

/-- A drawn element that is not 0 in E has words that are not all 0. -/
theorem words_ne_zero {x : W3 (F P)} {y : E3.Ext (F P)} (hs : DrawESpec x y) (hz : toE y ≠ 0) :
    (x.a.toU, x.b.toU, x.c.toU) ≠ ((0, 0, 0) : Fmt.Ext) := by
  obtain ⟨⟨-, ea⟩, ⟨-, eb⟩, ⟨-, ec⟩⟩ := hs
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc⟩ := h
  rw [ha] at ea; rw [hb] at eb; rw [hc] at ec
  simp only [UInt64.toNat_zero] at ea eb ec
  apply hz
  apply Code.Cubic.ext <;> simp only [toE, Code.Cubic.zero_c0, Code.Cubic.zero_c1,
    Code.Cubic.zero_c2] <;> exact (ZMod.val_eq_zero _).mp ‹_›

/-- **A round's draws from the gadgets' specs.** If element `i` of the round (`i < e.drawE`) is a
`DrawE` of three limb words that are row words `poss + 3 i, +1, +2`, and the last `e.drawNZ`
elements pass `NonZero`, then FlashProve's `drawRound` is `drawRound_eq`'s value, and the cells
are its words. -/
theorem drawRound_of_specs (e : Fmt.Entry) (k : Fmt.Kind) (r : Fmt.Row) (ht : e.trits = 0)
    (hs : k ≠ .seeds) (hd : k ≠ .sealed) (hle : e.drawNZ ≤ e.drawE)
    (xs : Fin e.drawE → W3 (F P)) (ys : Fin e.drawE → E3.Ext (F P))
    (hx : ∀ i : Fin e.drawE, (xs i).a.toU = r (e.poss + 3 * i) ∧
      (xs i).b.toU = r (e.poss + 3 * i + 1) ∧ (xs i).c.toU = r (e.poss + 3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i))
    (hz : ∀ i : Fin e.drawE, e.drawE - e.drawNZ ≤ i → toE (ys i) ≠ 0) :
    Fmt.drawRound .two e k r =
      ⟨List.ofFn (n := e.drawE - e.drawNZ) (fun i => elemAt r (e.poss + 3 * i)) ++
        List.ofFn (n := e.drawNZ) (fun i => elemAt r (e.poss + 3 * (e.drawE - e.drawNZ) + 3 * i)),
        List.ofFn (n := e.poss) (fun i => (r i).toNat % 2 ^ e.logN), [], none⟩ := by
  apply drawRound_eq e k r ht hs hd _ hle
  · intro i h1 h2
    have := words_ne_zero (hy ⟨i, h2⟩) (hz ⟨i, h2⟩ h1)
    obtain ⟨a, b, c⟩ := hx ⟨i, h2⟩
    rw [a, b, c] at this
    simpa [elemAt] using this
  · intro j hj
    obtain ⟨⟨la, -⟩, ⟨lb, -⟩, ⟨lc, -⟩⟩ := hy ⟨j / 3, by omega⟩
    obtain ⟨a, b, c⟩ := hx ⟨j / 3, by omega⟩
    simp only at a b c la lb lc
    have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [show e.poss + j = e.poss + 3 * (j / 3) by omega, ← a]; exact la
    · rw [show e.poss + j = e.poss + 3 * (j / 3) + 1 by omega, ← b]; exact lb
    · rw [show e.poss + j = e.poss + 3 * (j / 3) + 2 by omega, ← c]; exact lc

end Circuits

end FlashVerify.Transcript.Draws
