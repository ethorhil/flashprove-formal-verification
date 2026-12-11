import FlashVerify.Transcript.Draws
import Clean.Gadgets.Bits

/-!
# Positions from limb words (`Fmt.drawPos k`, k ≤ 32)

`Fmt.drawPos k` takes the low `k` bits of the next word: `(row c).toNat % 2^k`. For `k ≤ 32` they
are the low `k` bits of the word's low limb (`Query.toU_mod`).

`Pos.circuit k hk`: from a limb word, the position as one cell `y`. It witnesses `y = lo mod 2^k`
and `q = lo / 2^k`, range-checks `y < 2^k` and `q < 2^(32 - k)` (CLean's `ToBits.rangeCheck`:
32 bit cells in all) and asserts `lo = y + 2^k q`. Spec: `y.val = x.toU.toNat % 2^k`, which is
`(Fmt.drawPos k r c).1` when `x.toU = r c` (`pos_drawPos`). Sound for `Ok` limbs (the `Query` spec
gives them), complete for `Ok` limbs. Supported: `k ≤ 32` (Merkle depth up to 32).
-/

namespace FlashVerify.Transcript.Positions
open FlashVerify.Narrow
open FlashVerify.Draw (P P_eq)

instance factP2 : Fact (P > 2) := ⟨by rw [P_eq]; norm_num⟩

theorem pow_lt_P {n : ℕ} (hn : n ≤ 32) : 2 ^ n < P :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hn) (by rw [P_eq]; norm_num)

def main (k : ℕ) (hk : k ≤ 32) (x : Var Word (F P)) : Circuit (F P) (Expression (F P)) := do
  let y : Expression (F P) ← witness
    (((x.lo.val) % (2 ^ k : ℕ)).toField : field (Witgen.FExpr (F P)))
  let q : Expression (F P) ← witness
    (((x.lo.val) / (2 ^ k : ℕ)).toField : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck k (pow_lt_P hk) y
  Gadgets.ToBits.rangeCheck (32 - k) (pow_lt_P (by omega)) q
  assertZero (x.lo - (y + Expression.const ((2 ^ k : ℕ) : F P) * q))
  return y

instance elaborated (k : ℕ) (hk : k ≤ 32) : ElaboratedCircuit (F P) Word field (main k hk) := by
  elaborate_circuit

/-- The position is the word's value mod `2^k`. -/
def Spec (k : ℕ) (x : Word (F P)) (y : F P) : Prop := y.val = x.toU.toNat % 2 ^ k

theorem pos_math {k : ℕ} (hk : k ≤ 32) {lo hi y q : F P} (hok : (⟨lo, hi⟩ : Word (F P)).Ok)
    (hy : y.val < 2 ^ k) (hq : q.val < 2 ^ (32 - k))
    (h : lo - (y + ((2 ^ k : ℕ) : F P) * q) = 0) :
    y.val = (⟨lo, hi⟩ : Word (F P)).toU.toNat % 2 ^ k := by
  rw [Query.toU_mod hok hk]
  have h1 : 2 ^ k * (q.val + 1) ≤ 2 ^ 32 := by
    calc 2 ^ k * (q.val + 1) ≤ 2 ^ k * 2 ^ (32 - k) := Nat.mul_le_mul_left _ hq
      _ = 2 ^ 32 := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have h2 : 2 ^ k * (q.val + 1) = 2 ^ k * q.val + 2 ^ k := by ring
  have hP := P_eq
  have hlt : y.val + 2 ^ k * q.val < P := by omega
  have e : lo = ((y.val + 2 ^ k * q.val : ℕ) : F P) := by
    rw [sub_eq_zero.mp h]; push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  show y.val = lo.val % 2 ^ k
  rw [e, ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem soundness (k : ℕ) (hk : k ≤ 32) :
    GeneralFormalCircuit.Soundness (Input := Word) (Output := field) (F P) (main k hk) (fun x _ => x.Ok) (fun x y _ => Spec k x y) := by
  circuit_proof_start [main, Gadgets.ToBits.rangeCheck]
  obtain ⟨hy, hq, h⟩ := h_holds
  exact pos_math hk h_assumptions hy hq h

theorem completeness (k : ℕ) (hk : k ≤ 32) :
    GeneralFormalCircuit.Completeness (Input := Word) (Output := field) (F P) (main k hk) (fun x _ _ => x.Ok)
      (fun x y _ => Spec k x y) := by
  circuit_proof_start [main, Gadgets.ToBits.rangeCheck]
  obtain ⟨ey, eq⟩ := h_env
  have hl : input_lo.val < 2 ^ 32 := h_assumptions.1
  have hP := P_eq
  have pk : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hk
  have e1 : ZMod.val input_lo % 2 ^ 64 = ZMod.val input_lo := Nat.mod_eq_of_lt (by omega)
  have e2 : 2 ^ k % 2 ^ 64 = 2 ^ k := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2] at ey eq
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have vy : ZMod.val (env.get i₀) = ZMod.val input_lo % 2 ^ k := by
    rw [ey, ZMod.val_natCast_of_lt (by have := Nat.mod_lt (ZMod.val input_lo) hpos; omega)]
  have hdiv : ZMod.val input_lo / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hk]; exact hl
  have vq : ZMod.val (env.get (i₀ + 1)) = ZMod.val input_lo / 2 ^ k := by
    have h3 : 2 ^ (32 - k) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 32 k)
    rw [eq, ZMod.val_natCast_of_lt (by omega)]
  have hy : ZMod.val (env.get i₀) < 2 ^ k := by rw [vy]; exact Nat.mod_lt _ hpos
  have hq : ZMod.val (env.get (i₀ + 1)) < 2 ^ (32 - k) := by rw [vq]; exact hdiv
  have hc : input_lo - (env.get i₀ + ((2 ^ k : ℕ) : F P) * env.get (i₀ + 1)) = 0 := by
    rw [ey, eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val, sub_self]
  exact ⟨⟨hy, hq, hc⟩, pos_math hk h_assumptions hy hq hc⟩

/-- **A position below `2^k` from a limb word** (`k ≤ 32`): one output cell, 32 range bits. -/
def circuit (k : ℕ) (hk : k ≤ 32) : GeneralFormalCircuit (F P) Word field where
  main := main k hk
  elaborated := elaborated k hk
  Assumptions x _ := x.Ok
  Spec x y _ := Spec k x y
  ProverAssumptions x _ _ := x.Ok
  ProverSpec x y _ := Spec k x y
  soundness := soundness k hk
  completeness := completeness k hk

/-- The spec is FlashProve's position draw at that word. -/
theorem pos_drawPos {k : ℕ} {x : Word (F P)} {y : F P} (h : Spec k x y) (r : Fmt.Row) (c : ℕ)
    (hr : x.toU = r c) : (Fmt.drawPos k r c).1 = y.val := by
  rw [Draw.drawPos_eq, h, hr]

end FlashVerify.Transcript.Positions
