import FlashVerify.Round.Psc
import Johnson.Desc.Part.MaskedSumTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G0: the engine bridge (spec only, no circuit)

K3 and K5 hear through `Johnson/Desc/Part/MaskedSum4.lean` (`complete`/`valueAt`/`after`,
`powersFrom`, `hidingAt`); K4 through `OnBytes/K/Kc/Flat.lean` over `OnBytes.Psc`
(`Weight.complete`/`polyAt`/`claimAfter`, `Psc.powers`, `hidingWalk`) and `Model.powers`. The
gadgets are stated in the field (`Round.tw`); here the two engines are shown to read the same there,
so one gadget set serves both. Upstream proves the equations for any ring reading
(`MaskedSumTie`: `complete_read`, `after_read`, `powers_eq`, `hidingAt_read`); this file takes them
at the field reading `Model.Reading.gl` (whose `val` is `tw`, `gl_val`).

* `tw_complete`, `tw_round`: a round's completed polynomial and its value at the challenge;
* `tw_after`: the fold of the rounds;
* `powersFrom_eq` (`Psc.powers c x n = powersFrom x n c`), `tw_powersFrom` (member `b` reads
  `tw c · tw x ^ b`), `tw_modelPowers` (`Model.powers x n`, the `Fl` engine's batch);
* `tw_hidingAt`: the hiding polynomial's linear form and `P` (for G7, later).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.Round (tw tw_mul tw_one tw_zero)
open OnBytes (E zeroE oneE mulE)
open VerifiableInference.Desc.Part.MaskedSum (Var complete valueAt after powersFrom hidingAt asW)

theorem gl_val (a : E) : OnBytes.Model.Reading.gl.val a = tw a := rfl

/-- A `MaskedSum` round's completed polynomial reads as the `Psc` weight's. -/
theorem tw_complete (v : Var) (s : List E) (c : E) (hl : s.length + 1 = v.d) :
    (complete v s c).map tw = (v.weight.complete s c).map tw :=
  VerifiableInference.Desc.Part.MaskedSum.complete_read OnBytes.Model.Reading.gl v s c c hl rfl

/-- **One round, both engines**: `valueAt (complete v s c) r` reads as
`polyAt (v.weight.complete s c) r`. -/
theorem tw_round (v : Var) (s : List E) (c r : E) (hl : s.length + 1 = v.d) :
    tw (valueAt (complete v s c) r) = tw (OnBytes.Psc.polyAt (v.weight.complete s c) r) :=
  VerifiableInference.Desc.Part.MaskedSum.polyAt_congr OnBytes.Model.Reading.gl r _ _ (tw_complete v s c hl)

/-- **The rounds' fold, both engines.** -/
theorem tw_after (vs : List Var) (rs : List (List E × E)) (c : E)
    (hL : VerifiableInference.Desc.Part.MaskedSum.LensT vs rs) :
    tw (after vs rs c) = tw (OnBytes.Psc.claimAfter (vs.map Var.weight) rs c) :=
  VerifiableInference.Desc.Part.MaskedSum.after_read OnBytes.Model.Reading.gl vs rs c c hL rfl

/-! ## Powers -/

theorem powersFrom_eq (c x : E) (n : ℕ) : OnBytes.Psc.powers c x n = powersFrom x n c :=
  VerifiableInference.Desc.Part.MaskedSum.powers_eq c x n

/-- Member `b` of `powersFrom x n c`, read in the field. -/
theorem tw_powersFrom (x : E) : ∀ (n b : ℕ) (c : E), b < n →
    tw ((powersFrom x n c).getD b zeroE) = tw c * tw x ^ b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, c, _ => by simp [powersFrom]
  | n + 1, b + 1, c, h => by
    show tw ((powersFrom x n (mulE c x)).getD b zeroE) = _
    rw [tw_powersFrom x n b _ (by omega), tw_mul, pow_succ]
    ring

theorem modelLoop_size (x : E) : ∀ (n : ℕ) (c : E) (a : Array E),
    (OnBytes.Model.powersLoop x n c a).size = a.size + n
  | 0, _, _ => rfl
  | n + 1, c, a => by
    rw [OnBytes.Model.powersLoop, modelLoop_size x n, Array.size_push]
    omega

theorem modelLoop_old (x : E) : ∀ (n : ℕ) (c : E) (a : Array E) (j : ℕ), j < a.size →
    (OnBytes.Model.powersLoop x n c a).getD j zeroE = a.getD j zeroE
  | 0, _, _, _, _ => rfl
  | n + 1, c, a, j, h => by
    rw [OnBytes.Model.powersLoop, modelLoop_old x n _ _ j (by rw [Array.size_push]; omega)]
    simp [Array.getD, Array.getElem_push, h, Nat.lt_succ_of_lt h]

theorem modelLoop_val (x : E) : ∀ (n : ℕ) (c : E) (a : Array E) (i : ℕ), i < n →
    tw ((OnBytes.Model.powersLoop x n c a).getD (a.size + i) zeroE) = tw c * tw x ^ i
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, a, 0, _ => by
    rw [OnBytes.Model.powersLoop, Nat.add_zero, modelLoop_old x n _ _ a.size (by rw [Array.size_push]; omega)]
    simp [Array.getD]
  | n + 1, c, a, i + 1, h => by
    have e : a.size + (i + 1) = (a.push c).size + i := by rw [Array.size_push]; omega
    rw [OnBytes.Model.powersLoop, e, modelLoop_val x n _ _ i (by omega), tw_mul, pow_succ]
    ring

/-- **The `Fl` engine's batch powers** (`Model.powers x n`): member `b` reads `tw x ^ b`, the same
as `powersFrom x n 1` (`tw_powersFrom`). -/
theorem tw_modelPowers (x : E) (n b : ℕ) (hb : b < n) :
    tw ((OnBytes.Model.powers x n).getD b zeroE) = tw x ^ b := by
  have := modelLoop_val x n oneE (Array.emptyWithCapacity n) b hb
  have e0 : (Array.emptyWithCapacity n : Array E).size = 0 := rfl
  rw [e0, Nat.zero_add, tw_one, one_mul] at this
  exact this

theorem modelPowers_size (x : E) (n : ℕ) : (OnBytes.Model.powers x n).size = n := by
  have := modelLoop_size x n oneE (Array.emptyWithCapacity n)
  simpa using this

/-! ## The hiding polynomial (for G7) -/

/-- `hidingAt` and `Psc.hidingWalk` read the same. -/
theorem tw_hidingAt (l : List (Var × E)) :
    (hidingAt l).1.map tw = (OnBytes.Psc.hidingWalk (l.map asW)).1.map tw ∧
      tw (hidingAt l).2 = tw (OnBytes.Psc.hidingWalk (l.map asW)).2 :=
  VerifiableInference.Desc.Part.MaskedSum.hidingAt_read OnBytes.Model.Reading.gl l

end FlashVerify.Lane.Layers.HA
