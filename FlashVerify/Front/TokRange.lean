import FlashVerify.Tables.TokenClaim

/-!
# The front's token check: every public token below the vocabulary (4.4 front chunk)

The verifier's instance test `buildOk` is, at the stored shape, "every prompt, output and further
token is below `V`" (`Front.buildOk_stored`, Q3). The front chunk checks it on the prompt and output
cells it reads through its public view; the further tokens `aux` are checked by the chunk that reads
them (lead, status 4b2f5d3).

* `LtV nb V`: one cell below `V`, as `Tables.Tok.tokMain` does it: the cell and `V − 1 − w` both
  below `2^nb` (`ToBits.rangeCheck`), so `w < V` (`Tok.lt_of_range`). Needs `1 ≤ V ≤ 2^nb` and
  `2^(nb+1) < P`.
* **`AllLtV nb V k`**: every cell of a vector of `k` cells below `V`.
-/

namespace FlashVerify.Front.TokRange

open FlashVerify.E3
open FlashVerify.Tables.Tok (two_pow_lt lt_of_range)

instance : Fact (P > 2) := ⟨by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num⟩

variable (nb V : ℕ) (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb) (hn2 : 2 ^ (nb + 1) < P)

/-- One cell and `V − 1` minus it, both below `2^nb`. -/
def ltMain (w : Expression (F P)) : Circuit (F P) Unit := do
  Gadgets.ToBits.rangeCheck nb (two_pow_lt hn2) w
  Gadgets.ToBits.rangeCheck nb (two_pow_lt hn2) (Expression.const ((V - 1 : ℕ) : F P) - w)

include hV1 hVn in
/-- **One cell below `V`.** -/
def LtV : FormalAssertion (F P) field where
  main := ltMain nb V hn2
  Spec w := w.val < V
  soundness := by
    circuit_proof_start [ltMain, Gadgets.ToBits.rangeCheck]
    obtain ⟨hw, hd⟩ := h_holds
    exact lt_of_range hV1 hVn hn2 _ hw hd
  completeness := by
    circuit_proof_start [ltMain, Gadgets.ToBits.rangeCheck]
    have hp := two_pow_lt hn2
    refine ⟨by omega, ?_⟩
    have e : ((V - 1 : ℕ) : F P) - input = ((V - 1 - input.val : ℕ) : F P) := by
      rw [Nat.cast_sub (show input.val ≤ V - 1 by omega), ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Every cell of the vector, below `V`. -/
def allMain (k : ℕ) (x : Var (fields k) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach x fun w => LtV nb V hV1 hVn hn2 w

include hV1 hVn in
/-- **Every cell below `V`.** -/
def AllLtV (k : ℕ) : FormalAssertion (F P) (fields k) where
  main := allMain nb V hV1 hVn hn2 k
  Spec x := ∀ i : Fin k, x[i].val < V
  soundness := by
    circuit_proof_start [allMain, LtV]
    intro i
    have h := h_holds i
    rw [← h_input]
    simpa [circuit_norm] using h
  completeness := by
    circuit_proof_start [allMain, LtV]
    intro i
    have h := h_spec i
    rw [← h_input] at h
    simpa [circuit_norm] using h

end FlashVerify.Front.TokRange
