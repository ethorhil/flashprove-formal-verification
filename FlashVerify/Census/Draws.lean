import Johnson.G.DryProofSmall

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Census

/- These are written-round facts. The data/description bridge is a separate
obligation; no claim here equates a Python count to a verifier run. -/
theorem k8_written_count :
    (Johnson.G.dryProofFull.1.filter fun x =>
      VerifiableInference.Number.isSmall x.1.entry).length = 25 :=
  VerifiableInference.Number.Written.written_count

theorem k8_written_sorts :
    (Johnson.G.dryProofFull.1.filter fun x => x.1.entry.trits == 3083008).length = 12 ∧
    (Johnson.G.dryProofFull.1.filter fun x => x.1.entry.trits == 1311744).length = 12 ∧
    (Johnson.G.dryProofFull.1.filter fun x => x.1.entry.trits == 2649984).length = 1 :=
  VerifiableInference.Number.Written.written_sorts

theorem k8_written_shape {x : Fmt.Round × List Fmt.Stored}
    (hx : x ∈ Johnson.G.dryProofFull.1)
    (hs : VerifiableInference.Number.isSmall x.1.entry = true) :
    x.1.entry = { name := "RNG", trits := x.1.entry.trits } ∧ x.1.kind = .entries ∧
    x.1.items = [] ∧ x.1.opens = [] ∧ x.2 = [] ∧
    x.1.entry.trits ∈ [3083008, 1311744, 2649984] ∧ x.1.entry.trits % 128 = 0 :=
  VerifiableInference.Number.Written.written_shape hx hs

/- Arithmetic on the three pinned populations; this does not itself sum the
whole dry list. k8_written_sorts/shape supply its intended application. -/
theorem k8_word_arithmetic :
    12 * (3083008 / 32) + 12 * (1311744 / 32) + 2649984 / 32 = (1730844 : Nat) ∧
    64 * 1730844 = (110774016 : Nat) := by decide

end FlashVerify.Census
