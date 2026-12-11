import FlashVerify.Serial.FirstGen

/-!
# The arm's record `First.S` has an injective, self-delimiting serializer (4.7)

The instances are generated (`tools/gen_ser.lean` → `Serial/FirstGen.lean`, 118 types: the 117
`tools/count_state_types.lean` counts plus `OnBytes.Slot`, reached only through the alias
`OnBytes.MaskForm`). Every instance is `Ser.ofEquiv` with a kernel-checked left inverse, so these
facts are proved, not generated.
-/

namespace FlashVerify.Serial
open FlashVerify.Pilot

/-- The byte/cell-free form of an arm state: a list of numbers. -/
def encFirst (s : VerifiableInference.Desc.First.S) : List ℕ := Ser.enc s

/-- **`First.S`'s serializer is injective.** -/
theorem firstS_enc_inj : Function.Injective encFirst := Ser.enc_inj

/-- **It is self-delimiting**: what follows it is read back untouched. -/
theorem firstS_dec_enc (s : VerifiableInference.Desc.First.S) (rest : List ℕ) :
    Ser.dec (α := VerifiableInference.Desc.First.S) (encFirst s ++ rest) = some (s, rest) :=
  Ser.dec_enc s rest

/-- **Prefix-free** (an arm state can sit in front of other fields in a log line). -/
theorem firstS_enc_append_inj {s t : VerifiableInference.Desc.First.S} {r q : List ℕ}
    (h : encFirst s ++ r = encFirst t ++ q) : s = t ∧ r = q :=
  enc_append_inj h

end FlashVerify.Serial
