import FlashVerify.Pilot.Ser

/-!
# Library instances the generated serializers need beyond `Pilot.Ser`, and prefix-freeness (4.7)
-/

namespace FlashVerify.Serial
open FlashVerify.Pilot

instance : Ser ByteArray := Ser.ofEquiv ByteArray.data ByteArray.mk (fun _ => rfl)

/-- **Every serializer is prefix-free**: two encodings followed by anything are equal only for equal
values and equal rests (so an encoded state can sit in front of other fields in a log line). -/
theorem enc_append_inj {α : Type} [Ser α] {a b : α} {r q : List ℕ}
    (h : Ser.enc a ++ r = Ser.enc b ++ q) : a = b ∧ r = q := by
  have ha := Ser.dec_enc a r
  rw [h, Ser.dec_enc b q] at ha
  have := Option.some.inj ha
  exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

end FlashVerify.Serial
