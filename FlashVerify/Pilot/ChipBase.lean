import FlashVerify.Narrow.Vertex
import FlashVerify.Contract.Compose
import FlashVerify.Transcript.Draws

/-!
# The hash-chip base ensemble (step 4 groundwork G2)

Every chunk ensemble needs the narrow BLAKE2b chips: the `bytes` and `byte_xor` lookups, the
`blake2b_g` chip (pulls both lookups), the `xor64` chip (pulls both lookups), and the `blake2b_f`
compression chip (pulls `xor64` and `blake2b_g`). Here they are one `SoundEnsemble` with all five
channels finished, for any public input. A lane adds its own lookup-style tables on top
(`addChannel`, `addTable`, `markFinished`), then its chunk kind's VM (`ChunkVm.Kind.vm`, with
`SoundEnsemble.addVm`).
-/

namespace FlashVerify.Pilot.ChipBase

open Air.Flat
open FlashVerify.Narrow
open FlashVerify.Draw (P)

theorem gName : (gComponent (p := P)).circuit.name = "blake2b_g" := rfl
theorem xName : (xComponent (p := P)).circuit.name = "xor64" := rfl
theorem fName : (fComponent (p := P)).circuit.name = "blake2b_f" := rfl

variable (PublicIO : TypeMap) [ProvableType PublicIO] (balance : Balance (F P))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- **The chips, all channels finished.** -/
def base : SoundEnsemble (F P) PublicIO balance :=
  SoundEnsemble.empty (F P) PublicIO balance
  |>.addLookup bytes
  |>.addLookup byteXor (by simp [circuit_norm, bytes, byteXor, gChannel, xChannel, fChannel]) (by simp [circuit_norm, bytes, byteXor, xChannel, fChannel])
  |>.addChannel gChannel.toRaw (by simp [circuit_norm, bytes, byteXor, gChannel, xChannel, fChannel])
  |>.addTable gComponent
    (fun c hc => by rcases NVertex.gRow_guar c hc with rfl | rfl <;> simp [circuit_norm])
    (fun c hc => by
      rw [show gComponent.circuit.channelsWithRequirements = [gChannel.toRaw] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      simp [circuit_norm, bytes, byteXor, gChannel, xChannel, fChannel])
    (by simp [circuit_norm, gName, bytes, byteXor, gChannel, xChannel, fChannel])
  |>.markFinished gChannel.toRaw
  |>.addChannel xChannel.toRaw (by simp [circuit_norm, bytes, byteXor, gChannel, xChannel, fChannel])
  |>.addTable xComponent
    (fun c hc => by rcases NVertex.xRow_guar c hc with rfl | rfl <;> simp [circuit_norm])
    (fun c hc => by
      rw [show xComponent.circuit.channelsWithRequirements = [xChannel.toRaw] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      simp [circuit_norm, bytes, byteXor, gChannel, xChannel, fChannel])
    (by simp [circuit_norm, gName, xName, bytes, byteXor, gChannel, xChannel, fChannel])
  |>.markFinished xChannel.toRaw
  |>.addChannel fChannel.toRaw (by simp [circuit_norm, bytes, byteXor, gChannel, xChannel, fChannel])
  |>.addTable fComponent
    (fun c hc => by rcases NVertex.fRow_guar c hc with rfl | rfl <;> simp [circuit_norm])
    (fun c hc => by
      rw [show fComponent.circuit.channelsWithRequirements = [fChannel.toRaw] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      simp [circuit_norm, bytes, byteXor, gChannel, xChannel, fChannel])
    (by simp [circuit_norm, gName, xName, fName, bytes, byteXor, gChannel, xChannel, fChannel])
  |>.markFinished fChannel.toRaw

/-- The base's finished channels: the five chip channels. -/
theorem base_finished :
    (base PublicIO balance).finished =
      [fChannel.toRaw, xChannel.toRaw, gChannel.toRaw, byteXor.channel.toRaw, bytes.channel.toRaw] := by
  rfl

theorem base_channels :
    (base PublicIO balance).channels =
      [fChannel.toRaw, xChannel.toRaw, gChannel.toRaw, byteXor.channel.toRaw, bytes.channel.toRaw] := by
  rfl

end FlashVerify.Pilot.ChipBase
