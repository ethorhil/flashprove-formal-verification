import Run.Blake2b.SaltedPlain

/-!
# Salted BLAKE2b of an 80-byte message is one compression

For `data.size = 80` (a Merkle vertex: a 16-byte label and two 32-byte digests), FlashProve's
`blake2bSaltedPlain salt pers data 32` compresses a single last block: counter 80, last-block flag
set, the 80 bytes zero-filled to 128.
-/

namespace FlashVerify.Salted80
open Run.Blake2b

/-- The state in which the one block is compressed. -/
def lastState (salt pers : ByteArray) : State :=
  { firstStateSaltedPlain 32 salt pers with t0 := 80, t1 := 0, f0 := 0xffffffffffffffff, f1 := 0 }

theorem salted80 (salt pers data : ByteArray) (hd : data.size = 80) :
    blake2bSaltedPlain salt pers data 32 =
      (compress (lastState salt pers) (MessageBlock.ofBytesPlain data 0)).h.bytes 32 := by
  unfold blake2bSaltedPlain stateSaltedPlain message
  simp only [hd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.mul_zero, updateBlocks, finalBlock,
    incrementCounter, setLastblock, if_neg (by decide : ¬(32 = 0 ∨ 32 > 64))]
  rfl

end FlashVerify.Salted80
