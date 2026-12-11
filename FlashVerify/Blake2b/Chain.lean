import Run.Blake2b.SaltedPlain

/-!
# Salted BLAKE2b of any length as a chain of compressions

For a fixed circuit layout, every compression must have its counter and last-block flag as
constants. `salted_chain`: FlashProve's `blake2bSaltedPlain salt pers data outlen`, for
`0 < data.size < 2^64`, is `n = (data.size - 1) / 128` full-block compressions, block `k` with
counter `128 (k + 1)`, then one last compression with counter `data.size` and the last-block flag;
the digest is the first `outlen` bytes of its chaining value.
-/

namespace FlashVerify.Chain
open Run.Blake2b

/-- The all-ones last-block flag. -/
def ones : UInt64 := 0xffffffffffffffff

/-- The state in which a block is compressed: chaining value `h`, counter `t` (bytes so far, below
2^64), and the last-block flag. -/
def st (h : ChainingValue) (t : Nat) (last : Bool) : State :=
  ⟨h, UInt64.ofNat t, 0, if last then ones else 0, 0⟩

/-- The chaining value after `k` full blocks from `h0`. -/
def full (blk : Nat → MessageBlock) (h0 : ChainingValue) : Nat → ChainingValue
  | 0 => h0
  | k + 1 => (compress (st (full blk h0 k) (128 * (k + 1)) false) (blk k)).h

/-- `compress` changes only the chaining value. -/
theorem compress_eq (S : State) (m : MessageBlock) :
    compress S m = { S with h := (compress S m).h } := rfl

theorem compress_st (h : ChainingValue) (t : Nat) (last : Bool) (m : MessageBlock) :
    compress (st h t last) m = st (compress (st h t last) m).h t last := by
  rw [compress_eq]; rfl

/-- Moving the counter by `inc` from `t`, without overflow. -/
theorem incrementCounter_st (h : ChainingValue) (t inc : Nat) (hlt : t + inc < 2 ^ 64) :
    incrementCounter (st h t false) (UInt64.ofNat inc) = st h (t + inc) false := by
  have ht : t < 2 ^ 64 := by omega
  have hi : inc < 2 ^ 64 := by omega
  unfold incrementCounter st
  have e : UInt64.ofNat t + UInt64.ofNat inc = UInt64.ofNat (t + inc) := by
    rw [UInt64.ofNat_add]
  have nlt : ¬ (UInt64.ofNat (t + inc) < UInt64.ofNat inc) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hlt, UInt64.toNat_ofNat_of_lt' hi]
    omega
  simp only [e, nlt, if_false]
  rfl

/-- `updateBlocks` from block `i`, as the chain. -/
theorem updateBlocks_st (blk : Nat → MessageBlock) (h0 : ChainingValue) :
    ∀ (n i : Nat), 128 * (i + n) < 2 ^ 64 →
      updateBlocks blk n i (st (full blk h0 i) (128 * i) false) =
        st (full blk h0 (i + n)) (128 * (i + n)) false
  | 0, i, _ => rfl
  | n + 1, i, hlt => by
    simp only [updateBlocks]
    rw [show (128 : UInt64) = UInt64.ofNat 128 from rfl,
      incrementCounter_st _ _ _ (by omega), compress_st]
    have e : 128 * i + 128 = 128 * (i + 1) := by omega
    rw [e]
    change updateBlocks blk n (i + 1) (st (full blk h0 (i + 1)) (128 * (i + 1)) false) = _
    rw [updateBlocks_st blk h0 n (i + 1) (by omega)]
    rw [show i + 1 + n = i + (n + 1) by omega]

/-- The first state of a salted hash has counter 0 and no flag. -/
theorem first_st (outlen : Nat) (salt pers : ByteArray) :
    firstStateSaltedPlain outlen salt pers = st (firstStateSaltedPlain outlen salt pers).h 0 false :=
  rfl

/-- **Salted BLAKE2b as a chain of compressions with constant counters.** -/
theorem salted_chain (salt pers data : ByteArray) (outlen : Nat) (h1 : 0 < outlen)
    (h64 : outlen ≤ 64) (hd : 0 < data.size) (hs : data.size < 2 ^ 64) :
    blake2bSaltedPlain salt pers data outlen =
      (compress (st (full (fun j => MessageBlock.ofBytesPlain data (128 * j))
          (firstStateSaltedPlain outlen salt pers).h ((data.size - 1) / 128)) data.size true)
        (MessageBlock.ofBytesPlain data (128 * ((data.size - 1) / 128)))).h.bytes outlen := by
  unfold blake2bSaltedPlain stateSaltedPlain message finalBlock
  rw [if_neg (by omega)]
  dsimp only
  have hn : 128 * (0 + (data.size - 1) / 128) < 2 ^ 64 := by omega
  have hu : updateBlocks (fun j => MessageBlock.ofBytesPlain data (128 * j)) ((data.size - 1) / 128) 0
      (firstStateSaltedPlain outlen salt pers) =
      st (full (fun j => MessageBlock.ofBytesPlain data (128 * j))
        (firstStateSaltedPlain outlen salt pers).h ((data.size - 1) / 128))
        (128 * ((data.size - 1) / 128)) false := by
    have := updateBlocks_st (fun j => MessageBlock.ofBytesPlain data (128 * j))
      (firstStateSaltedPlain outlen salt pers).h ((data.size - 1) / 128) 0 hn
    simp only [Nat.zero_add, Nat.mul_zero] at this
    exact this
  rw [hu]
  have hlast : 128 * ((data.size - 1) / 128) + (data.size - 128 * ((data.size - 1) / 128)) =
      data.size := by omega
  rw [show (data.size - 128 * ((data.size - 1) / 128)).toUInt64 =
      UInt64.ofNat (data.size - 128 * ((data.size - 1) / 128)) from rfl,
    incrementCounter_st _ _ _ (by omega), hlast]
  rfl

end FlashVerify.Chain
