import FlashVerify.Blake2b.Chain
import FlashVerify.Blake2b.Bytes

/-!
# Every FlashProve hash as a chain of compressions

`formatHash_chain`: FlashProve's `Fmt.formatHash n t i start bytes`, for a 32-byte start and a message
`label n t i ++ bytes` of fewer than 2^64 bytes, is `Chain.salted_chain`'s chain: full blocks with
counters `128 (k + 1)`, then the last block with counter = size and the last-block flag; the first
chaining value is `IV` xor the parameter block (`h0_first`), salt = start[0:16], personalization =
start[16:32]. This covers the transcript's calls (number 162, 64 bytes), the leaves (174) and the
vertices (166).
-/

namespace FlashVerify.FormatChain
open Run.Blake2b
open FlashVerify.Chain

/-- The message that `formatHash` hashes. -/
def msg (n t i : Nat) (bytes : ByteArray) : ByteArray := Fmt.label n t i ++ bytes

/-- Its blocks. -/
def blk (n t i : Nat) (bytes : ByteArray) (j : Nat) : MessageBlock :=
  MessageBlock.ofBytesPlain (msg n t i bytes) (128 * j)

/-- The first chaining value for digest length `dlen` and a 32-byte start. -/
def h0 (dlen : Nat) (start : ByteArray) : ChainingValue :=
  (firstStateSaltedPlain dlen (start.extract 0 16) (start.extract 16 32)).h

theorem size_label (n t i : Nat) : (Fmt.label n t i).size = 16 := by
  simp [Fmt.label, Fmt.u64n, Fmt.u64, ByteArray.size]

/-- **Any `formatHash` is a chain of compressions with constant counters.** -/
theorem formatHash_chain (n t i : Nat) (start bytes : ByteArray) (hs : start.size = 32)
    (hlen : 16 + bytes.size < 2 ^ 64) :
    Fmt.formatHash n t i start bytes =
      (compress (st (full (blk n t i bytes) (h0 (Fmt.dlen n) start) ((16 + bytes.size - 1) / 128))
          (16 + bytes.size) true)
        (blk n t i bytes ((16 + bytes.size - 1) / 128))).h.bytes (Fmt.dlen n) := by
  have hfit : Fmt.fit 32 start = start := by
    unfold Fmt.fit
    rw [if_pos (by omega)]
    have e := ByteArray.extract_zero_size (b := start)
    rwa [hs] at e
  have hsize : (Fmt.label n t i ++ bytes).size = 16 + bytes.size := by
    rw [ByteArray.size_append, size_label]
  have hd : Fmt.dlen n = 32 ∨ Fmt.dlen n = 64 := by unfold Fmt.dlen; split <;> simp
  unfold Fmt.formatHash
  rw [hfit]
  unfold Fmt.blake2b
  rw [salted_chain _ _ _ _ (by omega) (by omega) (by rw [hsize]; omega) (by rw [hsize]; omega)]
  rw [hsize]
  rfl

section Cells
open FlashVerify.G (toU)
open FlashVerify.Bytes
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

/-- **The first chaining value from 32 start cells**: `IV` xor the parameter block's first word,
and the salt and personalization words read from the cells. -/
theorem h0_toBA (dlen : Nat) (c : Vector (F p) 32) (hc : AllBytes c) :
    h0 dlen (toBA c) =
      ⟨IV.h0 ^^^ parameterBlockFirstWord 0 dlen, IV.h1, IV.h2, IV.h3,
        IV.h4 ^^^ toU (wordAt c 0 (by norm_num)), IV.h5 ^^^ toU (wordAt c 8 (by norm_num)),
        IV.h6 ^^^ toU (wordAt c 16 (by norm_num)), IV.h7 ^^^ toU (wordAt c 24 (by norm_num))⟩ := by
  have hC := size_toBA c
  unfold h0 firstStateSaltedPlain initParam init0
  rw [load_extract _ 0 16 0 (by norm_num) (by omega), load_extract _ 0 16 8 (by norm_num) (by omega),
    load_extract _ 16 32 0 (by norm_num) (by omega), load_extract _ 16 32 8 (by norm_num) (by omega),
    load_toBA c hc 0 (by norm_num), load_toBA c hc 8 (by norm_num),
    load_toBA c hc 16 (by norm_num), load_toBA c hc 24 (by norm_num)]
  simp only [UInt64.xor_zero]

end Cells

end FlashVerify.FormatChain
