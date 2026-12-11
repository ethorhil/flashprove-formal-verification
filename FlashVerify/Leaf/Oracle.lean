import FlashVerify.Leaf.Hash
import Fmt.Rules23Laws

/-!
# The leaf hash over the verifier's oracle

As `Vertex.hDom_vertex` / `Vertex.spec_vertexW` do for vertices:

* `hDom_leaf`: a leaf's arguments are in `formatHash`'s domain (`Fmt.hDom`, numbers 174 and
  164): tree below `2^16` (and 0 when stored, number 174), `1 ≤ W < 2^24` column words, a salt of
  5 to 8 words (`saltLenOK`), an index `2^a + x < 2^63`, a 32-byte start, and the leaf's bytes
  (`leafOK`: the fill is zeros).
* `leafHash_oracle`: there, `Merkle.leafHash (Fmt.HO Fmt.oracle) = Merkle.leafHash Fmt.formatHash`
  (via `Fmt.HO_oracle`).
* `spec_oracle`: `Leaf.circuit`'s spec, read against `Merkle.leafHash (Fmt.HO Fmt.oracle)`.
-/

namespace FlashVerify.Leaf

theorem extract_mid (A B C : ByteArray) :
    ((A ++ B ++ C).extract A.size (A.size + B.size)).data = B.data := by
  rw [ByteArray.data_extract]
  simp only [ByteArray.data_append, ByteArray.size]
  rw [Array.extract_append, Array.extract_append]
  rw [Array.extract_empty_of_size_le_start (Nat.le_refl _)]
  simp

theorem size_colBytes (col : List UInt64) : (Fmt.colBytes col).size = 8 * col.length := by
  unfold Fmt.colBytes
  induction col with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, Fmt.cat_cons, ByteArray.size_append, ih, Fmt.size_u64, List.length_cons]
    omega

theorem size_zeroBytes (k : ℕ) : (Fmt.zeroBytes k).size = k := by
  simp [Fmt.zeroBytes, ByteArray.size]

/-- **A leaf's hash is in `formatHash`'s domain**: number 174 (stored, tree 0) or 164, a place
from a tree below `2^16`, `1 ≤ W < 2^24` column words and a salt of 5 to 8 words, an index below
`2^63`, a 32-byte start, and the leaf's bytes. -/
theorem hDom_leaf (sh : Fmt.Shape) (start : ByteArray) (x : ℕ) (col : List UInt64)
    (salt : ByteArray) (hs : start.size = 32) (hT : sh.tree < 2 ^ 16)
    (hT0 : sh.stored = true → sh.tree = 0) (hW1 : 1 ≤ col.length) (hW : col.length < 2 ^ 24)
    (hsl : Fmt.saltLenOK salt.size = true) (hx : 2 ^ sh.a + x < 2 ^ 63) :
    Fmt.hDom (Fmt.leafNo sh.stored) (Fmt.leafPlace sh.tree col.length (salt.size / 8))
      (2 ^ sh.a + x) start (Fmt.leafBytes col salt) = true := by
  simp only [Fmt.saltLenOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsl
  obtain ⟨⟨h8, h40⟩, h64⟩ := hsl
  have pT := Fmt.placeTree_leafPlace sh.tree col.length (salt.size / 8) hT
  have pW := Fmt.placeW_leafPlace sh.tree col.length (salt.size / 8) hT hW
  have pS := Fmt.placeS_leafPlace sh.tree col.length (salt.size / 8) hT hW
  have hlt := Fmt.leafPlace_lt sh.tree col.length (salt.size / 8) hT hW (by omega)
  have e8 : 8 * (salt.size / 8) = salt.size := by omega
  have hb : (Fmt.leafBytes col salt).size =
      8 * col.length + Fmt.leafFill col.length salt.size + salt.size := by
    unfold Fmt.leafBytes
    rw [ByteArray.size_append, ByteArray.size_append, size_colBytes, size_zeroBytes,
      Fmt.fillLen_eq]
  have hfill : Fmt.leafFill col.length salt.size ≤ 128 := by
    unfold Fmt.leafFill; split <;> omega
  have hz : ((Fmt.leafBytes col salt).extract (8 * col.length)
      (8 * col.length + Fmt.leafFill col.length salt.size)).data =
      (Fmt.zeroBytes (Fmt.leafFill col.length salt.size)).data := by
    have := extract_mid (Fmt.colBytes col) (Fmt.zeroBytes (Fmt.fillLen col.length salt.size)) salt
    rw [size_colBytes, size_zeroBytes, Fmt.fillLen_eq] at this
    exact this
  rw [ByteArray.data_extract] at hz
  cases hst : sh.stored
  · simp [Fmt.hDom, Fmt.leafNo, Fmt.isNumber, Fmt.numbers, Fmt.treeBound, Fmt.hasTree,
      Fmt.idxOK, Fmt.hasStart, Fmt.leafOK, Fmt.isLeaf, hs, pW, pS, e8, hb, hlt]
    exact ⟨⟨hx, by omega⟩, ⟨⟨hW1, by omega⟩, by omega⟩, hz⟩
  · have h0 := hT0 hst
    rw [h0] at pT pW pS hlt
    simp [Fmt.hDom, Fmt.leafNo, Fmt.isNumber, Fmt.numbers, Fmt.treeBound, Fmt.hasTree,
      Fmt.idxOK, Fmt.hasStart, Fmt.leafOK, Fmt.isLeaf, hs, pT, pW, pS, e8, hb, hlt, h0]
    exact ⟨⟨hx, by omega⟩, ⟨⟨hW1, by omega⟩, by omega⟩, hz⟩

/-- **The leaf hash over the oracle is `formatHash`** on the leaf's domain. -/
theorem leafHash_oracle (sh : Fmt.Shape) (start : ByteArray) (x : ℕ) (c : List UInt64 × ByteArray)
    (hs : start.size = 32) (hT : sh.tree < 2 ^ 16) (hT0 : sh.stored = true → sh.tree = 0)
    (hW1 : 1 ≤ c.1.length) (hW : c.1.length < 2 ^ 24) (hsl : Fmt.saltLenOK c.2.size = true)
    (hx : 2 ^ sh.a + x < 2 ^ 63) :
    Merkle.leafHash (Fmt.HO Fmt.oracle) sh start x c = Merkle.leafHash Fmt.formatHash sh start x c := by
  unfold Merkle.leafHash
  exact Fmt.HO_oracle _ _ _ _ _ (hDom_leaf sh start x c.1 c.2 hs hT hT0 hW1 hW hsl hx)


section Circuit
open FlashVerify.Narrow
open FlashVerify.Transcript.Call (wordsBA size_wordsBA)
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-- **The leaf circuit against FlashProve's verifier.** If `Leaf.circuit`'s spec holds, then on
the leaf's domain (tree below `2^16`, tree 0 if stored, `1 ≤ W < 2^24`, salt of 5 to 8 words,
index below `2^63`) its output bytes are the reader's leaf hash over the realised oracle,
`Merkle.leafHash (Fmt.HO Fmt.oracle)` (the body of `Fmt.leafV` in the verifier). -/
theorem spec_oracle (sh : Fmt.Shape) {W s8 : ℕ} {xv : Inputs W s8 (F p)} {o : Output (F p)}
    (h : Spec sh xv o) (hT : sh.tree < 2 ^ 16) (hT0 : sh.stored = true → sh.tree = 0)
    (hW1 : 1 ≤ W) (hW : W < 2 ^ 24) (hs5 : 5 ≤ s8) (hs8 : s8 ≤ 8) (xp : ℕ)
    (hv : xv.idx.value = 2 ^ sh.a + xp) (hx : 2 ^ sh.a + xp < 2 ^ 63) :
    wordsBA (o.toList.map Word.toU) =
      Merkle.leafHash (Fmt.HO Fmt.oracle) sh (wordsBA (xv.start.toList.map Word.toU)) xp
        (xv.col.toList.map Word.toU, wordsBA (xv.salt.toList.map Word.toU)) := by
  have hl : (xv.col.toList.map Word.toU).length = W := by simp
  have hsz : (wordsBA (xv.salt.toList.map Word.toU)).size = 8 * s8 := by
    rw [size_wordsBA]; simp
  rw [leafHash_oracle _ _ _ _ (by rw [size_wordsBA]; simp) hT hT0 (by rw [hl]; exact hW1)
    (by rw [hl]; exact hW) (by
      show Fmt.saltLenOK (wordsBA (xv.salt.toList.map Word.toU)).size = true
      rw [hsz]
      simp only [Fmt.saltLenOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega) hx]
  exact h.2 xp hv

end Circuit

end FlashVerify.Leaf
