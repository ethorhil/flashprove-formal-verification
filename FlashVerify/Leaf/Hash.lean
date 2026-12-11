import FlashVerify.Narrow.WHash
import FlashVerify.Merkle.Grid
import Fmt.Rules1Laws

/-!
# The Merkle leaf hash as a narrow circuit

`Merkle.leafHash Fmt.formatHash sh start x (col, salt)` (FlashVerify/Merkle/Grid.lean, the body
of FlashProve's `leafV`) hashes, with number `leafNo sh.stored` (174 stored, 164 made in a run)
and digest length 32, the message `label ++ leafBytes col salt`
(FlashProve Fmt/Rules7.lean, R7.3): the label (2 words: number and place
`leafPlace tree W s8`, then the index `2^a + x`), the column (`W` words, `u64` each), a zero
fill of `fillLen W (8 s8)` bytes, and the salt. The fill is 0 or `128 - (16 + 8 W) % 128`, a
multiple of 8, and the salt has `8 s8` bytes, so **the whole message is word-aligned**: no byte
packing is needed (`fillLen_eq`, `leaf_msg`).

* `leaf_msg`: `label … ++ leafBytes col (wordsBA salt) = wordsBA (leafWords …)`.
* `Leaf.circuit sh W s8`: inputs `start` (4 words), the column (`W` words), the salt (`s8`
  words), the index word; it hashes `leafWords` with `Narrow.WHash` (4 `XPull`s, then one `FPull`
  per block) and returns the 4 digest words. Generic in `W` and `s8`.
  Spec: the output limbs are `Ok`, and for every `x` with `idx.value = 2^a + x`, the output
  bytes are `leafHash Fmt.formatHash sh start x (col, wordsBA salt)`. Sound for any witness,
  complete for `Ok` inputs.
-/

namespace FlashVerify.Leaf
open Run.Blake2b
open FlashVerify.Transcript.Call (wordsBA size_wordsBA wordsBA_append)

/-! ## A leaf's message as words -/

/-- The fill between `W` column words and a salt of `s8` words, in words. -/
def fw (W s8 : ℕ) : ℕ := Fmt.fillLen W (8 * s8) / 8

theorem fillLen_eq (W s8 : ℕ) : Fmt.fillLen W (8 * s8) = 8 * fw W s8 := by
  unfold fw Fmt.fillLen
  split <;> omega

/-- The leaf's first label word: number and place. -/
def lab0 (sh : Fmt.Shape) (W s8 : ℕ) : UInt64 :=
  UInt64.ofNat (Fmt.leafNo sh.stored + 65536 * Fmt.leafPlace sh.tree W s8)

/-- The words of a leaf's hashed message: label (2 words), column, fill, salt. -/
def leafWords (sh : Fmt.Shape) (idx : UInt64) (col : List UInt64) (salt : List UInt64) :
    List UInt64 :=
  [lab0 sh col.length salt.length, idx] ++ col ++ List.replicate (fw col.length salt.length) 0 ++
    salt

theorem colBytes_eq (col : List UInt64) : Fmt.colBytes col = wordsBA col := by
  unfold Fmt.colBytes
  induction col with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Fmt.cat_cons, ih]; rfl

theorem zeroBytes_eq (k : ℕ) : Fmt.zeroBytes (8 * k) = wordsBA (List.replicate k 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, wordsBA, ← ih]
    apply ByteArray.ext
    simp only [Fmt.zeroBytes, ByteArray.data_append, Fmt.u64]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_replicate, show 8 * (k + 1) = 8 + 8 * k by omega,
      List.replicate_add]
    rfl

theorem leaf_msg (sh : Fmt.Shape) (x : ℕ) (idx : UInt64) (hx : UInt64.ofNat (2 ^ sh.a + x) = idx)
    (col salt : List UInt64) :
    Fmt.label (Fmt.leafNo sh.stored)
        (Fmt.leafPlace sh.tree col.length ((wordsBA salt).size / 8)) (2 ^ sh.a + x) ++
      Fmt.leafBytes col (wordsBA salt) = wordsBA (leafWords sh idx col salt) := by
  have hs : (wordsBA salt).size / 8 = salt.length := by rw [size_wordsBA]; omega
  unfold Fmt.label Fmt.leafBytes Fmt.u64n leafWords lab0
  rw [hs, size_wordsBA, fillLen_eq, colBytes_eq, zeroBytes_eq, hx]
  simp only [wordsBA_append, wordsBA, ByteArray.append_assoc,
    List.cons_append, List.nil_append]

theorem bytes32_eq (c : ChainingValue) : c.bytes 32 = wordsBA [c.h0, c.h1, c.h2, c.h3] := by
  unfold ChainingValue.bytes ChainingValue.bytes64
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  simp only [data_store64]
  apply Array.toList_inj.mp
  have e0 : (ByteArray.emptyWithCapacity 64).data = #[] := rfl
  simp [wordsBA, Fmt.u64, long8, e0, ByteArray.data_append]


theorem dlen_leaf (sh : Fmt.Shape) : Fmt.dlen (Fmt.leafNo sh.stored) = 32 := by
  unfold Fmt.dlen Fmt.leafNo; split <;> rfl

/-! ## The circuit -/

section Circuit
open FlashVerify.Narrow
open FlashVerify.Transcript.Call (vec4_toList vec8_toList)
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-- A leaf's inputs: the start (4 words), the column (`W` words), the salt (`s8` words) and the
label's index word `2^a + x`. -/
structure Inputs (W s8 : ℕ) (F : Type) where
  start : Vector (Word F) 4
  col : Vector (Word F) W
  salt : Vector (Word F) s8
  idx : Word F
deriving ProvableStruct

/-- The number of hashed words. -/
abbrev L (W s8 : ℕ) : ℕ := 2 + W + fw W s8 + s8

theorem four_le_L (W s8 : ℕ) (hs : 2 ≤ s8) : 4 ≤ L W s8 := by unfold L; omega

/-- The hashed words as limb expressions: label, column, fill, salt. -/
def words (sh : Fmt.Shape) {W s8 : ℕ} (x : Var (Inputs W s8) (F p)) :
    Vector (Word (Expression (F p))) (L W s8) :=
  ((#v[constW (p := p) (lab0 sh W s8), x.idx] ++ x.col) ++
    Vector.replicate (fw W s8) (constW (p := p) 0)) ++ x.salt

@[reducible] def Output := ProvableVector Word 4

def main (sh : Fmt.Shape) (W s8 : ℕ) (x : Var (Inputs W s8) (F p)) :
    Circuit (F p) (Var Output (F p)) := do
  let o ← WHash.circuit (L W s8) 32 ⟨x.start, words sh x⟩
  return #v[o[0], o[1], o[2], o[3]]

instance elaborated (sh : Fmt.Shape) (W s8 : ℕ) :
    ElaboratedCircuit (F p) (Inputs W s8) Output (main sh W s8) := by
  elaborate_circuit

/-- **The leaf hash.** The four output words are `Ok`, and for every position `x` whose label
index `2^a + x` is the index word, they are, as bytes, the reader's leaf hash of the column and
salt (`Merkle.leafHash Fmt.formatHash`). -/
def Spec (sh : Fmt.Shape) {W s8 : ℕ} (x : Inputs W s8 (F p)) (o : Output (F p)) : Prop :=
  (∀ k : Fin 4, o[k].Ok) ∧
  ∀ xp : ℕ, x.idx.value = 2 ^ sh.a + xp →
    wordsBA (o.toList.map Word.toU) =
      Merkle.leafHash Fmt.formatHash sh (wordsBA (x.start.toList.map Word.toU)) xp
        (x.col.toList.map Word.toU, wordsBA (x.salt.toList.map Word.toU))

def Assumptions {W s8 : ℕ} (x : Inputs W s8 (F p)) : Prop :=
  (∀ k : Fin 4, x.start[k].Ok) ∧ (∀ k : Fin W, x.col[k].Ok) ∧ (∀ k : Fin s8, x.salt[k].Ok) ∧
    x.idx.Ok

/-- The leaf spec from the word hash's spec, on values. -/
theorem spec_of (sh : Fmt.Shape) {W s8 : ℕ} (h4 : 4 ≤ L W s8) (h64 : 8 * L W s8 < 2 ^ 64)
    (xv : Inputs W s8 (F p)) (wv : Vector (Word (F p)) (L W s8))
    (hwv : wv.toList.map Word.toU = leafWords sh xv.idx.toU (xv.col.toList.map Word.toU)
      (xv.salt.toList.map Word.toU))
    (o : Vector (Word (F p)) 8) (hS : WHash.Spec 32 ⟨xv.start, wv⟩ o) :
    Spec sh xv #v[o[0], o[1], o[2], o[3]] := by
  refine ⟨fun k => ?_, fun xp hv => ?_⟩
  · fin_cases k
    · exact hS.1 0
    · exact hS.1 1
    · exact hS.1 2
    · exact hS.1 3
  · have hw : Fmt.label (Fmt.leafNo sh.stored)
        (Fmt.leafPlace sh.tree (xv.col.toList.map Word.toU).length
          ((wordsBA (xv.salt.toList.map Word.toU)).size / 8)) (2 ^ sh.a + xp) ++
        Fmt.leafBytes (xv.col.toList.map Word.toU) (wordsBA (xv.salt.toList.map Word.toU)) =
        wordsBA ((⟨xv.start, wv⟩ : WHash.Inputs (L W s8) (F p)).w.toList.map Word.toU) := by
      have hx : UInt64.ofNat (2 ^ sh.a + xp) = xv.idx.toU := by rw [Word.toU, hv]
      rw [leaf_msg sh xp _ hx]
      exact congrArg wordsBA hwv.symm
    have hS' : WHash.Spec (Fmt.dlen (Fmt.leafNo sh.stored)) ⟨xv.start, wv⟩ o := by
      rw [dlen_leaf]; exact hS
    have e := WHash.spec_bytes hS' hw h4 h64
    rw [dlen_leaf] at e
    unfold Merkle.leafHash
    rw [← e, bytes32_eq]
    rfl

theorem eval_words (sh : Fmt.Shape) {W s8 : ℕ} (env : Environment (F p))
    (x : Var (Inputs W s8) (F p)) (colv : Vector (Word (F p)) W) (saltv : Vector (Word (F p)) s8)
    (ec : eval env x.col = colv) (es : eval env x.salt = saltv) :
    (eval env (words sh x)).toList.map Word.toU =
      leafWords sh (ProvableStruct.eval env x.idx).toU (colv.toList.map Word.toU)
        (saltv.toList.map Word.toU) := by
  rw [← ec, ← es, eval_vector, eval_vector, eval_vector]
  simp only [words, leafWords, Vector.map_append, Vector.toList_append,
    List.map_append, Vector.map_replicate, Vector.toList_replicate, List.map_replicate,
    List.length_map, Vector.length_toList, Vector.map_mk, List.map_toArray, List.map_cons,
    List.map_nil, Vector.toList_mk, Transcript.Call.toU_constW']
  rw [ProvableStruct.eval_eq_eval]

theorem eval_take4 (env : Environment (F p)) (v : Vector (Word (Expression (F p))) 8) :
    eval env (#v[v[0], v[1], v[2], v[3]] : Vector (Word (Expression (F p))) 4) =
      #v[(eval env v)[0], (eval env v)[1], (eval env v)[2], (eval env v)[3]] := by
  rw [eval_vector]
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, ← getElem_eval_vector]

theorem words_ok (sh : Fmt.Shape) {W s8 : ℕ} (env : Environment (F p))
    (x : Var (Inputs W s8) (F p)) (colv : Vector (Word (F p)) W) (saltv : Vector (Word (F p)) s8)
    (ec : eval env x.col = colv) (es : eval env x.salt = saltv)
    (hi : (ProvableStruct.eval env x.idx).Ok) (hc : ∀ k : Fin W, colv[k].Ok)
    (hs : ∀ k : Fin s8, saltv[k].Ok) : ∀ k : Fin (L W s8), (eval env (words sh x))[k].Ok := by
  have hall : ∀ w ∈ (eval env (words sh x)).toList, w.Ok := by
    have cok : ∀ c, (eval env (constW c : Word (Expression (F p))) : Word (F p)).Ok :=
      fun c => by rw [ProvableStruct.eval_eq_eval]; exact Transcript.Call.constW_ok env c
    rw [eval_vector]
    simp only [words, Vector.map_append, Vector.toList_append, List.mem_append,
      Vector.map_replicate, Vector.toList_replicate, List.mem_replicate, Vector.map_mk,
      List.map_toArray, List.map_cons, List.map_nil, Vector.toList_mk, List.mem_cons,
      List.not_mem_nil, or_false, ← eval_vector, ec, es]
    intro w hw
    rcases hw with (((rfl | rfl) | hw) | hw) | hw
    · exact cok _
    · rw [ProvableStruct.eval_eq_eval]; exact hi
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
      simp only [Vector.getElem_toList]
      exact hc ⟨q, by simpa using hq⟩
    · rw [hw.2]; exact cok _
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
      simp only [Vector.getElem_toList]
      exact hs ⟨q, by simpa using hq⟩
  intro k
  exact hall _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))

theorem soundness (sh : Fmt.Shape) (W s8 : ℕ) (h4 : 4 ≤ L W s8) (h64 : 8 * L W s8 < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F p) (main sh W s8) (fun _ _ => True)
      (fun x o _ => Spec sh x o) := by
  circuit_proof_start [main, WHash.circuit]
  obtain ⟨es, ec, esl, ei0, ei1⟩ := h_input
  have h0lt : 0 < Transcript.Call.nf (L W s8 - 4) + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, eval_take4] at h_holds ⊢
  have hidx : ProvableStruct.eval env
      ({ lo := input_var_idx_lo, hi := input_var_idx_hi } : Word (Expression (F p))) =
      ⟨input_idx_lo, input_idx_hi⟩ := by
    rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, ei0, ei1]
  have hw := eval_words sh env (x := ⟨input_var_start, input_var_col, input_var_salt,
    ⟨input_var_idx_lo, input_var_idx_hi⟩⟩) input_col input_salt ec esl
  rw [hidx] at hw
  exact spec_of sh h4 h64 ⟨input_start, input_col, input_salt, ⟨input_idx_lo, input_idx_hi⟩⟩ _ hw
    _ h_holds

theorem completeness (sh : Fmt.Shape) (W s8 : ℕ) (h4 : 4 ≤ L W s8) (h64 : 8 * L W s8 < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F p) (main sh W s8) (fun x _ _ => Assumptions x)
      (fun x o _ => Spec sh x o) := by
  circuit_proof_start [main, WHash.circuit, WHash.Assumptions, Assumptions]
  obtain ⟨es, ec, esl, ei0, ei1⟩ := h_input
  obtain ⟨os, oc, osl, oi⟩ := h_assumptions
  have h0lt : 0 < Transcript.Call.nf (L W s8 - 4) + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, eval_take4] at h_env ⊢
  have hidx : ProvableStruct.eval env.toEnvironment
      ({ lo := input_var_idx_lo, hi := input_var_idx_hi } : Word (Expression (F p))) =
      ⟨input_idx_lo, input_idx_hi⟩ := by
    rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, ei0, ei1]
  have hw := eval_words sh env.toEnvironment (x := ⟨input_var_start, input_var_col, input_var_salt,
    ⟨input_var_idx_lo, input_var_idx_hi⟩⟩) input_col input_salt ec esl
  rw [hidx] at hw
  have wok := words_ok sh env.toEnvironment (x := ⟨input_var_start, input_var_col, input_var_salt,
    ⟨input_var_idx_lo, input_var_idx_hi⟩⟩) input_col input_salt ec esl (by rw [hidx]; exact oi)
    oc osl
  have S := h_env ⟨os, wok⟩
  exact ⟨⟨os, wok⟩, spec_of sh h4 h64 ⟨input_start, input_col, input_salt,
    ⟨input_idx_lo, input_idx_hi⟩⟩ _ hw _ S⟩

/-- **The leaf hash** (`Merkle.leafHash Fmt.formatHash`) of a column of `W` words and a salt of
`s8` words: sound for any witness, complete for `Ok` inputs. -/
def circuit (sh : Fmt.Shape) (W s8 : ℕ) (h4 : 4 ≤ L W s8) (h64 : 8 * L W s8 < 2 ^ 64) :
    GeneralFormalCircuit (F p) (Inputs W s8) Output where
  main := main sh W s8
  elaborated := elaborated sh W s8
  Spec x o _ := Spec sh x o
  ProverAssumptions x _ _ := Assumptions x
  ProverSpec x o _ := Spec sh x o
  soundness := soundness sh W s8 h4 h64
  completeness := completeness sh W s8 h4 h64

end Circuit

end FlashVerify.Leaf
