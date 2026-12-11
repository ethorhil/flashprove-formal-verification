import FlashVerify.Narrow.FPull
import FlashVerify.Blake2b.FormatChain
import Fmt.Rules5
import Fmt.Rules1Laws

/-!
# One transcript call (`Fmt.callW`, number 162) as a circuit

Call `j` of round `i` hashes `label 162 lab i ++ msg ++ tail kind w nonce j` with start `rho` to 64
bytes (`Fmt.call`). Everything is word-aligned: the label is 16 bytes, `msg` a multiple of 8 (by
`askOK`), the tail 16 bytes; the digest is 8 words. So the hashed message is a list of 64-bit words
(`callWords`) and no byte shuffling is needed.

* `wordsBA`: a list of words as bytes. `load_wordsBA`, `bytes64_eq`: reading and writing words.
* `call_chain`: `Fmt.call` is FlashProve's chain of compressions on the words (via
  `FormatChain.formatHash_chain`): `nf = (8 (n + 4) - 1) / 128` full blocks, then the last block.
* `Call.circuit n lab i kind w j`: for `n` message words, it takes `rho` (4 words), the message
  words and the nonce word; the first chaining value from `rho` (4 `XPull`s), then `nf + 1` `FPull`s
  (`Circuit.foldl`), with FlashProve's counters and last-block flag as constants. Its spec: the
  output words, as bytes, are `Fmt.call lab rho i msg kind w nonce j`, and all output limbs are
  below `2^32`. Soundness needs no assumption (only `8 n + 32 < 2^64`); completeness needs `Ok`
  inputs. `fold_chain` links the fold to `call_chain`; `spec_of` derives the spec from the 4 + `nf n
  + 1` sub-guarantees and is shared by soundness and completeness.
-/

namespace FlashVerify.Transcript.Call
open Run.Blake2b
open FlashVerify.Chain (st full ones)

/-! ## Words and bytes -/

/-- A list of words as bytes, each word little-endian (`Fmt.u64`). -/
def wordsBA : List UInt64 → ByteArray
  | [] => ByteArray.empty
  | a :: l => Fmt.u64 a ++ wordsBA l

theorem size_wordsBA (l : List UInt64) : (wordsBA l).size = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [wordsBA, ByteArray.size_append, Fmt.size_u64, ih, List.length_cons]
    omega

theorem wordsBA_append (l1 l2 : List UInt64) : wordsBA (l1 ++ l2) = wordsBA l1 ++ wordsBA l2 := by
  induction l1 with
  | nil => simp [wordsBA]
  | cons a l ih => simp [wordsBA, ih, ByteArray.append_assoc]

theorem byteOrZero_eq (a : ByteArray) (i : ℕ) : byteOrZero a i = (Fmt.byteAt a i).toUInt64 := by
  unfold byteOrZero Fmt.byteAt
  split <;> rfl

theorem load_eq_wordAt (a : ByteArray) (k : ℕ) : load64Plain a k = Fmt.wordAt a k := by
  unfold load64Plain Fmt.wordAt
  simp only [byteOrZero_eq, Nat.add_zero, UInt64.shiftLeft_zero]

theorem load_u64 (x : UInt64) : load64Plain (Fmt.u64 x) 0 = x := by
  rw [load_eq_wordAt, Fmt.wordAt_u64]

theorem load_wordsBA (l : List UInt64) (k : ℕ) : load64Plain (wordsBA l) (8 * k) = l.getD k 0 := by
  induction l generalizing k with
  | nil => exact Bytes.load_beyond _ _ (by simp [wordsBA])
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [wordsBA, Nat.mul_zero, List.getD_cons_zero]
      rw [Bytes.load_append_left _ _ 0 (by rw [Fmt.size_u64]), load_u64]
    | succ k =>
      simp only [wordsBA, List.getD_cons_succ]
      rw [show 8 * (k + 1) = (Fmt.u64 a).size + 8 * k by rw [Fmt.size_u64]; omega,
        Bytes.load_append_right, ih]

/-- Block `k` of a word list: words `16 k … 16 k + 15`, 0 beyond the end. -/
def blkOf (W : List UInt64) (k : ℕ) : MessageBlock :=
  ⟨W.getD (16 * k + 0) 0, W.getD (16 * k + 1) 0, W.getD (16 * k + 2) 0, W.getD (16 * k + 3) 0,
    W.getD (16 * k + 4) 0, W.getD (16 * k + 5) 0, W.getD (16 * k + 6) 0, W.getD (16 * k + 7) 0,
    W.getD (16 * k + 8) 0, W.getD (16 * k + 9) 0, W.getD (16 * k + 10) 0,
    W.getD (16 * k + 11) 0, W.getD (16 * k + 12) 0, W.getD (16 * k + 13) 0,
    W.getD (16 * k + 14) 0, W.getD (16 * k + 15) 0⟩

theorem ofBytesPlain_wordsBA (W : List UInt64) (k : ℕ) :
    MessageBlock.ofBytesPlain (wordsBA W) (128 * k) = blkOf W k := by
  unfold MessageBlock.ofBytesPlain blkOf
  have e : ∀ r, 128 * k + 8 * r = 8 * (16 * k + r) := fun r => by omega
  simp only [e, load_wordsBA]

theorem bytes64_eq (c : ChainingValue) :
    c.bytes 64 = wordsBA [c.h0, c.h1, c.h2, c.h3, c.h4, c.h5, c.h6, c.h7] := by
  unfold ChainingValue.bytes
  have hs : c.bytes64.size = 64 := size_bytes64 c
  rw [show (64 : ℕ) = c.bytes64.size from hs.symm, ByteArray.extract_zero_size]
  apply ByteArray.ext
  unfold ChainingValue.bytes64
  simp only [data_store64]
  apply Array.toList_inj.mp
  have e0 : (ByteArray.emptyWithCapacity 64).data = #[] := rfl
  simp [wordsBA, Fmt.u64, long8, e0, ByteArray.data_append]

/-! ## A call as a chain of compressions -/

/-- The words of call `j`'s hashed message: the label (2 words), the message, the tail (2 words). -/
def callWords (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (msg : List UInt64) (nonce : UInt64) :
    List UInt64 :=
  [UInt64.ofNat (162 + 65536 * lab), UInt64.ofNat i] ++ msg ++
    [UInt64.ofNat (kind.num + 2 ^ 8 * w + 2 ^ 16 * j), nonce]

theorem callBytes (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (msg : List UInt64) (nonce : UInt64) :
    Fmt.label 162 lab i ++ (wordsBA msg ++ Fmt.tail kind w nonce.toNat j) =
      wordsBA (callWords lab i kind w j msg nonce) := by
  unfold Fmt.label Fmt.tail Fmt.u64n callWords
  rw [wordsBA_append, wordsBA_append]
  simp only [wordsBA, UInt64.ofNat_toNat, ByteArray.append_assoc, ByteArray.append_empty]

/-- The first chaining value of a 64-byte hash with start `rho = [r0, r1, r2, r3]`. -/
def h0W (r0 r1 r2 r3 : UInt64) : ChainingValue :=
  ⟨IV.h0 ^^^ parameterBlockFirstWord 0 64, IV.h1, IV.h2, IV.h3, IV.h4 ^^^ r0, IV.h5 ^^^ r1,
    IV.h6 ^^^ r2, IV.h7 ^^^ r3⟩

theorem h0_eq (r0 r1 r2 r3 : UInt64) :
    FormatChain.h0 64 (wordsBA [r0, r1, r2, r3]) = h0W r0 r1 r2 r3 := by
  have hs : (wordsBA [r0, r1, r2, r3]).size = 32 := size_wordsBA _
  unfold FormatChain.h0 firstStateSaltedPlain initParam init0 h0W
  rw [Bytes.load_extract _ 0 16 0 (by norm_num) (by omega),
    Bytes.load_extract _ 0 16 8 (by norm_num) (by omega),
    Bytes.load_extract _ 16 32 0 (by norm_num) (by omega),
    Bytes.load_extract _ 16 32 8 (by norm_num) (by omega),
    show (0 + 0 : ℕ) = 8 * 0 from rfl, show (0 + 8 : ℕ) = 8 * 1 from rfl,
    show (16 + 0 : ℕ) = 8 * 2 from rfl, show (16 + 8 : ℕ) = 8 * 3 from rfl,
    load_wordsBA, load_wordsBA, load_wordsBA, load_wordsBA]
  simp only [UInt64.xor_zero, List.getD_cons_zero, List.getD_cons_succ]

/-- The number of full blocks of a call with `n` message words. -/
def nf (n : ℕ) : ℕ := (8 * (n + 4) - 1) / 128

/-- **A call is a chain of compressions on its words**: `nf n` full blocks with counters
`128 (k + 1)`, then the last block with counter `8 (n + 4)` and the last-block flag. -/
theorem call_chain (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (r0 r1 r2 r3 : UInt64)
    (msg : List UInt64) (nonce : UInt64) (hn : 8 * msg.length + 32 < 2 ^ 64) :
    Fmt.call lab (wordsBA [r0, r1, r2, r3]) i (wordsBA msg) kind w nonce.toNat j =
      (compress (st (full (blkOf (callWords lab i kind w j msg nonce)) (h0W r0 r1 r2 r3)
          (nf msg.length)) (8 * (msg.length + 4)) true)
        (blkOf (callWords lab i kind w j msg nonce) (nf msg.length))).h.bytes 64 := by
  have hsz : (wordsBA msg ++ Fmt.tail kind w nonce.toNat j).size = 8 * msg.length + 16 := by
    simp only [ByteArray.size_append, size_wordsBA, Fmt.tail, Fmt.u64n, Fmt.size_u64]
  change Fmt.formatHash 162 lab i _ _ = _
  rw [FormatChain.formatHash_chain _ _ _ _ _ (size_wordsBA _) (by rw [hsz]; omega), hsz,
    ← h0_eq, show Fmt.dlen 162 = 64 from rfl,
    show 16 + (8 * msg.length + 16) = 8 * (msg.length + 4) by omega]
  unfold FormatChain.blk FormatChain.msg
  rw [callBytes]
  simp only [ofBytesPlain_wordsBA]
  rfl

/-! ## The fold's counters, as values -/

/-- Block `k`'s counter: `128 (k + 1)` for a full block, the message size for the last. -/
def tK (n k : ℕ) : ℕ := if k < nf n then 128 * (k + 1) else 8 * (n + 4)

/-- Block `k`'s last-block flag. -/
def fK (n k : ℕ) : UInt64 := if k < nf n then 0 else ones

/-- Block `k`'s compression, from chaining value `h`. -/
def stepV (n : ℕ) (W : List UInt64) (k : ℕ) (h : ChainingValue) : ChainingValue :=
  (compress ⟨h, UInt64.ofNat (tK n k), 0, fK n k, 0⟩ (blkOf W k)).h

/-- **The fold's chain is FlashProve's chain.** If `out 0` is block 0's compression of `H` and each
`out (k + 1)` is block `k + 1`'s compression of `out k`, then `out (nf n)` is the last compression
of `call_chain`. -/
theorem fold_chain (n : ℕ) (W : List UInt64) (H : ChainingValue) (out : ℕ → ChainingValue)
    (h0 : out 0 = stepV n W 0 H)
    (hs : ∀ k, k + 1 < nf n + 1 → out (k + 1) = stepV n W (k + 1) (out k)) :
    out (nf n) = (compress (st (full (blkOf W) H (nf n)) (8 * (n + 4)) true) (blkOf W (nf n))).h := by
  have full_eq : ∀ k, k < nf n → out k = full (blkOf W) H (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [h0]
      unfold stepV tK fK full full
      rw [if_pos hk, if_pos hk]
      rfl
    | succ k ih =>
      intro hk
      rw [hs k (by omega), ih (by omega)]
      unfold stepV tK fK
      rw [if_pos hk, if_pos hk]
      rfl
  have hlast : ¬ nf n < nf n := Nat.lt_irrefl _
  cases h : nf n with
  | zero =>
    rw [h] at hlast
    rw [h0]
    unfold stepV tK fK
    rw [h, if_neg hlast, if_neg hlast]
    rfl
  | succ k =>
    rw [hs k (by omega), full_eq k (by omega)]
    unfold stepV tK fK
    rw [h, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]
    rfl

/-! ## The circuit -/

section Circuit
open FlashVerify.Narrow
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-- A call's inputs: the start `rho` (4 words), the `n` message words, the nonce word. -/
structure Inputs (n : ℕ) (F : Type) where
  rho : Vector (Word F) 4
  msg : Vector (Word F) n
  nonce : Word F
deriving ProvableStruct

/-- One block of the fold: its 16 words, its counter and its flag (as limb expressions). -/
structure Blk (F : Type) where
  m : Vector (Word F) 16
  t0 : Word F
  f0 : Word F

instance : Inhabited (Blk (Expression (F p))) :=
  ⟨⟨Vector.replicate 16 (constW 0), constW 0, constW 0⟩⟩

/-- The hashed message's words, as limb expressions. -/
def wordsV {n : ℕ} (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Var (Inputs n) (F p)) :
    List (Word (Expression (F p))) :=
  [constW (UInt64.ofNat (162 + 65536 * lab)), constW (UInt64.ofNat i)] ++ x.msg.toList ++
    [constW (UInt64.ofNat (kind.num + 2 ^ 8 * w + 2 ^ 16 * j)), x.nonce]

/-- The `nf n + 1` blocks with their counters and flags. -/
def blocks {n : ℕ} (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Var (Inputs n) (F p)) :
    Vector (Blk (Expression (F p))) (nf n + 1) :=
  Vector.ofFn fun k => ⟨Vector.ofFn fun r => (wordsV lab i kind w j x).getD (16 * k.val + r.val)
    (constW 0), constW (UInt64.ofNat (tK n k.val)), constW (fK n k.val)⟩

/-- The first chaining value's constant words. -/
def H0 : UInt64 := IV.h0 ^^^ parameterBlockFirstWord 0 64

def main (n : ℕ) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Var (Inputs n) (F p)) :
    Circuit (F p) (Var FPull.Output (F p)) := do
  let s0 ← XPull.circuit ⟨constW IV.h4, x.rho[0]⟩
  let s1 ← XPull.circuit ⟨constW IV.h5, x.rho[1]⟩
  let s2 ← XPull.circuit ⟨constW IV.h6, x.rho[2]⟩
  let s3 ← XPull.circuit ⟨constW IV.h7, x.rho[3]⟩
  Circuit.foldl (blocks lab i kind w j x)
    #v[constW H0, constW IV.h1, constW IV.h2, constW IV.h3, s0, s1, s2, s3]
    fun acc b => FPull.circuit ⟨acc, b.m, b.t0, constW 0, b.f0, constW 0⟩

instance elaborated (n : ℕ) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) :
    ElaboratedCircuit (F p) (Inputs n) FPull.Output (main n lab i kind w j) := by
  elaborate_circuit

def Spec {n : ℕ} (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Inputs n (F p))
    (o : FPull.Output (F p)) : Prop :=
  (∀ k : Fin 8, o[k].Ok) ∧
  wordsBA (o.toList.map Word.toU) = Fmt.call lab (wordsBA (x.rho.toList.map Word.toU)) i
    (wordsBA (x.msg.toList.map Word.toU)) kind w x.nonce.toU.toNat j

def Assumptions {n : ℕ} (x : Inputs n (F p)) : Prop :=
  (∀ k : Fin 4, x.rho[k].Ok) ∧ (∀ k : Fin n, x.msg[k].Ok) ∧ x.nonce.Ok

theorem eval_constW (env : Environment (F p)) (c : UInt64) :
    ProvableStruct.eval env (constW c) = GPull.splitV c := by
  simp [constW, GPull.splitV, circuit_norm, explicit_provable_type]

theorem toU_constW (env : Environment (F p)) (c : UInt64) :
    (ProvableStruct.eval env (constW c)).toU = c := by
  rw [eval_constW]; exact iv_toU c

theorem toU_constW' (env : Environment (F p)) (c : UInt64) :
    (eval env (constW c : Word (Expression (F p))) : Word (F p)).toU = c := by
  rw [ProvableStruct.eval_eq_eval, toU_constW]

theorem vec4_toList {α : Type} (v : Vector α 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem vec8_toList {α : Type} (v : Vector α 8) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem wordsV_toU {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv) :
    (wordsV lab i kind w j x).map (fun v => (ProvableStruct.eval env v).toU) =
      callWords lab i kind w j (msgv.toList.map Word.toU) (ProvableStruct.eval env x.nonce).toU := by
  have hmsg : x.msg.toList.map (fun v => (ProvableStruct.eval env v).toU) =
      msgv.toList.map Word.toU := by
    rw [← hm, eval_vector, Vector.toList_map, List.map_map]
    congr 1
    funext v
    simp only [Function.comp, ProvableStruct.eval_eq_eval]
  simp only [wordsV, callWords, List.map_append, List.map_cons, List.map_nil, toU_constW, hmsg]

theorem getD_toU (env : Environment (F p)) (L : List (Word (Expression (F p)))) (idx : ℕ) :
    (ProvableStruct.eval env (L.getD idx (constW 0))).toU =
      (L.map (fun v => (ProvableStruct.eval env v).toU)).getD idx 0 := by
  induction L generalizing idx with
  | nil => simp [toU_constW]
  | cons a L ih =>
    cases idx with
    | zero => simp only [List.getD_cons_zero, List.map_cons]
    | succ idx => simp only [List.getD_cons_succ, List.map_cons, ih]

theorem block_toU {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv)
    (k : ℕ) (hk : k < nf n + 1) (r : ℕ) (hr : r < 16) :
    (eval env (blocks lab i kind w j x)[k].m)[r].toU =
      (callWords lab i kind w j (msgv.toList.map Word.toU)
        (ProvableStruct.eval env x.nonce).toU).getD (16 * k + r) 0 := by
  rw [← getElem_eval_vector, ← wordsV_toU env lab i kind w j x msgv hm, ← getD_toU,
    ProvableStruct.eval_eq_eval]
  simp only [blocks, Vector.getElem_ofFn]

theorem blockW_eq {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv)
    (k : ℕ) (hk : k < nf n + 1) (h : Vector (Word (F p)) 8) (t0 t1 f0 f1 : Word (F p))
    (o : Vector (Word (F p)) 8) :
    blockW ⟨h, eval env (blocks lab i kind w j x)[k].m, t0, t1, f0, f1, o⟩ =
      blkOf (callWords lab i kind w j (msgv.toList.map Word.toU)
        (ProvableStruct.eval env x.nonce).toU) k := by
  simp only [blockW, blkOf, block_toU env lab i kind w j x msgv hm k hk]

theorem t0_toU {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (k : ℕ) (hk : k < nf n + 1) :
    (ProvableStruct.eval env (blocks lab i kind w j x)[k].t0).toU = UInt64.ofNat (tK n k) := by
  simp only [blocks, Vector.getElem_ofFn, toU_constW]

theorem f0_toU {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (k : ℕ) (hk : k < nf n + 1) :
    (ProvableStruct.eval env (blocks lab i kind w j x)[k].f0).toU = fK n k := by
  simp only [blocks, Vector.getElem_ofFn, toU_constW]

/-- One `FPull` guarantee in the fold, read as values: block `k`'s compression. -/
theorem step_of_fok {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv)
    (k : ℕ) (hk : k < nf n + 1) (hv o : Vector (Word (F p)) 8)
    (h : FOK (FPull.msg ⟨hv, eval env (blocks lab i kind w j x)[k].m,
      ProvableStruct.eval env (blocks lab i kind w j x)[k].t0, ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks lab i kind w j x)[k].f0,
      ProvableStruct.eval env (constW 0)⟩ o)) :
    (∀ r : Fin 8, o[r].Ok) ∧
      cvW o = stepV n (callWords lab i kind w j (msgv.toList.map Word.toU)
        (ProvableStruct.eval env x.nonce).toU) k (cvW hv) := by
  obtain ⟨-, -, -, -, -, -, ho, he⟩ := h
  refine ⟨ho, Eq.trans he ?_⟩
  unfold stepV
  show (compress ⟨cvW hv, (ProvableStruct.eval env (blocks lab i kind w j x)[k].t0).toU,
    (ProvableStruct.eval env (constW 0)).toU,
    (ProvableStruct.eval env (blocks lab i kind w j x)[k].f0).toU,
    (ProvableStruct.eval env (constW 0)).toU⟩
    (blockW ⟨hv, eval env (blocks lab i kind w j x)[k].m, _, _, _, _, o⟩)).h = _
  rw [t0_toU env lab i kind w j x k hk, f0_toU env lab i kind w j x k hk, toU_constW,
    blockW_eq env lab i kind w j x msgv hm k hk]

theorem wordsBA_cv (o : Vector (Word (F p)) 8) :
    wordsBA (o.toList.map Word.toU) = (cvW o).bytes 64 := by
  rw [vec8_toList, bytes64_eq]; rfl

theorem eval_wordVar (env : Environment (F p)) (a b : ℕ) :
    eval env ({ lo := var ⟨a⟩, hi := var ⟨b⟩ } : Word (Expression (F p))) =
      ⟨env.get a, env.get b⟩ := by
  rw [GPull.eval_wordE]; rfl

/-- The fold's first chaining value, from the four salt XORs. -/
theorem cv_init (env : Environment (F p)) (i₀ : ℕ) {z0 z1 z2 z3 : UInt64}
    (h0 : (⟨env.get i₀, env.get (i₀ + 1)⟩ : Word (F p)).toU = z0)
    (h1 : (⟨env.get (i₀ + 2), env.get (i₀ + 2 + 1)⟩ : Word (F p)).toU = z1)
    (h2 : (⟨env.get (i₀ + 2 + 2), env.get (i₀ + 2 + 2 + 1)⟩ : Word (F p)).toU = z2)
    (h3 : (⟨env.get (i₀ + 2 + 2 + 2), env.get (i₀ + 2 + 2 + 2 + 1)⟩ : Word (F p)).toU = z3) :
    cvW (eval env (#v[constW H0, constW IV.h1, constW IV.h2, constW IV.h3,
      { lo := var { index := i₀ }, hi := var { index := i₀ + 1 } },
      { lo := var { index := i₀ + 2 }, hi := var { index := i₀ + 2 + 1 } },
      { lo := var { index := i₀ + 2 + 2 }, hi := var { index := i₀ + 2 + 2 + 1 } },
      { lo := var { index := i₀ + 2 + 2 + 2 }, hi := var { index := i₀ + 2 + 2 + 2 + 1 } }] :
        Vector (Word (Expression (F p))) 8)) = ⟨H0, IV.h1, IV.h2, IV.h3, z0, z1, z2, z3⟩ := by
  rw [eval_vector]
  simp only [cvW, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, eval_wordVar,
    toU_constW', h0, h1, h2, h3]

/-- The fold's first chaining value as limb expressions: four constants, the four salt XORs. -/
def initV (i₀ : ℕ) : Vector (Word (Expression (F p))) 8 :=
  #v[constW H0, constW IV.h1, constW IV.h2, constW IV.h3,
    { lo := var { index := i₀ }, hi := var { index := i₀ + 1 } },
    { lo := var { index := i₀ + 2 }, hi := var { index := i₀ + 2 + 1 } },
    { lo := var { index := i₀ + 2 + 2 }, hi := var { index := i₀ + 2 + 2 + 1 } },
    { lo := var { index := i₀ + 2 + 2 + 2 }, hi := var { index := i₀ + 2 + 2 + 2 + 1 } }]

/-- The fold's output after block `k`. -/
abbrev outV (i₀ k : ℕ) : Vector (Word (Expression (F p))) 8 :=
  varFromOffset (ProvableVector Word 8) (i₀ + 2 + 2 + 2 + 2 + k * (8 * 2))

set_option maxHeartbeats 4000000 in
/-- **The call's spec from its sub-facts**: the four salt XOR guarantees and the `nf n + 1`
compression guarantees, wired as in `main`. -/
theorem spec_of {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (hn : 8 * n + 32 < 2 ^ 64) (i₀ : ℕ) (x : Var (Inputs n) (F p)) (xv : Inputs n (F p))
    (er : eval env x.rho = xv.rho) (em : eval env x.msg = xv.msg)
    (en : ProvableStruct.eval env x.nonce = xv.nonce)
    (X0 : XOK ⟨ProvableStruct.eval env (constW IV.h4), ProvableStruct.eval env x.rho[0],
      ⟨env.get i₀, env.get (i₀ + 1)⟩⟩)
    (X1 : XOK ⟨ProvableStruct.eval env (constW IV.h5), ProvableStruct.eval env x.rho[1],
      ⟨env.get (i₀ + 2), env.get (i₀ + 2 + 1)⟩⟩)
    (X2 : XOK ⟨ProvableStruct.eval env (constW IV.h6), ProvableStruct.eval env x.rho[2],
      ⟨env.get (i₀ + 2 + 2), env.get (i₀ + 2 + 2 + 1)⟩⟩)
    (X3 : XOK ⟨ProvableStruct.eval env (constW IV.h7), ProvableStruct.eval env x.rho[3],
      ⟨env.get (i₀ + 2 + 2 + 2), env.get (i₀ + 2 + 2 + 2 + 1)⟩⟩)
    (F0 : FOK (FPull.msg ⟨eval env (initV (p := p) i₀), eval env (blocks lab i kind w j x)[0].m,
      ProvableStruct.eval env (blocks lab i kind w j x)[0].t0, ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks lab i kind w j x)[0].f0, ProvableStruct.eval env (constW 0)⟩
      (eval env (varFromOffset (ProvableVector Word 8) (i₀ + 2 + 2 + 2 + 2) :
        Vector (Word (Expression (F p))) 8))))
    (FS : ∀ k (hk : k + 1 < nf n + 1), FOK (FPull.msg ⟨eval env (outV (p := p) i₀ k),
      eval env (blocks lab i kind w j x)[k + 1].m,
      ProvableStruct.eval env (blocks lab i kind w j x)[k + 1].t0,
      ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks lab i kind w j x)[k + 1].f0,
      ProvableStruct.eval env (constW 0)⟩ (eval env (outV (p := p) i₀ (k + 1))))) :
    Spec lab i kind w j xv (eval env (outV (p := p) i₀ (nf n))) := by
  have er' : ∀ k (hk : k < 4), ProvableStruct.eval env x.rho[k] = xv.rho[k] :=
    fun k hk => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, er]
  obtain ⟨-, -, -, u0⟩ := X0
  obtain ⟨-, -, -, u1⟩ := X1
  obtain ⟨-, -, -, u2⟩ := X2
  obtain ⟨-, -, -, u3⟩ := X3
  rw [er' 0 (by omega), toU_constW] at u0
  rw [er' 1 (by omega), toU_constW] at u1
  rw [er' 2 (by omega), toU_constW] at u2
  rw [er' 3 (by omega), toU_constW] at u3
  dsimp only at u0 u1 u2 u3
  have H := cv_init env i₀ u0 u1 u2 u3
  have s0 := step_of_fok env lab i kind w j _ xv.msg em 0 (by omega) _ _ F0
  rw [initV, H] at s0
  have sS := fun k hk => step_of_fok env lab i kind w j _ xv.msg em (k + 1) hk _ _ (FS k hk)
  simp only [en] at s0 sS
  have hchain := fold_chain n _ (h0W xv.rho[0].toU xv.rho[1].toU xv.rho[2].toU xv.rho[3].toU)
    (fun k => cvW (eval env (outV (p := p) i₀ k)))
    (by simp only [outV, Nat.zero_mul, Nat.add_zero]; exact s0.2) (fun k hk => (sS k hk).2)
  refine ⟨?_, ?_⟩
  · have okAll : ∀ k, k < nf n + 1 → ∀ r : Fin 8, (eval env (outV (p := p) i₀ k))[r].Ok := by
      intro k hk
      cases k with
      | zero => simpa only [outV, Nat.zero_mul, Nat.add_zero] using s0.1
      | succ k => exact (sS k hk).1
    exact okAll (nf n) (by omega)
  · rw [wordsBA_cv]
    simp only at hchain
    rw [hchain, vec4_toList]
    simp only [List.map_cons, List.map_nil]
    rw [call_chain lab i kind w j _ _ _ _ _ _
      (by simp only [List.length_map, Vector.length_toList]; omega)]
    simp only [List.length_map, Vector.length_toList]

set_option maxHeartbeats 4000000 in
theorem soundness (n : ℕ) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F p) (main n lab i kind w j) (fun _ _ => True)
      (fun x o _ => Spec lab i kind w j x o) := by
  circuit_proof_start [main, XPull.circuit, FPull.circuit, XPull.Spec, FPull.Spec]
  obtain ⟨er, em, en0, en1⟩ := h_input
  obtain ⟨X0, X1, X2, X3, F0, FS⟩ := h_holds
  have h0lt : 0 < nf n + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, Nat.add_sub_cancel]
  exact spec_of env lab i kind w j hn i₀ _ ⟨input_rho, input_msg, ⟨input_nonce_lo, input_nonce_hi⟩⟩
    er em (by rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, en0, en1]) X0 X1 X2 X3 F0 FS

theorem constW_ok (env : Environment (F p)) (c : UInt64) :
    (ProvableStruct.eval env (constW c)).Ok := by
  rw [eval_constW]; exact (GPull.splitV_ok c).1

theorem getD_ok (env : Environment (F p)) (L : List (Word (Expression (F p))))
    (h : ∀ v ∈ L, (ProvableStruct.eval env v).Ok) (idx : ℕ) :
    (ProvableStruct.eval env (L.getD idx (constW 0))).Ok := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : L[idx]? with
  | none => exact constW_ok env 0
  | some v => exact h v (List.mem_of_getElem? hv)

theorem blocks_ok {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (hm : ∀ k (hk : k < n), (ProvableStruct.eval env x.msg[k]).Ok)
    (hn : (ProvableStruct.eval env x.nonce).Ok) (k : ℕ) (hk : k < nf n + 1) :
    NRound.AllOk (eval env (blocks lab i kind w j x)[k].m) ∧
      (ProvableStruct.eval env (blocks lab i kind w j x)[k].t0).Ok ∧
      (ProvableStruct.eval env (blocks lab i kind w j x)[k].f0).Ok := by
  refine ⟨fun r => ?_, by simp only [blocks, Vector.getElem_ofFn]; exact constW_ok env _,
    by simp only [blocks, Vector.getElem_ofFn]; exact constW_ok env _⟩
  rw [Fin.getElem_fin, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  simp only [blocks, Vector.getElem_ofFn]
  apply getD_ok
  intro v hv
  simp only [wordsV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (hv | hv) | hv | hv
  · rcases hv with rfl | rfl <;> exact constW_ok env _
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
    simp only [Vector.getElem_toList]
    exact hm q (by simpa using hq)
  · exact hv ▸ constW_ok env _
  · exact hv ▸ hn

/-- The fold's output after block `k` has `Ok` limbs. -/
def OkAt (env : Environment (F p)) (i₀ k : ℕ) : Prop :=
  ∀ r : Fin 8, (eval env (outV (p := p) i₀ k))[r].Ok

theorem init_ok (env : Environment (F p)) (i₀ : ℕ)
    (h0 : (⟨env.get i₀, env.get (i₀ + 1)⟩ : Word (F p)).Ok)
    (h1 : (⟨env.get (i₀ + 2), env.get (i₀ + 2 + 1)⟩ : Word (F p)).Ok)
    (h2 : (⟨env.get (i₀ + 2 + 2), env.get (i₀ + 2 + 2 + 1)⟩ : Word (F p)).Ok)
    (h3 : (⟨env.get (i₀ + 2 + 2 + 2), env.get (i₀ + 2 + 2 + 2 + 1)⟩ : Word (F p)).Ok) :
    ∀ r : Fin 8, (eval env (initV (p := p) i₀))[r].Ok := by
  have c' : ∀ c, (eval env (constW c : Word (Expression (F p))) : Word (F p)).Ok :=
    fun c => by rw [ProvableStruct.eval_eq_eval]; exact constW_ok env c
  intro r
  rw [Fin.getElem_fin, ← getElem_eval_vector]
  fin_cases r
  · exact c' _
  · exact c' _
  · exact c' _
  · exact c' _
  · show (eval env (⟨var ⟨i₀⟩, var ⟨i₀ + 1⟩⟩ : Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h0
  · show (eval env (⟨var ⟨i₀ + 2⟩, var ⟨i₀ + 2 + 1⟩⟩ : Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h1
  · show (eval env (⟨var ⟨i₀ + 2 + 2⟩, var ⟨i₀ + 2 + 2 + 1⟩⟩ : Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h2
  · show (eval env (⟨var ⟨i₀ + 2 + 2 + 2⟩, var ⟨i₀ + 2 + 2 + 2 + 1⟩⟩ :
      Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h3

set_option maxHeartbeats 4000000 in
theorem completeness (n : ℕ) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F p) (main n lab i kind w j) (fun x _ _ => Assumptions x)
      (fun x o _ => Spec lab i kind w j x o) := by
  circuit_proof_start [main, XPull.circuit, FPull.circuit, XPull.Spec, FPull.Spec,
    FPull.Assumptions]
  obtain ⟨er, em, en0, en1⟩ := h_input
  obtain ⟨ho_rho, ho_msg, ho_n⟩ := h_assumptions
  obtain ⟨X0, X1, X2, X3, F0, FS⟩ := h_env
  have cok := constW_ok env.toEnvironment
  have er' : ∀ k (hk : k < 4), ProvableStruct.eval env.toEnvironment input_var_rho[k] =
      input_rho[k] :=
    fun k hk => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, er]
  have rok : ∀ k (hk : k < 4), (ProvableStruct.eval env.toEnvironment input_var_rho[k]).Ok :=
    fun k hk => by rw [er' k hk]; exact ho_rho ⟨k, hk⟩
  have mok : ∀ k (hk : k < n), (ProvableStruct.eval env.toEnvironment input_var_msg[k]).Ok :=
    fun k hk => by
      rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, em]; exact ho_msg ⟨k, hk⟩
  have hnon : ProvableStruct.eval env.toEnvironment
      ({ lo := input_var_nonce_lo, hi := input_var_nonce_hi } : Word (Expression (F p))) =
      ⟨input_nonce_lo, input_nonce_hi⟩ := by
    rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, en0, en1]
  have bok := blocks_ok env.toEnvironment lab i kind w j
    ⟨input_var_rho, input_var_msg, ⟨input_var_nonce_lo, input_var_nonce_hi⟩⟩ mok
    (by rw [hnon]; exact ho_n)
  have Y0 := X0 ⟨cok _, rok 0 (by omega)⟩
  have Y1 := X1 ⟨cok _, rok 1 (by omega)⟩
  have Y2 := X2 ⟨cok _, rok 2 (by omega)⟩
  have Y3 := X3 ⟨cok _, rok 3 (by omega)⟩
  have iok := init_ok env.toEnvironment i₀ Y0.2.2.1 Y1.2.2.1 Y2.2.2.1 Y3.2.2.1
  have G0 := F0 ⟨iok, (bok 0 (by omega)).1, (bok 0 (by omega)).2.1, cok 0,
    (bok 0 (by omega)).2.2, cok 0⟩
  have okO : ∀ k, k < nf n + 1 → OkAt env.toEnvironment i₀ k := by
    intro k
    induction k with
    | zero => intro _; simpa only [outV, Nat.zero_mul, Nat.add_zero] using G0.2.2.2.2.2.2.1
    | succ k ih =>
      intro hk
      exact (FS k hk ⟨ih (by omega), (bok (k + 1) hk).1, (bok (k + 1) hk).2.1, cok 0,
        (bok (k + 1) hk).2.2, cok 0⟩).2.2.2.2.2.2.1
  refine ⟨⟨⟨cok _, rok 0 (by omega)⟩, ⟨cok _, rok 1 (by omega)⟩, ⟨cok _, rok 2 (by omega)⟩,
    ⟨cok _, rok 3 (by omega)⟩, ⟨iok, (bok 0 (by omega)).1, (bok 0 (by omega)).2.1, cok 0,
    (bok 0 (by omega)).2.2, cok 0⟩, fun k hk => ⟨okO k (by omega), (bok (k + 1) hk).1,
      (bok (k + 1) hk).2.1, cok 0, (bok (k + 1) hk).2.2, cok 0⟩⟩, ?_⟩
  have h0lt : 0 < nf n + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, Nat.add_sub_cancel]
  exact spec_of env.toEnvironment lab i kind w j hn i₀ _
    ⟨input_rho, input_msg, ⟨input_nonce_lo, input_nonce_hi⟩⟩ er em hnon Y0 Y1 Y2 Y3 G0
    (fun k hk => FS k hk ⟨okO k (by omega), (bok (k + 1) hk).1, (bok (k + 1) hk).2.1, cok 0,
      (bok (k + 1) hk).2.2, cok 0⟩)

/-- **One transcript call** (`Fmt.call`, number 162) for `n` message words: sound for any witness
(the spec is FlashProve's call on the words' values), complete for `Ok` inputs. -/
def circuit (n : ℕ) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit (F p) (Inputs n) FPull.Output where
  main := main n lab i kind w j
  elaborated := elaborated n lab i kind w j
  Spec x o _ := Spec lab i kind w j x o
  ProverAssumptions x _ _ := Assumptions x
  ProverSpec x o _ := Spec lab i kind w j x o
  soundness := soundness n lab i kind w j hn
  completeness := completeness n lab i kind w j hn

end Circuit

end FlashVerify.Transcript.Call
