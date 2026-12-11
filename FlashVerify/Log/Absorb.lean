import FlashVerify.Narrow.Vertex
import FlashVerify.Narrow.WHash
import FlashVerify.Leaf.Hash
import FlashVerify.Transcript.Draws
import FlashVerify.Contract.Statement
import FlashVerify.Contract.State

/-!
# Step 4.3: the side-log *absorb* gadget (docs/contract.md section 14.1)

A side log absorbs blocks of 10 cells: the new digest is `stateHash (prev ++ blockBytes)` with
`prev` the 32-byte digest and `blockBytes` the cells in canonical bytes (each cell's `ZMod.val`,
8 little-endian bytes: `Contract.Ledger.stateBytesCanon`'s format). That is `Compose.logStep` of
4.1's section 14 (`logStep prev blk := stateHash (prev ++ blk)`). The input is 16 + 32 + 80 = 128
bytes: **one compression**.

* `absorb_value`: `stateHash (prev ++ cells)` is one `compress` of the label, the digest's four
  words and the ten cells' words, from the zero start (via `WHash.formatHash_words`).
* `CellWord`: a cell to its canonical word — eight witnessed bytes, range-checked through `bytes`,
  packed to limbs, and `Draws.DrawL` (the word is below `P` and equals the cell). Spec:
  `w.Ok ∧ w.toU.toNat = c.val`. Field-specific (portability rule): it is the canonical-word gadget.
* `Absorb`: ten `CellWord`s and one `blake2b_f` pull (`FPull`). Spec: the output's four words are
  `Ok` and spell `stateHash (prev ++ cellBytes blk)`. Sound with no assumption (the digest words'
  `Ok` comes with the `blake2b_f` guarantee).

The digest is carried as four limb words (8 cells), not 32 byte cells: any injective cell form
serves the cut hash, and words are what the compression chip takes.
-/

namespace FlashVerify.Log


open FlashVerify.Narrow
open FlashVerify.Transcript.Call (wordsBA wordsBA_append blkOf)
open Run.Blake2b (IV compress ChainingValue)
open FlashVerify.Chain (st full ones)

/-! ## 1. The value lemma -/

theorem foldl_append_acc (acc : ByteArray) : ∀ l : List ByteArray,
    l.foldl (· ++ ·) acc = acc ++ l.foldl (· ++ ·) ByteArray.empty
  | [] => by simp
  | b :: l => by
    simp only [List.foldl_cons]
    rw [foldl_append_acc (acc ++ b) l, foldl_append_acc (ByteArray.empty ++ b) l,
      ByteArray.empty_append, ByteArray.append_assoc]

theorem cat_cons (a : ByteArray) (l : List ByteArray) : Fmt.cat (a :: l) = a ++ Fmt.cat l := by
  unfold Fmt.cat
  rw [List.foldl_cons, foldl_append_acc, ByteArray.empty_append]

/-- The cells of a block in canonical bytes. -/
def cellBytes (cs : List ℕ) : ByteArray := Fmt.cat (cs.map Fmt.u64n)

theorem cellBytes_words : ∀ cs : List ℕ, cellBytes cs = wordsBA (cs.map UInt64.ofNat)
  | [] => rfl
  | c :: cs => by
    unfold cellBytes at *
    rw [List.map_cons, cat_cons, List.map_cons]
    show Fmt.u64n c ++ _ = Fmt.u64 (UInt64.ofNat c) ++ wordsBA _
    rw [show Fmt.cat (cs.map Fmt.u64n) = cellBytes cs from rfl, cellBytes_words cs]
    rfl

/-- The message words of one absorb: label, digest, cells. -/
def absWords (pw : List UInt64) (cs : List ℕ) : List UInt64 := [255, 0] ++ pw ++ cs.map UInt64.ofNat

/-- **One absorb is one compression.** -/
theorem absorb_value (pw : List UInt64) (hp : pw.length = 4) (cs : List ℕ) (hc : cs.length = 10) :
    Contract.stateHash (wordsBA pw ++ cellBytes cs) =
      (compress (st (WHash.h0W 32 0 0 0 0) 128 true) (blkOf (absWords pw cs) 0)).h.bytes 32 := by
  unfold Contract.stateHash Contract.cutLabel
  rw [show Fmt.zeroBytes 32 = wordsBA [0, 0, 0, 0] from Leaf.zeroBytes_eq 4]
  have hw : Fmt.label 255 0 0 ++ (wordsBA pw ++ cellBytes cs) = wordsBA (absWords pw cs) := by
    rw [cellBytes_words, absWords, wordsBA_append, wordsBA_append]
    rfl
  rw [WHash.formatHash_words 255 0 0 0 0 0 0 _ (absWords pw cs) hw
    (by simp [absWords, hp, hc]) (by simp [absWords, hp, hc])]
  simp only [List.replicate, absWords, List.length_append, List.length_cons, List.length_nil, hp,
    List.length_map, hc]
  rfl

/-! ## 2. A cell as its canonical word -/

open FlashVerify.Draw (P P_eq)
open Witgen

namespace CellWord

/-- The eight bytes of a cell's value, as witness expressions. -/
def bytesE (c : Expression (F P)) : U64 (FExpr (F P)) :=
  ⟨DWord.byteE (.val (.expr c)) 0, DWord.byteE (.val (.expr c)) 1, DWord.byteE (.val (.expr c)) 2,
    DWord.byteE (.val (.expr c)) 3, DWord.byteE (.val (.expr c)) 4, DWord.byteE (.val (.expr c)) 5,
    DWord.byteE (.val (.expr c)) 6, DWord.byteE (.val (.expr c)) 7⟩

def main (c : Expression (F P)) : Circuit (F P) (Var Word (F P)) := do
  let d ← witness (bytesE c)
  checkNormalized d
  let y ← Transcript.Draws.DrawL (pack d)
  assertZero (y - c)
  return pack d

instance elaborated : ElaboratedCircuit (F P) field Word main := by
  elaborate_circuit

theorem eval_bytesE (env : ProverEnvironment (F P)) (c : Expression (F P)) :
    Witgen.eval { env := env } (bytesE c) =
      U64.fromUInt64 (UInt64.ofNat (ZMod.val (Expression.eval env.toEnvironment c))) := by
  have h : ∀ k (hk : k < 8), FExpr.eval { env := env } (DWord.byteE (.val (.expr c)) k) =
      (((UInt64.ofNat (FiniteField.val (Expression.eval env.toEnvironment c))).toNat / 256 ^ k % 256
        : ℕ) : F P) := fun k hk => DWord.byte_eval _ k hk
  simp only [bytesE, circuit_norm, explicit_provable_type]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  simp only [U64.fromUInt64, U64.decomposeNat, UInt64.toFin_val, pow_zero, pow_one, Nat.div_one]
  rfl

/-- The word is the cell's canonical word. -/
def Spec (c : F P) (w : Word (F P)) : Prop := w.Ok ∧ w.toU.toNat = c.val

theorem soundness : GeneralFormalCircuit.Soundness (Input := field) (Output := Word) (F P) main
    (fun _ _ => True) (fun c w _ => Spec c w) := by
  circuit_proof_start [main, checkNormalized, Transcript.Draws.DrawL, Transcript.Draws.DrawLSpec]
  obtain ⟨hn, hd, hz⟩ := h_holds
  rw [eval_pack] at hd hz ⊢
  have hok := (packV_ok hn).1
  obtain ⟨_, hv⟩ := hd hok
  rw [sub_eq_zero.mp hz] at hv
  exact ⟨hok, hv.symm⟩

theorem completeness : GeneralFormalCircuit.Completeness (Input := field) (Output := Word) (F P) main
    (fun _ _ _ => True) (fun c w _ => Spec c w) := by
  circuit_proof_start [main, checkNormalized, Transcript.Draws.DrawL, Transcript.Draws.DrawLSpec]
  obtain ⟨hd, hdraw⟩ := h_env
  rw [eval_pack] at hdraw ⊢
  rw [eval_bytesE, h_input] at hd
  generalize (Eval.eval env.toEnvironment (varFromOffset U64 i₀ : U64 (Expression (F P))) :
    U64 (F P)) = D at hd hdraw ⊢
  have hn : D.Normalized := hd ▸ U64.fromUInt64_normalized _
  obtain ⟨hok, htoU⟩ := packV_ok hn
  have hval : (packV D).toU.toNat = input.val := by
    rw [htoU, G.toU_toNat hn, hd, U64.value_fromUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt input) (by rw [P_eq]; norm_num))
  have hlt := hval ▸ ZMod.val_lt input
  have e := (hdraw ⟨hok, hlt⟩).2.2
  have heq := ZMod.val_injective _ (e.trans hval)
  exact ⟨⟨hn, ⟨hok, hlt⟩, by rw [heq, sub_self]⟩, hok, hval⟩

/-- **A cell as its canonical word**: 8 byte cells (range-checked), one inverse cell. -/
def circuit : GeneralFormalCircuit (F P) field Word where
  main := main
  elaborated := elaborated
  Spec c w _ := Spec c w
  ProverAssumptions _ _ _ := True
  ProverSpec c w _ := Spec c w
  soundness := soundness
  completeness := completeness

end CellWord

/-! ## 3. The absorb row piece: ten cells and one compression -/

namespace Absorb

open FlashVerify.Narrow.GPull (splitV)

structure In (F : Type) where
  prev : Vector (Word F) 4
  blk : Vector F 10
deriving ProvableStruct

/-- The compression's inputs: chaining value `h0W 32 0 0 0 0` (the zero start), block
`255, 0, prev, w`, counter 128, last-block flag. -/
def fIn (prev : Vector (Word (Expression (F P))) 4) (w : Vector (Word (Expression (F P))) 10) :
    Var FPull.Inputs (F P) :=
  ⟨#v[constW (WHash.H0 32), constW IV.h1, constW IV.h2, constW IV.h3, constW IV.h4, constW IV.h5,
      constW IV.h6, constW IV.h7],
    #v[constW 255, constW 0, prev[0], prev[1], prev[2], prev[3], w[0], w[1], w[2], w[3], w[4], w[5],
      w[6], w[7], w[8], w[9]],
    constW 128, constW 0, constW ones, constW 0⟩

def fInV (prev : Vector (Word (F P)) 4) (w : Vector (Word (F P)) 10) : FPull.Inputs (F P) :=
  ⟨#v[splitV (WHash.H0 32), splitV IV.h1, splitV IV.h2, splitV IV.h3, splitV IV.h4, splitV IV.h5,
      splitV IV.h6, splitV IV.h7],
    #v[splitV 255, splitV 0, prev[0], prev[1], prev[2], prev[3], w[0], w[1], w[2], w[3], w[4], w[5],
      w[6], w[7], w[8], w[9]],
    splitV 128, splitV 0, splitV ones, splitV 0⟩

def main (i : Var In (F P)) : Circuit (F P) (Var (ProvableVector Word 4) (F P)) := do
  let w0 ← CellWord.circuit i.blk[0]
  let w1 ← CellWord.circuit i.blk[1]
  let w2 ← CellWord.circuit i.blk[2]
  let w3 ← CellWord.circuit i.blk[3]
  let w4 ← CellWord.circuit i.blk[4]
  let w5 ← CellWord.circuit i.blk[5]
  let w6 ← CellWord.circuit i.blk[6]
  let w7 ← CellWord.circuit i.blk[7]
  let w8 ← CellWord.circuit i.blk[8]
  let w9 ← CellWord.circuit i.blk[9]
  let o ← FPull.circuit (fIn i.prev #v[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9])
  return #v[o.get 0, o.get 1, o.get 2, o.get 3]

set_option maxHeartbeats 4000000 in
instance elaborated : ElaboratedCircuit (F P) In (ProvableVector Word 4) main := by
  elaborate_circuit

/-- **The absorb's spec**: the four output words are `Ok` and spell
`stateHash (prev ++ cellBytes blk)` (`Compose.logStep prev (cellBytes blk)`). -/
def Spec (i : In (F P)) (o : Vector (Word (F P)) 4) : Prop :=
  (∀ k : Fin 4, o[k].Ok) ∧
    wordsBA (o.toList.map Word.toU) =
      Contract.stateHash (wordsBA (i.prev.toList.map Word.toU) ++ cellBytes (i.blk.toList.map ZMod.val))

theorem toList4 {α : Type} (v : Vector α 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [_, _, _, _], _ => rfl

theorem toList10 {α : Type} (v : Vector α 10) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9]] := by
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _], _ => rfl

theorem toU_of_spec {c : F P} {w : Word (F P)} (h : CellWord.Spec c w) :
    w.toU = UInt64.ofNat c.val := by
  apply UInt64.toNat_inj.mp
  rw [h.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  exact lt_trans (ZMod.val_lt c) (by rw [P_eq]; norm_num)

/-- **The absorb's facts on values give its spec.** -/
theorem achain (prev : Vector (Word (F P)) 4) (blk : Vector (F P) 10) (w : Vector (Word (F P)) 10)
    (hw : ∀ j : Fin 10, CellWord.Spec blk[j] w[j]) (O : Vector (Word (F P)) 8)
    (hF : FOK (FPull.msg (fInV prev w) O)) : Spec ⟨prev, blk⟩ #v[O[0], O[1], O[2], O[3]] := by
  obtain ⟨-, -, -, -, -, -, hOk, E⟩ := hF
  have t : ∀ j : Fin 10, w[j].toU = UInt64.ofNat blk[j].val := fun j => toU_of_spec (hw j)
  have hs : stateW (FPull.msg (fInV prev w) O) = st (WHash.h0W 32 0 0 0 0) 128 true := by
    simp only [stateW, FPull.msg, fInV, st, WHash.h0W, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, iv_toU, UInt64.xor_zero, if_true]
    rfl
  have hb : blockW (FPull.msg (fInV prev w) O) =
      blkOf (absWords (prev.toList.map Word.toU) (blk.toList.map ZMod.val)) 0 := by
    rw [toList4 prev, toList10 blk]
    simp only [blockW, FPull.msg, fInV, blkOf, absWords, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, iv_toU, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp only [show w[0].toU = _ from t 0, show w[1].toU = _ from t 1, show w[2].toU = _ from t 2,
      show w[3].toU = _ from t 3, show w[4].toU = _ from t 4, show w[5].toU = _ from t 5,
      show w[6].toU = _ from t 6, show w[7].toU = _ from t 7, show w[8].toU = _ from t 8,
      show w[9].toU = _ from t 9]
    rfl
  rw [hs, hb] at E
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact hOk 0
    · exact hOk 1
    · exact hOk 2
    · exact hOk 3
  · rw [absorb_value _ (by simp) _ (by simp), ← E, Leaf.bytes32_eq]
    rfl

theorem achain10 (prev : Vector (Word (F P)) 4) (blk : Vector (F P) 10)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : Word (F P)}
    (h0 : CellWord.Spec blk[0] w0) (h1 : CellWord.Spec blk[1] w1) (h2 : CellWord.Spec blk[2] w2)
    (h3 : CellWord.Spec blk[3] w3) (h4 : CellWord.Spec blk[4] w4) (h5 : CellWord.Spec blk[5] w5)
    (h6 : CellWord.Spec blk[6] w6) (h7 : CellWord.Spec blk[7] w7) (h8 : CellWord.Spec blk[8] w8)
    (h9 : CellWord.Spec blk[9] w9) (O : Vector (Word (F P)) 8)
    (hF : FOK (FPull.msg (fInV prev #v[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]) O)) :
    Spec ⟨prev, blk⟩ #v[O[0], O[1], O[2], O[3]] :=
  achain prev blk _ (fun j => by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9) O hF

theorem eval_fIn (env : Environment (F P)) (prev : Vector (Word (Expression (F P))) 4)
    (w : Vector (Word (Expression (F P))) 10) :
    ProvableStruct.eval env (fIn prev w) =
      fInV (Eval.eval env prev) (w.map (ProvableStruct.eval env)) := by
  simp only [fIn, fInV]
  simp only [circuit_norm, Compress.eval_mk, explicit_provable_type]
  have e : ∀ k (hk : k < 4), (Eval.eval env prev)[k] = ProvableStruct.eval env prev[k] :=
    fun k hk => by rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  simp only [peval_constW, and_self, true_and, and_true, e 0 (by omega), e 1 (by omega),
    e 2 (by omega), e 3 (by omega)]

set_option maxHeartbeats 4000000 in
theorem soundness : GeneralFormalCircuit.Soundness (Input := In) (Output := ProvableVector Word 4)
    (F P) main (fun _ _ => True) (fun i o _ => Spec i o) := by
  circuit_proof_start [main, CellWord.circuit, FPull.circuit, FPull.Spec]
  obtain ⟨hp, hb⟩ := h_input
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hF⟩ := h_holds
  have hbk : ∀ j (hj : j < 10), Expression.eval env input_var_blk[j] = input_blk[j] :=
    fun j hj => by rw [← hb, Vector.getElem_map]
  rw [eval_fIn, hp] at hF
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil] at hF
  rw [hbk 0 (by omega)] at c0
  rw [hbk 1 (by omega)] at c1
  rw [hbk 2 (by omega)] at c2
  rw [hbk 3 (by omega)] at c3
  rw [hbk 4 (by omega)] at c4
  rw [hbk 5 (by omega)] at c5
  rw [hbk 6 (by omega)] at c6
  rw [hbk 7 (by omega)] at c7
  rw [hbk 8 (by omega)] at c8
  rw [hbk 9 (by omega)] at c9
  have key := achain10 input_prev input_blk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 _ hF
  have e := Leaf.eval_take4 env
    (varFromOffset (ProvableVector Word 8) (i₀ + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9))
  exact e ▸ key

theorem fInV_ok {prev : Vector (Word (F P)) 4} (hp : ∀ k : Fin 4, prev[k].Ok)
    {w : Vector (Word (F P)) 10} (hw : ∀ k : Fin 10, w[k].Ok) : FPull.Assumptions (fInV prev w) := by
  have s : ∀ c : UInt64, (splitV (p := P) c).Ok := fun c => (GPull.splitV_ok c).1
  refine ⟨?_, ?_, s _, s _, s _, s _⟩
  · intro j
    fin_cases j <;> exact s _
  · intro j
    fin_cases j
    all_goals simp only [fInV, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    all_goals first | exact s _ | exact hp ⟨_, by omega⟩ | exact hw ⟨_, by omega⟩

set_option maxHeartbeats 4000000 in
theorem completeness : GeneralFormalCircuit.Completeness (Input := In)
    (Output := ProvableVector Word 4) (F P) main (fun i _ _ => ∀ k : Fin 4, i.prev[k].Ok)
    (fun i o _ => Spec i o) := by
  circuit_proof_start [main, CellWord.circuit, FPull.circuit, FPull.Spec]
  obtain ⟨hp, hb⟩ := h_input
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hF⟩ := h_env
  have hbk : ∀ j (hj : j < 10), Expression.eval env.toEnvironment input_var_blk[j] = input_blk[j] :=
    fun j hj => by rw [← hb, Vector.getElem_map]
  rw [eval_fIn, hp] at hF ⊢
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil] at hF ⊢
  rw [hbk 0 (by omega)] at c0
  rw [hbk 1 (by omega)] at c1
  rw [hbk 2 (by omega)] at c2
  rw [hbk 3 (by omega)] at c3
  rw [hbk 4 (by omega)] at c4
  rw [hbk 5 (by omega)] at c5
  rw [hbk 6 (by omega)] at c6
  rw [hbk 7 (by omega)] at c7
  rw [hbk 8 (by omega)] at c8
  rw [hbk 9 (by omega)] at c9
  have A := fInV_ok h_assumptions (w := #v[_, _, _, _, _, _, _, _, _, _]) (fun k => by
    fin_cases k
    · exact c0.1
    · exact c1.1
    · exact c2.1
    · exact c3.1
    · exact c4.1
    · exact c5.1
    · exact c6.1
    · exact c7.1
    · exact c8.1
    · exact c9.1)
  have key := achain10 input_prev input_blk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 _ (hF A)
  have e := Leaf.eval_take4 env.toEnvironment
    (varFromOffset (ProvableVector Word 8) (i₀ + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9))
  refine ⟨A, ?_⟩
  rw [← e] at key
  exact key

/-- **The side-log absorb**: ten cells, one compression. Sound with no assumption; complete when
the previous digest's words are `Ok` (the previous absorb's spec gives it). -/
def circuit : GeneralFormalCircuit (F P) In (ProvableVector Word 4) where
  main := main
  elaborated := elaborated
  Spec i o _ := Spec i o
  ProverAssumptions i _ _ := ∀ k : Fin 4, i.prev[k].Ok
  ProverSpec i o _ := Spec i o
  soundness := soundness
  completeness := completeness

end Absorb

/-- **Cells per absorb: 106** (ten cells × 9: eight byte cells and one inverse; the compression's
16 output cells). The compression itself is one `blake2b_f` row elsewhere in the chunk (≈ 19.9k
cells with its G rows, docs/step4-plan.md size tracker). -/
theorem absorb_localLength (i : Var Absorb.In (F P)) : Absorb.circuit.localLength i = 106 := by
  simp only [Absorb.circuit, circuit_norm]

/-! ## 4. Reading a log: a run of absorbs

A chunk that reads a log holds the whole log as witness and recomputes its digest; the rows that do
it are absorb rows chained by the sequence device, one block per row (never one big row). The log
as a carried sequence: position `k` absorbs block `k`. `readSeq_runs_iff`: a whole run from the
zero digest ends exactly at the log's digest. `read_step_of_spec`: an absorb row's spec is the
sequence's step (the row rule's premise), with the digest read off the four output words. -/

/-- The log digest of blocks given as cell values (`Compose.logDigest (bs.map cellBytes)` of 4.1's
section 14: `logDigest l = l.foldl logStep logIV`, `logStep prev blk = stateHash (prev ++ blk)`). -/
def logDigestC (bs : List (List ℕ)) : ByteArray :=
  bs.foldl (fun d b => Contract.stateHash (d ++ cellBytes b)) (Fmt.zeroBytes 32)

/-- The log as a carried sequence. -/
def readSeq (bs : List (List ℕ)) : Contract.SeqSpec where
  σ := ByteArray
  ω := fun _ => Unit
  step := fun k d _ => bs[k]?.map fun b => Contract.stateHash (d ++ cellBytes b)
  len := bs.length
  inh := fun _ => ⟨()⟩

theorem runFrom_readSeq (bs : List (List ℕ)) (ws : ∀ j, (readSeq bs).ω j) :
    ∀ (n k : ℕ) (d : ByteArray), k + n = bs.length →
      (readSeq bs).runFrom ws k n d =
        some ((bs.drop k).foldl (fun d b => Contract.stateHash (d ++ cellBytes b)) d)
  | 0, k, d, h => by
    rw [Nat.add_zero] at h
    subst h
    show some d = some ((bs.drop bs.length).foldl _ d)
    rw [List.drop_length]
    rfl
  | n + 1, k, d, h => by
    have hk : k < bs.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.foldl_cons]
    show (bs[k]?.map fun b => Contract.stateHash (d ++ cellBytes b)).bind
      ((readSeq bs).runFrom ws (k + 1) n) = _
    rw [List.getElem?_eq_getElem hk, Option.map_some, Option.bind_some]
    exact runFrom_readSeq bs ws n (k + 1) _ (by omega)

/-- **A whole run of the read is the log's digest.** -/
theorem readSeq_runs_iff (bs : List (List ℕ)) (d : ByteArray) :
    (readSeq bs).Runs (Fmt.zeroBytes 32) d ↔ d = logDigestC bs := by
  constructor
  · rintro ⟨ws, h⟩
    have h' : (readSeq bs).runFrom ws 0 bs.length (Fmt.zeroBytes 32) = some d := h
    rw [runFrom_readSeq bs ws bs.length 0 _ (by simp), List.drop_zero] at h'
    exact (Option.some.inj h').symm
  · intro h
    refine ⟨fun _ => (), ?_⟩
    show (readSeq bs).runFrom _ 0 bs.length (Fmt.zeroBytes 32) = some d
    rw [runFrom_readSeq bs _ bs.length 0 _ (by simp), List.drop_zero, h]
    rfl

/-- **An absorb row is the read's step**: with block `k` of the log in its cells, the output
digest is the step's. -/
theorem read_step_of_spec (bs : List (List ℕ)) (k : ℕ) (hk : k < bs.length) (i : Absorb.In (F P))
    (o : Vector (Word (F P)) 4) (hb : i.blk.toList.map ZMod.val = bs[k]) (hs : Absorb.Spec i o) :
    (readSeq bs).step k (wordsBA (i.prev.toList.map Word.toU)) () =
      some (wordsBA (o.toList.map Word.toU)) := by
  show (bs[k]?.map fun b => Contract.stateHash (_ ++ cellBytes b)) = _
  rw [List.getElem?_eq_getElem hk, Option.map_some, hs.2, hb]

/-- The zero digest as four words. -/
theorem zero_digest : Fmt.zeroBytes 32 = wordsBA [0, 0, 0, 0] := Leaf.zeroBytes_eq 4

end FlashVerify.Log
