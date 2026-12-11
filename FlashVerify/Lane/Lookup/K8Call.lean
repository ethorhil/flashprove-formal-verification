import FlashVerify.Lane.Lookup.K8Word

/-! K8-4. One authenticated transcript call, eight packed words, two columns.
Each half has 128 trits. Columns consume the four words in decreasing order.
The call circuit pulls the existing compression/XOR channels; the chunk must
supply those channels, as for every `Transcript.Call.circuit` consumer. -/
namespace FlashVerify.Lane.Lookup.K8Call
open FlashVerify.E3
open FlashVerify.Narrow
open FlashVerify.Transcript
open Utils.Bits

set_option maxRecDepth 8000
set_option maxHeartbeats 200000
set_option Elab.async false

def bitsMain (w : Var Word (F P)) : Circuit (F P) (Var (fields 64) (F P)) := do
  let lo ← Gadgets.ToBits.toBits 32 DrawKinds.two32_lt_P w.lo
  let hi ← Gadgets.ToBits.toBits 32 DrawKinds.two32_lt_P w.hi
  return Vector.append (α := Expression (F P)) (n := 32) (m := 32) lo hi

instance bitsElaborated : ElaboratedCircuit (F P) Word (fields 64) bitsMain := by
  elaborate_circuit_with {
    localLength _ := 64
    channelsWithGuarantees := []
    output _ n := Vector.append (α := Expression (F P)) (n := 32) (m := 32)
      (Vector.mapRange 32 fun j => var ⟨n + j⟩)
      (Vector.mapRange 32 fun j => var ⟨n + 32 + j⟩)
  }

def BitsSpec (w : Word (F P)) (b : Vector (F P) 64) : Prop :=
  w.Ok ∧ b = K8Word.wordBits w.toU ∧ ∀ j : Fin 64, IsBool b[j]

theorem map_append_bits (env : Environment (F P)) (a b : Vector (Expression (F P)) 32) :
    (Vector.append a b).map (Expression.eval env) =
      Vector.append (a.map (Expression.eval env)) (b.map (Expression.eval env)) :=
  Vector.map_append

theorem bits_soundness : GeneralFormalCircuit.Soundness (Input := Word) (Output := fields 64)
    (F P) bitsMain (fun _ _ => True) (fun w b _ => BitsSpec w b) := by
  circuit_proof_start [bitsMain, Gadgets.ToBits.toBits]
  obtain ⟨⟨hl, el⟩, hh, eh⟩ := h_holds
  have he : Vector.map (Expression.eval env) (Vector.append
      (Vector.mapRange 32 fun j => var ⟨i₀ + j⟩ : Vector (Expression (F P)) 32)
      (Vector.mapRange 32 fun j => var ⟨i₀ + 32 + j⟩)) =
      K8Word.wordBits (⟨input_lo, input_hi⟩ : Word (F P)).toU := by
    rw [map_append_bits, el, eh]
    apply Vector.ext
    intro j hj
    simpa [K8Word.wordBits] using DrawKinds.bit_word hl hh j hj
  refine ⟨⟨hl, hh⟩, he, ?_⟩
  rw [he]
  intro j
  simp only [K8Word.wordBits, Fin.getElem_fin, Vector.getElem_ofFn]
  split <;> simp [IsBool]

theorem bits_completeness : GeneralFormalCircuit.Completeness (Input := Word) (Output := fields 64)
    (F P) bitsMain (fun w _ _ => w.Ok) (fun w b _ => BitsSpec w b) := by
  circuit_proof_start [bitsMain, Gadgets.ToBits.toBits]
  obtain ⟨hl, hh⟩ := h_assumptions
  obtain ⟨el, eh⟩ := h_env
  have el' := (el hl).2
  have eh' := (eh hh).2
  refine ⟨⟨hl, hh⟩, ⟨hl, hh⟩, ?_, ?_⟩
  · rw [map_append_bits, el', eh']
    apply Vector.ext
    intro j hj
    simpa [K8Word.wordBits] using DrawKinds.bit_word hl hh j hj
  · intro j
    rw [map_append_bits, el', eh', Fin.getElem_fin]
    have hb := DrawKinds.bit_word hl hh j.val j.isLt
    change ((Vector.append (fieldToBits 32 input_lo) (fieldToBits 32 input_hi))[j.val]) = _ at hb
    rw [hb]
    split <;> simp [IsBool]

def Bits : GeneralFormalCircuit (F P) Word (fields 64) where
  main := bitsMain
  elaborated := bitsElaborated
  Spec w b _ := BitsSpec w b
  ProverAssumptions w _ _ := w.Ok
  ProverSpec w b _ := BitsSpec w b
  soundness := bits_soundness
  completeness := bits_completeness

structure WordIn (F : Type) where
  word : Word F
  theta : Ext F
  acc : Ext F
deriving ProvableStruct

def wordMain (i : Var WordIn (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let bits ← Bits i.word
  K8Word.circuit ⟨bits, i.theta, i.acc⟩

instance wordElaborated : ElaboratedCircuit (F P) WordIn Ext wordMain := by
  elaborate_circuit_with {
    localLength _ := 115
    channelsWithGuarantees := []
    output _ n := varFromOffset Ext (n + 64 + 48)
  }

def WordSpec (i : WordIn (F P)) (o : Ext (F P)) : Prop :=
  i.word.Ok ∧ toE o = toE i.acc * toE i.theta ^ 32 +
    K8Word.wordSum (K8Word.wordBits i.word.toU) (toE i.theta)

theorem word_soundness : GeneralFormalCircuit.Soundness (Input := WordIn) (Output := Ext)
    (F P) wordMain (fun _ _ => True) (fun i o _ => WordSpec i o) := by
  circuit_proof_start [wordMain, Bits, K8Word.circuit]
  obtain ⟨hb, ho⟩ := h_holds
  exact ⟨hb.1, by rw [ho.2, hb.2.1]⟩

theorem word_complete_of (w : Word (F P)) (bs : Vector (F P) 64) (rest : Prop)
    (h : (w.Ok → BitsSpec w bs) ∧ rest) (hw : w.Ok) :
    w.Ok ∧ ∀ j : Fin 64, IsBool bs[j] :=
  ⟨hw, (h.1 hw).2.2⟩

set_option maxHeartbeats 400000 in
theorem word_completeness : GeneralFormalCircuit.Completeness (Input := WordIn) (Output := Ext)
    (F P) wordMain (fun i _ _ => i.word.Ok) (fun _ _ _ => True) := by
  circuit_proof_start [wordMain, Bits, K8Word.circuit]
  simpa only [Fin.getElem_fin, Vector.getElem_map] using
    word_complete_of _ _ _ h_env h_assumptions

def WordStep : GeneralFormalCircuit (F P) WordIn Ext where
  main := wordMain
  elaborated := wordElaborated
  Spec i o _ := WordSpec i o
  ProverAssumptions i _ _ := i.word.Ok
  soundness := word_soundness
  completeness := word_completeness

structure ColumnIn (F : Type) where
  words : Vector (Word F) 4
  theta : Ext F
deriving ProvableStruct

def columnMain (i : Var ColumnIn (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let a ← WordStep ⟨i.words[3], i.theta, ⟨0, 0, 0⟩⟩
  let b ← WordStep ⟨i.words[2], i.theta, a⟩
  let c ← WordStep ⟨i.words[1], i.theta, b⟩
  WordStep ⟨i.words[0], i.theta, c⟩

instance columnElaborated : ElaboratedCircuit (F P) ColumnIn Ext columnMain := by
  elaborate_circuit_with {
    localLength _ := 460
    channelsWithGuarantees := []
    output _ n := varFromOffset Ext (n + 115 + 115 + 115 + 112)
  }

def columnValue (ws : Vector UInt64 4) (x : Cb.Gl.E) : Cb.Gl.E :=
  ∑ q : Fin 4, K8Word.wordSum (K8Word.wordBits ws[q]) x * x ^ (32 * q.val)

def ColumnSpec (i : ColumnIn (F P)) (o : Ext (F P)) : Prop :=
  (∀ j : Fin 4, i.words[j].Ok) ∧
    toE o = columnValue (i.words.map Word.toU) (toE i.theta)

theorem column_combine (i : ColumnIn (F P)) (a b c o : Ext (F P))
    (ha : WordSpec ⟨i.words[3], i.theta, ⟨0, 0, 0⟩⟩ a)
    (hb : WordSpec ⟨i.words[2], i.theta, a⟩ b)
    (hc : WordSpec ⟨i.words[1], i.theta, b⟩ c)
    (ho : WordSpec ⟨i.words[0], i.theta, c⟩ o) : ColumnSpec i o := by
  refine ⟨?_, ?_⟩
  · intro j; fin_cases j
    · exact ho.1
    · exact hc.1
    · exact hb.1
    · exact ha.1
  · rw [ho.2, hc.2, hb.2, ha.2]
    simp only [columnValue, Fin.sum_univ_four, Fin.getElem_fin, Vector.getElem_map,
      Fin.val_zero, Fin.val_one]
    simp only [show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
    change (((0 * toE i.theta ^ 32 + _) * _ + _) * _ + _) * _ + _ = _
    ring

theorem column_soundness : GeneralFormalCircuit.Soundness (Input := ColumnIn) (Output := Ext)
    (F P) columnMain (fun _ _ => True) (fun i o _ => ColumnSpec i o) := by
  circuit_proof_start [columnMain, WordStep]
  obtain ⟨ha, hb, hc, ho⟩ := h_holds
  have he (k : Nat) (hk : k < 4) : ProvableStruct.eval env input_var_words[k] = input_words[k] := by
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, h_input.1]
  rw [he 3 (by decide)] at ha
  rw [he 2 (by decide)] at hb
  rw [he 1 (by decide)] at hc
  rw [he 0 (by decide)] at ho
  simp only [Nat.add_assoc, Nat.reduceAdd] at ha hb hc ho ⊢
  exact column_combine _ _ _ _ _ ha hb hc ho

theorem column_completeness : GeneralFormalCircuit.Completeness (Input := ColumnIn) (Output := Ext)
    (F P) columnMain (fun i _ _ => ∀ j : Fin 4, i.words[j].Ok) (fun _ _ _ => True) := by
  circuit_proof_start [columnMain, WordStep]
  have he (k : Nat) (hk : k < 4) :
      ProvableStruct.eval env.toEnvironment input_var_words[k] = input_words[k] := by
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, h_input.1]
  rw [he 3 (by decide), he 2 (by decide), he 1 (by decide), he 0 (by decide)]
  exact ⟨h_assumptions 3, h_assumptions 2, h_assumptions 1, h_assumptions 0⟩

def Column : GeneralFormalCircuit (F P) ColumnIn Ext where
  main := columnMain
  elaborated := columnElaborated
  Spec i o _ := ColumnSpec i o
  ProverAssumptions i _ _ := ∀ j : Fin 4, i.words[j].Ok
  soundness := column_soundness
  completeness := column_completeness

/-- The 128-trit polynomial uses the actual upstream decoder. -/
def tritsValue (ws : List UInt64) (x : Cb.Gl.E) : Cb.Gl.E :=
  ∑ j : Fin 128, (K8Word.signCoeff ((Fmt.tritsOf ws 128).getD j.val 0) : Cb.Gl.F) • x ^ j.val

theorem columnValue_tritsOf (ws : Vector UInt64 4) (x : Cb.Gl.E) :
    columnValue ws x = tritsValue ws.toList x := by
  have ht (q : Fin 4) (j : Fin 32) :
      (Fmt.tritsOf ws.toList 128).getD (32 * q.val + j.val) 0 = Fmt.tritAt ws[q] j.val := by
    rw [DrawKinds.tritsOf_eq _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD, show 32 * q.val + j.val < 128 by omega,
      show (32 * q.val + j.val) / 32 = q.val by omega,
      show (32 * q.val + j.val) % 32 = j.val by omega]
  have hr := Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin 32 ≃ Fin 128)
    (fun j : Fin 128 =>
      (K8Word.signCoeff ((Fmt.tritsOf ws.toList 128).getD j.val 0) : Cb.Gl.F) • x ^ j.val)
  rw [Fintype.sum_prod_type] at hr
  rw [tritsValue, ← hr]
  unfold columnValue
  apply Finset.sum_congr rfl
  intro q _
  rw [K8Word.wordSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  rw [show j.val + 32 * q.val = 32 * q.val + j.val by omega, ht,
    K8Word.coeff_wordBits, K8Word.signCoeff_tritAt, smul_mul_assoc, ← pow_add]
  congr 2
  omega

def halfWords {F : Type} (ws : Vector (Word F) 8) (h : Fin 2) : Vector (Word F) 4 :=
  Vector.ofFn fun k => ws[4 * h.val + k.val]'(by omega)

@[circuit_norm] theorem eval_halfWords (env : Environment (F P))
    (ws : Vector (Var Word (F P)) 8) (h : Fin 2) :
    eval env (halfWords ws h) = halfWords (eval env ws) h := by
  simp [halfWords, eval_vector, Function.comp_def]

structure Input (n : Nat) (F : Type) where
  call : Call.Inputs n F
  theta : Ext F
deriving ProvableStruct

structure Output (F : Type) where
  first : Ext F
  second : Ext F
deriving ProvableStruct

def main (n lab i w j : Nat) (hn : 8 * n + 32 < 2 ^ 64)
    (x : Var (Input n) (F P)) : Circuit (F P) (Var Output (F P)) := do
  let ws ← Call.circuit n lab i .entries w j hn x.call
  let first ← Column ⟨halfWords ws 0, x.theta⟩
  let second ← Column ⟨halfWords ws 1, x.theta⟩
  return ⟨first, second⟩

instance elaborated (n lab i w j : Nat) (hn : 8 * n + 32 < 2 ^ 64) :
    ElaboratedCircuit (F P) (Input n) Output (main n lab i w j hn) := by
  elaborate_circuit

def Spec {n : Nat} (lab i w j : Nat) (x : Input n (F P)) (o : Output (F P)) : Prop :=
  ∃ ws : Vector (Word (F P)) 8, Call.Spec lab i .entries w j x.call ws ∧
    ColumnSpec ⟨halfWords ws 0, x.theta⟩ o.first ∧
    ColumnSpec ⟨halfWords ws 1, x.theta⟩ o.second

theorem soundness (n lab i w j : Nat) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F P) (main n lab i w j hn)
      (fun _ _ => True) (fun x o _ => Spec lab i w j x o) := by
  circuit_proof_start [main, Call.circuit, Column]
  obtain ⟨hw, h0, h1⟩ := h_holds
  exact ⟨_, hw, h0, h1⟩

theorem completeness (n lab i w j : Nat) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F P) (main n lab i w j hn)
      (fun x _ _ => Call.Assumptions x.call) (fun _ _ _ => True) := by
  circuit_proof_start [main, Call.circuit, Column]
  have hw := h_env.1 h_assumptions
  refine ⟨h_assumptions, ?_⟩
  constructor <;> intro k <;>
    simpa only [halfWords, Vector.getElem_ofFn] using hw.1 ⟨_, by omega⟩

def circuit (n lab i w j : Nat) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit (F P) (Input n) Output where
  main := main n lab i w j hn
  elaborated := elaborated n lab i w j hn
  Spec x o _ := Spec lab i w j x o
  ProverAssumptions x _ _ := Call.Assumptions x.call
  soundness := soundness n lab i w j hn
  completeness := completeness n lab i w j hn

theorem halfWords_toList (ws : Vector (Word (F P)) 8) (h : Fin 2) :
    (halfWords ws h).toList.map Word.toU = Query.half (ws.toList.map Word.toU) h.val := by
  fin_cases h <;>
    simp [halfWords, Call.vec4_toList, Call.vec8_toList, Query.half]

theorem block_eq {n : Nat} (lab i w j : Nat) (x : Call.Inputs n (F P))
    (ws : Vector (Word (F P)) 8) (hs : Call.Spec lab i .entries w j x ws) (h : Fin 2) :
    Fmt.block lab (Call.wordsBA (x.rho.toList.map Word.toU)) i
      (Call.wordsBA (x.msg.toList.map Word.toU)) .entries w x.nonce.toU.toNat (2 * j + h.val) =
    Call.wordsBA ((halfWords ws h).toList.map Word.toU) := by
  rw [Fmt.block, show (2 * j + h.val) / 2 = j by omega,
    show (2 * j + h.val) % 2 = h.val by omega, ← hs.2,
    Query.extract_half _ (by simp) _ h.isLt, halfWords_toList]

def blockWords (b : ByteArray) : Vector UInt64 4 :=
  Vector.ofFn fun k => Fmt.wordAt b (8 * k.val)

theorem blockWords_wordsBA (ws : Vector UInt64 4) :
    blockWords (Call.wordsBA ws.toList) = ws := by
  apply Vector.ext
  intro k hk
  simp only [blockWords, Vector.getElem_ofFn, ← Call.load_eq_wordAt, Call.load_wordsBA]
  simp [List.getD_eq_getElem?_getD, hk]

/-- Direct bridge to `tritsOf ∘ wordAt ∘ block`, for both halves of any call.
`2*j+h` is an absolute answer-block index, before the `firstBlock` query offset. -/
theorem spec_tritsOf_wordAt_block {n : Nat} (lab i w j : Nat)
    (x : Input n (F P)) (o : Output (F P)) (hs : Spec lab i w j x o) (h : Fin 2) :
    toE (if h.val = 0 then o.first else o.second) =
      tritsValue (blockWords (Fmt.block lab (Call.wordsBA (x.call.rho.toList.map Word.toU)) i
        (Call.wordsBA (x.call.msg.toList.map Word.toU)) .entries w x.call.nonce.toU.toNat
        (2 * j + h.val))).toList (toE x.theta) := by
  obtain ⟨ws, hw, h0, h1⟩ := hs
  rw [block_eq _ _ _ _ _ ws hw h]
  have he : (halfWords ws h).toList.map Word.toU = ((halfWords ws h).map Word.toU).toList := by
    exact (Vector.toList_map ..).symm
  rw [he, blockWords_wordsBA, ← columnValue_tritsOf]
  fin_cases h
  · exact h0.2
  · exact h1.2

#guard (wordMain (varFromOffset WordIn 0)).localLength = 115
#guard ((wordMain (varFromOffset WordIn 0)).operations 8).constraints.all (fun e => e.degreeBound ≤ 3)
#guard (columnMain (varFromOffset ColumnIn 0)).localLength = 460
#guard ((columnMain (varFromOffset ColumnIn 0)).operations 11).constraints.length = 724
#guard ((columnMain (varFromOffset ColumnIn 0)).operations 11).constraints.all (fun e => e.degreeBound ≤ 3)
#guard ((columnMain (varFromOffset ColumnIn 0)).operations 11).lookups.isEmpty
#guard ((columnMain (varFromOffset ColumnIn 0)).operations 11).interactions.isEmpty

end FlashVerify.Lane.Lookup.K8Call
