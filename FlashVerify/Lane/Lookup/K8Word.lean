import FlashVerify.Field.DotConst
import FlashVerify.Transcript.DrawKinds
import Clean.Circuit.ExpressionPolynomial
import OnBytes.Model.Tail
import Mathlib.Algebra.BigOperators.Fin

/-!
K8-2: a packed word's 32 signed trits, in four groups of eight.
Bits are little endian. The low pair of bits is the coefficient of theta^0.
The word accumulator therefore consumes words from highest to lowest index.
-/

namespace FlashVerify.Lane.Lookup.K8Word
open FlashVerify.E3

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option Elab.async false

structure Powers (F : Type) where
  low : Vector (Ext F) 8
  eight : Ext F
  thirtyTwo : Ext F
deriving ProvableStruct

def powersMain (x : Var Ext (F P)) : Circuit (F P) (Var Powers (F P)) := do
  let x2 ← E3.Mul ⟨x, x⟩
  let x3 ← E3.Mul ⟨x2, x⟩
  let x4 ← E3.Mul ⟨x2, x2⟩
  let x5 ← E3.Mul ⟨x4, x⟩
  let x6 ← E3.Mul ⟨x3, x3⟩
  let x7 ← E3.Mul ⟨x6, x⟩
  let x8 ← E3.Mul ⟨x4, x4⟩
  let x16 ← E3.Mul ⟨x8, x8⟩
  let x32 ← E3.Mul ⟨x16, x16⟩
  return ⟨#v[⟨1, 0, 0⟩, x, x2, x3, x4, x5, x6, x7], x8, x32⟩

instance powersElaborated : ElaboratedCircuit (F P) Ext Powers powersMain := by
  elaborate_circuit_with {
    localLength _ := 27
    channelsWithGuarantees := []
    output x n := ⟨#v[⟨1, 0, 0⟩, x, varFromOffset Ext n,
      varFromOffset Ext (n + 3), varFromOffset Ext (n + 3 + 3),
      varFromOffset Ext (n + 3 + 3 + 3), varFromOffset Ext (n + 3 + 3 + 3 + 3),
      varFromOffset Ext (n + 3 + 3 + 3 + 3 + 3)],
      varFromOffset Ext (n + 3 + 3 + 3 + 3 + 3 + 3),
      varFromOffset Ext (n + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3)⟩
  }

def PowersSpec (x : Ext (F P)) (p : Powers (F P)) : Prop :=
  (∀ j : Fin 8, toE p.low[j.val] = toE x ^ j.val) ∧
  toE p.eight = toE x ^ 8 ∧ toE p.thirtyTwo = toE x ^ 32

theorem powers_soundness : Soundness (F P) powersMain (fun _ => True) PowersSpec := by
  circuit_proof_start [powersMain, E3.Mul, mulSpec]
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h16, h32⟩ := h_holds
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      simp only [eval_vector, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
        circuit_norm, explicit_provable_type, h_input.1, h_input.2.1, h_input.2.2,
        h2, h3, h4, h5, h6, h7]
    all_goals first | rfl | ring
  · rw [h8, h4, h2]; ring
  · rw [h32, h16, h8, h4, h2]; ring

theorem powers_completeness : Completeness (F P) powersMain (fun _ => True) := by
  circuit_proof_start [powersMain, E3.Mul]

def PowerTable : FormalCircuit (F P) Ext Powers where
  main := powersMain
  Spec := PowersSpec
  soundness := powers_soundness
  completeness := powers_completeness

structure GroupIn (F : Type) where
  lo : Vector F 8
  hi : Vector F 8
  powers : Vector (Ext F) 8
deriving ProvableStruct

def trit (a b : F P) : F P := a - 2 * a * b

def groupValue (i : GroupIn (F P)) : Cb.Gl.E :=
  ((List.finRange 8).map fun j => (trit i.lo[j] i.hi[j] : Cb.Gl.F) • toE i.powers[j]).sum

def groupExpr (i : Var GroupIn (F P)) : Var Ext (F P) :=
  let t (j : Fin 8) := Transcript.DrawKinds.tritE i.lo[j] i.hi[j]
  ⟨exprSum ((List.finRange 8).map fun j => t j * i.powers[j].c0),
   exprSum ((List.finRange 8).map fun j => t j * i.powers[j].c1),
   exprSum ((List.finRange 8).map fun j => t j * i.powers[j].c2)⟩

def groupMain (i : Var GroupIn (F P)) : Circuit (F P) (Var Ext (F P)) :=
  witnessEq (groupExpr i)

instance groupElaborated : ElaboratedCircuit (F P) GroupIn Ext groupMain := by
  elaborate_circuit_with {
    localLength _ := 3
    channelsWithGuarantees := []
    output _ n := varFromOffset Ext n
  }

def GroupSpec (i : GroupIn (F P)) (o : Ext (F P)) : Prop := toE o = groupValue i

theorem group_soundness : Soundness (F P) groupMain (fun _ => True) GroupSpec := by
  circuit_proof_start [groupMain, witnessEq, groupExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  obtain ⟨hl, hh, hp⟩ := h_input
  have he (j : Fin 8) : ProvableStruct.eval env input_var_powers[j.val] = input_powers[j.val] := by
    rw [← hp, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  have hb (j : Fin 8) :
      Expression.eval env input_var_lo[j.val] = input_lo[j.val] ∧
      Expression.eval env input_var_hi[j.val] = input_hi[j.val] := by
    rw [← hl, ← hh]
    simp [circuit_norm]
  apply Code.Cubic.ext
  all_goals simp only [toE, groupValue, sum_c0, sum_c1, sum_c2,
    Code.Cubic.smul_c0, Code.Cubic.smul_c1, Code.Cubic.smul_c2]
  · rw [h0, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    simp [Transcript.DrawKinds.tritE, trit, circuit_norm, (hb j).1, (hb j).2, he j]
  · rw [h1, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    simp [Transcript.DrawKinds.tritE, trit, circuit_norm, (hb j).1, (hb j).2, he j]
  · rw [h2, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    simp [Transcript.DrawKinds.tritE, trit, circuit_norm, (hb j).1, (hb j).2, he j]

theorem group_completeness : Completeness (F P) groupMain (fun _ => True) := by
  circuit_proof_start [groupMain, witnessEq, groupExpr]
  simp_all

def Group : FormalCircuit (F P) GroupIn Ext where
  main := groupMain
  Spec := GroupSpec
  soundness := group_soundness
  completeness := group_completeness

structure Input (F : Type) where
  bits : Vector F 64
  theta : Ext F
  acc : Ext F
deriving ProvableStruct

def groupInput {F : Type} (bits : Vector F 64) (p : Vector (Ext F) 8)
    (q : Fin 4) : GroupIn F :=
  ⟨Vector.ofFn (fun j : Fin 8 => bits[2 * (8 * q.val + j.val)]'(by omega)),
   Vector.ofFn (fun j : Fin 8 => bits[2 * (8 * q.val + j.val) + 1]'(by omega)), p⟩

def main (i : Var Input (F P)) : Circuit (F P) (Var Ext (F P)) := do
  Circuit.forEach i.bits assertBool
  let p ← PowerTable i.theta
  let i0 ← Group (groupInput i.bits p.low 0)
  let i1 ← Group (groupInput i.bits p.low 1)
  let i2 ← Group (groupInput i.bits p.low 2)
  let i3 ← Group (groupInput i.bits p.low 3)
  let s2 ← MAdd ⟨i2, i3, p.eight⟩
  let s1 ← MAdd ⟨i1, s2, p.eight⟩
  let s0 ← MAdd ⟨i0, s1, p.eight⟩
  MAdd ⟨s0, i.acc, p.thirtyTwo⟩

instance elaborated : ElaboratedCircuit (F P) Input Ext main := by
  elaborate_circuit_with {
    localLength _ := 51
    channelsWithGuarantees := []
    output _ n := varFromOffset Ext (n + 27 + 3 + 3 + 3 + 3 + 3 + 3 + 3)
  }

def coeff (bits : Vector (F P) 64) (j : Fin 32) : F P :=
  trit (bits[2 * j.val]'(by omega)) (bits[2 * j.val + 1]'(by omega))

def chunkSum (bits : Vector (F P) 64) (x : Cb.Gl.E) (q : Fin 4) : Cb.Gl.E :=
  ∑ j : Fin 8, (coeff bits ⟨8 * q.val + j.val, by omega⟩ : Cb.Gl.F) • x ^ j.val

def wordSum (bits : Vector (F P) 64) (x : Cb.Gl.E) : Cb.Gl.E :=
  ∑ j : Fin 32, (coeff bits j : Cb.Gl.F) • x ^ j.val

def grouped (bits : Vector (F P) 64) (x : Cb.Gl.E) : Cb.Gl.E :=
  chunkSum bits x 0 + (chunkSum bits x 1 +
    (chunkSum bits x 2 + chunkSum bits x 3 * x ^ 8) * x ^ 8) * x ^ 8

def Spec (i : Input (F P)) (o : Ext (F P)) : Prop :=
  (∀ j : Fin 64, IsBool i.bits[j]) ∧
  toE o = toE i.acc * toE i.theta ^ 32 + wordSum i.bits (toE i.theta)

theorem groupValue_eq (bits : Vector (F P) 64) (x : Ext (F P)) (p : Powers (F P))
    (hp : PowersSpec x p) (q : Fin 4) :
    groupValue (groupInput bits p.low q) = chunkSum bits (toE x) q := by
  simp only [groupValue, groupInput, Vector.getElem_ofFn, Fin.getElem_fin,
    List.sum_ofFn, ← List.ofFn_eq_map, chunkSum, coeff, hp.1]

theorem grouped_eq (bits : Vector (F P) 64) (x : Cb.Gl.E) :
    grouped bits x = wordSum bits x := by
  have block (q : Fin 4) :
      chunkSum bits x q * x ^ (8 * q.val) =
        ∑ j : Fin 8, (coeff bits ⟨8 * q.val + j.val, by omega⟩ : Cb.Gl.F) •
          x ^ (8 * q.val + j.val) := by
    rw [chunkSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, ← pow_add]
    congr 2
    omega
  have hs : wordSum bits x = ∑ q : Fin 4, chunkSum bits x q * x ^ (8 * q.val) := by
    simp_rw [block]
    have h := Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin 8 ≃ Fin 32)
      (fun j : Fin 32 => (coeff bits j : Cb.Gl.F) • x ^ j.val)
    rw [Fintype.sum_prod_type] at h
    simpa only [wordSum, finProdFinEquiv, Nat.add_comm] using h.symm
  rw [hs]
  rw [Fin.sum_univ_four]
  change grouped bits x = chunkSum bits x 0 * x ^ 0 + chunkSum bits x 1 * x ^ 8 +
    chunkSum bits x 2 * x ^ 16 + chunkSum bits x 3 * x ^ 24
  unfold grouped
  ring

@[circuit_norm] theorem eval_groupInput (env : Environment (F P))
    (bs : Vector (Expression (F P)) 64) (ps : Vector (Var Ext (F P)) 8) (q : Fin 4) :
    ProvableStruct.eval env (groupInput bs ps q) =
      groupInput (eval env bs) (eval env ps) q := by
  simp [groupInput, circuit_norm, explicit_provable_type, eval_vector, Function.comp_def]

theorem combine (i : Input (F P)) (p : Powers (F P)) (a b c d s2 s1 s0 o : Ext (F P))
    (hp : PowersSpec i.theta p)
    (ha : GroupSpec (groupInput i.bits p.low 0) a)
    (hb : GroupSpec (groupInput i.bits p.low 1) b)
    (hc : GroupSpec (groupInput i.bits p.low 2) c)
    (hd : GroupSpec (groupInput i.bits p.low 3) d)
    (h2 : maddSpec ⟨c, d, p.eight⟩ s2)
    (h1 : maddSpec ⟨b, s2, p.eight⟩ s1)
    (h0 : maddSpec ⟨a, s1, p.eight⟩ s0)
    (ho : maddSpec ⟨s0, i.acc, p.thirtyTwo⟩ o) :
    toE o = toE i.acc * toE i.theta ^ 32 + wordSum i.bits (toE i.theta) := by
  unfold GroupSpec at ha hb hc hd
  rw [groupValue_eq _ _ _ hp] at ha hb hc hd
  simp only [maddSpec] at h2 h1 h0 ho
  rw [ho, h0, h1, h2, ha, hb, hc, hd, hp.2.1, hp.2.2, ← grouped_eq]
  exact add_comm _ _

theorem bit_eval (env : Environment (F P)) (vs : Vector (Expression (F P)) 64)
    (bs : Vector (F P) 64) (h : vs.map (Expression.eval env) = bs) (j : Fin 64) :
    Expression.eval env vs[j.val] = bs[j.val] := by
  rw [← h, Vector.getElem_map]

set_option maxHeartbeats 2000000 in
theorem soundness : GeneralFormalCircuit.Soundness (Input := Input) (Output := Ext)
    (F P) main (fun _ _ => True) (fun i o _ => Spec i o) := by
  circuit_proof_start [main, PowerTable, Group, MAdd]
  obtain ⟨hbits, hp, h0, h1, h2, h3, hs2, hs1, hs0, ho⟩ := h_holds
  have hb := bit_eval env input_var_bits input_bits h_input.1
  refine ⟨fun j => by simpa only [hb j] using hbits j, ?_⟩
  exact combine ⟨input_bits, ⟨input_theta_c0, input_theta_c1, input_theta_c2⟩,
    ⟨input_acc_c0, input_acc_c1, input_acc_c2⟩⟩ _ _ _ _ _ _ _ _ _
    hp h0 h1 h2 h3 hs2 hs1 hs0 ho

set_option maxHeartbeats 2000000 in
theorem completeness : GeneralFormalCircuit.Completeness (Input := Input) (Output := Ext)
    (F P) main (fun i _ _ => ∀ j : Fin 64, IsBool i.bits[j]) (fun _ _ _ => True) := by
  circuit_proof_start [main, PowerTable, Group, MAdd]
  intro j
  have hb := bit_eval env.toEnvironment input_var_bits input_bits h_input.1 j
  rw [hb]
  exact h_assumptions j

/-- 64 bit input cells, 51 local cells, no lookup messages. -/
def circuit : GeneralFormalCircuit (F P) Input Ext where
  main := main
  Spec i o _ := Spec i o
  ProverAssumptions i _ _ := ∀ j : Fin 64, IsBool i.bits[j]
  soundness := soundness
  completeness := completeness

/-! The bridge is to the actual array fold used by `HTailF2.foldSums`. -/

def readE (x : OnBytes.E) : Cb.Gl.E := OnBytes.Slice.toE x.triple

def signCoeff (t : Int) : F P := if t == 0 then 0 else if t < 0 then -1 else 1

theorem read_signed (t : Int) (s y : OnBytes.E) :
    readE (if t == 0 then s else if t < 0 then OnBytes.subE s y else OnBytes.addE s y) =
      readE s + (signCoeff t : Cb.Gl.F) • readE y := by
  unfold signCoeff
  split
  · simp
  · split
    · simp [readE, OnBytes.subE_triple, OnBytes.Slice.toE_subE, sub_eq_add_neg]
    · simp [readE, OnBytes.addE_triple, OnBytes.Slice.toE_addE]

theorem foldColumn_eq (cf : Array Int) (base n : Nat) (v : Array OnBytes.E)
    (hv : v.size = n) :
    readE (OnBytes.Model.HTailF2.foldColumn cf base n v) =
      ∑ j ∈ Finset.range n,
        (signCoeff (cf.getD (base + j) 0) : Cb.Gl.F) • readE (v.getD j OnBytes.zeroE) := by
  unfold OnBytes.Model.HTailF2.foldColumn
  rw [Array.extract_eq_self_of_le (by omega)]
  let step (s : OnBytes.E × Nat) (y : OnBytes.E) : OnBytes.E × Nat :=
    (if cf.getD (base + s.2) 0 == 0 then s.1
      else if cf.getD (base + s.2) 0 < 0 then OnBytes.subE s.1 y else OnBytes.addE s.1 y,
      s.2 + 1)
  have h := Array.foldl_induction (as := v)
    (fun k (s : OnBytes.E × Nat) => s.2 = k ∧ readE s.1 =
      ∑ j ∈ Finset.range k,
        (signCoeff (cf.getD (base + j) 0) : Cb.Gl.F) • readE (v.getD j OnBytes.zeroE))
    (init := (OnBytes.zeroE, 0)) (f := step)
    (by simp [readE, OnBytes.zeroE_triple, OnBytes.Slice.toE_zeroE]) (by
      intro j s hs
      rcases hs with ⟨hk, hs⟩
      dsimp only [step]
      rw [hk, read_signed, hs, Finset.sum_range_succ]
      simp [Array.getD, j.isLt])
  simpa only [hv] using h.2

def wordBits (w : UInt64) : Vector (F P) 64 :=
  Vector.ofFn fun j => if w.toNat.testBit j.val then 1 else 0

theorem coeff_wordBits (w : UInt64) (j : Fin 32) :
    coeff (wordBits w) j = ((Fmt.tritAt w j.val : Int) : F P) := by
  simpa [coeff, wordBits, trit] using Transcript.DrawKinds.trit_eq w j.val

theorem signCoeff_tritAt (w : UInt64) (j : Nat) :
    signCoeff (Fmt.tritAt w j) = ((Fmt.tritAt w j : Int) : F P) := by
  unfold Fmt.tritAt
  split
  · split <;> norm_num [signCoeff]
  · norm_num [signCoeff]

def wordTrits (w : UInt64) : Array Int := Array.ofFn fun j : Fin 32 => Fmt.tritAt w j.val

def wordPowers (x : Cb.Gl.E) : Array OnBytes.E :=
  Array.ofFn fun j : Fin 32 => OnBytes.E.ofTriple (OnBytes.Slice.ofE (x ^ j.val))

/-- The polynomial is exactly the upstream 32-entry column fold, not a new fold specification. -/
theorem wordSum_foldColumn (w : UInt64) (x : Cb.Gl.E) :
    wordSum (wordBits w) x =
      readE (OnBytes.Model.HTailF2.foldColumn (wordTrits w) 0 32 (wordPowers x)) := by
  rw [foldColumn_eq _ _ _ _ (by simp [wordPowers]), Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [wordTrits, wordPowers, Array.getD, j.isLt,
    readE, OnBytes.E.ofTriple, OnBytes.E.triple, OnBytes.E.mk3, OnBytes.Slice.toE_ofE,
    coeff_wordBits, signCoeff_tritAt]

/-- `foldSums`'s first column, with both weight arrays equal and all 32 trits present.
The matrix is fresh; no shape or "already taken" check is assumed away. -/
def oneColumn (w : UInt64) (x : Cb.Gl.E) : OnBytes.Model.HTailF2 :=
  { NM := 1, tau := 32, mats := #[{ k := 1 }], cfFirst := #[0],
    cfF := wordTrits w, vp := wordPowers x, vt := wordPowers x,
    gamX := #[#[]], gamV := #[#[]], foldTakenF := #[false] }

theorem foldSums_word (w : UInt64) (x : Cb.Gl.E) :
    ((oneColumn w x).foldSums 0).map (fun tl =>
      readE ((tl.gamX.getD 0 #[]).getD 0 OnBytes.zeroE)) =
        some (wordSum (wordBits w) x) := by
  rw [wordSum_foldColumn]
  simp [oneColumn, OnBytes.Model.HTailF2.foldSums]

theorem wordTrits_eq (w : UInt64) : (wordTrits w).toList = Fmt.tritsOf [w] 32 := by
  apply List.ext_getElem
  · simp [wordTrits, Fmt.tritsOf]
  · intro j hj hj'
    simp [wordTrits] at hj
    simp only [wordTrits, Array.getElem_toList, Array.getElem_ofFn, Fmt.tritsOf,
      Nat.min_self, List.append_nil, List.getElem_map, List.getElem_range]

/-- The circuit's accumulator update against the fold called by upstream `foldSums`. -/
theorem spec_foldColumn {i : Input (F P)} {o : Ext (F P)} (w : UInt64)
    (hbits : i.bits = wordBits w) (h : Spec i o) :
    toE o = toE i.acc * toE i.theta ^ 32 +
      readE (OnBytes.Model.HTailF2.foldColumn (wordTrits w) 0 32 (wordPowers (toE i.theta))) := by
  rw [h.2, hbits, wordSum_foldColumn]

/-- The same update against a successful call of the named `foldSums` executable. -/
theorem spec_foldSums {i : Input (F P)} {o : Ext (F P)} (w : UInt64)
    (hbits : i.bits = wordBits w) (h : Spec i o) (tl : OnBytes.Model.HTailF2)
    (hfold : (oneColumn w (toE i.theta)).foldSums 0 = some tl) :
    toE o = toE i.acc * toE i.theta ^ 32 +
      readE ((tl.gamX.getD 0 #[]).getD 0 OnBytes.zeroE) := by
  have hf := foldSums_word w (toE i.theta)
  rw [hfold] at hf
  simp only [Option.map_some, Option.some.injEq] at hf
  rw [hf, ← hbits]
  exact h.2

/-! These guards inspect the actual expanded constraint list with independent input variables. -/
def inputVars : Var Input (F P) := varFromOffset Input 0

#guard (main inputVars).localLength = 51
#guard ((main inputVars).operations 70).constraints.length = 115
#guard ((main inputVars).operations 70).constraints.all (fun e => e.degreeBound ≤ 3)
#guard ((main inputVars).operations 70).lookups.isEmpty
#guard ((main inputVars).operations 70).interactions.isEmpty

end FlashVerify.Lane.Lookup.K8Word
