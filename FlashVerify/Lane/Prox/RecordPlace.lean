import FlashVerify.Lane.Prox.RecordShapeNat

/-! Table dimensions computed from context cells, for `Own.placeFits`. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure OracleTableInput (base mask : Nat) (F : Type) where
  baseCount : F
  maskCount : F
  baseElls : Vector F base
  maskElls : Vector F mask
  code : F
  maskCode : F
  mainRows : F
  maskRows : F
  part : F
deriving ProvableStruct

def tableRows {base mask : Nat} (i : OracleTableInput base mask (F P)) : F P :=
  if i.part = 1 then i.maskRows else i.mainRows

def tableEll {base mask : Nat} (i : OracleTableInput base mask (F P)) : F P :=
  if i.part = 1 then (i.maskElls.toList.take i.maskCount.val).getD i.maskCode.val 0
  else (i.baseElls.toList.take i.baseCount.val).getD i.code.val 0

def oracleTableValue {base mask : Nat} (i : OracleTableInput base mask (F P)) : Nat :=
  OnBytes.ceilLog2 (tableRows i).val +
    if tableRows i = 0 then 0 else OnBytes.ceilLog2 (tableEll i).val

def oracleTableSmall {base mask : Nat} (i : OracleTableInput base mask (F P)) : Prop :=
  (tableRows i).val < 2 ^ 32 ∧ (tableEll i).val < 2 ^ 32

def oracleTableMain (base mask : Nat) (hb : base ≤ P) (hm : mask ≤ P)
    (i : Var (OracleTableInput base mask) (F P)) : Circuit (F P) (Expression (F P)) := do
  let tag ← Gadgets.IsZeroField.circuit (i.part - 1)
  let b ← scalarRead base hb ⟨i.baseCount, i.code, i.baseElls⟩
  let m ← scalarRead mask hm ⟨i.maskCount, i.maskCode, i.maskElls⟩
  let rows <== (1 - tag) * i.mainRows + tag * i.maskRows
  let ell <== (1 - tag) * b + tag * m
  let rowBits ← ceilLog2Circuit rows
  let placeBits ← ceilLog2Circuit ell
  let noRows ← Gadgets.IsZeroField.circuit rows
  let result <== rowBits + (1 - noRows) * placeBits
  return result

instance oracleTableElaborated (base mask : Nat) (hb : base ≤ P) (hm : mask ≤ P) :
    ElaboratedCircuit (F P) (OracleTableInput base mask) field (oracleTableMain base mask hb hm) := by
  elaborate_circuit

theorem oracleTable_value {base mask : Nat} (i : OracleTableInput base mask (F P))
    (tag b m rows ell rb pb nr result : F P)
    (ht : tag = if i.part = 1 then 1 else 0)
    (hb : b = (i.baseElls.toList.take i.baseCount.val).getD i.code.val 0)
    (hm : m = (i.maskElls.toList.take i.maskCount.val).getD i.maskCode.val 0)
    (hr : rows = (1 - tag) * i.mainRows + tag * i.maskRows)
    (he : ell = (1 - tag) * b + tag * m)
    (hrb : rb = (OnBytes.ceilLog2 rows.val : F P))
    (hpb : pb = (OnBytes.ceilLog2 ell.val : F P))
    (hnr : nr = if rows = 0 then 1 else 0)
    (hresult : result = rb + (1 - nr) * pb) : result = (oracleTableValue i : F P) := by
  have hrows : rows = tableRows i := by by_cases h : i.part = 1 <;> simp_all [tableRows]
  have hell : ell = tableEll i := by by_cases h : i.part = 1 <;> simp_all [tableEll]
  rw [hresult, hrb, hpb, hnr, hrows, hell]
  unfold oracleTableValue
  split_ifs <;> simp

theorem oracleTable_soundness (base mask : Nat) (hb : base ≤ P) (hm : mask ≤ P) :
    GeneralFormalCircuit.Soundness (Input := OracleTableInput base mask) (Output := field)
      (F P) (oracleTableMain base mask hb hm) (fun _ _ => True)
      (fun i o _ => o = (oracleTableValue i : F P)) := by
  circuit_proof_start [oracleTableMain, Gadgets.IsZeroField.circuit, scalarRead, ceilLog2Circuit]
  obtain ⟨ht, hb, hm, hr, he, hrb, hpb, hnr, hout⟩ := h_holds
  simp only [sub_eq_zero] at ht
  exact oracleTable_value
    (⟨input_baseCount, input_maskCount, input_baseElls, input_maskElls, input_code,
      input_maskCode, input_mainRows, input_maskRows, input_part⟩ : OracleTableInput base mask (F P))
    _ _ _ _ _ _ _ _ _ ht hb hm hr he hrb.2 hpb.2 hnr hout

theorem oracleTable_completeness (base mask : Nat) (hb : base ≤ P) (hm : mask ≤ P) :
    GeneralFormalCircuit.Completeness (Input := OracleTableInput base mask) (Output := field)
      (F P) (oracleTableMain base mask hb hm)
      (fun i _ _ => oracleTableSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [oracleTableMain, Gadgets.IsZeroField.circuit, scalarRead, ceilLog2Circuit]
  obtain ⟨ht, hb, hm, hr, he, hrb, hpb, hnr, hout⟩ := h_env
  simp only [sub_eq_zero] at ht
  by_cases h : input_part = 1 <;>
    simp_all [oracleTableSmall, tableRows, tableEll]

def oracleTable (base mask : Nat) (hb : base ≤ P) (hm : mask ≤ P) :
    GeneralFormalCircuit (F P) (OracleTableInput base mask) field where
  main := oracleTableMain base mask hb hm
  Assumptions _ _ := True
  Spec i o _ := o = (oracleTableValue i : F P)
  ProverAssumptions i _ _ := oracleTableSmall i
  soundness := oracleTable_soundness base mask hb hm
  completeness := oracleTable_completeness base mask hb hm

/-- The exact upstream record read by this component. The fields framed out
here (`logN`, randomness, pads, groups) do not occur in `Statement.tableBits`. -/
def oracleTableStatement {base mask : Nat} (i : OracleTableInput base mask (F P)) :
    OnBytes.Statement where
  codes := ⟨((i.baseElls.toList.take i.baseCount.val).map fun e =>
    (⟨0, e.val, 0⟩ : OnBytes.Code)).toArray,
    ((i.maskElls.toList.take i.maskCount.val).map fun e =>
      (⟨0, e.val, 0⟩ : OnBytes.Code)).toArray⟩
  oracles := #[{
    shape := {
      code := i.code.val
      maskCode := i.maskCode.val
      mainRows := i.mainRows.val
      maskRows := i.maskRows.val
    }
  }]

theorem oracleTableValue_spec {base mask : Nat} (i : OracleTableInput base mask (F P)) :
    oracleTableValue i = (oracleTableStatement i).tableBits 0 (part i.part) := by
  have getEll' {n : Nat} (xs : Vector (F P) n) (count index : F P) :
      (((xs.toList.map fun e => (⟨0, e.val, 0⟩ : OnBytes.Code)).take count.val)[index.val]?.getD default).ell =
        ((xs.toList.take count.val)[index.val]?.getD 0).val := by
    by_cases hc : index.val < count.val <;> by_cases hi : index.val < n <;>
      simp [List.getElem?_take, hc, hi]
    all_goals rfl
  by_cases htag : i.part = 1 <;>
    simp [oracleTableValue, tableRows, tableEll, oracleTableStatement,
      OnBytes.Statement.tableBits, OnBytes.Statement.rowBits, OnBytes.Statement.placeBits,
      OnBytes.OracleShape.rows, OnBytes.Code.logEll, part, htag, getEll',
      ZMod.val_eq_zero]

theorem oracleTable_upstream_soundness (base mask : Nat) (hb : base ≤ P) (hm : mask ≤ P) :
    GeneralFormalCircuit.Soundness (Input := OracleTableInput base mask) (Output := field)
      (F P) (oracleTableMain base mask hb hm) (fun _ _ => True)
      (fun i o _ => o = ((oracleTableStatement i).tableBits 0 (part i.part) : F P)) := by
  intro offset env vars input hi ha hh
  simpa only [oracleTableValue_spec] using
    oracleTable_soundness base mask hb hm offset env vars input hi ha hh

end FlashVerify.Lane.Prox.Record
