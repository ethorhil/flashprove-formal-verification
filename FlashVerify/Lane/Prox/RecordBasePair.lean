import FlashVerify.Lane.Prox.RecordGroup

/-! The base case's two oracle records. The input contains oracle data and
indices, never lookup-success bits or a `lastPairOk` verdict. -/
namespace FlashVerify.Lane.Prox.RecordBasePair
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc VerifiableInference.Desc.K12
open VerifiableInference.Desc.Prox (BasePar)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def oneSpec (c : OnBytes.Params.IoppStage) (s : ShapeCells (F P)) : Prop :=
  s.mainRows = 1 ∧ s.mainDeg = 3 ∧ s.code = (c.code : F P) ∧
    s.maskRows = 1 ∧ s.maskCode = (c.maskCode : F P)

def oneMain (c : OnBytes.Params.IoppStage) (s : Var ShapeCells (F P)) : Circuit (F P) Unit := do
  s.mainRows === 1
  s.mainDeg === 3
  s.code === Expression.const (c.code : F P)
  s.maskRows === 1
  s.maskCode === Expression.const (c.maskCode : F P)

instance oneElaborated (c : OnBytes.Params.IoppStage) :
    ElaboratedCircuit (F P) ShapeCells unit (oneMain c) := by elaborate_circuit

theorem one_soundness (c : OnBytes.Params.IoppStage) :
    FormalAssertion.Soundness (F P) (oneMain c) (fun _ => True) (oneSpec c) := by
  circuit_proof_start [oneMain]
  exact h_holds

theorem one_completeness (c : OnBytes.Params.IoppStage) :
    FormalAssertion.Completeness (F P) (oneMain c) (fun _ => True) (oneSpec c) := by
  circuit_proof_start [oneMain]
  exact h_spec

def one (c : OnBytes.Params.IoppStage) : FormalAssertion (F P) ShapeCells where
  main := oneMain c
  Spec := oneSpec c
  soundness := one_soundness c
  completeness := one_completeness c

theorem oneRowEach_of_spec (c : OnBytes.Params.IoppStage) (s : ShapeCells (F P))
    (hc : c.code < P) (hz : c.maskCode < P) (h : oneSpec c s) (o : OnBytes.Oracle)
    (hs : o.shape = shapeAbs s) : oneRowEach o c = true := by
  obtain ⟨h1, h3, hcode, hmask, hzcode⟩ := h
  have hp3 : (3 : Nat) < P := by norm_num [P, Code.pGold_eq]
  have hv1 : (1 : F P).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by norm_num [P, Code.pGold_eq])
  have hv3 : (3 : F P).val = 3 := ZMod.val_ofNat_of_lt hp3
  simp [oneRowEach, hs, shapeAbs, h1, h3, hcode, hmask, hzcode,
    ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hz, hv1, hv3]

def publicCodes (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage) (bp : BasePar) : Bool :=
  decide (c.code < P ∧ c.maskCode < P) && match codes.base[c.code]?, codes.mask[c.maskCode]? with
  | some k, some z =>
    (k.logN, k.ell, k.r) == (bp.C.a, bp.C.l, bp.C.r) &&
      (z.logN, z.ell, z.r) == (bp.Z.a, bp.Z.l, bp.Z.r)
  | _, _ => false

structure OracleData (F : Type) where
  shape : ShapeCells F
  sampled : F
  spent : F
  memberships : F
deriving ProvableStruct

def oracleDataOf {w : FrontSize} {F : Type} (x : FrontOracleCells w F) : OracleData F :=
  ⟨x.shape, x.sampled, x.spentAsMask, x.membershipCount⟩

abbrev OracleInput := ProvablePair field OracleData

def oracleSpec (member : Bool) (c : OnBytes.Params.IoppStage) (cap : Nat)
    (i : OracleInput (F P)) : Prop :=
  i.1 ≠ 0 → oneSpec c i.2.shape ∧
    if member then min i.2.memberships.val cap ≤ 1
    else maskSpec ⟨1, i.2.sampled, i.2.shape.answers, i.2.spent⟩

def shapeGateSpec (c : OnBytes.Params.IoppStage) (i : OracleInput (F P)) : Prop :=
  i.1 ≠ 0 → oneSpec c i.2.shape

def shapeGateMain (c : OnBytes.Params.IoppStage) (i : Var OracleInput (F P)) : Circuit (F P) Unit := do
  i.1 * (i.2.shape.mainRows - 1) === 0
  i.1 * (i.2.shape.mainDeg - 3) === 0
  i.1 * (i.2.shape.code - Expression.const (c.code : F P)) === 0
  i.1 * (i.2.shape.maskRows - 1) === 0
  i.1 * (i.2.shape.maskCode - Expression.const (c.maskCode : F P)) === 0

instance shapeGateElaborated (c : OnBytes.Params.IoppStage) :
    ElaboratedCircuit (F P) OracleInput unit (shapeGateMain c) := by elaborate_circuit

theorem shapeGate_soundness (c : OnBytes.Params.IoppStage) :
    FormalAssertion.Soundness (F P) (shapeGateMain c) (fun _ => True) (shapeGateSpec c) := by
  circuit_proof_start [shapeGateMain]
  have hi : (Expression.eval env input_var.1, ProvableStruct.eval env input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  obtain ⟨h1, h3, hc, hz, hzc⟩ := h_holds
  intro hg
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg),
    sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hg),
    sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hg),
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg),
    sub_eq_zero.mp ((mul_eq_zero.mp hzc).resolve_left hg)⟩

theorem shapeGate_completeness (c : OnBytes.Params.IoppStage) :
    FormalAssertion.Completeness (F P) (shapeGateMain c) (fun _ => True) (shapeGateSpec c) := by
  circuit_proof_start [shapeGateMain]
  have hi : (Expression.eval env.toEnvironment input_var.1,
      ProvableStruct.eval env.toEnvironment input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  by_cases hg : Expression.eval env.toEnvironment input_var.1 = 0
  · simp only [hg, zero_mul, and_self]
  · obtain ⟨h1, h3, hc, hz, hzc⟩ := h_spec hg
    dsimp only at h1 h3 hc hz hzc
    simp only [h1, h3, hc, hz, hzc, sub_self, mul_zero, and_self]

def shapeGate (c : OnBytes.Params.IoppStage) : FormalAssertion (F P) OracleInput where
  main := shapeGateMain c
  Spec := shapeGateSpec c
  soundness := shapeGate_soundness c
  completeness := shapeGate_completeness c

theorem present_yes (n : Nat) (count index out : F P)
    (h : presentSpec n ⟨count, index⟩ out) (h1 : out = 1) : index.val < min count.val n := by
  by_contra hn
  simp only [presentSpec, if_neg hn] at h
  exact zero_ne_one (h.symm.trans h1)

theorem many_zero (n : Nat) (count out : F P)
    (h : presentSpec n ⟨count, 1⟩ out) : out = 0 ↔ min count.val n ≤ 1 := by
  simp only [presentSpec] at h
  rw [h, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < P by norm_num [P, Code.pGold_eq])]
  split_ifs <;> simp_all <;> omega

def memberMain (c : OnBytes.Params.IoppStage) (cap : Nat) (hc : cap ≤ P)
    (i : Var OracleInput (F P)) : Circuit (F P) Unit := do
  shapeGate c i
  let many ← present cap hc ⟨i.2.memberships, 1⟩
  i.1 * many === 0

instance memberElaborated (c : OnBytes.Params.IoppStage) (cap : Nat) (hc : cap ≤ P) :
    ElaboratedCircuit (F P) OracleInput unit (memberMain c cap hc) := by elaborate_circuit

theorem member_soundness (c : OnBytes.Params.IoppStage) (cap : Nat) (hc : cap ≤ P) :
    FormalAssertion.Soundness (F P) (memberMain c cap hc) (fun _ => True)
      (oracleSpec true c cap) := by
  circuit_proof_start [memberMain, shapeGate, present]
  have hi : (Expression.eval env input_var.1, ProvableStruct.eval env input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  obtain ⟨hshape, hmany, hgm⟩ := h_holds
  intro hg
  refine ⟨hshape hg, ?_⟩
  exact (many_zero _ _ _ hmany).mp ((mul_eq_zero.mp hgm).resolve_left hg)

theorem member_completeness (c : OnBytes.Params.IoppStage) (cap : Nat) (hc : cap ≤ P) :
    FormalAssertion.Completeness (F P) (memberMain c cap hc) (fun _ => True)
      (oracleSpec true c cap) := by
  circuit_proof_start [memberMain, shapeGate, present]
  have hi : (Expression.eval env.toEnvironment input_var.1,
      ProvableStruct.eval env.toEnvironment input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  refine ⟨fun hg => (h_spec hg).1, ?_⟩
  by_cases hg : Expression.eval env.toEnvironment input_var.1 = 0
  · simp only [hg, zero_mul]
  · have hmany : min (ProvableStruct.eval env.toEnvironment input_var.2).memberships.val cap ≤ 1 :=
      (h_spec hg).2
    rw [(many_zero _ _ _ h_env).mpr hmany, mul_zero]

def memberCircuit (c : OnBytes.Params.IoppStage) (cap : Nat) (hc : cap ≤ P) :
    FormalAssertion (F P) OracleInput where
  main := memberMain c cap hc
  Spec := oracleSpec true c cap
  soundness := member_soundness c cap hc
  completeness := member_completeness c cap hc

def maskMain (c : OnBytes.Params.IoppStage) (i : Var OracleInput (F P)) : Circuit (F P) Unit := do
  shapeGate c i
  mask ⟨i.1, i.2.sampled, i.2.shape.answers, i.2.spent⟩

instance maskElaborated (c : OnBytes.Params.IoppStage) :
    ElaboratedCircuit (F P) OracleInput unit (maskMain c) := by elaborate_circuit

theorem mask_soundness (c : OnBytes.Params.IoppStage) (cap : Nat) :
    FormalAssertion.Soundness (F P) (maskMain c) (fun _ => True) (oracleSpec false c cap) := by
  circuit_proof_start [maskMain, shapeGate, RecordFront.mask]
  have hi : (Expression.eval env input_var.1, ProvableStruct.eval env input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  intro hg
  refine ⟨h_holds.1 hg, ?_⟩
  intro _
  exact h_holds.2 hg

theorem mask_completeness (c : OnBytes.Params.IoppStage) (cap : Nat) :
    FormalAssertion.Completeness (F P) (maskMain c) (fun _ => True) (oracleSpec false c cap) := by
  circuit_proof_start [maskMain, shapeGate, RecordFront.mask]
  have hi : (Expression.eval env.toEnvironment input_var.1,
      ProvableStruct.eval env.toEnvironment input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  exact ⟨fun hg => (h_spec hg).1, fun hg => (h_spec hg).2 one_ne_zero⟩

def maskCircuit (c : OnBytes.Params.IoppStage) (cap : Nat) :
    FormalAssertion (F P) OracleInput where
  main := maskMain c
  Spec := oracleSpec false c cap
  soundness := mask_soundness c cap
  completeness := mask_completeness c cap

def oracle (member : Bool) (c : OnBytes.Params.IoppStage) (cap : Nat) (hc : cap ≤ P) :
    FormalAssertion (F P) OracleInput :=
  if member then memberCircuit c cap hc else maskCircuit c cap

theorem oracle_length (member : Bool) (c : OnBytes.Params.IoppStage) (cap : Nat) (hc : cap ≤ P)
    (i : Var OracleInput (F P)) :
    (oracle member c cap hc).localLength i = (oracle member c cap hc).localLength default := by
  cases member <;> simp +instances [oracle, memberCircuit, maskCircuit, memberMain,
    maskMain, shapeGate, present, RecordFront.mask, circuit_norm]

structure Inputs (w : FrontSize) (F : Type) where
  count : F
  member : F
  star : F
  oracles : Vector (OracleData F) w.oracles
deriving ProvableStruct

def inputOf {w : FrontSize} {F : Type} (member : F) (x : FrontCells w F) : Inputs w F :=
  ⟨x.oracleCount, member, x.mask, x.oracles.map oracleDataOf⟩

def oracleAt {w : FrontSize} (i : Inputs w (F P)) (index : F P) : OracleData (F P) :=
  (i.oracles.toList.take i.count.val).getD index.val (zeroValue OracleData)

def Spec {w : FrontSize} (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage)
    (bp : BasePar) (i : Inputs w (F P)) : Prop :=
  publicCodes codes c bp = true ∧
  i.member.val < min i.count.val w.oracles ∧ i.star.val < min i.count.val w.oracles ∧
  i.member ≠ i.star ∧
  oracleSpec true c w.memberships (1, oracleAt i i.member) ∧
  oracleSpec false c w.memberships (1, oracleAt i i.star)

def main (w : FrontSize) (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage)
    (bp : BasePar) (ho : w.oracles ≤ P) (hm : w.memberships ≤ P)
    (i : Var (Inputs w) (F P)) : Circuit (F P) Unit := do
  RecordGroup.publicGuard (publicCodes codes c bp) ()
  let mp ← present w.oracles ho ⟨i.count, i.member⟩
  let sp ← present w.oracles ho ⟨i.count, i.star⟩
  mp === 1
  sp === 1
  let eq ← Gadgets.IsZeroField.circuit (i.member - i.star)
  eq === 0
  let m ← structRead OracleData w.oracles ho ⟨i.count, i.member, i.oracles⟩
  let s ← structRead OracleData w.oracles ho ⟨i.count, i.star, i.oracles⟩
  memberCircuit c w.memberships hm (1, m)
  maskCircuit c w.memberships (1, s)

instance elaborated (w : FrontSize) (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage)
    (bp : BasePar) (ho : w.oracles ≤ P) (hm : w.memberships ≤ P) :
    ElaboratedCircuit (F P) (Inputs w) unit (main w codes c bp ho hm) := by
  elaborate_circuit_with {
    localLength _ := 140 * w.oracles + 7 * w.memberships + 69
    output _ _ := ()
    channelsWithGuarantees := []
  } using by
    and_intros
    · intro input
      simp +arith +instances [main, memberCircuit, maskCircuit, memberMain, maskMain,
        shapeGate, present, structRead, RecordFront.mask, circuit_norm]
      <;> ring
    · intros
      rfl
    · simp +instances [main, memberCircuit, maskCircuit, memberMain, maskMain,
        shapeGate, present, structRead, RecordFront.mask, circuit_norm]

theorem soundness (w : FrontSize) (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage)
    (bp : BasePar) (ho : w.oracles ≤ P) (hm : w.memberships ≤ P) :
    FormalAssertion.Soundness (F P) (main w codes c bp ho hm) (fun _ => True) (Spec codes c bp) := by
  circuit_proof_start [main, RecordGroup.publicGuard, present, Gadgets.IsZeroField.circuit,
    structRead, memberCircuit, maskCircuit]
  obtain ⟨hc, hmem, hstar, hos⟩ := h_input
  obtain ⟨hcode, hmp, hsp, hm1, hs1, heq, heq0, hmr, hsr, hmo, hso⟩ := h_holds
  let ii : Inputs w (F P) := ⟨input_count, input_member, input_star, input_oracles⟩
  simp only [structReadSpec, hos] at hmr hsr
  change _ = oracleAt ii ii.member at hmr
  change _ = oracleAt ii ii.star at hsr
  refine ⟨hcode, present_yes _ _ _ _ hmp hm1, present_yes _ _ _ _ hsp hs1, ?_, ?_, ?_⟩
  · intro he
    simp only [he, sub_self, if_true] at heq
    exact one_ne_zero (heq.symm.trans heq0)
  · simpa only [circuit_norm, hmr] using hmo
  · simpa only [circuit_norm, hsr] using hso

theorem completeness (w : FrontSize) (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage)
    (bp : BasePar) (ho : w.oracles ≤ P) (hm : w.memberships ≤ P) :
    FormalAssertion.Completeness (F P) (main w codes c bp ho hm) (fun _ => True) (Spec codes c bp) := by
  circuit_proof_start [main, RecordGroup.publicGuard, present, Gadgets.IsZeroField.circuit,
    structRead, memberCircuit, maskCircuit]
  obtain ⟨hc, hmem, hstar, hos⟩ := h_input
  obtain ⟨hmp, hsp, heq, hmr, hsr⟩ := h_env
  obtain ⟨hcode, hmi, hsi, hne, hmo, hso⟩ := h_spec
  let ii : Inputs w (F P) := ⟨input_count, input_member, input_star, input_oracles⟩
  simp only [structReadSpec, hos] at hmr hsr
  change _ = oracleAt ii ii.member at hmr
  change _ = oracleAt ii ii.star at hsr
  have hn : input_member - input_star ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨hcode, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [presentSpec, if_pos hmi] using hmp
  · simpa only [presentSpec, if_pos hsi] using hsp
  · simpa only [if_neg hn] using heq
  · simpa only [circuit_norm, hmr] using hmo
  · simpa only [circuit_norm, hsr] using hso

theorem lastPairOk_of_reads (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage)
    (bp : BasePar) (S : OnBytes.Statement) (member star : Nat) (m s : OnBytes.Oracle)
    (hcode : publicCodes codes c bp = true) (hc : S.codes = codes)
    (hm : S.oracles[member]? = some m) (hs : S.oracles[star]? = some s)
    (hn : star ≠ member) (hmOne : oneRowEach m c = true) (hmLen : m.groups.length ≤ 1)
    (hsOne : oneRowEach s c = true)
    (hmask : s.sampled = false ∧ s.shape.answers = 0 ∧ s.spentAsMask = false) :
    lastPairOk bp S c member star = true := by
  cases hk : codes.base[c.code]? with
  | none => simp [publicCodes, hk] at hcode
  | some k =>
    cases hz : codes.mask[c.maskCode]? with
    | none => simp [publicCodes, hk, hz] at hcode
    | some z =>
      simp only [publicCodes, hk, hz, Bool.and_eq_true, decide_eq_true_eq] at hcode
      simpa only [lastPairOk, hc, hk, hz, hm, hs, hmOne, hsOne,
        hmask.1, hmask.2.1, hmask.2.2, Bool.not_false, Nat.beq_eq_true_eq,
        Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_true, true_and, and_assoc] using
          And.intro hcode.2 (And.intro hn hmLen)

theorem lastPairOk_of_spec {w : FrontSize} (codes : OnBytes.Codes) (c : OnBytes.Params.IoppStage)
    (bp : BasePar) (frame : T12) (x : FrontCells w (F P)) (member : F P)
    (h : Spec codes c bp (inputOf member x)) :
    lastPairOk bp (frontAbs codes frame x).st c member.val x.mask.val = true := by
  obtain ⟨hcode, hmi, hsi, hne, hmo, hso⟩ := h
  change member.val < min x.oracleCount.val w.oracles at hmi
  change x.mask.val < min x.oracleCount.val w.oracles at hsi
  have hmi' : member.val < w.oracles := by omega
  have hsi' : x.mask.val < w.oracles := by omega
  have hmo' : oracleSpec true c w.memberships (1, oracleDataOf x.oracles[member.val]) := by
    simpa [oracleAt, inputOf, List.getD_eq_getElem?_getD, List.getElem?_take,
      hmi', show member.val < x.oracleCount.val by omega] using hmo
  have hso' : oracleSpec false c w.memberships (1, oracleDataOf x.oracles[x.mask.val]) := by
    simpa [oracleAt, inputOf, List.getD_eq_getElem?_getD, List.getElem?_take,
      hsi', show x.mask.val < x.oracleCount.val by omega] using hso
  have hmoData := hmo' (by exact one_ne_zero)
  have hsoData := hso' (by exact one_ne_zero)
  simp only [oracleDataOf, Bool.true_eq, Bool.false_eq_true, if_true, if_false] at hmoData hsoData
  let m := frontOracleAbs (frame.st.oracles.getD member.val default) x.oracles[member.val]
  let s := frontOracleAbs (frame.st.oracles.getD x.mask.val default) x.oracles[x.mask.val]
  have hm : (frontAbs codes frame x).st.oracles[member.val]? = some m :=
    by simp [frontAbs, m, List.getElem?_take, hmi', show member.val < x.oracleCount.val by omega]
  have hs : (frontAbs codes frame x).st.oracles[x.mask.val]? = some s :=
    by simp [frontAbs, s, List.getElem?_take, hsi', show x.mask.val < x.oracleCount.val by omega]
  have hbounds : c.code < P ∧ c.maskCode < P :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hcode).1
  have hmOne := oneRowEach_of_spec c _ hbounds.1 hbounds.2 hmoData.1 m rfl
  have hsOne := oneRowEach_of_spec c _ hbounds.1 hbounds.2 hsoData.1 s rfl
  have hmask := mask_of_spec (frame.st.oracles.getD x.mask.val default)
    x.oracles[x.mask.val] 1 one_ne_zero hsoData.2
  have hmLen : m.groups.length ≤ 1 := by simpa [m, frontOracleAbs] using hmoData.2
  have hn : x.mask.val ≠ member.val := by
    intro he
    exact hne ((val_eq_iff _ _).mp he.symm)
  exact lastPairOk_of_reads codes c bp (frontAbs codes frame x).st member.val x.mask.val m s
    hcode rfl hm hs hn hmOne hmLen hsOne hmask

theorem lastPairOk_of_circuit {w : FrontSize} (codes : OnBytes.Codes)
    (c : OnBytes.Params.IoppStage) (bp : BasePar) (frame : T12)
    (x : FrontCells w (F P)) (member : F P) (ho : w.oracles ≤ P) (hm : w.memberships ≤ P)
    (offset : Nat) (env : Environment (F P)) (iv : Var (Inputs w) (F P))
    (hi : eval env iv = inputOf member x)
    (hh : ConstraintsHold.Soundness env ((main w codes c bp ho hm iv).operations offset)) :
    lastPairOk bp (frontAbs codes frame x).st c member.val x.mask.val = true :=
  lastPairOk_of_spec codes c bp frame x member
    ((soundness w codes c bp ho hm offset env iv _ hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordBasePair
