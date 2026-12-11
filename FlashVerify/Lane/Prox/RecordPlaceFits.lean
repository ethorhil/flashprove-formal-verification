import FlashVerify.Lane.Prox.RecordContext
import FlashVerify.Lane.Prox.RecordPlace
import FlashVerify.Lane.Prox.RecordGatedRead
import FlashVerify.Lane.Prox.RecordGatedRange
import FlashVerify.Lane.Prox.RecordTensorOrder

/-! Placement checks over the same carried context as rowL. Oracle presence,
membership, dimensions and index bounds are computed, including for changing
oracle and part tags. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure PlaceFitsInput (w : RowContextSize) (F : Type) where
  enabled : F
  context : RowContextCells w F
  group : RowGroupCells w.members F
  oracle : F
  part : F
  checkVars : F
  vars : F
  index : F
deriving ProvableStruct

def shapeTableInput {w : RowContextSize} {F : Type} (c : RowContextCells w F)
    (o : RowOracleCells w.pads F) (tag : F) : OracleTableInput w.baseCodes w.maskCodes F :=
  ⟨c.baseCodeCount, c.maskCodeCount, c.baseCodes.map CodeCells.ell,
    c.maskCodes.map CodeCells.ell, o.code, o.maskCode, o.mainRows, o.maskRows, tag⟩

theorem shapeTableInput_eval {w : RowContextSize} (env : Environment (F P))
    (c : RowContextCells w (Expression (F P))) (o : RowOracleCells w.pads (Expression (F P)))
    (tag : Expression (F P)) :
    ProvableStruct.eval env (shapeTableInput c o tag) =
      shapeTableInput (ProvableStruct.eval env c) (ProvableStruct.eval env o) (env tag) := by
  cases c
  cases o
  simp only [shapeTableInput, circuit_norm, eval_vector, Vector.map_map, Function.comp_def]

theorem shapeTableInput_spec {w : RowContextSize} (c : RowContextCells w (F P))
    (o : RowOracleCells w.pads (F P)) (tag key : F P)
    (ho : (rowStatementAbs c).oracles[key.val]? = some (rowOracleAbs o)) :
    oracleTableValue (shapeTableInput c o tag) = (rowStatementAbs c).tableBits key.val (part tag) := by
  rw [oracleTableValue_spec]
  have codes {n : Nat} (xs : Vector (CodeCells (F P)) n) (cnt k : F P) :
      ((((xs.map CodeCells.ell).toList.take cnt.val).map fun e =>
        (⟨0, e.val, 0⟩ : OnBytes.Code)).toArray.getD k.val default).logEll =
      (((xs.toList.take cnt.val).toArray.map codeAbs).getD k.val default).logEll := by
    by_cases hk : k.val < min cnt.val n
    · have hcnt : k.val < cnt.val := by omega
      have hn : k.val < n := by omega
      simp [Array.getD, List.getElem?_take, List.getElem?_map, hcnt, hn, codeAbs,
        OnBytes.Code.logEll]
    · simp [Array.getD, List.getElem?_take, List.getElem?_map, hk, codeAbs, OnBytes.Code.logEll]
  by_cases htag : tag = 1 <;>
    simp only [OnBytes.Statement.tableBits, OnBytes.Statement.rowBits,
      OnBytes.Statement.placeBits, ho, oracleTableStatement, shapeTableInput,
      Array.getElem?_singleton, Option.some.injEq, Option.getD_some,
      rowOracleAbs, OnBytes.OracleShape.rows, part, htag, ↓reduceIte]
  all_goals
    split_ifs <;> simp_all [rowStatementAbs, codes]

theorem oracleTableValue_bound {b m : Nat} (i : OracleTableInput b m (F P)) :
    oracleTableValue i ≤ 128 := by
  have bound (x : F P) : OnBytes.ceilLog2 x.val ≤ 64 := by
    by_contra hn
    have h := (ceilLog2_threshold x.val 64).1 (by omega)
    have hx := x.val_lt
    have hP : P < 2 ^ 64 := by norm_num [P, Code.pGold_eq]
    omega
  unfold oracleTableValue
  have h1 := bound (tableRows i)
  have h2 := bound (tableEll i)
  split_ifs <;> omega

def placeFitsSpec {w : RowContextSize} (i : PlaceFitsInput w (F P)) (bits : F P) : Prop :=
  i.enabled = 1 →
    bits.val = (rowStatementAbs i.context).tableBits i.oracle.val (part i.part) ∧
    Own.placeFits (rowStatementAbs i.context) (rowGroupAbs i.group) i.oracle.val (part i.part)
      bits.val i.index.val = true ∧
    (i.checkVars = 1 → i.vars.val = bits.val)

def placeFitsMain (w : RowContextSize) (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P)
    (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (i : Var (PlaceFitsInput w) (F P)) : Circuit (F P) (Expression (F P)) := do
  let member ← membership w.members hn ⟨i.group.memberCount, i.oracle, i.group.member⟩
  i.enabled * (1 - member) === 0
  let oracle ← gatedRecord w.oracles ho (i.enabled, (i.context.oracleCount, (i.oracle, i.context.oracles)))
  let tag ← Gadgets.IsZeroField.circuit (i.part - 1)
  let rows <== (1 - tag) * oracle.mainRows + tag * oracle.maskRows
  let empty ← Gadgets.IsZeroField.circuit rows
  i.enabled * empty === 0
  let bits ← oracleTable w.baseCodes w.maskCodes hb hm (shapeTableInput i.context oracle i.part)
  i.enabled * i.checkVars * (i.vars - bits) === 0
  gatedRange ⟨i.enabled, i.index, bits⟩
  return bits

instance placeFitsElaborated (w : RowContextSize) (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P)
    (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    ElaboratedCircuit (F P) (PlaceFitsInput w) field (placeFitsMain w hb hm ho hn) := by
  elaborate_circuit

theorem membership_upstream {n : Nat} (count key : F P) (data : Vector (F P) n)
    (flag : F P) (h : membershipSpec ⟨count, key, data⟩ flag) (hf : flag = 1) :
    ((data.toList.take count.val).toArray.map ZMod.val).contains key.val = true := by
  have hm : ∃ k : Fin n, k.val < count.val ∧ data[k] = key := by
    by_contra hn
    simp only [Fin.getElem_fin] at hn
    simp [membershipSpec, hn, hf] at h
  obtain ⟨k, hc, hk⟩ := hm
  rw [Array.contains_iff_mem]
  apply Array.mem_map.mpr
  refine ⟨data[k], ?_, congrArg ZMod.val hk⟩
  rw [List.mem_toArray]
  have hmem := List.getElem_mem (l := data.toList.take count.val)
    (n := k.val) (by simp; omega)
  simpa using hmem

theorem placeFits_value {w : RowContextSize} (i : PlaceFitsInput w (F P))
    (member tag rows empty bits : F P) (o : RowOracleCells w.pads (F P))
    (hm : membershipSpec ⟨i.group.memberCount, i.oracle, i.group.member⟩ member)
    (hmg : i.enabled * (1 - member) = 0)
    (ho : gatedRecordSpec (i.enabled, (i.context.oracleCount, (i.oracle, i.context.oracles))) o)
    (ht : tag = if i.part = 1 then 1 else 0)
    (hr : rows = (1 - tag) * o.mainRows + tag * o.maskRows)
    (he : empty = if rows = 0 then 1 else 0)
    (heg : i.enabled * empty = 0)
    (hb : bits = (oracleTableValue (shapeTableInput i.context o i.part) : F P))
    (hv : i.enabled * i.checkVars * (i.vars - bits) = 0)
    (hi : i.index.val < 2 ^ 32 ∧ (i.enabled = 1 → i.index.val < 2 ^ bits.val)) :
    placeFitsSpec i bits := by
  intro hen
  obtain ⟨hcap, hcount, ho⟩ := ho.2 hen
  have horacle : (rowStatementAbs i.context).oracles[i.oracle.val]? = some (rowOracleAbs o) := by
    simp only [rowStatementAbs, Array.getElem?_map, List.getElem?_toArray,
      List.getElem?_take, hcount, ↓reduceIte, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hcap, Option.map_some, ho]
  have htbits := shapeTableInput_spec i.context o i.part i.oracle horacle
  have hbitsP : oracleTableValue (shapeTableInput i.context o i.part) < P := by
    have := oracleTableValue_bound (shapeTableInput i.context o i.part)
    have := record_pow_lt 32 (by omega)
    omega
  have hbits : bits.val = (rowStatementAbs i.context).tableBits i.oracle.val (part i.part) := by
    rw [hb, ZMod.val_natCast_of_lt hbitsP, htbits]
  refine ⟨hbits, ?_, ?_⟩
  · have hmem := membership_upstream _ _ _ _ hm (gate_flag _ _ hen hmg)
    change (rowGroupAbs i.group).members.contains i.oracle.val = true at hmem
    have hempty : empty = 0 := by simpa [hen] using heg
    have hrows : rows ≠ 0 := by intro hz; simp [hz, hempty] at he
    have htable : Own.tableThere (rowStatementAbs i.context) i.oracle.val (part i.part) = true := by
      rw [Own.tableThere, horacle]
      have hpos : 0 < rows.val := by
        exact Nat.pos_of_ne_zero (fun hz => hrows (ZMod.val_injective P (by simpa using hz)))
      by_cases htag : i.part = 1 <;>
        simp_all [rowOracleAbs, OnBytes.OracleShape.rows, part]
    simp only [Own.placeFits, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hmem, htable⟩, by rw [hbits]; simp⟩, by simpa only [hbits] using hi.2 hen⟩
  · intro hcheck
    have heq : i.vars = bits := by
      simpa only [hen, hcheck, one_mul, sub_eq_zero] using hv
    exact congrArg ZMod.val heq

theorem placeFits_soundness (w : RowContextSize) (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P)
    (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    GeneralFormalCircuit.Soundness (Input := PlaceFitsInput w) (Output := field) (F P)
      (placeFitsMain w hb hm ho hn) (fun _ _ => True)
      (fun i bits _ => placeFitsSpec i bits) := by
  circuit_proof_start [placeFitsMain, membership, gatedRecord, Gadgets.IsZeroField.circuit,
    oracleTable, gatedRange, shapeTableInput_eval]
  obtain ⟨hm, hmg, ho, ht, hr, he, heg, hb, hv, hi⟩ := h_holds
  simp only [sub_eq_zero] at ht
  exact placeFits_value
    (⟨input_enabled,
      ⟨input_context_baseCodeCount, input_context_maskCodeCount, input_context_oracleCount,
        input_context_groupCount, input_context_baseCodes, input_context_maskCodes,
        input_context_oracles, input_context_groups, input_context_group⟩,
      ⟨input_group_inRun, input_group_memberCount, input_group_member⟩, input_oracle, input_part,
      input_checkVars, input_vars, input_index⟩ : PlaceFitsInput w (F P))
    _ _ _ _ _ _ hm hmg ho ht hr he heg hb hv hi

def placeFitsHonest {w : RowContextSize} (i : PlaceFitsInput w (F P)) : Prop :=
  IsBool i.enabled ∧ IsBool i.checkVars ∧ i.index.val < 2 ^ 32 ∧
  (i.enabled = 1 →
    Own.placeFits (rowStatementAbs i.context) (rowGroupAbs i.group) i.oracle.val (part i.part)
      ((rowStatementAbs i.context).tableBits i.oracle.val (part i.part)) i.index.val = true ∧
    (i.checkVars = 1 → i.vars.val = (rowStatementAbs i.context).tableBits i.oracle.val (part i.part))) ∧
  (∀ o : RowOracleCells w.pads (F P),
    recordReadSpec (i.context.oracleCount, (i.oracle, i.context.oracles)) o →
      oracleTableSmall (shapeTableInput i.context o i.part))

theorem placeFits_members {w : RowContextSize} (i : PlaceFitsInput w (F P))
    (h : ((rowGroupAbs i.group).members.contains i.oracle.val) = true) :
    ∃ k : Fin w.members, k.val < i.group.memberCount.val ∧ i.group.member[k] = i.oracle := by
  rw [Array.contains_iff_mem] at h
  obtain ⟨x, hx, hxkey⟩ := Array.mem_map.mp h
  rw [List.mem_toArray] at hx
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hx
  have hmin : k < min i.group.memberCount.val w.members := by simpa using hk
  have hcap : k < w.members := by omega
  refine ⟨⟨k, hcap⟩, by dsimp; omega, ?_⟩
  apply ZMod.val_injective
  simpa only [List.getElem_take, Vector.getElem_toList, Fin.getElem_fin] using
    (congrArg ZMod.val he).trans hxkey

theorem placeFits_oracle_bounds {w : RowContextSize} (i : PlaceFitsInput w (F P))
    (h : Own.tableThere (rowStatementAbs i.context) i.oracle.val (part i.part) = true) :
    i.oracle.val < i.context.oracleCount.val ∧ i.oracle.val < w.oracles := by
  by_contra hn
  have hn' : ¬ i.oracle.val < min i.context.oracleCount.val w.oracles := by omega
  simp [Own.tableThere, rowStatementAbs, List.getElem?_take, hn'] at h

theorem membership_flag_of_member {n : Nat} (count key : F P) (data : Vector (F P) n)
    (flag : F P) (h : membershipSpec ⟨count, key, data⟩ flag)
    (hm : ∃ k : Fin n, k.val < count.val ∧ data[k] = key) : flag = 1 := by
  unfold membershipSpec at h
  dsimp only at h
  simp only [Fin.getElem_fin] at h hm
  exact h.trans (if_pos hm)

theorem placeFits_complete_value {w : RowContextSize} (i : PlaceFitsInput w (F P))
    (member tag rows empty bits : F P) (o : RowOracleCells w.pads (F P))
    (ha : placeFitsHonest i)
    (hm : membershipSpec ⟨i.group.memberCount, i.oracle, i.group.member⟩ member)
    (ho : recordReadSpec (i.context.oracleCount, (i.oracle, i.context.oracles)) o)
    (ht : tag = if i.part = 1 then 1 else 0)
    (hr : rows = (1 - tag) * o.mainRows + tag * o.maskRows)
    (he : empty = if rows = 0 then 1 else 0)
    (hb : bits = (oracleTableValue (shapeTableInput i.context o i.part) : F P)) :
    i.enabled * (1 - member) = 0 ∧
    (IsBool i.enabled ∧ (i.enabled = 1 →
      i.oracle.val < i.context.oracleCount.val ∧ i.oracle.val < w.oracles)) ∧
    i.enabled * empty = 0 ∧ oracleTableSmall (shapeTableInput i.context o i.part) ∧
    i.enabled * i.checkVars * (i.vars - bits) = 0 ∧
    (i.index.val < 2 ^ 32 ∧ IsBool i.enabled ∧ (i.enabled = 1 → i.index.val < 2 ^ bits.val)) := by
  obtain ⟨hen, hcheck, hidx, hactive, hsmall⟩ := ha
  have hbsmall := hsmall o ho
  refine ⟨?_, ⟨hen, ?_⟩, ?_, hbsmall, ?_, hidx, hen, ?_⟩
  all_goals
    rcases hen with hzero | hone
    · simp [hzero]
    · obtain ⟨hfit, hvars⟩ := hactive hone
      have hfit' := hfit
      simp only [Own.placeFits, Bool.and_eq_true, decide_eq_true_eq] at hfit'
      obtain ⟨⟨⟨hmem, htable⟩, _⟩, hrange⟩ := hfit'
      have hbounds := placeFits_oracle_bounds i htable
      have horec := recordReadSpec_get (i.context.oracleCount, (i.oracle, i.context.oracles)) o ho
        hbounds.1 hbounds.2
      have horacle : (rowStatementAbs i.context).oracles[i.oracle.val]? = some (rowOracleAbs o) := by
        simp only [rowStatementAbs, Array.getElem?_map, List.getElem?_toArray,
          List.getElem?_take, hbounds.1, ↓reduceIte, Vector.getElem?_toList,
          Vector.getElem?_eq_getElem hbounds.2, Option.map_some, horec]
      have htb := shapeTableInput_spec i.context o i.part i.oracle horacle
      have hbp : oracleTableValue (shapeTableInput i.context o i.part) < P := by
        have := oracleTableValue_bound (shapeTableInput i.context o i.part)
        have := record_pow_lt 32 (by omega)
        omega
      have hbits : bits.val = (rowStatementAbs i.context).tableBits i.oracle.val (part i.part) := by
        rw [hb, ZMod.val_natCast_of_lt hbp, htb]
      solve
      | intro _; exact hbounds
      | have hm1 := membership_flag_of_member _ _ _ _ hm (placeFits_members i hmem)
        simp only [hm1, sub_self, mul_zero]
      | have hrows : rows ≠ 0 := by
          have hpos : 0 < (rowOracleAbs o).shape.rows (part i.part) := by
            simpa only [Own.tableThere, horacle, Option.any_some, decide_eq_true_eq] using htable
          by_cases htag : i.part = 1 <;>
            simp_all [rowOracleAbs, OnBytes.OracleShape.rows, part, ZMod.val_eq_zero]
        simp [he, hrows]
      | rcases hcheck with hz | hc
        · simp [hz]
        · have hv : i.vars = bits := ZMod.val_injective P ((hvars hc).trans hbits.symm)
          simp [hv]
      | intro _; simpa only [hbits] using hrange

theorem placeFits_read_domain {w : RowContextSize} (i : PlaceFitsInput w (F P))
    (ha : placeFitsHonest i) : IsBool i.enabled ∧
      (i.enabled = 1 → i.oracle.val < i.context.oracleCount.val ∧ i.oracle.val < w.oracles) := by
  refine ⟨ha.1, ?_⟩
  intro hen
  have h := (ha.2.2.2.1 hen).1
  have ht : Own.tableThere (rowStatementAbs i.context) i.oracle.val (part i.part) = true := by
    simp only [Own.placeFits, Bool.and_eq_true] at h
    exact h.1.1.2
  exact placeFits_oracle_bounds i ht

theorem placeFits_completeness (w : RowContextSize) (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P)
    (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    GeneralFormalCircuit.Completeness (Input := PlaceFitsInput w) (Output := field) (F P)
      (placeFitsMain w hb hm ho hn) (fun i _ _ => placeFitsHonest i) (fun _ _ _ => True) := by
  circuit_proof_start [placeFitsMain, membership, gatedRecord, Gadgets.IsZeroField.circuit,
    oracleTable, gatedRange, shapeTableInput_eval]
  obtain ⟨hm, ho, ht, hr, he, hb, _⟩ := h_env
  have hd := placeFits_read_domain
    (⟨input_enabled,
      ⟨input_context_baseCodeCount, input_context_maskCodeCount, input_context_oracleCount,
        input_context_groupCount, input_context_baseCodes, input_context_maskCodes,
        input_context_oracles, input_context_groups, input_context_group⟩,
      ⟨input_group_inRun, input_group_memberCount, input_group_member⟩, input_oracle, input_part,
      input_checkVars, input_vars, input_index⟩ : PlaceFitsInput w (F P)) h_assumptions
  have ho' := (ho hd).1
  simp only [sub_eq_zero] at ht
  have hb' := hb (h_assumptions.2.2.2.2 _ ho')
  have h := placeFits_complete_value
    (⟨input_enabled,
      ⟨input_context_baseCodeCount, input_context_maskCodeCount, input_context_oracleCount,
        input_context_groupCount, input_context_baseCodes, input_context_maskCodes,
        input_context_oracles, input_context_groups, input_context_group⟩,
      ⟨input_group_inRun, input_group_memberCount, input_group_member⟩, input_oracle, input_part,
      input_checkVars, input_vars, input_index⟩ : PlaceFitsInput w (F P))
    _ _ _ _ _ _ h_assumptions hm ho' ht hr he hb'
  obtain ⟨hmg, hread, heg, hsmall, hv, hi⟩ := h
  exact ⟨hmg, hread, hr, heg, hsmall, hv, hi⟩

def placeFits (w : RowContextSize) (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P)
    (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    GeneralFormalCircuit (F P) (PlaceFitsInput w) field where
  main := placeFitsMain w hb hm ho hn
  Spec i o _ := placeFitsSpec i o
  ProverAssumptions i _ _ := placeFitsHonest i
  soundness := placeFits_soundness w hb hm ho hn
  completeness := placeFits_completeness w hb hm ho hn

end FlashVerify.Lane.Prox.Record
