import FlashVerify.Lane.Prox.RecordFrontAt
import FlashVerify.Lane.Prox.RecordFrontFacts

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option Elab.async false

abbrev GroupScan (w : FrontSize) := ProvablePair (FrontGroupMetaCells w) (fields w.rows)

def groupScanOf {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : GroupScan w F :=
  (x.1, x.rows.map (·.kind))

abbrev FrontInput (w : FrontSize) :=
  ProvablePair (FrontData w) (ProvableVector (GroupScan w) w.groups)

instance frontInputExprInhabited (w : FrontSize) : Inhabited (Var (FrontInput w) (F P)) :=
  ⟨((default : Var (AtInput w) (F P)).2,
    Vector.replicate w.groups
      (⟨0, 0, Vector.replicate w.members 0, 0, 0⟩, Vector.replicate w.rows 0))⟩

def frontInputOf {w : FrontSize} {F : Type} (x : FrontCells w F) : FrontInput w F :=
  (frontDataOf x, x.groups.map groupScanOf)

def headerOfData {w : FrontSize} {F : Type} (x : FrontData w F) : Header F :=
  ⟨x.counts.roots, x.counts.passing, x.oracleCount, x.placeCount⟩

def selectedGroup {w : FrontSize} (x : FrontInput w (F P)) : GroupScan w (F P) :=
  (x.2.toList.take x.1.counts.groupCount.val).getD x.1.group.val
    (zeroValue (GroupScan w))

def frontSpec {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (x : FrontInput w (F P)) : Prop :=
  let g := selectedGroup x
  headerSpec p codes w.oracles w.places (headerOfData x.1) ∧
  x.1.group.val < min x.1.counts.groupCount.val w.groups ∧
  groupHeaderSpec w.members ⟨g.1.inRun, g.1.memberCount, g.1.keptCount⟩ ∧
  orderSpec ⟨g.1.memberCount, 0, g.1.members⟩ ∧
  noSamplesSpec ⟨g.1.rowCount, 0, g.2⟩ ∧
  (∀ k : Fin w.members, atSpec true codes
    (⟨bit (decide (k.val < g.1.memberCount.val)), g.1.members[k]⟩, x.1)) ∧
  atSpec false codes (⟨bit (decide (x.1.counts.maskPresent = 1)), x.1.counts.mask⟩, x.1) ∧
  (x.1.counts.maskPresent = 1 → x.1.counts.mask ∉ g.1.members.toList.take g.1.memberCount.val)

/-- Every lookup and every scan is fed from the carried cells. No transcript
view, predicate bit, independently supplied root count or public pad is read. -/
def frontMain (w : FrontSize) (p : P12) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) (x : Var (FrontInput w) (F P)) : Circuit (F P) Unit := do
  header p codes w.oracles w.places h.oracles h.places (headerOfData x.1)
  let gp ← present w.groups h.groups.le ⟨x.1.counts.groupCount, x.1.group⟩
  gp === 1
  let g ← structRead (GroupScan w) w.groups h.groups.le
    ⟨x.1.counts.groupCount, x.1.group, x.2⟩
  groupHeader w.members h.members ⟨g.1.inRun, g.1.memberCount, g.1.keptCount⟩
  order w.members h.members.le ⟨g.1.memberCount, 0, g.1.members⟩
  noSamples w.rows h.rows ⟨g.1.rowCount, 0, g.2⟩
  let active ← prefixCircuit w.members h.members.le g.1.memberCount
  Circuit.forEach (Vector.ofFn fun k : Fin w.members => (active[k], g.1.members[k])) fun z =>
    atCircuit w true codes h (⟨z.1, z.2⟩, x.1)
  let mask ← Gadgets.IsZeroField.circuit (x.1.counts.maskPresent - 1)
  atCircuit w false codes h (⟨mask, x.1.counts.mask⟩, x.1)
  let isMember ← contains w.members h.members.le ⟨g.1.memberCount, x.1.counts.mask, g.1.members⟩
  mask * isMember === 0

instance frontElaborated (w : FrontSize) (p : P12) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) :
    ElaboratedCircuit (F P) (FrontInput w) unit (frontMain w p codes h) := by
  elaborate_circuit

theorem front_value {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (x : FrontInput w (F P)) (g : GroupScan w (F P)) (gp ma isMember : F P)
    (active : Vector (F P) w.members)
    (hh : headerSpec p codes w.oracles w.places (headerOfData x.1))
    (hgp : presentSpec w.groups ⟨x.1.counts.groupCount, x.1.group⟩ gp) (hgp1 : gp = 1)
    (hy : structReadSpec ⟨x.1.counts.groupCount, x.1.group, x.2⟩ g)
    (hg : groupHeaderSpec w.members ⟨g.1.inRun, g.1.memberCount, g.1.keptCount⟩)
    (ho : orderSpec ⟨g.1.memberCount, 0, g.1.members⟩)
    (hr : noSamplesSpec ⟨g.1.rowCount, 0, g.2⟩)
    (ha : prefixSpec g.1.memberCount active)
    (hm : ∀ k : Fin w.members, atSpec true codes (⟨active[k], g.1.members[k]⟩, x.1))
    (hmask : ma = if x.1.counts.maskPresent = 1 then 1 else 0)
    (hms : atSpec false codes (⟨ma, x.1.counts.mask⟩, x.1))
    (hc : containsSpec ⟨g.1.memberCount, x.1.counts.mask, g.1.members⟩ isMember)
    (hn : ma * isMember = 0) : frontSpec p codes x := by
  have hi : x.1.group.val < min x.1.counts.groupCount.val w.groups := by
    by_contra hn
    simp only [presentSpec, hn, if_false] at hgp
    exact zero_ne_one (hgp.symm.trans hgp1)
  change g = selectedGroup x at hy
  subst g
  refine ⟨hh, hi, hg, ho, hr, ?_, ?_, ?_⟩
  · intro k
    simpa only [ha k, bit, decide_eq_true_eq] using hm k
  · simpa only [hmask, bit, decide_eq_true_eq] using hms
  · intro hx hmemb
    have hma : ma = 1 := by simpa only [hx, if_true] using hmask
    have hcm : isMember = 1 := by simpa only [containsSpec, hmemb, if_true] using hc
    simpa only [hma, hcm, one_mul, one_ne_zero] using hn

theorem front_reverse {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (x : FrontInput w (F P)) (g : GroupScan w (F P)) (gp ma isMember : F P)
    (active : Vector (F P) w.members) (h : frontSpec p codes x)
    (hgp : presentSpec w.groups ⟨x.1.counts.groupCount, x.1.group⟩ gp)
    (hy : structReadSpec ⟨x.1.counts.groupCount, x.1.group, x.2⟩ g)
    (ha : prefixSpec g.1.memberCount active)
    (hmask : ma = if x.1.counts.maskPresent = 1 then 1 else 0)
    (hc : containsSpec ⟨g.1.memberCount, x.1.counts.mask, g.1.members⟩ isMember) :
    headerSpec p codes w.oracles w.places (headerOfData x.1) ∧ gp = 1 ∧
    groupHeaderSpec w.members ⟨g.1.inRun, g.1.memberCount, g.1.keptCount⟩ ∧
    orderSpec ⟨g.1.memberCount, 0, g.1.members⟩ ∧ noSamplesSpec ⟨g.1.rowCount, 0, g.2⟩ ∧
    (∀ k : Fin w.members, atSpec true codes (⟨active[k], g.1.members[k]⟩, x.1)) ∧
    atSpec false codes (⟨ma, x.1.counts.mask⟩, x.1) ∧ ma * isMember = 0 := by
  change g = selectedGroup x at hy
  subst g
  obtain ⟨hh, hi, hg, ho, hr, hm, hms, hn⟩ := h
  refine ⟨hh, ?_, hg, ho, hr, ?_, ?_, ?_⟩
  · simpa only [presentSpec, if_pos hi] using hgp
  · intro k
    simpa only [ha k, bit, decide_eq_true_eq] using hm k
  · simpa only [hmask, bit, decide_eq_true_eq] using hms
  · by_cases hx : x.1.counts.maskPresent = 1
    · have hmc : isMember = 0 := by simpa only [containsSpec, if_neg (hn hx)] using hc
      simp only [hmc, mul_zero]
    · simp only [hmask, if_neg hx, zero_mul]

theorem front_eval_group (env : Environment (F P))
    (x : FrontMetaCells (Expression (F P))) :
    (ProvableStruct.eval env x).group = Expression.eval env x.group := by
  change eval env x.group = _
  simp only [circuit_norm]

theorem group_eval_members {w : FrontSize} (env : Environment (F P))
    (x : FrontGroupMetaCells w (Expression (F P))) :
    (ProvableStruct.eval env x).members = x.members.map (Expression.eval env) := by
  change eval env x.members = _
  simp only [circuit_norm]

/-- Evaluate the large data component once, preserving vector evaluations rather
than repeatedly normalizing the entire decoder at each child assertion. -/
def frontDataValue {w : FrontSize} (env : Environment (F P))
    (x : FrontData w (Expression (F P))) : FrontData w (F P) :=
  (ProvableStruct.eval env x.1,
    (eval env x.oracles, (eval env x.places, eval env x.trees)))

theorem frontDataValue_eq_eval {w : FrontSize} (env : Environment (F P))
    (x : FrontData w (Expression (F P))) : eval env x = frontDataValue env x := by
  rw [CircuitType.eval_var_provablePair (M := FrontMetaCells)
    (N := ProvablePair (ProvableVector (FrontOracleCells w) w.oracles)
      (ProvablePair (ProvableVector FrontPlaceCells w.places)
        (ProvableVector FrontTreeCells w.trees))) env x]
  rw [CircuitType.eval_var_provablePair
    (M := ProvableVector (FrontOracleCells w) w.oracles)
    (N := ProvablePair (ProvableVector FrontPlaceCells w.places)
      (ProvableVector FrontTreeCells w.trees)) env x.2]
  rw [CircuitType.eval_var_provablePair
    (M := ProvableVector FrontPlaceCells w.places)
    (N := ProvableVector FrontTreeCells w.trees) env x.2.2]
  rw [ProvableStruct.eval_eq_eval]
  rfl

def frontValue {w : FrontSize} (env : Environment (F P))
    (x : FrontInput w (Expression (F P))) : FrontInput w (F P) :=
  (frontDataValue env x.1, eval env x.2)

theorem frontValue_eq_eval {w : FrontSize} (env : Environment (F P))
    (x : FrontInput w (Expression (F P))) : eval env x = frontValue env x := by
  rw [CircuitType.eval_var_provablePair (M := FrontData w)
    (N := ProvableVector (GroupScan w) w.groups)]
  rw [frontDataValue_eq_eval]
  rfl

theorem front_soundness (w : FrontSize) (p : P12) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) :
    FormalAssertion.Soundness (F P) (frontMain w p codes h) (fun _ => True)
      (frontSpec p codes) := by
  circuit_proof_start_core
  simp +instances only [circuit_norm, frontMain, header, present, structRead,
    groupHeader, order, noSamples, prefixCircuit, atCircuit,
    Gadgets.IsZeroField.circuit, contains] at h_holds ⊢
  obtain ⟨hh, hp, hp1, hy, hg, ho, hr, ha, hm, hma, hms, hc, hn⟩ := h_holds
  let v := frontValue env input_var
  have hv := front_value p codes v _ _ _ _ _
    (by simpa only [v, frontValue, frontDataValue, headerOfData, FrontData.counts,
      FrontData.oracleCount, FrontData.placeCount] using hh)
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts, FrontData.group,
      front_eval_group] using hp) hp1
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts, FrontData.group,
      front_eval_group] using hy)
    hg (by simpa only [group_eval_members] using ho) hr ha
    (by intro k; simpa only [v, frontValue, frontDataValue, Vector.getElem_ofFn, Fin.getElem_fin,
      group_eval_members, FrontData.oracles, FrontData.places, FrontData.trees,
      Vector.getElem_map] using hm k)
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts, sub_eq_zero] using hma)
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts,
      FrontData.oracles, FrontData.places, FrontData.trees] using hms)
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts, group_eval_members] using hc) hn
  have hpair : v = input := (frontValue_eq_eval env input_var).symm.trans h_input
  exact hpair ▸ hv

theorem front_completeness (w : FrontSize) (p : P12) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) :
    FormalAssertion.Completeness (F P) (frontMain w p codes h) (fun _ => True)
      (frontSpec p codes) := by
  circuit_proof_start_core
  simp +instances only [circuit_norm, frontMain, header, present, structRead,
    groupHeader, order, noSamples, prefixCircuit, atCircuit,
    Gadgets.IsZeroField.circuit, contains] at h_env ⊢
  obtain ⟨hp, hy, ha, hma, hc⟩ := h_env
  have hin : eval env.toEnvironment input_var = input :=
    (CircuitType.eval_var_prover_to_verifier (M := FrontInput w) env input_var).symm.trans h_input
  let v := frontValue env.toEnvironment input_var
  have hpair : v = input := (frontValue_eq_eval env.toEnvironment input_var).symm.trans hin
  have hspec : frontSpec p codes v := hpair.symm ▸ h_spec
  have hv := front_reverse p codes v _ _ _ _ _ hspec
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts, FrontData.group,
      front_eval_group] using hp)
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts, FrontData.group,
      front_eval_group] using hy)
    ha (by simpa only [v, frontValue, frontDataValue, FrontData.counts, sub_eq_zero] using hma)
    (by simpa only [v, frontValue, frontDataValue, FrontData.counts, group_eval_members] using hc)
  simpa only [v, frontValue, frontDataValue, headerOfData, FrontData.counts, FrontData.oracleCount,
    FrontData.placeCount, Vector.getElem_ofFn, Fin.getElem_fin,
    group_eval_members, FrontData.oracles, FrontData.places, FrontData.trees,
    Vector.getElem_map] using hv

def frontCircuit (w : FrontSize) (p : P12) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) : FormalAssertion (F P) (FrontInput w) where
  main := frontMain w p codes h
  Spec := frontSpec p codes
  soundness := front_soundness w p codes h
  completeness := front_completeness w p codes h

theorem selectedGroup_of_prefix {w : FrontSize} (x : FrontCells w (F P))
    (h : x.group.val < min x.groupCount.val w.groups) :
    selectedGroup (frontInputOf x) = groupScanOf (x.groups[x.group.val]'(by omega)) := by
  have hc : x.1.group.val < x.1.groupCount.val := by
    change x.group.val < x.groupCount.val
    omega
  have hg : x.1.group.val < w.groups := by change x.group.val < w.groups; omega
  simp [selectedGroup, frontInputOf, frontDataOf, FrontData.group,
    FrontData.counts,
    FrontCells.group, FrontCells.groupCount, FrontCells.counts,
    List.getD_eq_getElem?_getD, List.getElem?_take,
    hc, hg]

theorem frontGroup_at {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (h : x.group.val < min x.groupCount.val w.groups) :
    (frontAbs codes frame x).st.groups[(frontAbs codes frame x).g]? =
      some (frontGroupAbs (frame.st.groups.getD x.group.val default)
        (x.groups[x.group.val]'(by omega))) := by
  simp [frontAbs, List.getElem?_take, show x.group.val < x.groupCount.val by omega,
    show x.group.val < w.groups by omega]

theorem frontL_of_spec {w : FrontSize} (p : P12) (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (h : frontSpec p codes (frontInputOf x)) :
    Ground.ok (frontL (frontAbs codes frame x).st (frontAbs codes frame x).book
      (frontAbs codes frame x).g (frontAbs codes frame x).mask) = true := by
  obtain ⟨hh, hi, hgroup, horder, hrows, hmembers, hmask, hnot⟩ := h
  change x.group.val < min x.groupCount.val w.groups at hi
  rw [selectedGroup_of_prefix x hi] at hgroup horder hrows hmembers hnot
  let gx := x.groups[x.group.val]'(by omega)
  let gf := frame.st.groups.getD x.group.val default
  let G := frontGroupAbs gf gx
  have hgh := groupHeader_of_spec gf gx hgroup
  have header := header_of_spec p codes frame x hh
  have sourceMember (o : Nat) (ho : o ∈ G.members.toList) :
      ∃ k : Fin w.members, k.val < gx.memberCount.val ∧ gx.members[k].val = o := by
    change o ∈ ((gx.members.toList.take gx.memberCount.val).toArray.map ZMod.val).toList at ho
    simp only [Array.toList_map, List.toList_toArray] at ho
    obtain ⟨v, hv, he⟩ := List.mem_map.mp ho
    obtain ⟨k, hk, hkv⟩ := (mem_prefix_iff gx.members gx.memberCount.val v).mp hv
    exact ⟨k, hk, by simpa only [hkv] using he⟩
  have memberAt (k : Fin w.members) (hk : k.val < gx.memberCount.val) :
      atSpec true codes (⟨1, gx.members[k]⟩, frontDataOf x) := by
    have hs := hmembers k
    change atSpec true codes
      (⟨bit (decide (k.val < gx.memberCount.val)), gx.members[k]⟩, frontDataOf x) at hs
    simpa only [bit, decide_eq_true_eq, if_pos hk] using hs
  have maskAt (hx : x.maskPresent = 1) :
      atSpec false codes (⟨1, x.mask⟩, frontDataOf x) := by
    have hs := hmask
    change atSpec false codes (⟨bit (decide (x.maskPresent = 1)), x.mask⟩, frontDataOf x) at hs
    simpa only [bit, decide_eq_true_eq, if_pos hx] using hs
  apply frontL_of_facts
  refine ⟨G, frontGroup_at codes frame x hi, hgh.1, hgh.2.1, hgh.2.2,
    order_of_spec gf gx horder, ?_, noSamples_of_spec gf gx hrows, ?_, header.2.2.1, ?_⟩
  · intro o ho
    obtain ⟨k, hk, he⟩ := sourceMember o ho
    simpa only [he] using at_member_of_spec codes frame x 1 gx.members[k]
      one_ne_zero (memberAt k hk)
  · intro m hm
    have hx : x.maskPresent = 1 := by
      by_contra hn
      simp [frontAbs, hn] at hm
    have hm' : m = x.mask.val := by simpa [frontAbs, hx, eq_comm] using hm
    subst m
    obtain ⟨y, hy, hs, ha, ht⟩ := at_mask_of_spec codes frame x 1 x.mask
      one_ne_zero (maskAt hx)
    refine ⟨y, hy, hs, ha, ht, ?_⟩
    have hn : x.mask ∉ gx.members.toList.take gx.memberCount.val := hnot hx
    have hnm : x.mask.val ∉ G.members := by
      intro ho
      obtain ⟨k, hk, he⟩ := sourceMember x.mask.val (by simpa using ho)
      have heq : gx.members[k] = x.mask := (val_eq_iff _ _).mp he
      exact hn ((mem_prefix_iff gx.members gx.memberCount.val x.mask).mpr ⟨k, hk, heq⟩)
    simpa using hnm
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨k, hk, he⟩ := sourceMember o ho
      simpa only [he] using at_tree_of_spec true codes frame x 1 gx.members[k]
        one_ne_zero (memberAt k hk)
    · have hm : (frontAbs codes frame x).mask = some o := by simpa using ho
      have hx : x.maskPresent = 1 := by
        by_contra hn
        simp [frontAbs, hn] at hm
      have hm' : o = x.mask.val := by simpa [frontAbs, hx, eq_comm] using hm
      simpa only [hm'] using at_tree_of_spec false codes frame x 1 x.mask
        one_ne_zero (maskAt hx)

/-- PX-R owns the row checker. This is the single approved temporary gap,
stated on the decoded row data and the very same decoded statement. -/
def RowLOk {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) : Prop :=
  ∀ j : Fin w.groups, j.val = x.group.val → j.val < x.groupCount.val →
    ∀ k : Fin w.rows, k.val < x.groups[j].rowCount.val →
      Ground.ok (Ground.rowL (frontAbs codes frame x).st x.group.val
        (rowAbs x.groups[j].rows[k])) = true

theorem openClaims_of_RowLOk {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (frame : T12) (x : FrontCells w (F P))
    (h : frontSpec p codes (frontInputOf x)) (rows : RowLOk codes frame x) :
    Ground.openClaimsE (frontAbs codes frame x).st (frontAbs codes frame x).g = .ok () := by
  have hi := h.2.1
  change x.group.val < min x.groupCount.val w.groups at hi
  let j : Fin w.groups := ⟨x.group.val, by omega⟩
  let gx := x.groups[j]
  let gf := frame.st.groups.getD x.group.val default
  apply openClaims_of_rows (frontAbs codes frame x) (frontGroupAbs gf gx)
    (frontGroup_at codes frame x hi)
  intro r hr
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hr
  have hks : k < min gx.rowCount.val w.rows := by
    simpa only [Array.length_toList, frontGroupAbs_row_count] using hk
  have he' : (frontGroupAbs gf gx).rows[k]'(by simpa using hk) = r := by simpa using he
  change Ground.ok (Ground.rowL (frontAbs codes frame x).st x.group.val r) = true
  rw [← he', frontGroupAbs_rowL gf gx (frontAbs codes frame x).st x.group.val k hks]
  have hgc : j.val < x.groupCount.val := by change x.group.val < x.groupCount.val; omega
  have hrc : k < x.groups[j].rowCount.val := by change k < gx.rowCount.val; omega
  exact rows j rfl hgc ⟨k, by omega⟩ hrc

theorem guarded_front_of_spec {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (frame : T12) (x : FrontCells w (F P))
    (h : frontSpec p codes (frontInputOf x)) (rows : RowLOk codes frame x)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    (guardedProximityTestParts.front p).planOk = true ∧
      (guardedProximityTestParts.front p).decide (frontAbs codes frame x) rs gs =
        .ok (frontAbs codes frame x) := by
  have header := header_of_spec p codes frame x h.1
  have hf := frontL_of_spec p codes frame x h
  have hr := openClaims_of_RowLOk p codes frame x h rows
  have hfront : frontE (frontAbs codes frame x).st (frontAbs codes frame x).book
      (frontAbs codes frame x).g (frontAbs codes frame x).mask = .ok () := by
    simp only [frontE, refuse_of_ok _ hf, hr, bind, Except.bind, pure, Except.pure]
  refine ⟨header.2.2.2.2, ?_⟩
  simp [guardedProximityTestParts, frontJ, header.1, header.2.1, hfront,
    header.2.2.2.1, need, bind, Except.bind, pure, Except.pure]

end FlashVerify.Lane.Prox.RecordFront
