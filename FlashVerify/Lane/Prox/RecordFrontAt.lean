import FlashVerify.Lane.Prox.RecordFrontMember
import FlashVerify.Lane.Prox.RecordFrontScan

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record
open VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

structure AtKey (F : Type) where
  guard : F
  index : F
deriving ProvableStruct

/-- The oracle/book projection has no row coefficient payload. The projection
from the carried cells is fixed, so no extra state binding is introduced. -/
abbrev FrontData (w : FrontSize) := ProvablePair FrontMetaCells
  (ProvablePair (ProvableVector (FrontOracleCells w) w.oracles)
    (ProvablePair (ProvableVector FrontPlaceCells w.places)
      (ProvableVector FrontTreeCells w.trees)))

def FrontData.counts {w : FrontSize} {F : Type} (x : FrontData w F) : FrontMetaCells F := x.1
def FrontData.oracles {w : FrontSize} {F : Type} (x : FrontData w F) :
    Vector (FrontOracleCells w F) w.oracles := x.2.1
def FrontData.places {w : FrontSize} {F : Type} (x : FrontData w F) :
    Vector (FrontPlaceCells F) w.places := x.2.2.1
def FrontData.trees {w : FrontSize} {F : Type} (x : FrontData w F) :
    Vector (FrontTreeCells F) w.trees := x.2.2.2
def FrontData.oracleCount {w : FrontSize} {F : Type} (x : FrontData w F) : F := x.1.oracleCount
def FrontData.placeCount {w : FrontSize} {F : Type} (x : FrontData w F) : F := x.1.placeCount
def FrontData.treeCount {w : FrontSize} {F : Type} (x : FrontData w F) : F := x.1.treeCount
def FrontData.group {w : FrontSize} {F : Type} (x : FrontData w F) : F := x.1.group

def frontDataOf {w : FrontSize} {F : Type} (x : FrontCells w F) : FrontData w F :=
  (x.counts, (x.oracles, (x.places, x.trees)))

def treeInputOfData {w : FrontSize} {F : Type} (oracle : F) (x : FrontData w F) :
    TreeInput w.places w.trees F :=
  ⟨oracle, x.placeCount, x.treeCount, x.places.map (·.tree),
    x.trees.map (·.oneList), x.trees.map (·.lists)⟩

abbrev AtInput (w : FrontSize) := ProvablePair AtKey (FrontData w)

structure FrontBounds (w : FrontSize) (codes : OnBytes.Codes) : Prop where
  oracles : w.oracles < P
  groups : w.groups < P
  members : w.members < P
  memberships : w.memberships ≤ P
  pads : w.pads < P
  rows : w.rows ≤ P
  places : w.places < P
  trees : w.trees ≤ P
  base : codes.base.size < P
  mask : codes.mask.size < P

def atOracle {w : FrontSize} (i : AtInput w (F P)) : FrontOracleCells w (F P) :=
  (i.2.oracles.toList.take i.2.oracleCount.val).getD i.1.index.val
    (zeroValue (FrontOracleCells w))

def atSpec {w : FrontSize} (member : Bool) (codes : OnBytes.Codes)
    (i : AtInput w (F P)) : Prop :=
  (i.1.guard ≠ 0 → i.1.index.val < min i.2.oracleCount.val w.oracles ∧
    (treeOption (treeInputOfData i.1.index i.2)).isSome = true ∧
    VerifiableInference.Desc.Ground.on (treeOption (treeInputOfData i.1.index i.2))
      (fun t => !t.1 || t.2 == 0) = true) ∧
  ∀ k : Fin w.oracles,
    let guard := i.1.guard * bit (decide (i.1.index = (k.val : F P))) *
      bit (decide (k.val < i.2.oracleCount.val))
    if member then memberOracleSpec codes (⟨guard, i.2.group⟩, i.2.oracles[k])
    else maskSpec ⟨guard, i.2.oracles[k].sampled, i.2.oracles[k].shape.answers,
      i.2.oracles[k].spentAsMask⟩

instance oracleExprInhabited (w : FrontSize) :
    Inhabited (FrontOracleCells w (Expression (F P))) :=
  ⟨⟨⟨0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, Vector.replicate w.memberships 0,
    0, Vector.replicate w.pads ⟨0, 0⟩⟩⟩

instance atExprInhabited (w : FrontSize) : Inhabited (Var (AtInput w) (F P)) :=
  ⟨(⟨0, 0⟩, (⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    (Vector.replicate w.oracles default,
      (Vector.replicate w.places ⟨0, 0⟩, Vector.replicate w.trees ⟨0, 0⟩))))⟩

def atMain (w : FrontSize) (member : Bool) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) (i : Var (AtInput w) (F P)) : Circuit (F P) Unit := do
  let present ← present w.oracles h.oracles.le ⟨i.2.oracleCount, i.1.index⟩
  let tr ← tree w.places w.trees h.places.le h.trees (treeInputOfData i.1.index i.2)
  i.1.guard * (present - 1) === 0
  i.1.guard * (tr.present - 1) === 0
  i.1.guard * (tr.ready - 1) === 0
  let same ← flags w.oracles i.1.index
  let active ← prefixCircuit w.oracles h.oracles.le i.2.oracleCount
  let rows := Vector.ofFn fun k : Fin w.oracles =>
    (i.1.guard * same[k] * active[k], i.2.oracles[k])
  Circuit.forEach rows (fun z =>
    checkOracle w member codes h.memberships h.pads h.base h.mask (⟨z.1, i.2.group⟩, z.2)) (by
      cases member <;> (try dsimp only [checkOracle]) <;> infer_constant_length)

instance atElaborated (w : FrontSize) (member : Bool) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) :
    ElaboratedCircuit (F P) (AtInput w) unit (atMain w member codes h) := by
  elaborate_circuit_with {
    localLength _ := 11 * w.oracles + 14 * w.places + 21 * w.trees + 22 +
      w.oracles * (if member then
        6 * w.memberships + 6 * w.pads + 7 * codes.base.size + 7 * codes.mask.size + 3279
        else 4)
    output _ _ := ()
    channelsWithGuarantees := []
  } using by
    and_intros
    · intro input
      cases member <;>
        simp +arith +instances [atMain, present, tree, flags, prefixCircuit,
          checkOracle, memberOracle, maskOracle, circuit_norm] <;> ring
    · intros
      rfl
    · cases member <;>
        simp +instances [atMain, present, tree, flags, prefixCircuit,
          checkOracle, memberOracle, maskOracle, circuit_norm]

theorem at_common (n : Nat) (count index guard present : F P)
    {places trees : Nat} (ti : TreeInput places trees (F P)) (tr : TreeResult (F P))
    (hp : presentSpec n ⟨count, index⟩ present) (ht : treeSpec ti tr)
    (h1 : guard * (present - 1) = 0)
    (h2 : guard * (tr.present - 1) = 0) (h3 : guard * (tr.ready - 1) = 0) :
    guard ≠ 0 → index.val < min count.val n ∧
      (treeOption ti).isSome = true ∧
      VerifiableInference.Desc.Ground.on (treeOption ti) (fun t => !t.1 || t.2 == 0) = true := by
  intro hg
  have hp1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg)
  have hp2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hg)
  have hp3 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hg)
  refine ⟨?_, (bit_eq_one _).mp (ht.1.symm.trans hp2),
    (bit_eq_one _).mp (ht.2.symm.trans hp3)⟩
  by_contra hn
  simp only [presentSpec, hn, if_false] at hp
  exact zero_ne_one (hp.symm.trans hp1)

theorem at_common_reverse (n : Nat) (count index guard present : F P)
    {places trees : Nat} (ti : TreeInput places trees (F P)) (tr : TreeResult (F P))
    (hp : presentSpec n ⟨count, index⟩ present) (ht : treeSpec ti tr)
    (hs : guard ≠ 0 → index.val < min count.val n ∧
      (treeOption ti).isSome = true ∧
      VerifiableInference.Desc.Ground.on (treeOption ti) (fun t => !t.1 || t.2 == 0) = true) :
    guard * (present - 1) = 0 ∧ guard * (tr.present - 1) = 0 ∧
      guard * (tr.ready - 1) = 0 := by
  by_cases hg : guard = 0
  · simp [hg]
  · have h := hs hg
    have hp1 : present = 1 := by simpa only [presentSpec, if_pos h.1] using hp
    have hp2 := ht.1.trans ((bit_eq_one _).mpr h.2.1)
    have hp3 := ht.2.trans ((bit_eq_one _).mpr h.2.2)
    simp only [hp1, hp2, hp3, sub_self, mul_zero, and_self]

theorem eval_front_counts {w : FrontSize} (env : Environment (F P))
    (x : FrontData w (Expression (F P))) :
    FrontData.counts (eval env x) = ProvableStruct.eval env x.counts := by
  simp only [FrontData.counts, circuit_norm]

theorem eval_front_oracles {w : FrontSize} (env : Environment (F P))
    (x : FrontData w (Expression (F P))) :
    FrontData.oracles (eval env x) = x.oracles.map (ProvableStruct.eval env) := by
  simp only [FrontData.oracles, circuit_norm, eval_vector]
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_map]
  exact ProvableStruct.eval_eq_eval env _

theorem eval_front_places {w : FrontSize} (env : Environment (F P))
    (x : FrontData w (Expression (F P))) :
    FrontData.places (eval env x) = x.places.map (ProvableStruct.eval env) := by
  simp only [FrontData.places, circuit_norm, eval_vector]
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_map]
  exact ProvableStruct.eval_eq_eval env _

theorem eval_front_trees {w : FrontSize} (env : Environment (F P))
    (x : FrontData w (Expression (F P))) :
    FrontData.trees (eval env x) = x.trees.map (ProvableStruct.eval env) := by
  simp only [FrontData.trees, circuit_norm, eval_vector]
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_map]
  exact ProvableStruct.eval_eq_eval env _

theorem place_eval_tree (env : Environment (F P)) (x : FrontPlaceCells (Expression (F P))) :
    (ProvableStruct.eval env x).tree = Expression.eval env x.tree := by
  change eval env x.tree = _
  simp only [circuit_norm]

theorem tree_eval_oneList (env : Environment (F P)) (x : FrontTreeCells (Expression (F P))) :
    (ProvableStruct.eval env x).oneList = Expression.eval env x.oneList := by
  change eval env x.oneList = _
  simp only [circuit_norm]

theorem tree_eval_lists (env : Environment (F P)) (x : FrontTreeCells (Expression (F P))) :
    (ProvableStruct.eval env x).lists = Expression.eval env x.lists := by
  change eval env x.lists = _
  simp only [circuit_norm]

theorem at_soundness (w : FrontSize) (member : Bool) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) :
    FormalAssertion.Soundness (F P) (atMain w member codes h) (fun _ => True)
      (atSpec member codes) := by
  cases member <;> circuit_proof_start_core
  all_goals
    simp +instances only [circuit_norm, atMain, present, flags, prefixCircuit, tree,
      checkOracle, memberOracle, maskOracle, maskOracleSpec,
      treeInputOfData, FrontData.oracleCount, FrontData.placeCount, FrontData.treeCount,
      FrontData.group] at h_holds ⊢
  all_goals
    have hpair : (eval env input_var.1, eval env input_var.2) = input :=
      (CircuitType.eval_var_provablePair (M := AtKey) (N := FrontData w) env input_var).symm.trans h_input
    have hkey : ProvableStruct.eval env input_var.1 = input.1 := by
      have hk := congrArg Prod.fst hpair
      rwa [ProvableStruct.eval_eq_eval] at hk
    have hdata : eval env input_var.2 = input.2 := congrArg Prod.snd hpair
    have hcounts := congrArg FrontData.counts hdata
    rw [eval_front_counts] at hcounts
    dsimp only [FrontData.counts] at hcounts
    have horacles := congrArg FrontData.oracles hdata
    rw [eval_front_oracles] at horacles
    have hplaces := congrArg FrontData.places hdata
    rw [eval_front_places] at hplaces
    have htrees := congrArg FrontData.trees hdata
    rw [eval_front_trees] at htrees
    try simp only [← horacles, ← hplaces, ← htrees, FrontData.oracleCount,
      FrontData.placeCount, FrontData.treeCount, FrontData.group, ← hcounts,
      ← hkey, Vector.map_map, Function.comp_def,
      place_eval_tree, tree_eval_oneList, tree_eval_lists] at h_holds
    obtain ⟨hp, ht, h1, h2, h3, hf, ha, hm⟩ := h_holds
    have hc := at_common w.oracles _ _ _ _ _ _ hp ht h1 h2 h3
    simp only [atSpec, atOracle, treeInputOfData, FrontData.oracleCount,
      FrontData.placeCount, FrontData.treeCount, FrontData.group,
      ← horacles, ← hplaces, ← htrees, ← hcounts, ← hkey,
      Vector.map_map, Function.comp_def, place_eval_tree, tree_eval_oneList, tree_eval_lists,
      Bool.false_eq_true, Bool.true_eq, if_false, if_true, decide_eq_true_eq]
    refine ⟨hc, ?_⟩
    intro k
    have hsame := hf k
    have hactive := ha k
    simp only [flagsSpec, prefixSpec, Fin.getElem_fin, eval_vector,
      Vector.getElem_map] at hsame hactive
    simpa only [Vector.getElem_ofFn, Fin.getElem_fin, hsame, hactive, bit, decide_eq_true_eq,
      ← horacles, Vector.getElem_map, ← hcounts, ← hkey,
      FrontData.group, FrontData.oracleCount] using hm k

set_option maxHeartbeats 2000000 in
theorem at_completeness (w : FrontSize) (member : Bool) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) :
    FormalAssertion.Completeness (F P) (atMain w member codes h) (fun _ => True)
      (atSpec member codes) := by
  cases member <;> circuit_proof_start_core
  all_goals
    simp +instances only [circuit_norm, atMain, present, flags, prefixCircuit, tree,
      checkOracle, memberOracle, maskOracle, maskOracleSpec,
      treeInputOfData, FrontData.oracleCount, FrontData.placeCount, FrontData.treeCount,
      FrontData.group] at h_env ⊢
    simp only [Vector.map_map, Function.comp_def] at h_env
  all_goals
    have hin : eval env.toEnvironment input_var = input := by
      exact (CircuitType.eval_var_prover_to_verifier (M := AtInput w) env input_var).symm.trans h_input
    have hpair : (eval env.toEnvironment input_var.1,
        eval env.toEnvironment input_var.2) = input :=
      (CircuitType.eval_var_provablePair (M := AtKey) (N := FrontData w)
        env.toEnvironment input_var).symm.trans hin
    have hkey : ProvableStruct.eval env.toEnvironment input_var.1 = input.1 := by
      have hk := congrArg Prod.fst hpair
      rwa [ProvableStruct.eval_eq_eval] at hk
    have hdata : eval env.toEnvironment input_var.2 = input.2 := congrArg Prod.snd hpair
    have hcounts := congrArg FrontData.counts hdata
    rw [eval_front_counts] at hcounts
    dsimp only [FrontData.counts] at hcounts
    have horacles := congrArg FrontData.oracles hdata
    rw [eval_front_oracles] at horacles
    have hplaces := congrArg FrontData.places hdata
    rw [eval_front_places] at hplaces
    have htrees := congrArg FrontData.trees hdata
    rw [eval_front_trees] at htrees
    simp only [atSpec, treeInputOfData, FrontData.oracleCount,
      FrontData.placeCount, FrontData.treeCount, FrontData.group,
      ← horacles, ← hplaces, ← htrees, ← hcounts, ← hkey,
      Vector.map_map, Function.comp_def, place_eval_tree, tree_eval_oneList, tree_eval_lists,
      Bool.false_eq_true, Bool.true_eq, if_false, if_true, decide_eq_true_eq] at h_spec
    obtain ⟨hp, ht, hf, ha⟩ := h_env
    have hc := at_common_reverse w.oracles _ _
      (ProvableStruct.eval env.toEnvironment input_var.1).guard _ _ _ hp ht h_spec.1
    refine ⟨hc.1, hc.2.1, hc.2.2, ?_⟩
    intro k
    have hsame := hf k
    have hactive := ha k
    simp only [flagsSpec, prefixSpec, Fin.getElem_fin, eval_vector,
      Vector.getElem_map] at hsame hactive
    simpa only [Vector.getElem_ofFn, Fin.getElem_fin, hsame, hactive, bit, decide_eq_true_eq,
      ← horacles, Vector.getElem_map, ← hcounts, ← hkey,
      FrontData.group, FrontData.oracleCount] using h_spec.2 k

def atCircuit (w : FrontSize) (member : Bool) (codes : OnBytes.Codes)
    (h : FrontBounds w codes) : FormalAssertion (F P) (AtInput w) := by
  cases member
  · exact {
      main := atMain w false codes h
      Spec := atSpec false codes
      soundness := at_soundness w false codes h
      completeness := at_completeness w false codes h
      requirementsChannelsLawful := by
        intros
        simp +instances [atMain, checkOracle, maskOracle, present, tree, flags,
          prefixCircuit, circuit_norm] }
  · exact {
      main := atMain w true codes h
      Spec := atSpec true codes
      soundness := at_soundness w true codes h
      completeness := at_completeness w true codes h
      requirementsChannelsLawful := by
        intros
        simp +instances [atMain, checkOracle, memberOracle, present, tree, flags,
          prefixCircuit, circuit_norm] }

theorem at_oracle_selected {w : FrontSize} (member : Bool) (codes : OnBytes.Codes)
    (x : FrontCells w (F P)) (guard index : F P) (hg : guard ≠ 0)
    (h : atSpec member codes (⟨guard, index⟩, frontDataOf x)) :
    ∃ k : Fin w.oracles, k.val = index.val ∧ k.val < x.oracleCount.val ∧
      (if member then memberOracleSpec codes (⟨guard, x.group⟩, x.oracles[k])
       else maskSpec ⟨guard, x.oracles[k].sampled, x.oracles[k].shape.answers,
         x.oracles[k].spentAsMask⟩) := by
  have hi := (h.1 hg).1
  change index.val < min x.oracleCount.val w.oracles at hi
  let k : Fin w.oracles := ⟨index.val, by omega⟩
  refine ⟨k, rfl, by change index.val < x.oracleCount.val; omega, ?_⟩
  have hs := h.2 k
  have he : index = (k.val : F P) := by simp [k]
  have hk : k.val < x.oracleCount.val := by change index.val < x.oracleCount.val; omega
  change (if member then memberOracleSpec codes
    (⟨guard * bit (decide (index = (k.val : F P))) * bit (decide (k.val < x.oracleCount.val)),
      x.group⟩, x.oracles[k]) else maskSpec
      ⟨guard * bit (decide (index = (k.val : F P))) * bit (decide (k.val < x.oracleCount.val)),
        x.oracles[k].sampled, x.oracles[k].shape.answers, x.oracles[k].spentAsMask⟩) at hs
  simpa only [he, hk, decide_true, bit, Bool.true_eq, if_true, mul_one] using hs

theorem frontOracle_at {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (k : Fin w.oracles) (hk : k.val < x.oracleCount.val) :
    (frontAbs codes frame x).st.oracles[k.val]? =
      some (frontOracleAbs (frame.st.oracles.getD k.val default) x.oracles[k]) := by
  simp [frontAbs, List.getElem?_take, hk, k.isLt]

theorem at_member_of_spec {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (guard index : F P) (hg : guard ≠ 0)
    (h : atSpec true codes (⟨guard, index⟩, frontDataOf x)) :
    ∃ y, (frontAbs codes frame x).st.oracles[index.val]? = some y ∧
      y.sampled = true ∧ y.groups.contains x.group.val = true ∧
      y.sampleRows.size = y.shape.answers ∧
      (match VerifiableInference.Desc.Own.padMade codes y.shape with
      | none => false
      | some ps => y.pad == ps.map fun p => (p.part, p.index)) = true := by
  obtain ⟨k, hk, hc, hm⟩ := at_oracle_selected true codes x guard index hg h
  refine ⟨frontOracleAbs (frame.st.oracles.getD k.val default) x.oracles[k], ?_, ?_⟩
  · simpa only [hk] using frontOracle_at codes frame x k hc
  exact memberOracle_of_spec codes _ _ guard x.group hg hm

theorem at_mask_of_spec {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (guard index : F P) (hg : guard ≠ 0)
    (h : atSpec false codes (⟨guard, index⟩, frontDataOf x)) :
    ∃ y, (frontAbs codes frame x).st.oracles[index.val]? = some y ∧
      y.sampled = false ∧ y.shape.answers = 0 ∧ y.spentAsMask = false := by
  obtain ⟨k, hk, hc, hm⟩ := at_oracle_selected false codes x guard index hg h
  refine ⟨frontOracleAbs (frame.st.oracles.getD k.val default) x.oracles[k], ?_, ?_⟩
  · simpa only [hk] using frontOracle_at codes frame x k hc
  exact mask_of_spec _ _ guard hg hm

theorem at_tree_of_spec {w : FrontSize} (member : Bool) (codes : OnBytes.Codes)
    (frame : T12) (x : FrontCells w (F P)) (guard index : F P) (hg : guard ≠ 0)
    (h : atSpec member codes (⟨guard, index⟩, frontDataOf x)) :
    ∃ tr, (((frontAbs codes frame x).book.place[index.val]?).bind fun p =>
      (frontAbs codes frame x).book.trees[p.1]?) = some tr ∧
      (!tr.oneList || tr.lists == 0) = true := by
  have hs := h.1 hg
  have ht : treeSpec (treeInputOf index x) ⟨1, 1⟩ :=
    ⟨((bit_eq_one _).mpr hs.2.1).symm, ((bit_eq_one _).mpr hs.2.2).symm⟩
  have hv := tree_of_spec codes frame index x ⟨1, 1⟩ ht
  have hp := (bit_eq_one _).mp hv.1.symm
  obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp hp
  refine ⟨tr, htr, ?_⟩
  have hr := (bit_eq_one _).mp hv.2.symm
  simpa only [htr, VerifiableInference.Desc.Ground.on, Option.map_some,
    Option.getD_some] using hr

end FlashVerify.Lane.Prox.RecordFront
