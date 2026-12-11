import FlashVerify.Lane.Prox.RecordBaseClaim

/-! The BASE book projection. Only the tree selected by the member's book
place has its metadata decoded here. Other trees retain their frame payloads.
The selected tree has capacity two for each list: every accepted BASE tree
has exactly two entries. No tree predicate or successful lookup is an input. -/
namespace FlashVerify.Lane.Prox.RecordBaseTree
open FlashVerify.E3 PartState RecordFront
open VerifiableInference.Desc VerifiableInference.Desc.K12
open VerifiableInference.Desc.Prox (BasePar)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

structure TreeData (F : Type) where
  number : F
  logN : F
  logNzk : F
  lists : F
  partCount : F
  part0 : F
  part1 : F
  mainCount : F
  main0 : F
  main1 : F
  maskCount : F
  mask0 : F
  mask1 : F
deriving ProvableStruct

def treeAbs (frame : OnBytes.Tree) (x : TreeData (F P)) : OnBytes.Tree :=
  { frame with
    number := x.number.val
    shape := ⟨x.logN.val, x.logNzk.val,
      ([x.main0.val, x.main1.val].take x.mainCount.val).toArray,
      ([x.mask0.val, x.mask1.val].take x.maskCount.val).toArray⟩
    parts := ([x.part0.val, x.part1.val].take x.partCount.val).toArray
    lists := x.lists.val }

abbrev TreeInput := ProvablePair (ProvablePair field field) TreeData

def treeSpec (bp : BasePar) (i : TreeInput (F P)) : Prop :=
  (bp.label < P ∧ bp.C.a < P ∧ bp.Z.a < P) ∧
  i.2.number = (bp.label : F P) ∧ i.2.logN = (bp.C.a : F P) ∧
  i.2.logNzk = (bp.Z.a : F P) ∧ i.2.lists = 0 ∧
  i.2.partCount = 2 ∧ i.2.part0 = i.1.1 ∧ i.2.part1 = i.1.2 ∧
  i.2.mainCount = 2 ∧ i.2.main0 = 3 ∧ i.2.main1 = 3 ∧
  i.2.maskCount = 2 ∧ i.2.mask0 = 3 ∧ i.2.mask1 = 3

def treeMain (bp : BasePar) (i : Var TreeInput (F P)) : Circuit (F P) Unit := do
  RecordGroup.publicGuard (decide (bp.label < P ∧ bp.C.a < P ∧ bp.Z.a < P)) ()
  i.2.number === Expression.const (bp.label : F P)
  i.2.logN === Expression.const (bp.C.a : F P)
  i.2.logNzk === Expression.const (bp.Z.a : F P)
  i.2.lists === 0
  i.2.partCount === 2
  i.2.part0 === i.1.1
  i.2.part1 === i.1.2
  i.2.mainCount === 2
  i.2.main0 === 3
  i.2.main1 === 3
  i.2.maskCount === 2
  i.2.mask0 === 3
  i.2.mask1 === 3

instance treeElaborated (bp : BasePar) :
    ElaboratedCircuit (F P) TreeInput unit (treeMain bp) := by elaborate_circuit

theorem tree_soundness (bp : BasePar) :
    FormalAssertion.Soundness (F P) (treeMain bp) (fun _ => True) (treeSpec bp) := by
  circuit_proof_start [treeMain, RecordGroup.publicGuard]
  have hi : ((env input_var.1.1, env input_var.1.2), ProvableStruct.eval env input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  exact h_holds

theorem tree_completeness (bp : BasePar) :
    FormalAssertion.Completeness (F P) (treeMain bp) (fun _ => True) (treeSpec bp) := by
  circuit_proof_start [treeMain, RecordGroup.publicGuard]
  have hi : ((env.toEnvironment input_var.1.1, env.toEnvironment input_var.1.2),
      ProvableStruct.eval env.toEnvironment input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  exact h_spec

def treeCircuit (bp : BasePar) : FormalAssertion (F P) TreeInput where
  main := treeMain bp
  Spec := treeSpec bp
  soundness := tree_soundness bp
  completeness := tree_completeness bp

theorem tree_of_spec (bp : BasePar) (i : TreeInput (F P)) (frame : OnBytes.Tree)
    (h : treeSpec bp i) :
    let T := treeAbs frame i.2
    T.parts = #[i.1.1.val, i.1.2.val] ∧ T.number = bp.label ∧ T.shape.logN = bp.C.a ∧
    T.shape.logNzk = bp.Z.a ∧ T.shape.mainSymbols = #[3, 3] ∧
    T.shape.maskSymbols = #[3, 3] ∧ T.lists = 0 := by
  obtain ⟨hb, hn, hl, hz, hs, hpc, hp0, hp1, hmc, hm0, hm1, hzc, hz0, hz1⟩ := h
  have hv2 : (2 : F P).val = 2 := ZMod.val_ofNat_of_lt (by norm_num [P, Code.pGold_eq])
  have hv3 : (3 : F P).val = 3 := ZMod.val_ofNat_of_lt (by norm_num [P, Code.pGold_eq])
  simp [treeAbs, hn, hl, hz, hs, hpc, hp0, hp1, hmc, hm0, hm1, hzc, hz0, hz1,
    hv2, hv3, ZMod.val_natCast_of_lt hb.1, ZMod.val_natCast_of_lt hb.2.1,
    ZMod.val_natCast_of_lt hb.2.2]

structure Inputs (np nt : Nat) (F : Type) where
  placeCount : F
  treeCount : F
  member : F
  star : F
  places : Vector (FrontPlaceCells F) np
  trees : Vector (TreeData F) nt
deriving ProvableStruct

theorem present_yes (n : Nat) (count index out : F P)
    (h : presentSpec n ⟨count, index⟩ out) (h1 : out = 1) : index.val < min count.val n := by
  by_contra hn
  simp only [presentSpec, if_neg hn] at h
  exact zero_ne_one (h.symm.trans h1)

def placeRead {np nt : Nat} (i : Inputs np nt (F P)) (index : F P) : FrontPlaceCells (F P) :=
  (i.places.toList.take i.placeCount.val).getD index.val (zeroValue FrontPlaceCells)

def treeRead {np nt : Nat} (i : Inputs np nt (F P)) : TreeData (F P) :=
  (i.trees.toList.take i.treeCount.val).getD (placeRead i i.member).tree.val (zeroValue TreeData)

def Spec {np nt : Nat} (bp : BasePar) (i : Inputs np nt (F P)) : Prop :=
  i.member.val < min i.placeCount.val np ∧ i.star.val < min i.placeCount.val np ∧
  (placeRead i i.member).part = 0 ∧ (placeRead i i.star).part = 1 ∧
  (placeRead i i.member).tree = (placeRead i i.star).tree ∧
  (placeRead i i.member).tree.val < min i.treeCount.val nt ∧
  treeSpec bp ((i.member, i.star), treeRead i)

def main (np nt : Nat) (bp : BasePar) (hp : np ≤ P) (ht : nt ≤ P)
    (i : Var (Inputs np nt) (F P)) : Circuit (F P) Unit := do
  let mp ← present np hp ⟨i.placeCount, i.member⟩
  let sp ← present np hp ⟨i.placeCount, i.star⟩
  mp === 1
  sp === 1
  let m ← structRead FrontPlaceCells np hp ⟨i.placeCount, i.member, i.places⟩
  let s ← structRead FrontPlaceCells np hp ⟨i.placeCount, i.star, i.places⟩
  m.part === 0
  s.part === 1
  m.tree === s.tree
  let tp ← present nt ht ⟨i.treeCount, m.tree⟩
  tp === 1
  let t ← structRead TreeData nt ht ⟨i.treeCount, m.tree, i.trees⟩
  treeCircuit bp ((i.member, i.star), t)

instance elaborated (np nt : Nat) (bp : BasePar) (hp : np ≤ P) (ht : nt ≤ P) :
    ElaboratedCircuit (F P) (Inputs np nt) unit (main np nt bp hp ht) := by
  elaborate_circuit_with {
    localLength _ := 42 * np + 98 * nt + 60
    output _ _ := ()
    channelsWithGuarantees := []
  } using by
    and_intros
    · intro input
      simp +arith +instances [main, present, structRead, treeCircuit, treeMain,
        RecordGroup.publicGuard, circuit_norm]
      <;> ring
    · intros
      rfl
    · simp +instances [main, present, structRead, treeCircuit, treeMain,
        RecordGroup.publicGuard, circuit_norm]

theorem soundness (np nt : Nat) (bp : BasePar) (hp : np ≤ P) (ht : nt ≤ P) :
    FormalAssertion.Soundness (F P) (main np nt bp hp ht) (fun _ => True) (Spec bp) := by
  circuit_proof_start [main, present, structRead, treeCircuit]
  obtain ⟨hpc, htc, hm, hs, hps, hts⟩ := h_input
  obtain ⟨hmp, hsp, hm1, hs1, hmr, hsr, hm0, hs0, he, htp, ht1, htr, htree⟩ := h_holds
  let ii : Inputs np nt (F P) :=
    ⟨input_placeCount, input_treeCount, input_member, input_star, input_places, input_trees⟩
  simp only [structReadSpec, hps, hts] at hmr hsr htr
  change _ = placeRead ii ii.member at hmr
  change _ = placeRead ii ii.star at hsr
  have hmt := congrArg FrontPlaceCells.tree hmr
  have hst := congrArg FrontPlaceCells.tree hsr
  have hmpart := congrArg FrontPlaceCells.part hmr
  have hspart := congrArg FrontPlaceCells.part hsr
  rw [hmt] at htp htr
  change _ = treeRead ii at htr
  refine ⟨present_yes _ _ _ _ hmp hm1,
    present_yes _ _ _ _ hsp hs1, ?_, ?_, ?_,
    present_yes _ _ _ _ htp ht1, ?_⟩
  · exact hmpart.symm.trans hm0
  · exact hspart.symm.trans hs0
  · exact hmt.symm.trans (he.trans hst)
  · simpa only [circuit_norm, htr] using htree

theorem completeness (np nt : Nat) (bp : BasePar) (hp : np ≤ P) (ht : nt ≤ P) :
    FormalAssertion.Completeness (F P) (main np nt bp hp ht) (fun _ => True) (Spec bp) := by
  circuit_proof_start [main, present, structRead, treeCircuit]
  obtain ⟨hpc, htc, hm, hs, hps, hts⟩ := h_input
  obtain ⟨hmp, hsp, hmr, hsr, htp, htr⟩ := h_env
  obtain ⟨hmi, hsi, hm0, hs0, he, hti, htree⟩ := h_spec
  let ii : Inputs np nt (F P) :=
    ⟨input_placeCount, input_treeCount, input_member, input_star, input_places, input_trees⟩
  change (placeRead ii ii.member).tree.val < min input_treeCount.val nt at hti
  simp only [structReadSpec, hps, hts] at hmr hsr htr
  change _ = placeRead ii ii.member at hmr
  change _ = placeRead ii ii.star at hsr
  have hmt := congrArg FrontPlaceCells.tree hmr
  have hst := congrArg FrontPlaceCells.tree hsr
  have hmpart := congrArg FrontPlaceCells.part hmr
  have hspart := congrArg FrontPlaceCells.part hsr
  rw [hmt] at htp htr
  change _ = treeRead ii at htr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [presentSpec, if_pos hmi] using hmp
  · simpa only [presentSpec, if_pos hsi] using hsp
  · exact hmpart.trans hm0
  · exact hspart.trans hs0
  · exact hmt.trans (he.trans hst.symm)
  · simpa only [presentSpec, if_pos hti] using htp
  · simpa only [circuit_norm, htr] using htree

def bookAbs {np nt : Nat} (frame : OnBytes.TreeBook) (i : Inputs np nt (F P)) : OnBytes.TreeBook where
  place := (i.places.toList.take i.placeCount.val).toArray.map fun p => (p.tree.val, p.part.val)
  trees := ((i.trees.toList.take i.treeCount.val).zipIdx.map fun z =>
    if z.2 = (placeRead i i.member).tree.val then
      treeAbs (frame.trees.getD z.2 default) z.1
    else frame.trees.getD z.2 default).toArray

def inputOf {w : FrontSize} {F : Type} (x : FrontCells w F)
    (a : RecordBaseClaim.Data F) (trees : Vector (TreeData F) w.trees) :
    Inputs w.places w.trees F :=
  ⟨x.placeCount, x.treeCount, a.member, x.mask, x.places, trees⟩

def abs {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (a : RecordBaseClaim.Data (F P))
    (trees : Vector (TreeData (F P)) w.trees) : T12 :=
  { RecordBaseClaim.abs codes frame x a with
    book := bookAbs frame.book (inputOf x a trees) }

theorem lastTree_of_spec {np nt : Nat} (bp : BasePar) (frame : OnBytes.TreeBook)
    (i : Inputs np nt (F P)) (h : Spec bp i) :
    lastTree bp (bookAbs frame i) i.member.val i.star.val =
      some (placeRead i i.member).tree.val := by
  obtain ⟨hmi, hsi, hm0, hs1, he, hti, ht⟩ := h
  have hmnp : i.member.val < np := by omega
  have hmn : i.member.val < i.placeCount.val := by omega
  have hsnp : i.star.val < np := by omega
  have hsn : i.star.val < i.placeCount.val := by omega
  have htnp : (placeRead i i.member).tree.val < nt := by omega
  have htn : (placeRead i i.member).tree.val < i.treeCount.val := by omega
  have hmp : (bookAbs frame i).place[i.member.val]? =
      some ((placeRead i i.member).tree.val, 0) := by
    simp [bookAbs, placeRead, List.getD_eq_getElem?_getD, List.getElem?_take, hmnp, hmn] at hm0 ⊢
    exact hm0
  have hsp : (bookAbs frame i).place[i.star.val]? =
      some ((placeRead i i.member).tree.val, 1) := by
    have hv1 : (1 : F P).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_eq_of_lt (by norm_num [P, Code.pGold_eq])
    simp [placeRead, List.getD_eq_getElem?_getD, List.getElem?_take, hmnp, hmn, hsnp, hsn] at he hs1
    simp [bookAbs, placeRead, List.getD_eq_getElem?_getD, List.getElem?_take, hmnp, hmn, hsnp, hsn,
      ← he, hs1, hv1]
  have htr : (bookAbs frame i).trees[(placeRead i i.member).tree.val]? =
      some (treeAbs (frame.trees.getD (placeRead i i.member).tree.val default) (treeRead i)) := by
    simp [bookAbs, treeRead, List.getD_eq_getElem?_getD, List.getElem?_take, htnp, htn]
  obtain ⟨hparts, hnum, hlog, hzk, hmain, hmask, hlists⟩ :=
    tree_of_spec bp _ (frame.trees.getD (placeRead i i.member).tree.val default) ht
  dsimp only at hparts hnum hlog hzk hmain hmask hlists
  simp only [Array.getD_eq_getD_getElem?] at hparts hnum hlog hzk hmain hmask hlists
  simp [lastTree, hmp, hsp, htr, hparts, hnum, hlog, hzk, hmain, hmask, hlists]

theorem lastTree_of_circuit {np nt : Nat} (bp : BasePar) (frame : OnBytes.TreeBook)
    (i : Inputs np nt (F P)) (hp : np ≤ P) (ht : nt ≤ P)
    (offset : Nat) (env : Environment (F P)) (iv : Var (Inputs np nt) (F P))
    (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env ((main np nt bp hp ht iv).operations offset)) :
    lastTree bp (bookAbs frame i) i.member.val i.star.val =
      some (placeRead i i.member).tree.val :=
  lastTree_of_spec bp frame i ((soundness np nt bp hp ht offset env iv i hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordBaseTree
