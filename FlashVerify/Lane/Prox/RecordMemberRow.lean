import FlashVerify.Lane.Prox.RecordRowPad
import FlashVerify.Lane.Prox.RecordMemberScan

/-! The complete value clause of rowL over a group member list and oracle
prefix. Missing oracles have no pads, exactly as in the upstream check. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def memberStatement {oracles pads members : Nat} {w : RowSize}
    (i : MemberPadInput oracles pads members (RowCells w) (F P)) : OnBytes.Statement where
  oracles := (i.oracles.toList.take i.oracleCount.val).toArray.map rowOracleAbs

def memberGroup {oracles pads members : Nat} {w : RowSize}
    (i : MemberPadInput oracles pads members (RowCells w) (F P)) : OnBytes.Group where
  code := 0
  members := (i.member.toList.take i.memberCount.val).toArray.map ZMod.val

def rowMemberClause {oracles pads members : Nat} {w : RowSize}
    (i : MemberPadInput oracles pads members (RowCells w) (F P)) : Prop :=
  i.enabled = 1 → ∀ j (hj : j < (memberGroup i).members.size),
    ∀ q ∈ (((memberStatement i).oracles[(memberGroup i).members[j]]?).map (·.pad)).getD [],
      rowValue (rowAbs i.state) (memberGroup i).members[j] q.1 q.2 = 0

theorem rowMember_of_spec {oracles pads members : Nat} {w : RowSize}
    (ho : oracles ≤ P) (hw : RowCapacity w)
    (i : MemberPadInput oracles pads members (RowCells w) (F P)) (d : ProverData (F P))
    (h : memberPadSpec (rowPadQuery w) (rowCoefficient w hw) i d) : rowMemberClause i := by
  unfold memberPadSpec at h
  intro hen j hj q hq
  have hjmin : j < min i.memberCount.val members := by
    simpa only [memberGroup, Array.size_map, List.size_toArray, List.length_take,
      Vector.length_toList] using hj
  have hjcap : j < members := by omega
  have hjcnt : j < i.memberCount.val := by omega
  have hread : (memberGroup i).members[j] = i.member[j].val := by
    simp only [memberGroup, Array.getElem_map, List.getElem_toArray, List.getElem_take,
      Vector.getElem_toList]
  rw [hread] at hq ⊢
  let o := i.member[j].val
  by_cases hoc : o < i.oracleCount.val
  · by_cases hon : o < oracles
    · let k : Fin oracles := ⟨o, hon⟩
      have hOracle : (memberStatement i).oracles[o]? = some (rowOracleAbs i.oracles[k]) := by
        simp only [memberStatement, Array.getElem?_map, List.getElem?_toArray,
          List.getElem?_take, hoc, ↓reduceIte, Vector.getElem?_toList,
          Vector.getElem?_eq_getElem hon, Option.map_some]
        rfl
      have hpad : q ∈ (rowOracleAbs i.oracles[k]).pad := by
        simpa only [show i.member[j].val = o from rfl, hOracle, Option.map_some,
          Option.getD_some] using hq
      have hm : ∃ l : Fin members, l.val < i.memberCount.val ∧ i.member[l] = (k.val : F P) := by
        refine ⟨⟨j, hjcap⟩, hjcnt, ?_⟩
        simp only [k, o, Fin.getElem_fin, ZMod.natCast_zmod_val]
      let leaf : PadCheckInput pads w (F P) := ⟨1, (k.val : F P), i.oracles[k], i.state⟩
      have hleaf : padCheckSpec leaf := by
        intro _ l hl
        have hz := h hen k hoc hm l hl
        change (0 : Cb.Gl.E) = rowValue (rowAbs i.state) (k.val : F P).val
          (part i.oracles[k].pad[l].part) i.oracles[k].pad[l].index.val at hz
        exact hz.symm
      have hz := (padCheckSpec_iff leaf).mp hleaf rfl q hpad
      have hkP : k.val < P := lt_of_lt_of_le k.isLt ho
      simpa only [leaf, ZMod.val_natCast_of_lt hkP] using hz
    · have hnone : (memberStatement i).oracles[o]? = none := by
        simp [memberStatement, Array.getElem?_map, List.getElem?_take, hoc,
          Vector.getElem?_toList, hon]
      simp only [show i.member[j].val = o from rfl, hnone, Option.map_none,
        Option.getD_none, List.not_mem_nil] at hq
  · have hnone : (memberStatement i).oracles[o]? = none := by
      simp [memberStatement, Array.getElem?_map, List.getElem?_take, hoc]
    simp only [show i.member[j].val = o from rfl, hnone, Option.map_none,
      Option.getD_none, List.not_mem_nil] at hq

def rowMemberMain (oracles pads members : Nat) (w : RowSize)
    (ho : oracles ≤ P) (hp : pads ≤ P) (hm : members ≤ P) (hw : RowCapacity w) :=
  memberPadMain (rowPadQuery w) (rowCoefficient w hw) (rowPadEntryConstant w hw)
    (rowPadQuery_eval w) oracles pads members ho hp hm

instance rowMemberElaborated (oracles pads members : Nat) (w : RowSize)
    (ho : oracles ≤ P) (hp : pads ≤ P) (hm : members ≤ P) (hw : RowCapacity w) :
    ElaboratedCircuit (F P) (MemberPadInput oracles pads members (RowCells w)) unit
      (rowMemberMain oracles pads members w ho hp hm hw) := by
  exact memberPadElaborated (rowPadQuery w) (rowCoefficient w hw) (rowPadEntryConstant w hw)
    (rowPadQuery_eval w) oracles pads members ho hp hm

theorem rowMember_soundness (oracles pads members : Nat) (w : RowSize)
    (ho : oracles ≤ P) (hp : pads ≤ P) (hm : members ≤ P) (hw : RowCapacity w) :
    GeneralFormalCircuit.Soundness (Input := MemberPadInput oracles pads members (RowCells w))
      (Output := unit) (F P) (rowMemberMain oracles pads members w ho hp hm hw)
      (fun _ _ => True) (fun i _ _ => rowMemberClause i) := by
  intro offset env vars input hi ha hh
  have hs := memberPad_soundness (rowPadQuery w) (rowCoefficient w hw)
    (rowPadEntryConstant w hw) (rowPadQuery_eval w) (fun _ _ => trivial)
    oracles pads members ho hp hm offset env vars input hi ha hh
  exact ⟨rowMember_of_spec ho hw input env.data hs.1, hs.2⟩

def rowMember (oracles pads members : Nat) (w : RowSize)
    (ho : oracles ≤ P) (hp : pads ≤ P) (hm : members ≤ P) (hw : RowCapacity w) :
    GeneralFormalCircuit (F P) (MemberPadInput oracles pads members (RowCells w)) unit :=
  { memberPad (rowPadQuery w) (rowCoefficient w hw) (rowPadEntryConstant w hw)
      (rowPadQuery_eval w) (fun _ _ => trivial) oracles pads members ho hp hm with
    Spec := fun i _ _ => rowMemberClause i
    soundness := rowMember_soundness oracles pads members w ho hp hm hw }
end FlashVerify.Lane.Prox.Record
