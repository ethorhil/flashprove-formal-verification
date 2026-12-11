import FlashVerify.Lane.Prox.RecordFrontScan

/-! Record reads for group creation and beginRun. Codes are fixed public data;
group and member indices are cells, with the exact saturating-prefix decoder.
No record-test result is an input. -/
namespace FlashVerify.Lane.Prox.RecordGroup

open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- A fixed public-plan guard. Its Boolean is computed from public data at
circuit construction; a false plan has inconsistent constraints. -/
def publicMain (b : Bool) (_ : Var unit (F P)) : Circuit (F P) Unit :=
  (Expression.const (bit b) : Expression (F P)) === 1

instance publicElaborated (b : Bool) :
    ElaboratedCircuit (F P) unit unit (publicMain b) := by elaborate_circuit

theorem public_soundness (b : Bool) : FormalAssertion.Soundness (F P)
    (publicMain b) (fun _ => True) (fun _ => b = true) := by
  circuit_proof_start [publicMain]
  exact (bit_eq_one b).mp h_holds

theorem public_completeness (b : Bool) : FormalAssertion.Completeness (F P)
    (publicMain b) (fun _ => True) (fun _ => b = true) := by
  circuit_proof_start [publicMain]
  exact (bit_eq_one b).mpr h_spec

def publicGuard (b : Bool) : FormalAssertion (F P) unit where
  main := publicMain b
  Spec _ := b = true
  soundness := public_soundness b
  completeness := public_completeness b

def newGroup (codes : OnBytes.Codes) (code maskCode : Nat) : FormalAssertion (F P) unit :=
  publicGuard (Ground.ok (Ground.groupL codes code maskCode))

theorem newGroup_of_spec (codes : OnBytes.Codes) (code maskCode : Nat)
    (S : OnBytes.Statement) (hc : S.codes = codes)
    (h : (newGroup codes code maskCode).Spec ()) :
    Ground.ok (Ground.newGroupL S code maskCode) = true := by
  simpa only [Ground.newGroupL, hc] using h

structure Inputs (w : FrontSize) (F : Type) where
  groupCount : F
  group : F
  oracleCount : F
  groups : Vector (FrontGroupMetaCells w F) w.groups
deriving ProvableStruct

def inputOf {w : FrontSize} {F : Type} (x : FrontCells w F) : Inputs w F :=
  ⟨x.groupCount, x.group, x.oracleCount, x.groups.map Prod.fst⟩

def selected {w : FrontSize} (i : Inputs w (F P)) : FrontGroupMetaCells w (F P) :=
  (i.groups.toList.take i.groupCount.val).getD i.group.val (zeroValue (FrontGroupMetaCells w))

def Spec {w : FrontSize} (i : Inputs w (F P)) : Prop :=
  i.group.val < min i.groupCount.val w.groups ∧
  ∀ k : Fin w.members, k.val < (selected i).memberCount.val →
    (selected i).members[k].val < min i.oracleCount.val w.oracles

def main (w : FrontSize) (hg : w.groups ≤ P) (hm : w.members ≤ P) (ho : w.oracles ≤ P)
    (i : Var (Inputs w) (F P)) : Circuit (F P) Unit := do
  let gp ← present w.groups hg ⟨i.groupCount, i.group⟩
  gp === 1
  let g ← structRead (FrontGroupMetaCells w) w.groups hg ⟨i.groupCount, i.group, i.groups⟩
  let active ← prefixCircuit w.members hm g.memberCount
  Circuit.forEach (Vector.ofFn fun k : Fin w.members => (active[k], g.members[k])) fun z => do
    let op ← present w.oracles ho ⟨i.oracleCount, z.2⟩
    z.1 * (op - 1) === 0

instance elaborated (w : FrontSize) (hg : w.groups ≤ P) (hm : w.members ≤ P)
    (ho : w.oracles ≤ P) : ElaboratedCircuit (F P) (Inputs w) unit (main w hg hm ho) := by
  elaborate_circuit

theorem value {w : FrontSize} (i : Inputs w (F P)) (gp : F P)
    (g : FrontGroupMetaCells w (F P)) (active : Vector (F P) w.members)
    (hp : presentSpec w.groups ⟨i.groupCount, i.group⟩ gp) (hp1 : gp = 1)
    (hy : structReadSpec ⟨i.groupCount, i.group, i.groups⟩ g)
    (ha : prefixSpec g.memberCount active)
    (hs : ∀ k : Fin w.members, ∃ op : F P,
      presentSpec w.oracles ⟨i.oracleCount, g.members[k]⟩ op ∧ active[k] * (op - 1) = 0) :
    Spec i := by
  have hg : g = selected i := hy
  subst g
  simp only [selected, Fin.getElem_fin] at *
  refine ⟨?_, ?_⟩
  · by_contra hn
    simp only [presentSpec, if_neg hn] at hp
    exact zero_ne_one (hp.symm.trans hp1)
  · intro k hk
    dsimp only [selected] at hk
    obtain ⟨op, hop, he⟩ := hs k
    have hak : active[k] = 1 := by simpa only [if_pos hk, Fin.getElem_fin] using ha k
    simp only [Fin.getElem_fin] at hak
    have hop1 : op = 1 := sub_eq_zero.mp (by simpa only [hak, one_mul] using he)
    by_contra hn
    simp only [selected, Fin.getElem_fin] at hn
    simp only [presentSpec, Fin.getElem_fin, if_neg hn] at hop
    exact zero_ne_one (hop.symm.trans hop1)

theorem soundness (w : FrontSize) (hg : w.groups ≤ P) (hm : w.members ≤ P)
    (ho : w.oracles ≤ P) : FormalAssertion.Soundness (F P) (main w hg hm ho)
      (fun _ => True) Spec := by
  circuit_proof_start [main, present, structRead, prefixCircuit]
  obtain ⟨hgc, hgi, hoc, hgs⟩ := h_input
  obtain ⟨hp, hp1, hy, ha, hs⟩ := h_holds
  apply value ⟨input_groupCount, input_group, input_oracleCount, input_groups⟩ _ _ _ hp hp1
    hy ha
  intro k
  have h := hs k
  simp only [Vector.getElem_ofFn, Fin.getElem_fin] at h
  exact ⟨_, by simpa only [eval_vector, Vector.getElem_map, Fin.getElem_fin] using h⟩

theorem completeness (w : FrontSize) (hg : w.groups ≤ P) (hm : w.members ≤ P)
    (ho : w.oracles ≤ P) : FormalAssertion.Completeness (F P) (main w hg hm ho)
      (fun _ => True) Spec := by
  circuit_proof_start [main, present, structRead, prefixCircuit]
  obtain ⟨hgc, hgi, hoc, hgs⟩ := h_input
  obtain ⟨hp, hy, ha, hs⟩ := h_env
  change _ = selected ⟨input_groupCount, input_group, input_oracleCount, input_groups⟩ at hy
  obtain ⟨hidx, hmembers⟩ := h_spec
  try simp only [eval_vector, Vector.getElem_map, Fin.getElem_fin] at ha ⊢
  refine ⟨?_, ?_⟩
  · simpa only [presentSpec, if_pos hidx] using hp
  · intro k
    have h := hs k
    simp only [Vector.getElem_ofFn, Fin.getElem_fin] at h ⊢
    have hak := ha k
    simp only [prefixSpec, Fin.getElem_fin, Vector.getElem_map] at hak
    by_cases hk : k.val < (selected
        (⟨input_groupCount, input_group, input_oracleCount, input_groups⟩ : Inputs w (F P))).memberCount.val
    · have hb := hmembers k hk
      simp only [hy, if_pos hk] at hak
      simp only [presentSpec, hy, if_pos hb] at h
      simp only [h, sub_self, mul_zero]
    · simp only [hy, if_neg hk] at hak
      simp only [hak, zero_mul]

def circuit (w : FrontSize) (hg : w.groups ≤ P) (hm : w.members ≤ P) (ho : w.oracles ≤ P) :
    FormalAssertion (F P) (Inputs w) where
  main := main w hg hm ho
  Spec := Spec
  soundness := soundness w hg hm ho
  completeness := completeness w hg hm ho

theorem selected_inputOf {w : FrontSize} (x : FrontCells w (F P))
    (h : x.group.val < min x.groupCount.val w.groups) :
    selected (inputOf x) = (x.groups[x.group.val]'(by omega)).1 := by
  simp [selected, inputOf, List.getD_eq_getElem?_getD, List.getElem?_take,
    show x.group.val < x.groupCount.val by omega, show x.group.val < w.groups by omega]

/-- The selected group and all its active member indices come from the same
carried state. The frame cannot alter the member list or its length. -/
theorem record_of_spec {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (h : Spec (inputOf x)) :
    ∃ G, (frontAbs codes frame x).st.groups[x.group.val]? = some G ∧
      G.members.all (fun o => decide (o < (frontAbs codes frame x).st.oracles.size)) = true := by
  have hi : x.group.val < min x.groupCount.val w.groups := h.1
  refine ⟨frontGroupAbs (frame.st.groups.getD x.group.val default)
    (x.groups[x.group.val]'(by omega)), ?_, ?_⟩
  · simp [frontAbs, List.getElem?_take, show x.group.val < x.groupCount.val by omega,
      show x.group.val < w.groups by omega]
  apply Array.all_eq_true.mpr
  intro k hk
  have hsize : k < min (x.groups[x.group.val]'(by omega)).memberCount.val w.members := by
    simpa only [frontGroupAbs_member_count] using hk
  have hb := h.2 ⟨k, by omega⟩ (by
    rw [selected_inputOf x hi]
    exact (show k < (x.groups[x.group.val]'(by omega)).memberCount.val by omega))
  rw [selected_inputOf x hi] at hb
  simpa [frontGroupAbs, frontAbs_oracle_count, show k < w.members by omega,
    show k < (x.groups[x.group.val]'(by omega)).memberCount.val by omega] using hb

def groupValue {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) : OnBytes.Group :=
  ((frontAbs codes frame x).st.groups[x.group.val]?).getD default

theorem groupValue_record {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (h : Spec (inputOf x)) :
    (frontAbs codes frame x).st.groups[x.group.val]? = some (groupValue codes frame x) ∧
      (groupValue codes frame x).members.all
        (fun o => decide (o < (frontAbs codes frame x).st.oracles.size)) = true := by
  obtain ⟨G, hg, hm⟩ := record_of_spec codes frame x h
  simpa only [groupValue, hg, Option.getD_some] using And.intro hg hm

theorem record_of_circuit {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (hg : w.groups ≤ P) (hm : w.members ≤ P) (ho : w.oracles ≤ P)
    (offset : Nat) (env : Environment (F P)) (iv : Var (Inputs w) (F P))
    (hi : eval env iv = inputOf x)
    (hh : ConstraintsHold.Soundness env ((main w hg hm ho iv).operations offset)) :
    (frontAbs codes frame x).st.groups[x.group.val]? = some (groupValue codes frame x) ∧
      (groupValue codes frame x).members.all
        (fun o => decide (o < (frontAbs codes frame x).st.oracles.size)) = true :=
  groupValue_record codes frame x ((soundness w hg hm ho offset env iv _ hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordGroup
