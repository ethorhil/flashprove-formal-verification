import FlashVerify.Lane.Prox.RecordGroup
import FlashVerify.Lane.Prox.K12Fold

/-! Both FOLD mask-arrival branches. The notice depends only on the public
stage. The circuit checks the actual statement/book counts when a mask is
received; reuse reads the carried option tag. The result is a data update,
not a premise that recvP succeeds. -/
namespace FlashVerify.Lane.Prox.RecordFoldArrival
open FlashVerify.E3 PartState RecordFront
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Inputs (F : Type) where
  tag : F
  mask : F
  oracles : F
  places : F
deriving ProvableStruct

def notice (stage : OnBytes.Params.IoppStage) : Array OnBytes.OracleNotice :=
  #[OnBytes.foldMaskNotice (OnBytes.ioppFoldShape stage {})]

def check (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) : Bool :=
  Ground.ok (Ground.sentL codes (notice stage))

def Spec (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) (i : Inputs (F P)) : Prop :=
  i.tag ≠ 1 → check codes stage = true ∧ i.oracles = i.places

def main (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (i : Var Inputs (F P)) : Circuit (F P) Unit := do
  let reuse ← Gadgets.IsZeroField.circuit (i.tag - 1)
  (1 - reuse) * (Expression.const (bit (check codes stage)) - 1) === 0
  (1 - reuse) * (i.oracles - i.places) === 0

instance elaborated (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) :
    ElaboratedCircuit (F P) Inputs unit (main codes stage) := by elaborate_circuit

theorem soundness (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) :
    FormalAssertion.Soundness (F P) (main codes stage) (fun _ => True) (Spec codes stage) := by
  circuit_proof_start [main, Gadgets.IsZeroField.circuit]
  obtain ⟨hz, hg, hc⟩ := h_holds
  intro ht
  rw [if_neg (sub_ne_zero.mpr ht)] at hz
  rw [hz] at hg hc
  simp only [sub_zero, one_mul] at hg hc
  exact ⟨(bit_eq_one _).mp (sub_eq_zero.mp hg), sub_eq_zero.mp hc⟩

theorem completeness (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) :
    FormalAssertion.Completeness (F P) (main codes stage) (fun _ => True) (Spec codes stage) := by
  circuit_proof_start [main, Gadgets.IsZeroField.circuit]
  by_cases ht : input_tag = 1
  · simp [ht] at h_env
    simp [h_env]
  · obtain ⟨hg, hc⟩ := h_spec ht
    simp only [if_neg (sub_ne_zero.mpr ht)] at h_env
    simp [h_env, hg, hc, bit]

def circuit (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) :
    FormalAssertion (F P) Inputs where
  main := main codes stage
  Spec := Spec codes stage
  soundness := soundness codes stage
  completeness := completeness codes stage

def mask (i : Inputs (F P)) : Option Nat :=
  if i.tag = 1 then some i.mask.val else none

def id (i : Inputs (F P)) : Nat := if i.tag = 1 then i.mask.val else i.oracles.val

/-- Written-out successful receive update, with the public tree layout.
No recvP test result or guessed post-state is an input. -/
def received (firstTree : Nat) (d : _root_.Desc.Plain.DState Unit)
    (sent : Array OnBytes.OracleNotice) (lay : OnBytes.TreeLay) : _root_.Desc.Plain.DState Unit :=
  { d with
    st := OnBytes.Slice.stSent d.st sent
    book := {
      trees := OnBytes.Slice.partsLaid sent lay d.st.oracles.size d.book.trees.size
        (OnBytes.Slice.treesSent firstTree lay.shapes.toList d.roots d.book.trees)
      place := d.book.place ++ (Array.range sent.size).map fun j =>
        (d.book.trees.size + lay.tree.getD j 0, lay.part.getD j 0) }
    roots := d.roots + lay.shapes.size }

def after (firstTree : Nat) (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (d : _root_.Desc.Plain.DState Unit) (i : Inputs (F P)) : _root_.Desc.Plain.DState Unit :=
  if i.tag = 1 then d else
    received firstTree d (notice stage) ((Own.treesMade codes (notice stage)).getD default)

structure Reading (i : Inputs (F P)) (d : _root_.Desc.Plain.DState Unit) : Prop where
  oracles : i.oracles.val = d.st.oracles.size
  places : i.places.val = d.book.place.size

theorem arrival_of_spec (firstTree : Nat) (codes : OnBytes.Codes)
    (stage : OnBytes.Params.IoppStage) (L : OnBytes.GroupLayout)
    (d : _root_.Desc.Plain.DState Unit) (i : Inputs (F P))
    (hc : d.st.codes = codes) (rd : Reading i d) (h : Spec codes stage i) :
    K12Fold.MaskReady firstTree d (OnBytes.ioppFoldShape stage L) (mask i) (id i)
      (after firstTree codes stage d i) := by
  by_cases ht : i.tag = 1
  · simp [mask, id, after, ht, K12Fold.MaskReady]
  · obtain ⟨hgood, hcounts⟩ := h ht
    have hn : d.st.oracles.size = d.book.place.size := by
      rw [← rd.oracles, ← rd.places, hcounts]
    have hsent : Ground.sentL codes (notice stage) =
        [("recv: every notice's shape fits the codes", true), ("recv: the trees can be laid", true)] := by
      have hg := hgood
      simp only [check, Ground.ok, Ground.sentL, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hg
      simp only [Ground.sentL, hg.1, hg.2]
    have hcan : (Own.treesMade codes (notice stage)).isSome = true := by
      have hg := hgood
      simp only [check, Ground.ok, Ground.sentL, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hg
      exact hg.2
    obtain ⟨lay, hlay⟩ := Option.isSome_iff_exists.mp hcan
    have hclauses : Ground.recvL d.st d.book (notice stage) =
        [("recv: every notice's shape fits the codes", true),
         ("recv: the trees can be laid", true),
         ("recv: statement and book are in step", true)] := by
      simp only [Ground.recvL, hc, hsent, hn, beq_self_eq_true]
      rfl
    have hnotice : #[OnBytes.foldMaskNotice (OnBytes.ioppFoldShape stage L)] = notice stage := rfl
    simp only [mask, id, after, if_neg ht, K12Fold.MaskReady]
    rw [hnotice]
    refine ⟨?_, #[d.st.oracles.size], ?_, ?_⟩
    · simp [hclauses, First.Close.named]
    · simp only [Ground.recvP, hclauses, Ground.ok, List.all_cons, List.all_nil,
        Bool.and_true, ite_true, hc, hlay, Option.map_some, Option.getD_some]
      have hrange : Array.range (notice stage).size = #[0] := by
        change Array.range 1 = #[0]
        decide
      rw [hrange]
      simp only [received, hrange, Array.map_singleton, Nat.zero_add]
    · simp [rd.oracles]

theorem arrival_of_circuit (firstTree : Nat) (codes : OnBytes.Codes)
    (stage : OnBytes.Params.IoppStage) (L : OnBytes.GroupLayout)
    (d : _root_.Desc.Plain.DState Unit) (i : Inputs (F P))
    (hc : d.st.codes = codes) (rd : Reading i d)
    (offset : Nat) (env : Environment (F P)) (iv : Var Inputs (F P))
    (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env ((main codes stage iv).operations offset)) :
    K12Fold.MaskReady firstTree d (OnBytes.ioppFoldShape stage L) (mask i) (id i)
      (after firstTree codes stage d i) :=
  arrival_of_spec firstTree codes stage L d i hc rd
    ((soundness codes stage offset env iv i hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordFoldArrival
