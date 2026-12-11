import FlashVerify.Lane.Prox.RecordFrontAt

/-! Spending a mask from the same carried oracle cells. The shared mask scan
also checks its book entry. The resulting state is an explicit data update. -/
namespace FlashVerify.Lane.Prox.RecordSpend
open FlashVerify.E3 PartState RecordFront
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def after {L : Type} (d : _root_.Desc.Plain.DState L) (o : Nat) : _root_.Desc.Plain.DState L :=
  { d with st := { d.st with oracles := d.st.oracles.modify o fun x => { x with spentAsMask := true } } }

theorem spend_of_spec {w : FrontSize} {L : Type} (codes : OnBytes.Codes)
    (frame : K12.T12) (x : FrontCells w (F P)) (index : F P)
    (d : _root_.Desc.Plain.DState L) (state : d.st = (frontAbs codes frame x).st)
    (h : atSpec false codes (⟨1, index⟩, frontDataOf x)) :
    First.Close.named (Ground.spendAsMaskL d.st index.val) = .ok () ∧
      Ground.spendAsMaskP d index.val = some (after d index.val) := by
  obtain ⟨y, hy, hs, ha, hspent⟩ := at_mask_of_spec codes frame x 1 index one_ne_zero h
  have hy' : d.st.oracles[index.val]? = some y := by rw [state]; exact hy
  have clauses : Ground.spendAsMaskL d.st index.val =
      [("spendAsMask: the message is there", true),
       ("spendAsMask: not sampled", true),
       ("spendAsMask: its shape counts no answer", true),
       ("spendAsMask: not spent before", true)] := by
    simp [Ground.spendAsMaskL, Ground.has, hy', hs, ha, hspent]
  constructor
  · simp [clauses, First.Close.named]
  · simp [Ground.spendAsMaskP, clauses, Ground.ok, after]

theorem spend_of_circuit {w : FrontSize} {L : Type} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (frame : K12.T12) (x : FrontCells w (F P)) (index : F P)
    (d : _root_.Desc.Plain.DState L) (state : d.st = (frontAbs codes frame x).st)
    (offset : Nat) (env : Environment (F P)) (iv : Var (AtInput w) (F P))
    (hi : eval env iv = (⟨1, index⟩, frontDataOf x))
    (hh : ConstraintsHold.Soundness env ((atMain w false codes bounds iv).operations offset)) :
    First.Close.named (Ground.spendAsMaskL d.st index.val) = .ok () ∧
      Ground.spendAsMaskP d index.val = some (after d index.val) :=
  spend_of_spec codes frame x index d state
    ((at_soundness w false codes bounds offset env iv _ hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordSpend
