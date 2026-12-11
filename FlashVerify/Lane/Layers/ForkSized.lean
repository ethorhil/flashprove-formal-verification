import OnBytes.Tie.Pv.Psc.PscFork
import Johnson.Desc.First.Walk.FirstQuiet

/-! `Sized` (three arrays of one entry per slot) for the two ways of setting up fresh slots:
`Fork.slots` (Hide.lean:239-245) and `emptySlots` (FirstQuiet.lean:43-49). -/

namespace FlashVerify.Lane.Layers.ForkSized

open OnBytes OnBytes.Model

/-- Setting up the slots makes the three arrays of that size. -/
theorem slots_sized' (F : Fork) (n : Nat) : OnBytes.PscRun.Sized (F.slots n) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fork.slots]

/-- `emptySlots` makes the three arrays of that size. -/
theorem emptySlots_sized (F : Fork) (n : Nat) :
    OnBytes.PscRun.Sized (Johnson.Desc.First.Walk.emptySlots F n) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Johnson.Desc.First.Walk.emptySlots]

end FlashVerify.Lane.Layers.ForkSized
