import Lean

/-! The closure driver imports this compiled module so the command-line option is registered
before evaluation. A register_option in the driver itself cannot be evaluated there. -/

register_option k9ClosureGroup : String := {
  defValue := "core"
  descr := "K9 used-constant roots: core, addList, adds, new, or all"
}

