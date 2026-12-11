import Lake
open Lake DSL

-- One Lean environment for FlashProve's verifier definitions and our CLean circuits:
-- Lean v4.29.1 and FlashProve's Mathlib pin (docs/lean-probe-results.md).
package FlashVerify where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "5e932f97dd25535344f80f9dd8da3aab83df0fe6"
require Clean from "vendor" / "clean"
require verifiableInference from ".." / "upstream" / "FlashProve" / "lean"

-- Large circuits (e.g. BLAKE2b compression, ~14k cells) need a larger thread stack, as FlashProve's
-- own build does (lean/CHECKING.md: --tstack).
@[default_target]
lean_lib FlashVerify where
  moreLeanArgs := #["--tstack=262144"]

-- `lake exe export_vertex N` prints the vertex slice's Rust AIR (docs/slice-vertex.md).
lean_exe export_vertex where
  root := `FlashVerify.Slice.Export
  moreLeanArgs := #["--tstack=262144"]

-- `lake exe export_g N` prints the G-chip test ensemble's Rust AIR (measurement only).
lean_exe export_g where
  root := `FlashVerify.Narrow.ExportG
  moreLeanArgs := #["--tstack=262144"]

-- `lake exe export_narrow N` prints the narrow vertex ensemble's Rust AIR (docs/layout-narrow.md).
lean_exe export_narrow where
  root := `FlashVerify.Narrow.ExportVertex
  moreLeanArgs := #["--tstack=262144"]

-- `lake exe export_forest` prints the forest grid ensemble's Rust AIR (FlashVerify/Merkle/ExportForest.lean).
lean_exe export_forest where
  root := `FlashVerify.Merkle.ExportForest
  moreLeanArgs := #["--tstack=262144"]
