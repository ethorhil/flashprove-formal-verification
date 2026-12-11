import FlashVerify.Narrow.Vertex
import Clean.Backends.Plonky3.Print
import Code.Field

/-! Reproducible small-instance export for K8's hash cost. Run with
`lake env lean --tstack=262144 --run FlashVerify/Lane/Lookup/K8Cost.lean OUTPUT.rs`.
The printed widths and pulls come from the backend program used by the
Plonky3 printer. This measures an allocation, not a padded proof witness. -/
namespace FlashVerify.Lane.Lookup.K8Cost
open FlashVerify.Narrow.NVertex
instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩
set_option maxRecDepth 100000

def run (path : System.FilePath) : IO Unit := do
  let program ← match Backends.lower (ensemble (p := Code.pGold) 4) 4000000000 with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
  for c in program.components do
    let degree := c.constraints.foldl (fun n e => max n e.degreeBound) 0
    let msgDegree := c.interactions.foldl (fun n m =>
      m.msg.toList.foldl (fun n e => max n e.degreeBound) n) 0
    unless degree ≤ 3 && msgDegree ≤ 2 do
      throw (IO.userError s!"degree limit exceeded: {c.name}")
    IO.println s!"{c.name}: input={c.inputWidth} width={c.width} constraints={c.constraints.length} interactions={c.interactions.length} degree={degree} messageDegree={msgDegree}"
    for name in ["blake2b_f", "blake2b_g", "xor64"] do
      let n := (c.interactions.filter fun m => m.channel.name == name &&
        m.direction == .pull).length
      if n > 0 then IO.println s!"  pulls {name}: {n}"
end FlashVerify.Lane.Lookup.K8Cost

def main (args : List String) : IO Unit :=
  match args with
  | [path] => FlashVerify.Lane.Lookup.K8Cost.run path
  | _ => throw (IO.userError "usage: K8Cost.lean OUTPUT.rs")
