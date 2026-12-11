
/-! ## Measurement (discovery only, never cited as a proof) -/
open OnBytes

namespace K12Supp

structure Stat where
  n : Nat := 0
  r : Nat := 0          -- rows with some mask-part term/unit/run
  rUnits : Nat := 0     -- of which no mask term (units/runs only)
  rTerm : Nat := 0      -- of which a structured mask term
  kSparse : Nat := 0    -- mask entries named by units and runs
  kTerm : Nat := 0      -- upper bound: sum of table sizes of mask terms' oracles
  maxRowK : Nat := 0
  deriving Repr

def rowStat (S : Statement) (row : Row) : Nat × Nat × Nat :=
  let u := (row.units.toList.filter (·.part == .mask)).length
  let w := ((row.runs.toList.filter (·.part == .mask)).map (·.coeffs.size)).sum
  let t := ((row.terms.toList.filter (·.part == .mask)).map
    (fun t => 2 ^ (S.tableBits t.oracle .mask))).sum
  (u + w, t, (row.terms.toList.filter (·.part == .mask)).length)

def stats (S : Statement) (rows : Array Row) : Stat × Stat × Stat :=
  let go := fun (k : RowKind) => rows.foldl (fun (a : Stat) row =>
    if row.kind != k then a else
    let (sp, tm, nt) := rowStat S row
    { a with n := a.n + 1, r := a.r + (if sp + tm > 0 then 1 else 0),
             rUnits := a.rUnits + (if sp > 0 && nt == 0 then 1 else 0),
             rTerm := a.rTerm + (if nt > 0 then 1 else 0),
             kSparse := a.kSparse + sp, kTerm := a.kTerm + tm,
             maxRowK := max a.maxRowK (sp + tm) }) ({} : Stat)
  (go .plain, go .sample, go .generator)

/-- Prefix of `Key.oneTime`: up to (not including) the ranges' proximity test. Returns the group. -/
def keyPrefix (p : Params.OneTime) : Blk Nat := do
  let ids ← sendVerify #[p.indexMasks]
  let masks ← Blk.get ids[0]?
  let (out, _) ← WfC.rowsVerify p.ranges p.lin masks
  pure out.group

def report (name : String) (S : Statement) (g : Nat) : IO Unit := do
  let some G := S.groups[g]? | IO.println s!"{name}: no group {g}"
  let rows := Slice.runRows S G
  let (a, b, c) := stats S rows
  let L := (S.layout g).getD default
  IO.println s!"{name}: group {g} n(runRows)={rows.size} D=2^(h+logEllZk)=2^({L.h}+{L.logEllZk})={2 ^ (L.h + L.logEllZk)} members={G.members.size} openRows={G.rows.size}"
  IO.println s!"  plain: {repr a}"
  IO.println s!"  sample: {repr b}"
  IO.println s!"  generator: {repr c}"
  IO.println s!"  TOTAL R={a.r+b.r+c.r} (unitsOnly {a.rUnits+b.rUnits+c.rUnits}, withTerm {a.rTerm+b.rTerm+c.rTerm}) Ksparse={a.kSparse+b.kSparse+c.kSparse} Kterm(bound)={a.kTerm+b.kTerm+c.kTerm}"

def main : IO Unit := do
  let dir := "../upstream/FlashProve/prover/examples/target_full_f2/"
  let pol ← IO.FS.readBinFile (dir ++ "policy.txt")
  let KL ← IO.FS.readBinFile (dir ++ "KL.bin")
  let lay ← IO.FS.readBinFile (dir ++ "layout.txt")
  match Model.Verify.planned pol KL (some lay) with
  | .error e => IO.println s!"planned: {e}"
  | .ok P =>
    let p := P.chains.key.oneTime
    match (keyPrefix p) { ch := { dry := true, entries := p.given.rounds, samples := p.given.plan.samples },
                          st := { codes := p.codes } } with
    | .error e => IO.println s!"prefix failed: {repr e.name}"
    | .ok (g, c) => report "key:c1:p5 ranges group at beginRun" c.st g

#eval main
end K12Supp
