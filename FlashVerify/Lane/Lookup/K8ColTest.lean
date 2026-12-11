import FlashVerify.Lane.Lookup.K8Col

namespace FlashVerify.Lane.Lookup.K8Col.Test
open FlashVerify.E3

def ops := (invMain (varFromOffset Ext 0)).operations 3 |>.toFlat

def holds (row : Array (F P)) : Bool :=
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun e => e.eval env == 0

def run : IO Unit := do
  let values : Array (Ext (F P)) := #[⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩,
    ⟨2, 3, 5⟩, ⟨18446744069414584320, 7, 11⟩]
  for g in values do
    let row := FlatOperation.witgen (.empty _) default ops (toElements g).toArray
    unless row.size == 6 && holds row do throw (IO.userError "nonzero column rejected")
    for k in [3:6] do
      if holds (row.set! k (row[k]! + 1)) then throw (IO.userError "tampered inverse accepted")
  let zeroRow := FlatOperation.witgen (.empty _) default ops #[0, 0, 0]
  if holds zeroRow then throw (IO.userError "zero column accepted")
  -- A nonzero inverse guess still cannot rescue a zero column.
  if holds #[0, 0, 0, 1, 2, 3] then throw (IO.userError "zero column with forged inverse accepted")
  IO.println "K8-3 PASS: 5 nonzero columns, 15 inverse-cell negatives, 2 zero-column negatives."

#eval run
end FlashVerify.Lane.Lookup.K8Col.Test
