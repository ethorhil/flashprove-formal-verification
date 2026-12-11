import FlashVerify.Pilot.K3Tie
import Johnson.Desc.First.Look.Via.Rounds

/-!
# Lane Lookup, card K3-4: the leaves' sumcheck, left open (`K3.openV`)

`openV C vs` (Johnson/Desc/First/Look/Via/Rounds.lean:156) is `MaskedSum.hear` at `ends := none`:
a masked sumcheck over `vs` whose row is NOT made now. Not a forest opening.

* `readAll_open_values`: with no ends, nothing is read as end values.
* `openV_eq`: `openV` returns `K3Tie.heardOf` and the ledger with only `next` moved past the
  sumcheck's own slots (no slot write: `hideRun` over the empty list), and cuts `vs.length + 1`
  rounds.

Where it is closed (read, not proved here): key file, `planesV` (Rounds.lean:286) by
`MaskedSum.row h.leaves 1 {}`; proof file, `toHeard` only carries the record (as `toPsc`, open,
`rowMade := false`), and the row is made in the tail claims, `eqPscRow g.leaves oneE`
(Johnson/Desc/First/TailClaims/Equations.lean:170, stand-in for Model's `pscRow`). Both use
summand `1` with no kept terms; the table-row factor `leavesA` enters as the run's factor there.
-/

namespace FlashVerify.Lane.Lookup.K3Open

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.K3 (openV)
open FlashVerify.Pilot.K3Tie

/-- The call `openV` makes. -/
def openCall (vs : List Var) : Call := { lead := 0, vs := vs, ends := none }

theorem openCall_all (vs : List Var) : (openCall vs).all = vs := rfl

theorem readAll_open_values (vs : List Var) (rs : List Fmt.RoundView) (R : Read)
    (h : readAll (openCall vs) rs = some R) : R.values = [] := by
  unfold readAll at h
  split at h
  · simp at h
  · split at h
    · simp at h; rw [← h]
    · simp [openCall] at *
    · simp at h

/-- **`openV` is a counter move.** Where C has a public part T and the rounds read as R, `openV`
hands back `heardOf C (openCall vs) F T R`, the ledger with `next` moved by `ownSlots vs` and
nothing else changed, and the rounds behind its `vs.length + 1`. -/
theorem openV_eq (C : Aff) (vs : List Var) (F : Fork) (rs : List Fmt.RoundView) (T : E) (R : Read)
    (hs : shapeOk (openCall vs) = true) (hT : F.publicPart C = some T)
    (hal : VerifiableInference.Desc.First.ProdV.elementsAlone (rs.take (vs.length + 1)) = true)
    (hR : readAll (openCall vs) (rs.take (vs.length + 1)) = some R) :
    openV C vs F rs =
      some (heardOf C (openCall vs) F T R, { F with next := F.next + ownSlots vs },
        rs.drop (vs.length + 1)) := by
  have hv := readAll_open_values vs _ R hR
  have hh : hear C (openCall vs) F (rs.take (vs.length + 1)) =
      some (heardOf C (openCall vs) F T R, { F with next := F.next + ownSlots vs }) := by
    unfold hear
    simp [hs, hT, hR, hv, heardOf, openCall_all, Fork.hideRun]
  unfold openV
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [show ({ lead := 0, vs := vs, ends := none } : Call) = openCall vs from rfl, hh]
  rfl

end FlashVerify.Lane.Lookup.K3Open
