import FlashVerify.Contract.Boundary
import OnBytes.TypedOracleCompiler.Slice.EntryData
import OnBytes.Slice.BlkProxGp
import OnBytes.K.ArmLetters

/-!
# Step 4.4: the record's bit order, and the record cells mean one record (Ledger section B)

The boundary carries the leaf table's record `e.rcd : RecFull = RecP NZ v 29 1` as cells
(`Boundary.RecCells`), the array indexed by `Boundary.recIndex` (bit `i` has weight `2 ^ i`). This
file shows that this is upstream's own order:

* `recIndex_eq_rowNo`: `recIndex` **is** upstream's `Sz.rowNo` (OnBytes/Slice/LinkAt.lean:124), by
  `rfl`: the number of a row that both the record's reader (`anT`,
  OnBytes/TypedOracleCompiler/Slice/EntryData.lean:78) and the program's key (`keyOf`,
  OnBytes/Slice/KeyOfRec.lean:61, through `vtx`) use.
* `recIndex_vtx`: `vtx v n` (the bits of row `n`, as `keyOf` lays entry `n`) has index `n`.
* `recOne_arr`: the record the readers make (`recOne`, from the table's answers) has at bits `b`
  the answer number `recIndex b`.
* `arr_of_recMeans`: where the cells mean `rcd`, cell `n` of the array is the record at row `n`
  (`rcd.2 (vtx v n, 0)`), which is entry `n` of `keyOf`.
* `recMeans_inj`: the cells mean at most one record (`Boundary.steps_of_boundary`'s `hrecInj`).
-/

namespace FlashVerify.Witness

open FlashVerify.Contract
open OnBytes.Flat (RecFull)

/-- **The boundary's bit order is upstream's row number.** -/
theorem recIndex_eq_rowNo {v : ℕ} (b : Fin v → Bool) : recIndex b = OnBytes.Slice.Sz.rowNo b := rfl

/-- The bits of row `n` have index `n`. -/
theorem recIndex_vtx (v n : ℕ) (hn : n < 2 ^ v) : recIndex (OnBytes.Slice.vtx v n) = n :=
  OnBytes.Slice.ProxRun.rowNo_vtx v n hn

/-- **The record the readers make** has at bits `b` the table's answer number `recIndex b`. -/
theorem recOne_arr (v lg : ℕ) (t : OnBytes.Params.TableName) (l : List (List OnBytes.E × OnBytes.E))
    (b : Fin v → Bool) :
    (OnBytes.K.recOne v lg 1 t l).2 (b, 0) =
      OnBytes.Slice.toE ((t.answers.map OnBytes.E.triple).getD (recIndex b) (0, 0, 0)) := by
  simp [OnBytes.K.recOne, TypedOracleCompiler.Slice.anT, recIndex_eq_rowNo]

/-- **Cell `n` of the array is row `n` of the record.** -/
theorem arr_of_recMeans {n : ℕ} {c : RecCells n (F P)} {rcd : RecFull} (h : RecMeans c rcd)
    (j : ℕ) (hj : j < 2 ^ OnBytes.Slice.frS.P.v) :
    rcd.2 (OnBytes.Slice.vtx _ j, 0) = FlashVerify.E3.toE (c.arr.toList.getD j ⟨0, 0, 0⟩) := by
  rw [h.2.2, recIndex_vtx _ j hj]

/-- **The record cells mean at most one record.** -/
theorem recMeans_inj {n : ℕ} (c : RecCells n (F P)) (a b : RecFull) (ha : RecMeans c a)
    (hb : RecMeans c b) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨ht, hz, hr⟩ := ha
  obtain ⟨ht', hz', hr'⟩ := hb
  have e1 : a1 = b1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have ep : (a1 0).1 = (b1 0).1 := funext fun k => (ht k).trans (ht' k).symm
    have en : (a1 0).2 = (b1 0).2 := Subtype.ext (hz.trans hz'.symm)
    exact Prod.ext ep en
  have e2 : a2 = b2 := by
    funext x
    obtain ⟨bits, i⟩ := x
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact (hr bits).trans (hr' bits).symm
  rw [e1, e2]

end FlashVerify.Witness
