import FlashVerify.Tables.TableAtAttention
import Johnson.Road.Lane5AttExp

/-!
# The attention tables at the reference softmax numbers

At a configuration with S = 12, rx = 8 (what upstream's certificate `attB` gives for every group at
the stored files, `Johnson/AtFull/Public/AttLaws.lean:308`, `att_at`; that module is not built here),
the shape's table of exponentials is FlashProve's reference list `refL` (`expTable_ref`,
`Johnson/Road/Lane5AttExp.lean:105`, by kernel evaluation upstream). So the KFD words are
`rowKFD refL …`: fixed constants for each shift.
-/

namespace FlashVerify.Tables.Att
open OnBytes OnBytes.Model OnBytes.Slice OnBytes.Attention FlashVerify.Tables

theorem eq_of_map_refL (x : Option (Array ℕ))
    (h : x.map Array.toList = some OnBytes.Road.L5.refL) : x = some OnBytes.Road.L5.refL.toArray := by
  cases x with
  | none => cases h
  | some a =>
    have h' : a.toList = OnBytes.Road.L5.refL := Option.some.inj h
    rw [← h', Array.toArray_toList]

/-- `expTable 12 8` as an array: the library's list `refL` (as upstream's `expTable_W`). -/
theorem expTable_W : OnBytes.Attention.expTable 12 8 = some OnBytes.Road.L5.refL.toArray :=
  eq_of_map_refL _ OnBytes.Road.L5.expTable_ref

theorem some_of_orRefuse {α : Type} {x : Option α} {n : String} {a : α}
    (h : orRefuse x n = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some b => cases h; rfl

/-- The shape keeps the table of exponentials of its configuration. -/
theorem tt_of_shape {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) :
    expTable cf.S cf.rx = some S.Tt := by
  unfold Attention.shape at h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨Tt, hTt, h⟩ := ok_of_bind h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨u, -, h⟩ := ok_of_bind h
  obtain ⟨-, -, h⟩ := ok_of_bind h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨calls, -, h⟩ := ok_of_bind h
  have e := Except.ok.inj h
  rw [some_of_orRefuse hTt, ← e]

/-- At S = 12, rx = 8 the shape's exponentials are `refL`. -/
theorem tt_ref {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) (hS : cf.S = 12)
    (hr : cf.rx = 8) : S.Tt = OnBytes.Road.L5.refL.toArray := by
  have := tt_of_shape h
  rw [hS, hr, expTable_W] at this
  exact (Option.some.inj this).symm

/-- **KFD at the reference softmax numbers**: the words are `rowKFD` of the library's list. -/
theorem tableAt_KFD_ref {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) (hS : cf.S = 12)
    (hr : cf.rx = 8) {q : ℕ} {a : ACall} (ha : S.calls[q]? = some a) (hk : a.kind = .kfd)
    (u : Array E) (hu : u.size = cf.kFD) (v : Vector (E3.Ext (F E3.P)) cf.kFD)
    (hv : ∀ j (hj : j < cf.kFD), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt cf.kFD fun t => toF ((rowsOf cf.kFD
      (rowKFD OnBytes.Road.L5.refL.toArray (shdOf 2307 (smOf cf) a.sh) a.sh)).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  have ht := tt_ref h hS hr
  have hsz : OnBytes.Road.L5.refL.toArray.size = 2307 := by
    rw [List.size_toArray, OnBytes.Road.L5.refL_length]
  refine tableAt_KFD h ha hk u hu v hv o ?_
  rw [ht, hsz]
  exact hs

end FlashVerify.Tables.Att
