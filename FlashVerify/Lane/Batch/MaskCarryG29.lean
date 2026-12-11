import Johnson.Desc.K2.Honest.Inner.PadsWords

/-!
BX-3 M4: G29 for the carried switch row, without inspecting mask coefficients.

`Returns.madeRows_pass` already proves G29 for every made row (including the
carried head), for arbitrary symbols and arbitrary mask coefficients. Its G29
proof is `padClause_made` -> `padsUnread`. Here we reuse just the carried case
of that proof, avoiding premises about generator positions, symbols, or the
other seven clauses of `rowL`.

All fields of `ShapeFacts` inspect public structure only. In `OldFits`,
`mainVars` inspects tensor dimensions; `d0`/`d1` inspect lengths only; `rows`,
`named`, `once`, `keptCode` inspect layout/counts/IDs; `stored` inspects whether
stored rows have runs/forms. `check` inspects code/target/layout sizes,
`restMain` the destination part, `keptPos` row counts, `seated` shapes and
distinct IDs, and `lengths` code sizes. No field tests any element of `old.d`.
`ShapeFacts.with_d` makes this independence explicit for arbitrary new arrays; `ShapeFacts.with_c`
likewise for a new main form `c'`, needing only `mainVars` for it.

`Enc/K2Join.lean` is absent on this branch but was inspected at
`origin/lane/enc-k12` (0be07e41). Its `AddFits.check`, `restMain`, `fits`,
`keptPos`, `seated`, `lengths`, `logC`, `logZ`, and `stored` are shape-only.
`AddFits.make` supplies upstream `MakeFits`: `gIn`/`copiesIn` are membership,
`bitsG`/`bitsKept` bit bounds. Its `claimMain`/`claimKept` and `stored` also
check dense tensor markers equal `(oneE, oneE)` (`Own.tensorInOrder` /
`Own.InOrder`), so those are not strictly shape-only. All of `AddFits` is
independent of `old.d` values. None of `MakeFits` is needed for G29 here.

The frame/row equations identify the actual upstream outputs; they add no
value predicate. `PadsStored` pins the stored pad lists to the target shapes;
the group equation and member premise pin the group and its member IDs.
`carried_g29` is exactly the Boolean guard in `Tw.L9.addRowS`
(Johnson/Top/H0/Tw/L9/Switch.lean:226-229). It proves only G29, not the other
guards. The proof is structural: `spares_stretch` uses
`SwitchPlaces.places_of_check` to avoid pads for every coefficient function,
`spares_lift` avoids the main pad, and `spares_addKept` cancels copied pads.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.MaskCarryG29

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.K2.Honest
open VerifiableInference.Desc.First.K2Hands (placeOf carriedOf)
open OnBytes.Slice (coefAt)

/-- Public shape premises, with no condition on a mask coefficient. -/
structure ShapeFacts (S : Statement) (old : SingleRows) (T : SwitchTarget)
    (g : Nat) (anew : Array Nat) : Prop where
  check : switchTargetCheck S old T = true
  restMain : T.rest.part = .main
  fits : OldFits S old
  keptPos : ∀ k ∈ T.kept.toList, 0 < k.shape.mainRows
  seated : SeatedAt S old T g anew
  lengths : S.codes.lengthsOk = true

variable {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
  {anew : Array Nat} {W : SwitchFrame} {row : Row}

/-- Arbitrary replacement masks need only the two public length bounds. -/
theorem ShapeFacts.with_d (H : ShapeFacts S old T g anew) (d : Array (Array E))
    (d0 : (d.getD 0 #[]).size ≤ (S.codes.mask.getD old.maskCode default).ell)
    (d1 : (d.getD 1 #[]).size ≤ (S.codes.mask.getD old.maskCode default).ell) :
    ShapeFacts S { old with d := d } T g anew := by
  refine ⟨H.check, H.restMain, ?_, H.keptPos, ?_, H.lengths⟩
  · exact ⟨H.fits.mainVars, d0, d1, H.fits.rows, H.fits.named, H.fits.once,
      H.fits.keptCode, H.fits.stored⟩
  · exact ⟨H.seated.carrying, H.seated.copies, H.seated.olds, H.seated.apart⟩

/-- An arbitrary replacement main form `c'` needs only `OldFits.mainVars` for it: every tensor
of `c'` has `vars` equal to the main code's `logEll`. Nothing else about `c'` (no coefficient,
not the tensor count, not its other fields) is required. This is the only premise that reads `c`:
`switchTargetCheck` (via `switchParts`/`switchKept`) reads `code`, `maskCode`, `masks`,
`keptRows`, `layout`; `SeatedAt` reads `switchKept` (`layout`); the other `OldFits` fields read
`d`, `keptRows`, `kept`, `layout`. So those fields carry over unchanged by definition. -/
theorem ShapeFacts.with_c (H : ShapeFacts S old T g anew) (c' : Form)
    (hshape : ∀ v ∈ c'.tensors, v.vars = (S.codes.base.getD old.code default).logEll) :
    ShapeFacts S { old with c := c' } T g anew := by
  refine ⟨H.check, H.restMain, ?_, H.keptPos, ?_, H.lengths⟩
  · exact ⟨hshape, H.fits.d0, H.fits.d1, H.fits.rows, H.fits.named, H.fits.once,
      H.fits.keptCode, H.fits.stored⟩
  · exact ⟨H.seated.carrying, H.seated.copies, H.seated.olds, H.seated.apart⟩

/-- The carried row has field coefficient zero at every target pad. -/
theorem carried_spares (H : ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W)
    (hrow : Own.swCarried W old = some row) :
    Spares S T g anew (coefAt row) := by
  have A := atPublic H.check H.restMain H.fits H.keptPos H.seated H.lengths
  have hFr : switchFrame S old T g anew = some W := hW
  obtain ⟨ks, hks, hc⟩ :=
    (VerifiableInference.Desc.First.K2Hands.switchCarried_iff W old row).1 hrow
  obtain ⟨_, hmem⟩ := Lists.mapM_mem _ _ _ hks
  rw [hc, carried_pieces A hFr ks]
  refine Spares.add (Spares.add (Spares.add (spares_lift A hFr _ A.fits.mainVars) ?_)
    (spares_stretch A hFr _ _ _)) (spares_stretch A hFr _ _ _)
  refine Spares.sum (fun x : KeptForm × KeptPlace => coefAt (W.addKept {} x.2 x.1.c)) _ ?_
  intro x hx
  obtain ⟨_, a, hk⟩ := place_at x.1 x.2 (hmem x hx)
  exact spares_addKept A hFr a x.2 hk _

/-- The upstream G29 clause passes when the stored pads are the target pads. -/
theorem carried_padClause (H : ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W)
    (hrow : Own.swCarried W old = some row)
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    padClause S grp row = true := by
  have sp := carried_spares H hW hrow
  unfold padClause VerifiableInference.Desc.Ground.has
  rw [hG]
  show (G.members.all fun o => _) = true
  rw [Array.all_eq_true_iff_forall_mem]
  intro o ho
  rw [List.all_eq_true]
  intro q hq
  rw [allZero_coef]
  rcases members o (Array.mem_toList_iff.2 ho) with rfl | ⟨a, k, hk, rfl⟩
  · rw [stored.carrying] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact sp.1 p hp
  · rw [stored.copies a k hk] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact sp.2 a k hk p hp

/-- Exactly `addRowS`'s G29 guard, including its three-word zero test. -/
theorem carried_g29 (H : ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W)
    (hrow : Own.swCarried W old = some row)
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    (G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row.coefficient o p.1 p.2)) = true := by
  have h := carried_padClause H hW hrow stored grp G hG members
  unfold padClause VerifiableInference.Desc.Ground.has at h
  rw [hG] at h
  exact h

/-- G29 for every replacement mask array, with only length checks on `d`. -/
theorem carried_g29_any_d (H : ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W) (d : Array (Array E))
    (d0 : (d.getD 0 #[]).size ≤ (S.codes.mask.getD old.maskCode default).ell)
    (d1 : (d.getD 1 #[]).size ≤ (S.codes.mask.getD old.maskCode default).ell)
    (hrow : Own.swCarried W { old with d := d } = some row)
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    (G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row.coefficient o p.1 p.2)) = true :=
  carried_g29 (H.with_d d d0 d1) hW hrow stored grp G hG members

/-- G29 for every replacement main form, with only the tensor-`vars` shape check on `c'`. -/
theorem carried_g29_any_c (H : ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W) (c' : Form)
    (hshape : ∀ v ∈ c'.tensors, v.vars = (S.codes.base.getD old.code default).logEll)
    (hrow : Own.swCarried W { old with c := c' } = some row)
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    (G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row.coefficient o p.1 p.2)) = true :=
  carried_g29 (H.with_c c' hshape) hW hrow stored grp G hG members

/-- G29 when both the main form and the mask arrays are replaced: shape checks only. -/
theorem carried_g29_any_cd (H : ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W) (c' : Form) (d : Array (Array E))
    (hshape : ∀ v ∈ c'.tensors, v.vars = (S.codes.base.getD old.code default).logEll)
    (d0 : (d.getD 0 #[]).size ≤ (S.codes.mask.getD old.maskCode default).ell)
    (d1 : (d.getD 1 #[]).size ≤ (S.codes.mask.getD old.maskCode default).ell)
    (hrow : Own.swCarried W { old with c := c', d := d } = some row)
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    (G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row.coefficient o p.1 p.2)) = true :=
  carried_g29 ((H.with_c c' hshape).with_d d d0 d1) hW hrow stored grp G hG members

end FlashVerify.Lane.Batch.MaskCarryG29
