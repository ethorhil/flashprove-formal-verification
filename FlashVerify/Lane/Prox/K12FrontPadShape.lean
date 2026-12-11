import FlashVerify.Lane.Prox.K12FrontPads

/-!
PAD-SHAPE: the K12 FRONT's pad-zero check (`openClaimsE`'s eighth `rowL` clause, upstream
`Johnson/Desc/First/Base/Ground.lean:209-212`) on every open row, from switch SHAPE facts only.

ROWL-PAD (`K12FrontPads.openPads_of_carried`) left the switch's non-carried rows (`rest`: kept
members' old sample rows ++ generator rows) as a bare hypothesis `restPads`. Here it is proved,
for EVERY symbol array `y` and every stored sample-row value, with no premise on symbols,
coefficients, masks or Δ.

* `swRows_spares`: every row the switch lays has field coefficient zero at every target pad.
  A local re-proof of the shape argument (upstream `padsUnread` is NOT used, nor
  `padClause_made`): the carried row as Batch's `MaskCarryG29.carried_spares`, sample rows by
  `spares_addKept`, generator rows by `spares_lift`/`spares_stretch`/`spares_addKept`/
  `spares_mask` (the same public-shape pieces Batch reuses).
* `padClause_of_spares`: spares + `PadsStored` + the member premise give the front clause.
* `rest_padClause`: the ROWL-PAD sketch, every `r ∈ rest`.
* `openPads_shape`: all open rows after the switch's rows are inserted into its fresh group.
* `front_pads_shape`: at the K12 front record (`t.st = withRows S grp rows`, `t.g = grp`): the
  literal eighth clause is `[true]` on every open row and `K12Front.padWords t` are all zero.

Premises (all public shape or statement facts; none reads `y`, coefficients, `old.c` values or
`old.d` entries):
* `H : ShapeFacts` (Batch): (c)/(a) as classed in `MaskCarryG29` and Enc's `K2Join.AddFits`
  (`check` = SW-4 `targetOk`; `restMain`, `keptPos`, `lengths` plan constants; `fits`, `seated`
  facts of the switch's input statement).
* `hlogC`, `hlogZ`: code log-lengths ≤ 32, plan constants (c) (Enc `AddFits.logC/logZ`).
* `hx`: every position below the old code's length: the switch's position draw (b)/(a),
  same premise as Enc's `K2Join` row lemma.
* `stored : PadsStored`: g's and each copy's stored `pad` lists are the target shapes' pad places.
  Not completeness-only: pads are written by the verifier itself (`OnBytes.Iop.Send.admit`,
  `pad := places.map …` for the message's own shape). A state fact of the statement the switch is
  handed, (b), Enc-SW (`K2Join.AddFits.stored`).
* `members`: members of the group are g and copies: Enc `memOk_S3` (b).
* `fresh`, `t.st`/`t.g` ties: Prox replay (ROWL-PAD "Caller ties").
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12FrontPadShape

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.K2.Honest (Spares PadsStored atPublic carried_pieces place_at
  spares_lift spares_stretch spares_addKept spares_mask main_pieces keptGen_pieces tensor_vars
  mem_keptFrom allZero_coef)
open VerifiableInference.Desc.First.K2Hands (formOn)
open OnBytes.Slice (coefAt)
open FlashVerify.Lane.Batch.MaskCarryG29 (ShapeFacts)
open FlashVerify.Lane.Prox.K12FrontPads (frontPadClause)

variable {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat} {anew : Array Nat}

/-- **Every row the switch lays has coefficient zero at every target pad**, for every `y`.
Shape premises only (re-proof; upstream's `padsUnread` is not used). -/
theorem swRows_spares (H : ShapeFacts S old T g anew)
    (hlogC : (S.codes.base.getD old.code default).logN ≤ 32)
    (hlogZ : (S.codes.mask.getD old.maskCode default).logN ≤ 32)
    {pos : Positions} {y : Array E} {rows : List Row}
    (hx : ∀ x ∈ pos.all.toList, x < 2 ^ (S.codes.base.getD old.code default).logN)
    (hrows : Own.swRows S old T g anew pos y = some rows) :
    ∀ r ∈ rows, Spares S T g anew (coefAt r) := by
  intro r hr
  have A := atPublic H.check H.restMain H.fits H.keptPos H.seated H.lengths
  obtain ⟨Fr, carried, L⟩ := VerifiableInference.Desc.First.K2Hands.laid_of
    (show OnBytes.switchRows S old T g anew pos y = some rows from hrows)
  have hFr := L.frame
  have hm := A.target.masks
  have hpow : (S.codes.base.getD old.code default).ell =
      2 ^ (S.codes.base.getD old.code default).logEll := A.target.power.2.symm
  rw [L.rows, List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · -- the carried row (as Batch's `carried_spares`)
    obtain ⟨ks, hks, hc⟩ :=
      (VerifiableInference.Desc.First.K2Hands.switchCarried_iff Fr old carried).1 L.claim
    obtain ⟨_, hmem⟩ := K2.Honest.Lists.mapM_mem _ _ _ hks
    rw [hr, hc, carried_pieces A hFr ks]
    refine Spares.add (Spares.add (Spares.add (spares_lift A hFr _ A.fits.mainVars) ?_)
      (spares_stretch A hFr _ _ _)) (spares_stretch A hFr _ _ _)
    refine Spares.sum (fun x : KeptForm × KeptPlace => coefAt (Fr.addKept {} x.2 x.1.c)) _ ?_
    intro x hxm
    obtain ⟨_, a, hk⟩ := place_at x.1 x.2 (hmem x hxm)
    exact spares_addKept A hFr a x.2 hk _
  · -- a kept member's old sample row: one `addKept` piece, whatever the sample holds
    obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨sample, _, rfl⟩ := List.mem_map.1 hr
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hk
    exact spares_addKept A hFr a k ha (formOn sample)
  · -- a generator row, whatever symbol it carries
    obtain ⟨x, hxm, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨i, _, hlt, hget⟩ := VerifiableInference.Desc.K2.Honest.listed_at pos x (L.listed x hxm)
    have hxin : x ∈ pos.all.toList := by
      rw [← hget, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
      exact Array.getElem_mem_toList hlt
    have hxlt := hx x hxin
    rw [H2K.Lift.switchGenerators_all, List.cons_append, List.mem_cons, List.mem_append] at hr
    rcases hr with hr | hr | hr
    · rw [hr, main_pieces A hFr hlogC x hxlt]
      exact Spares.add (spares_lift A hFr _ (tensor_vars _ x hpow)) (spares_stretch A hFr _ _ _)
    · obtain ⟨a, k, b, hk, hb, hr⟩ := mem_keptFrom Fr x _ r Fr.kept 0 hr
      rw [hr]
      simp only [Nat.zero_add]
      rw [keptGen_pieces A hFr hlogC a k hk b hb x hxlt]
      exact Spares.add (spares_addKept A hFr a k hk _) (spares_stretch A hFr _ _ _)
    · obtain ⟨jj, hjj, hr⟩ := List.mem_map.1 hr
      have hj2 : jj < 2 := by
        have := List.mem_range.1 hjj
        omega
      rw [← hr]
      exact spares_mask A hFr hlogZ jj hj2 x _

/-- Spares at every target pad, pads stored as the target shapes', members g and copies:
the front's clause passes. -/
theorem padClause_of_spares {row : Row} (sp : Spares S T g anew (coefAt row))
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group) (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    frontPadClause S grp row = true := by
  unfold frontPadClause VerifiableInference.Desc.Ground.has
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

/-- **ROWL-PAD's missing `restPads`**, shape-only: every non-carried switch row (kept members'
old sample rows ++ generator rows) passes the front's pad clause, for every `y`. -/
theorem rest_padClause (H : ShapeFacts S old T g anew)
    (hlogC : (S.codes.base.getD old.code default).logN ≤ 32)
    (hlogZ : (S.codes.mask.getD old.maskCode default).logN ≤ 32)
    {pos : Positions} {y : Array E} {carried : Row} {rest : List Row}
    (hx : ∀ x ∈ pos.all.toList, x < 2 ^ (S.codes.base.getD old.code default).logN)
    (hrows : Own.swRows S old T g anew pos y = some (carried :: rest))
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group) (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    ∀ r ∈ rest, frontPadClause S grp r = true := fun r hr =>
  padClause_of_spares (swRows_spares H hlogC hlogZ hx hrows r (List.mem_cons_of_mem _ hr))
    stored grp G hG members

/-- **All open rows after the switch, shape-only.** Batch's carried lemma (through ROWL-PAD's
`openPads_of_carried`) plus `rest_padClause`. -/
theorem openPads_shape (H : ShapeFacts S old T g anew)
    (hlogC : (S.codes.base.getD old.code default).logN ≤ 32)
    (hlogZ : (S.codes.mask.getD old.maskCode default).logN ≤ 32)
    {pos : Positions} {y : Array E} {carried : Row} {rest : List Row}
    (hx : ∀ x ∈ pos.all.toList, x < 2 ^ (S.codes.base.getD old.code default).logN)
    (hrows : Own.swRows S old T g anew pos y = some (carried :: rest))
    (stored : PadsStored S T g anew) {grp : Nat} {G : Group} (hG : S.groups[grp]? = some G)
    (fresh : G.rows = #[])
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    ∀ G', (OnBytes.Slice.withRows S grp (carried :: rest)).groups[grp]? = some G' →
      ∀ r ∈ G'.rows.toList,
        frontPadClause (OnBytes.Slice.withRows S grp (carried :: rest)) grp r = true := by
  obtain ⟨W, c, L⟩ := VerifiableInference.Desc.First.K2Hands.laid_of
    (show OnBytes.switchRows S old T g anew pos y = some (carried :: rest) from hrows)
  obtain ⟨hc, -⟩ := List.cons.inj (L.rows.trans List.cons_append)
  subst hc
  exact K12FrontPads.openPads_of_carried H L.frame L.claim stored G hG fresh members rest
    (rest_padClause H hlogC hlogZ hx hrows stored grp G hG members)

/-- **The front's pad check, shape-only (InvF form).** At the K12 front record whose statement
is the switch's statement with the switch's rows inserted into its fresh group: FRONT's literal
eighth `rowL` clause is `[true]` on every open row, and the front circuit's pad words are zero
(`hz` of `K12Front.openClaims_of_checks`). -/
theorem front_pads_shape (t : K12.T12) (H : ShapeFacts S old T g anew)
    (hlogC : (S.codes.base.getD old.code default).logN ≤ 32)
    (hlogZ : (S.codes.mask.getD old.maskCode default).logN ≤ 32)
    {pos : Positions} {y : Array E} {carried : Row} {rest : List Row}
    (hx : ∀ x ∈ pos.all.toList, x < 2 ^ (S.codes.base.getD old.code default).logN)
    (hrows : Own.swRows S old T g anew pos y = some (carried :: rest))
    (stored : PadsStored S T g anew) {grp : Nat} {G : Group} (hG : S.groups[grp]? = some G)
    (fresh : G.rows = #[])
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId)
    (hst : t.st = OnBytes.Slice.withRows S grp (carried :: rest)) (hg : t.g = grp) :
    (∀ G', t.st.groups[t.g]? = some G' → ∀ r ∈ G'.rows.toList,
      ((Ground.rowL t.st t.g r).drop 7).map (·.2) = [true]) ∧
      ∀ w ∈ K12Front.padWords t, w = 0 := by
  have h : ∀ G', t.st.groups[t.g]? = some G' →
      ∀ r ∈ G'.rows.toList, frontPadClause t.st t.g r = true := by
    rw [hst, hg]
    exact openPads_shape H hlogC hlogZ hx hrows stored hG fresh members
  exact ⟨K12FrontPads.front_pads_true t h, K12FrontPads.padWords_zero t h⟩

end FlashVerify.Lane.Prox.K12FrontPadShape
