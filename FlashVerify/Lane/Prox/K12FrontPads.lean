import FlashVerify.Lane.Prox.K12CoeffIndep
import FlashVerify.Lane.Prox.K12Front
import Johnson.Top.H0.Tw.K2.Switch

/-!
ROWL-PAD: the K12 FRONT's `rowL` pad clause (upstream `Johnson/Desc/First/Base/Ground.lean:209-212`,
the eighth clause) on every open row of the tested group.

`frontPadClause` restates that clause locally (no `Honest` lemma is used; the only mention of
`K2.Honest.padClause` is the `rfl` bridge to Batch's carried lemma). Open rows at the finish front
are exactly the switch's rows `carried :: samples ++ gens` (the group is fresh before the switch,
`Tw.K2.switchBehind` adds them by `addRowsG`, and nothing between the switch and the front writes
members, pads or rows). Batch's `MaskCarryG29.carried_padClause` covers the carried row only.

* `openPads_of_rows`: frame form. If every row laid by the switch (and every row already open)
  passes the clause at the switch's statement, every open row passes it after the insertions.
* `openPads_of_addRowsG`: the same from the switch's own successful `addRowsG` (G23-G29).
* `openPads_of_carried`: the split form, carried row from Batch, other rows a named hypothesis.
* `padWords_zero` / `front_pads_true`: the FRONT circuit's pad-word check and the literal eighth
  clause follow at the front statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12FrontPads

open OnBytes VerifiableInference.Desc
open FlashVerify.Lane.Prox.K12CoeffIndep (PadFrame)

/-- FRONT's eighth `rowL` clause, restated: every member's every pad has coefficient zero. -/
def frontPadClause (S : Statement) (grp : Nat) (row : Row) : Bool :=
  Ground.has S.groups[grp]? fun G => G.members.all fun o =>
    ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun q =>
      Own.allZero (row.coefficient o q.1 q.2)

/-- It is literally the eighth clause of `rowL`. -/
theorem rowL_pad_is (S : Statement) (grp : Nat) (row : Row) :
    ((Ground.rowL S grp row).drop 7).map (·.2) = [frontPadClause S grp row] := rfl

/-- Bridge to Batch's statement form (definitional). -/
theorem frontPadClause_eq (S : Statement) (grp : Nat) (row : Row) :
    frontPadClause S grp row = K2.Honest.padClause S grp row := rfl

/-- Same members at `grp` and same pads: the clause is unchanged. -/
theorem padFrame_clause {S S' : Statement} {grp : Nat} (h : PadFrame S S' grp)
    (row : Row) : frontPadClause S grp row = frontPadClause S' grp row :=
  h.padClause row

/-- A passing `rowL` passes its pad clause. -/
theorem padClause_of_rowL {S : Statement} {grp : Nat} {row : Row}
    (h : Ground.ok (Ground.rowL S grp row) = true) : frontPadClause S grp row = true := by
  unfold Ground.ok at h
  have hd : ((((Ground.rowL S grp row).drop 7).map (·.2)).all id) = true := by
    rw [List.all_map]
    apply List.all_eq_true.2
    intro x hx
    exact List.all_eq_true.1 h x (List.mem_of_mem_drop hx)
  rw [rowL_pad_is] at hd
  simpa using hd

/-- The tested group's rows after the insertions. -/
theorem withRows_group (S : Statement) (grp : Nat) (rows : List Row) :
    (OnBytes.Slice.withRows S grp rows).groups[grp]? =
      (S.groups[grp]?).map fun G => { G with rows := G.rows ++ rows.toArray } := by
  unfold OnBytes.Slice.withRows
  induction rows generalizing S with
  | nil => cases h : S.groups[grp]? <;> simp [h]
  | cons r rows ih =>
    have e : ∀ a : Array Row, a.push r ++ rows.toArray = a ++ (r :: rows).toArray := by
      intro a
      apply Array.ext'
      simp
    rw [List.foldl_cons, ih]
    simp only [OnBytes.Slice.withRow, Array.getElem?_modify, ↓reduceIte]
    cases h : S.groups[grp]? with
    | none => rfl
    | some G => simp [e]

/-- **Frame form.** Every row open after the insertions passes the pad clause there, if every
row open before and every inserted row passes it at the statement before. -/
theorem openPads_of_rows {S : Statement} {grp : Nat} {G : Group}
    (hG : S.groups[grp]? = some G) (rows : List Row)
    (h : ∀ r ∈ G.rows.toList ++ rows, frontPadClause S grp r = true) :
    ∀ G', (OnBytes.Slice.withRows S grp rows).groups[grp]? = some G' →
      ∀ r ∈ G'.rows.toList, frontPadClause (OnBytes.Slice.withRows S grp rows) grp r = true := by
  intro G' hG' r hr
  rw [withRows_group, hG] at hG'
  simp only [Option.map_some, Option.some.injEq] at hG'
  subst hG'
  rw [← padFrame_clause (PadFrame.withRows S grp grp rows) r]
  apply h
  simpa using hr

/-- One successful row insertion: the clause held at the statement before, and the new
statement is `withRow`. -/
theorem addRowsFrom_pads {L : Type} (grp : Nat) :
    ∀ (rows : List Row) (d d' : _root_.Desc.Plain.DState L), Ground.addRowsFrom grp rows d = some d' →
      d'.st = OnBytes.Slice.withRows d.st grp rows ∧
        ∀ r ∈ rows, frontPadClause d.st grp r = true := by
  intro rows
  induction rows with
  | nil =>
    intro d d' h
    simp only [Ground.addRowsFrom, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp⟩
  | cons row rows ih =>
    intro d d' h
    simp only [Ground.addRowsFrom] at h
    unfold Ground.addRowP at h
    split at h
    · rename_i hok
      change Ground.addRowsFrom grp rows { d with st := OnBytes.Slice.withRow d.st grp row } = some d' at h
      obtain ⟨hst, hp⟩ := ih _ _ h
      refine ⟨hst, ?_⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact padClause_of_rowL hok
      · rw [padFrame_clause (PadFrame.withRow d.st grp grp row) r]
        exact hp r hr
    · simp at h

/-- The finish switch's `addRowsG` (K2/Switch.lean:219-223) succeeded: the new statement is the
row insertion, and every inserted row passed the pad clause at the switch's statement. -/
theorem addRowsG_pads {S S' : Statement} {grp : Nat} {rows : List Row}
    (h : Tw.K2.addRowsG S grp rows = .ok S') :
    S' = OnBytes.Slice.withRows S grp rows ∧ ∀ r ∈ rows, frontPadClause S grp r = true := by
  unfold Tw.K2.addRowsG at h
  split at h
  · rename_i d hd
    simp only [Except.ok.injEq] at h
    subst h
    unfold Ground.addRowsP at hd
    split at hd
    · exact addRowsFrom_pads grp rows _ d hd
    · simp at hd
  · simp at h

/-- **From the switch's own G29.** At the switch's successful `addRowsG` on a group with no open
rows before, every open row at the result passes FRONT's pad clause. -/
theorem openPads_of_addRowsG {S S' : Statement} {grp : Nat} {rows : List Row}
    (h : Tw.K2.addRowsG S grp rows = .ok S') {G : Group}
    (hG : S.groups[grp]? = some G) (fresh : G.rows = #[]) :
    ∀ G', S'.groups[grp]? = some G' →
      ∀ r ∈ G'.rows.toList, frontPadClause S' grp r = true := by
  obtain ⟨rfl, hp⟩ := addRowsG_pads h
  apply openPads_of_rows hG rows
  simpa [fresh] using hp

/-- **Split form.** The carried row by Batch's `carried_padClause`; the kept members' sample rows
and the generator rows (`rest`) by the named hypothesis `restPads`. -/
theorem openPads_of_carried {S : Statement} {old : SingleRows} {T : SwitchTarget}
    {g grp : Nat} {anew : Array Nat} {W : SwitchFrame} {row : Row}
    (H : FlashVerify.Lane.Batch.MaskCarryG29.ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W)
    (hrow : Own.swCarried W old = some row)
    (stored : K2.Honest.PadsStored S T g anew) (G : Group)
    (hG : S.groups[grp]? = some G) (fresh : G.rows = #[])
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId)
    (rest : List Row) (restPads : ∀ r ∈ rest, frontPadClause S grp r = true) :
    ∀ G', (OnBytes.Slice.withRows S grp (row :: rest)).groups[grp]? = some G' →
      ∀ r ∈ G'.rows.toList,
        frontPadClause (OnBytes.Slice.withRows S grp (row :: rest)) grp r = true := by
  apply openPads_of_rows hG
  intro r hr
  simp only [fresh] at hr
  simp only [List.mem_append, List.mem_cons] at hr
  simp at hr
  rcases hr with rfl | hr
  · rw [frontPadClause_eq]
    exact FlashVerify.Lane.Batch.MaskCarryG29.carried_padClause H hW hrow stored grp G hG members
  · exact restPads r hr

/-- The FRONT circuit's pad words (`K12Front.padWords`, all three words at every member's pad,
every open row) are zero when every open row passes the pad clause. This discharges the `hz`
premise of `K12Front.openClaims_of_checks`. -/
theorem padWords_zero (t : K12.T12)
    (h : ∀ G, t.st.groups[t.g]? = some G →
      ∀ r ∈ G.rows.toList, frontPadClause t.st t.g r = true) :
    ∀ w ∈ K12Front.padWords t, w = 0 := by
  intro w hw
  obtain ⟨G, hGm, hw⟩ := List.mem_flatMap.mp hw
  have hG : t.st.groups[t.g]? = some G := by simpa using hGm
  obtain ⟨r, hr, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨q, hq, hw⟩ := List.mem_flatMap.mp hw
  have hc := h G hG r hr
  simp only [frontPadClause, Ground.has, hG, Option.map_some, Option.getD_some] at hc
  have ho' := Array.all_eq_true_iff_forall_mem.1 hc o (Array.mem_toList_iff.1 ho)
  have hz := List.all_eq_true.1 ho' q hq
  simp only [Own.allZero, Bool.and_eq_true, beq_iff_eq] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact hz.1.1
  · exact hz.1.2
  · exact hz.2

/-- FRONT's literal eighth clause is `true` on every open row. -/
theorem front_pads_true (t : K12.T12)
    (h : ∀ G, t.st.groups[t.g]? = some G →
      ∀ r ∈ G.rows.toList, frontPadClause t.st t.g r = true) :
    ∀ G, t.st.groups[t.g]? = some G → ∀ r ∈ G.rows.toList,
      ((Ground.rowL t.st t.g r).drop 7).map (·.2) = [true] := by
  intro G hG r hr
  rw [rowL_pad_is, h G hG r hr]

/-- **The discharge at the finish front.** The front's record is the switch's statement after
`addRowsG` on its fresh group (`hst`, `hg`: caller ties through `finishBehindQ_st` /
`enterFinish`). Then FRONT's pad clause holds on every open row and its pad words are zero. -/
theorem front_pads_of_switch (t : K12.T12) {S3 : Statement} {grp : Nat} {rows : List Row}
    (hadd : Tw.K2.addRowsG S3 grp rows = .ok t.st) (hg : t.g = grp) {G : Group}
    (hG : S3.groups[grp]? = some G) (fresh : G.rows = #[]) :
    (∀ G', t.st.groups[t.g]? = some G' → ∀ r ∈ G'.rows.toList,
      ((Ground.rowL t.st t.g r).drop 7).map (·.2) = [true]) ∧
      ∀ w ∈ K12Front.padWords t, w = 0 := by
  subst hg
  have h := openPads_of_addRowsG hadd hG fresh
  exact ⟨front_pads_true t h, padWords_zero t h⟩

end FlashVerify.Lane.Prox.K12FrontPads
