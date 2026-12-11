import FlashVerify.Serial.Erase
import Johnson.Desc.Own.Rows
import OnBytes.Iop.Ground
import Johnson.Desc.First.Base.Ground
import Johnson.Desc.First.Batch.Text

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Close[0] (`K9.oneEquation`) respects erasure: the statement reads `door` makes (E2; Batch (8))

Design: `docs/lane-notes/batch8-close0-congruence.md` §4. `door`'s new row is checked by `Ground.addRowP`'s
`rowL` and built by `termsRow` against the STATEMENT through `rowBits`/`placeBits`/`tableBits` (upstream
`OnBytes/Iop/Ground.lean:405-423`) and `Own.tableThere`/`Own.placeFits` (`Johnson/Desc/Own/Rows.lean:38-46`). All of
them read only an oracle's `shape` and the statement's `codes`, never a stored form. `stErase` (`FirstChainV.lean:135`)
touches only the oracles' `sampleRows` and the groups' `rows`, so all of them are unchanged by erasing (READ; this
closes the two INFERRED cells of the design note's §2):

* `oracle_stErase`: the oracle at `o` after erasing is the erased oracle.
* `rowBits_stErase`, `placeBits_stErase`, `tableBits_stErase`, `tableThere_stErase`.
* `placeFits_stErase`: with the erased group too (`placeFits` reads only `G.members`).
* `map_modify_comm`: `Array.map` past `Array.modify` for commuting maps.
* (E4) `takeMaskL_stErase`, **`takeMaskP_erase`**: taking the next mask entry (`Ground.takeMaskP`, which reads and writes
  only `oracles[o].ledger`) commutes with erasing the statement.
* (E1) `equation_eraseLink` (`rfl`: `equation` reads `L` only through fields `eraseLink` keeps); (E3)
  `messageNow_eraseFrame` (`rfl`), **`termsRow_erase`** (the new row's forms are computed from the layout and the
  statement's bits, never from a stored form); `eraseSt`, **`takeN_erase`** (E4 iterated).
* (E5) `ex_map_bind`, `ex_bind_map`, `ex_map_pure`, `ex_map_ite` (the `Except` plumbing), **`asRow_erase`**.
* (E6) `group_stErase`, `stErase_withRow_erase` (erasing after `withRow` forgets that the statement was erased before),
  `rowL_stErase`, **`addRowP_erase`** (equal after erasing).
* (E7) `eraseOut`, `there_bind_erase'`, **`door_erase`**: `door` on the erased link record and plain record agrees, after
  erasing the output, with `door` on the originals (both refuse or both pass).
* NOT here: E8 (`oneEquation` through `atS`).

**First caller (ruling 216):** close[0]'s `door_erase` (E7 of the design note), then `oneEquation_erasedCongr` (E8).
Until they cite this file, PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.K9DoorErase

open FlashVerify.Serial
open OnBytes

/-- The oracle at `o` after erasing the statement is the erased oracle. -/
theorem oracle_stErase (st : Statement) (o : ℕ) :
    (stErase st).oracles[o]? = (st.oracles[o]?).map oracleErase := by
  simp [stErase]

theorem rowBits_stErase (st : Statement) (o : ℕ) (part : Part) :
    (stErase st).rowBits o part = st.rowBits o part := by
  unfold Statement.rowBits
  rw [oracle_stErase]
  cases st.oracles[o]? <;> rfl

theorem placeBits_stErase (st : Statement) (o : ℕ) (part : Part) :
    (stErase st).placeBits o part = st.placeBits o part := by
  unfold Statement.placeBits
  rw [oracle_stErase]
  cases st.oracles[o]? <;> rfl

theorem tableBits_stErase (st : Statement) (o : ℕ) (part : Part) :
    (stErase st).tableBits o part = st.tableBits o part := by
  unfold Statement.tableBits
  rw [rowBits_stErase, placeBits_stErase]

theorem tableThere_stErase (st : Statement) (o : ℕ) (part : Part) :
    VerifiableInference.Desc.Own.tableThere (stErase st) o part =
      VerifiableInference.Desc.Own.tableThere st o part := by
  unfold VerifiableInference.Desc.Own.tableThere
  rw [oracle_stErase]
  cases st.oracles[o]? <;> rfl

/-- `placeFits` reads the group's members and the statement's shapes only. -/
theorem placeFits_stErase (st : Statement) (G : Group) (o : ℕ) (part : Part) (vars index : ℕ) :
    VerifiableInference.Desc.Own.placeFits (stErase st) (groupErase G) o part vars index =
      VerifiableInference.Desc.Own.placeFits st G o part vars index := by
  unfold VerifiableInference.Desc.Own.placeFits
  rw [tableThere_stErase, tableBits_stErase]
  rfl

/-- `Array.map` past `Array.modify`, for maps that commute. -/
theorem map_modify_comm {α : Type} (a : Array α) (i : ℕ) (g g' h : α → α) (hc : ∀ x, h (g x) = g' (h x)) :
    (a.modify i g).map h = (a.map h).modify i g' := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_map, Array.getElem_modify]
    split <;> simp_all

/-- `takeMask`'s clauses read the oracle's presence and ledger only. -/
theorem takeMaskL_stErase (st : Statement) (o : ℕ) :
    VerifiableInference.Desc.Ground.takeMaskL (stErase st) o = VerifiableInference.Desc.Ground.takeMaskL st o := by
  unfold VerifiableInference.Desc.Ground.takeMaskL
  rw [oracle_stErase]
  cases st.oracles[o]? <;> rfl

/-- **E4: taking a mask entry commutes with erasing the statement.** -/
theorem takeMaskP_erase {X : Type} (d : _root_.Desc.Plain.DState X) (o : ℕ) :
    VerifiableInference.Desc.Ground.takeMaskP { d with st := stErase d.st } o =
      (VerifiableInference.Desc.Ground.takeMaskP d o).map
        (fun p => (p.1, { p.2 with st := stErase p.2.st })) := by
  unfold VerifiableInference.Desc.Ground.takeMaskP
  simp only [takeMaskL_stErase, oracle_stErase]
  by_cases hc : VerifiableInference.Desc.Ground.ok (VerifiableInference.Desc.Ground.takeMaskL d.st o) = true
  · simp only [hc, if_true]
    cases hx : d.st.oracles[o]? with
    | none => rfl
    | some x =>
      cases hl : x.ledger with
      | none => simp [oracleErase, hl]
      | some l =>
        simp only [Option.map_some, Option.bind_some, oracleErase, hl, Option.some.injEq, Prod.mk.injEq, true_and]
        have key : ∀ (a : Array Oracle) (v : Option Ledger),
            (a.modify o fun y => { y with ledger := v }).map oracleErase =
              (a.map oracleErase).modify o (fun y => { y with ledger := v }) :=
          fun a v => map_modify_comm _ _ _ _ _ (fun _ => rfl)
        simp only [stErase]
        rw [key]
  · simp [hc]

theorem equation_eraseLink (L : Model.LinkCtx) (F : _) :
    VerifiableInference.Desc.K9.equation (eraseLink L) F = VerifiableInference.Desc.K9.equation L F := rfl

theorem messageNow_eraseFrame (f : ReqFrame) (born message : ℕ) :
    VerifiableInference.Desc.K9.messageNow (eraseFrame f) born message =
      VerifiableInference.Desc.K9.messageNow f born message := rfl

theorem termsRow_erase (layout : Params.ReqLayout) (f : ReqFrame) (S : Statement) :
    ∀ (ts : List _) (row : Row),
      VerifiableInference.Desc.K9.termsRow layout (eraseFrame f) (stErase S) ts row =
        VerifiableInference.Desc.K9.termsRow layout f S ts row
  | [], row => rfl
  | t :: ts, row => by
    simp only [VerifiableInference.Desc.K9.termsRow, messageNow_eraseFrame, rowBits_stErase, placeBits_stErase]
    congr 1
    funext a
    congr 1
    funext o
    congr 1
    funext c
    exact termsRow_erase layout f S ts _

/-- The plain record with its statement erased. -/
def eraseSt {X : Type} (d : _root_.Desc.Plain.DState X) : _root_.Desc.Plain.DState X := { d with st := stErase d.st }

theorem takeN_erase {X : Type} (o : ℕ) :
    ∀ (n : ℕ) (d : _root_.Desc.Plain.DState X) (acc : List ℕ),
      VerifiableInference.Desc.K9.takeN o n (eraseSt d) acc =
        (VerifiableInference.Desc.K9.takeN o n d acc).map (fun p => (p.1, eraseSt p.2))
  | 0, d, acc => rfl
  | n + 1, d, acc => by
    simp only [VerifiableInference.Desc.K9.takeN]
    rw [show eraseSt d = { d with st := stErase d.st } from rfl, takeMaskP_erase]
    cases h : VerifiableInference.Desc.Ground.takeMaskP d o with
    | none => rfl
    | some p =>
      obtain ⟨i, d'⟩ := p
      simp only [Option.map_some, VerifiableInference.Desc.K9.there, bind, Except.bind]
      exact takeN_erase o n d' (i :: acc)

theorem ex_map_bind {ε α β γ : Type} (f : β → γ) (x : Except ε α) (g : α → Except ε β) :
    Except.map f (x >>= g) = x >>= fun a => Except.map f (g a) := by cases x <;> rfl

theorem ex_bind_map {ε α β γ : Type} (h : α → β) (x : Except ε α) (k : β → Except ε γ) :
    (Except.map h x) >>= k = x >>= fun a => k (h a) := by cases x <;> rfl

theorem ex_map_pure {ε α β : Type} (f : α → β) (a : α) : Except.map f (pure a : Except ε α) = pure (f a) := rfl

theorem ex_map_ite {ε α β : Type} (f : α → β) (c : Prop) [Decidable c] (x y : Except ε α) :
    Except.map f (if c then x else y) = if c then Except.map f x else Except.map f y := by split <;> rfl

theorem asRow_erase {X : Type} (R : ReqRows) (f : ReqFrame) (q : VerifiableInference.Desc.K9.Equation)
    (d : _root_.Desc.Plain.DState X) :
    VerifiableInference.Desc.K9.asRow R (eraseFrame f) q (eraseSt d) =
      (VerifiableInference.Desc.K9.asRow R f q d).map (fun p => (p.1, eraseSt p.2)) := by
  unfold VerifiableInference.Desc.K9.asRow
  simp only [show (eraseSt d).st = stErase d.st from rfl, termsRow_erase, messageNow_eraseFrame,
    show (eraseFrame f).shape = f.shape from rfl, show (eraseFrame f).link = f.link from rfl,
    takeN_erase, ex_map_bind, ex_bind_map, ex_map_pure, ex_map_ite]

theorem group_stErase (st : Statement) (g : ℕ) :
    (stErase st).groups[g]? = (st.groups[g]?).map groupErase := by
  simp [stErase]

theorem stErase_withRow_erase (S : Statement) (g : ℕ) (row : Row) :
    stErase (OnBytes.Slice.withRow (stErase S) g row) = stErase (OnBytes.Slice.withRow S g row) := by
  simp only [stErase, OnBytes.Slice.withRow, Statement.mk.injEq, true_and]
  constructor
  · simp [Array.map_map, Function.comp_def, oracleErase, rowErase_idem]
  · apply Array.ext
    · simp
    · intro j h1 h2
      simp only [Array.getElem_map, Array.getElem_modify]
      split
      · simp [groupErase, Array.map_map, Function.comp_def, rowErase_idem]
      · simp [groupErase, Array.map_map, Function.comp_def, rowErase_idem]

theorem rowL_stErase (S : Statement) (g : ℕ) (row : Row) :
    VerifiableInference.Desc.Ground.rowL (stErase S) g row = VerifiableInference.Desc.Ground.rowL S g row := by
  unfold VerifiableInference.Desc.Ground.rowL
  rw [group_stErase]
  cases S.groups[g]? with
  | none => rfl
  | some G =>
    simp only [Option.map_some, VerifiableInference.Desc.Ground.has, placeFits_stErase, tableBits_stErase,
      oracle_stErase]
    simp [groupErase, Option.map_map, Function.comp_def, oracleErase]

theorem addRowP_erase {X : Type} (d : _root_.Desc.Plain.DState X) (g : ℕ) (row : Row) :
    (VerifiableInference.Desc.Ground.addRowP (eraseSt d) g row).map eraseSt =
      (VerifiableInference.Desc.Ground.addRowP d g row).map eraseSt := by
  unfold VerifiableInference.Desc.Ground.addRowP
  rw [show (eraseSt d).st = stErase d.st from rfl, rowL_stErase]
  split
  · simp only [Option.map_some, eraseSt, stErase_withRow_erase]
  · rfl

/-- `door`'s output, erased: the link record and the plain record's statement. -/
def eraseOut {X : Type} (o : VerifiableInference.Desc.K9.Out X) : VerifiableInference.Desc.K9.Out X :=
  { o with L := eraseLink o.L, d := eraseSt o.d }

theorem there_bind_erase' {X : Type} (n : String) (a b : Option (_root_.Desc.Plain.DState X))
    (hab : a.map eraseSt = b.map eraseSt) (ke ko : _root_.Desc.Plain.DState X → VerifiableInference.Desc.K9.Out X)
    (hk : ∀ x y, eraseSt x = eraseSt y → eraseOut (ke x) = eraseOut (ko y)) :
    (VerifiableInference.Desc.K9.there n a >>= fun d => Except.map eraseOut (pure (ke d) : Except String _)) =
      (VerifiableInference.Desc.K9.there n b >>= fun d => Except.map eraseOut (pure (ko d) : Except String _)) := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => simp at hab
  | some x =>
    cases b with
    | none => simp at hab
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at hab
      show Except.ok (eraseOut (ke x)) = Except.ok (eraseOut (ko y))
      rw [hk x y hab]

/-- **E7: `door` respects erasure** (equal after erasing the output). -/
theorem door_erase {X : Type} (owed : _) (laid : Option ℕ) (L : Model.LinkCtx) (F : _)
    (d : _root_.Desc.Plain.DState X) :
    (VerifiableInference.Desc.K9.door owed laid (eraseLink L) F (eraseSt d)).map eraseOut =
      (VerifiableInference.Desc.K9.door owed laid L F d).map eraseOut := by
  unfold VerifiableInference.Desc.K9.door
  simp only [equation_eraseLink, show (eraseLink L).link = L.link from rfl,
    show (eraseLink L).check.link = L.check.link from rfl, show (eraseLink L).check.inLink = L.check.inLink from rfl,
    show (eraseLink L).check.moments = L.check.moments from rfl,
    show (eraseLink L).check.momentsDue = L.check.momentsDue from rfl,
    show (eraseLink L).check.rows = L.check.rows from rfl,
    show (eraseLink L).check.frame = eraseFrame L.check.frame from rfl,
    show (eraseLink L).check.group = L.check.group from rfl, asRow_erase, ex_bind_map]
  simp only [ex_map_bind]
  congr 1; funext lb; congr 1; funext x; congr 1; funext u1; congr 1; funext u2; congr 1; funext u3
  rcases hy : VerifiableInference.Desc.K9.asRow L.check.rows L.check.frame x.1 d with e | y
  · rfl
  · exact there_bind_erase' _ _ _ (addRowP_erase y.2 L.check.group y.1)
      (fun a => { owed := none, L := eraseLink L, F := x.2, d := a })
      (fun a => { owed := none, L := L, F := x.2, d := a })
      (fun a b hab => by simp only [eraseOut, eraseLink_idem, hab])

end FlashVerify.Lane.Batch.K9DoorErase
