import FlashVerify.Lane.Enc.ReadOldSymbols
import FlashVerify.Lane.Enc.Loc
import FlashVerify.Lane.Enc.Rows

/-!
# K2-2: the step behind the sending (`Tw.K2.switchBehind`) on the SW gadgets

Upstream (read-only): `Johnson/Top/H0/Tw/K2/Switch.lean:234 switchBehind`; its closed form
`Johnson/Top/H0/Tw/K2C/Closed.lean` `BehindIs` / `switchBehind_of` / `switchBehind_iff`.

`switchBehind` is, in order: [G30] the old main code; LOC's positions [G1–G7]; `readOld` [G8–G16];
[G31] `closeLedgerG`; [G17–G22] `joinG` (g, then the kept members); [G32] `rowsL`; [G33] `rowsCan`
and the maker `Own.swRows`; [G23–G29] `addRowsG`.

What the SW gadgets give, and where:
| piece | from |
|---|---|
| G1–G7 (`locOk`) | `Loc.loc_sound` (SW-2 gadget spec + `Loc.Rep`, caller's) |
| G8–G16 (`readOld`) | `ReadOld.Glue.readOld_eq'` (SW-3/3b; `staticOk`, `g16Ok` decided by the caller) |
| G32, G33, `swRows = some rows` | `Rows.guards` (SW-5 spec + `Rows.Tie`) |
| G30 | **derived**: G33's clause 2 (`old.code < base.size`) at `S3`, and the joins keep the codes (`codes_S3`) |
| G31 | `closeLedgerG_of` (one clause `o < oracles.size`); from SW-5's `Lt` gadget by `g31_of_lt` |

Hypotheses left (not yet rows): the joins (`hLedger`, `hJoinG`, `hJoinKept`; one-step facts
`joinG_of` / `joinG_iff` turn each into upstream's eight clauses `joinL`), adding the rows
(`hAdd`; `addRowsG_of` turns it into `addRowsFrom`, after G32), and the tie of the switch's `logN`
cell to the old code's `logN` (`hcL`). Main theorem: `behind_of_cells`.
Completeness: upstream `switchBehind_inv` gives every piece of a yes; here `closeLedgerG_iff`,
`joinG_iff`, and the SW gadgets' own completeness. Not done: the converse of `g16Ok`.
-/

namespace FlashVerify.Lane.Enc.K2Behind
open FlashVerify.Draw (P P_eq)
open OnBytes
open _root_.Tw.K2 (SwIn SwOut Col switchBehind closeLedgerG joinG addRowsG dOf readOld)
open VerifiableInference.Desc.Ground (ok joinL joinP rowsL addRowsP addRowsFrom closeLedgerL
  closeLedgerP)
open VerifiableInference.Desc.First.K2 (BehindIs switchBehind_of outOf locOk)
open FlashVerify.Lane.Enc.ReadOld FlashVerify.Lane.Enc.ReadOld.Sym FlashVerify.Lane.Enc.ReadOld.SymC
  FlashVerify.Lane.Enc.ReadOld.Glue

/-! ## G31: the ledger -/

theorem closeLedgerG_of {S : Statement} {o : ℕ} (h : o < S.oracles.size) :
    closeLedgerG S o = .ok (OnBytes.Slice.closeLedgers S [o]) := by
  have hp : closeLedgerP (dOf S) o = some { dOf S with st := OnBytes.Slice.closeLedgers S [o] } := by
    unfold closeLedgerP
    have hc : ok (closeLedgerL (dOf S).st o) = true := by
      simp [closeLedgerL, ok, dOf, h]
    rw [if_pos hc]; rfl
  unfold closeLedgerG; rw [hp]

theorem closeLedgerG_iff {S S' : Statement} {o : ℕ} :
    closeLedgerG S o = .ok S' ↔ o < S.oracles.size ∧ S' = OnBytes.Slice.closeLedgers S [o] := by
  constructor
  · intro h
    by_cases ho : o < S.oracles.size
    · rw [closeLedgerG_of ho] at h; cases h; exact ⟨ho, rfl⟩
    · have hn : closeLedgerP (dOf S) o = none := by
        unfold closeLedgerP
        have hc : ¬ ok (closeLedgerL (dOf S).st o) = true := by simp [closeLedgerL, ok, dOf, ho]
        rw [if_neg hc]
      unfold closeLedgerG at h; rw [hn] at h; cases h
  · rintro ⟨ho, rfl⟩; exact closeLedgerG_of ho

/-- **G31 from SW-5's `Lt` gadget** (cells `a = o`, `b = oracles.size`). -/
theorem g31_of_lt {S : Statement} {o : ℕ} {a b : F P} (h : Rows.LtSpec ⟨a, b⟩)
    (ha : a = ((o : ℕ) : F P)) (hb : b = ((S.oracles.size : ℕ) : F P)) (ho : o < P)
    (hs : S.oracles.size < P) : closeLedgerG S o = .ok (OnBytes.Slice.closeLedgers S [o]) := by
  obtain ⟨-, hlt⟩ := h
  simp only at hlt
  rw [ha, hb, Rows.val_cast ho, Rows.val_cast hs] at hlt
  exact closeLedgerG_of hlt

/-! ## G17–G22: a message joins a group -/

theorem joinG_of {S : Statement} {g o : ℕ} {kept : Bool} (h : ok (joinL S g o kept) = true) :
    ∃ G, S.groups[g]? = some G ∧
      joinG S g o kept = .ok (OnBytes.Slice.withMessageInGroup S g o kept G) := by
  cases hG : S.groups[g]? with
  | none => simp [joinL, ok, hG] at h
  | some G =>
    refine ⟨G, rfl, ?_⟩
    have hp : joinP (dOf S) g o kept =
        some { dOf S with st := OnBytes.Slice.withMessageInGroup S g o kept G } := by
      unfold joinP
      have hc : ok (joinL (dOf S).st g o kept) = true := h
      rw [if_pos hc]
      simp only [dOf, hG, Option.map_some]
    unfold joinG; rw [hp]

theorem joinG_iff {S S' : Statement} {g o : ℕ} {kept : Bool} :
    joinG S g o kept = .ok S' ↔ ok (joinL S g o kept) = true ∧
      ∃ G, S.groups[g]? = some G ∧ S' = OnBytes.Slice.withMessageInGroup S g o kept G := by
  constructor
  · intro h
    by_cases hc : ok (joinL S g o kept) = true
    · obtain ⟨G, hG, he⟩ := joinG_of hc
      rw [he] at h; cases h; exact ⟨hc, G, hG, rfl⟩
    · have hn : joinP (dOf S) g o kept = none := by
        unfold joinP
        have hc' : ¬ ok (joinL (dOf S).st g o kept) = true := hc
        rw [if_neg hc']
      unfold joinG at h; rw [hn] at h; cases h
  · rintro ⟨hc, G, hG, rfl⟩
    obtain ⟨G', hG', he⟩ := joinG_of hc
    rw [hG] at hG'; cases hG'; exact he

/-! ## G23–G29: the rows are added -/

theorem addRowsG_of {S : Statement} {g : ℕ} {rows : List Row} {d : Desc.Plain.DState Unit}
    (hg : ok (rowsL S g) = true) (h : addRowsFrom g rows (dOf S) = some d) :
    addRowsG S g rows = .ok d.st := by
  have hp : addRowsP (dOf S) g rows = some d := by
    unfold addRowsP
    have hg' : ok (rowsL (dOf S).st g) = true := hg
    rw [if_pos hg', h]
  unfold addRowsG; rw [hp]

/-! ## G30: the joins keep the codes -/

theorem codes_closeLedgerG {S S' : Statement} {o : ℕ} (h : closeLedgerG S o = .ok S') :
    S'.codes = S.codes := by
  obtain ⟨-, rfl⟩ := closeLedgerG_iff.1 h; rfl

theorem codes_joinG {S S' : Statement} {g o : ℕ} {kept : Bool} (h : joinG S g o kept = .ok S') :
    S'.codes = S.codes := by
  obtain ⟨-, G, -, rfl⟩ := joinG_iff.1 h; rfl

theorem codes_foldlM {α : Type} (f : Statement → α → Except String Statement)
    (hf : ∀ S S' a, f S a = .ok S' → S'.codes = S.codes) :
    ∀ (l : List α) (S S' : Statement), l.foldlM f S = .ok S' → S'.codes = S.codes
  | [], S, S', h => by
    simp only [List.foldlM_nil, pure, Except.pure] at h; cases h; rfl
  | a :: l, S, S', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases ha : f S a with
    | error e => rw [ha] at h; cases h
    | ok S1 =>
      rw [ha] at h
      exact (codes_foldlM f hf l S1 S' h).trans (hf S S1 a ha)

/-- The statement `S3` in front of [G32] has the codes of the switch's statement. -/
theorem codes_S3 {i : SwIn} {S1 S2 S3 : Statement}
    (hLedger : (if 0 < i.T.shape.maskRows then closeLedgerG i.st (i.ids.getD 0 noId) else
      .ok i.st) = .ok S1)
    (hJoinG : joinG S1 i.grp (i.ids.getD 0 noId) false = .ok S2)
    (hJoinKept : ((i.ids.extract 1 (1 + i.T.kept.size)).zip i.T.kept).foldlM (fun S p =>
      joinG S i.grp p.1 p.2.keptAgain) S2 = .ok S3) :
    S3.codes = i.st.codes := by
  have h1 : S1.codes = i.st.codes := by
    by_cases hm : 0 < i.T.shape.maskRows
    · rw [if_pos hm] at hLedger; exact codes_closeLedgerG hLedger
    · rw [if_neg hm] at hLedger; cases hLedger; rfl
  rw [← Array.foldlM_toList] at hJoinKept
  have h3 := codes_foldlM _ (fun S S' p h => codes_joinG h) _ _ _ hJoinKept
  exact h3.trans ((codes_joinG hJoinG).trans h1)

/-! ## The step behind the sending -/

/-- **`switchBehind` from the SW gadgets** (soundness against upstream). LOC: the SW-2 gadget's
spec and `Rep`; readOld: the hypotheses of `readOld_eq'` (positions' list `av`, column words `w`,
slot cells `x` under the layout `idx`, out cells `out` meeting the rows' spec at `gamma`); rows: the
SW-5 gadget's spec and its tie (for every `y` of the read's size). G30 is derived. Left as
hypotheses: the ledger and the joins (`hLedger`, `hJoinG`, `hJoinKept`), adding the made rows
(`hAdd`), and the `logN` tie `hcL`. Then the step behind says yes with `S4`, the book `bookOf i L`,
the columns `left`, and the out record at the round's positions. -/
theorem behind_of_cells {i : SwIn} {L : ℕ}
    -- LOC (SW-1/SW-2)
    {e : Fmt.Entry} (hk : e.logN ≤ 32) {m nE nT : ℕ} {r : Fmt.Row} {xl : Loc.LocIn m (F P)}
    {ys : fields m (F P)} (hLoc : Loc.Spec e m nE nT xl ys) (hRep : Loc.Rep e m nE nT r xl i)
    (hL : xl.logN.val = L) (hcL : ∀ c, i.st.codes.base[i.old.code]? = some c → c.logN = L)
    -- readOld (SW-3/SW-3b)
    {pl : Array (ℕ × ℕ)} {cnt : ℕ} (av : ℕ → ℕ) (w : ℕ → ℕ → List UInt64) (left : List Col)
    (hc : (List.range cnt).map av = OnBytes.listOfT i.drawn.poss)
    (hpl : placesOf i = some pl) (hS : ReadOld.staticOk i L = true) (hG : g16Ok i pl = true)
    (hw : ∀ t ∈ treesOf pl, ∀ k, k < cnt → (w t k).length = widthAt i.book t)
    (ho : i.opened = (treesOf pl).flatMap (fun t =>
      (List.range cnt).map fun k => (keyAt i.firstTree i.book t, av k, w t k)) ++ left)
    (idx : ℕ → ℕ → ℕ) {NW : ℕ} (x : ℕ → Vector (F P) NW)
    (hx : ∀ slot, slot < cnt → ∀ t ∈ treesOf pl, ∀ q, q < widthAt i.book t →
      ∃ h : idx t q < NW, (x slot)[idx t q] = OnBytes.Slice.toF ((w t slot).getD q 0))
    (out : ℕ → RowsOut i.old.keptRows (F P))
    (hout : ∀ slot, slot < cnt → RowsSpec (selOf i pl idx) (OnBytes.Slice.readL i.old.gamma)
      (OnBytes.Slice.readL (i.old.gamma.take i.old.layout.h)) (x slot) (out slot))
    -- the ledger and the joins (hypotheses: not yet rows)
    {S1 S2 S3 S4 : Statement}
    (hLedger : (if 0 < i.T.shape.maskRows then closeLedgerG i.st (i.ids.getD 0 noId) else
      .ok i.st) = .ok S1)
    (hJoinG : joinG S1 i.grp (i.ids.getD 0 noId) false = .ok S2)
    (hJoinKept : ((i.ids.extract 1 (1 + i.T.kept.size)).zip i.T.kept).foldlM (fun S p =>
      joinG S i.grp p.1 p.2.keptAgain) S2 = .ok S3)
    -- G32/G33 (SW-5)
    {nK nC nPr nPt : ℕ} {xr : Rows.Cells nK nC nPr nPt (F P)} (hR : Rows.Spec xr)
    (hTie : ∀ y : Array E, y.size = cnt * i.old.rows → Rows.Tie xr S3 i.old i.T i.grp
      (i.ids.extract 1 (1 + i.T.kept.size)) (OnBytes.Positions.ofDraws L i.drawn.poss) y)
    -- adding the rows (hypothesis: not yet rows)
    (hAdd : ∀ (y : Array E) rows, VerifiableInference.Desc.Own.swRows S3 i.old i.T
      (i.ids.getD 0 noId) (i.ids.extract 1 (1 + i.T.kept.size))
      (OnBytes.Positions.ofDraws L i.drawn.poss) y = some rows → addRowsG S3 i.grp rows = .ok S4) :
    switchBehind i = .ok (⟨S4, bookOf i L, left,
      outOf i (OnBytes.Positions.ofDraws L i.drawn.poss)⟩ : SwOut) := by
  obtain ⟨hok, -⟩ := Loc.loc_sound hk hLoc hRep hL
  obtain ⟨y, hy, hsz, -⟩ := readOld_eq' (L := L) (ds := i.drawn.poss) av w left hc hpl hS hG hw ho
    idx x hx out hout
  obtain ⟨hgrp, hcan, rows, hrows, -, -⟩ :=
    Rows.guards (g := i.ids.getD 0 noId) hR (hTie y hsz)
  have hlt := (Tw.K2.rowsCan_iff_facts.1 hcan).oldCode
  rw [codes_S3 hLedger hJoinG hJoinKept] at hlt
  obtain ⟨c, hcc⟩ : ∃ c, i.st.codes.base[i.old.code]? = some c :=
    ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hcl := hcL c hcc
  subst hcl
  exact switchBehind_of (c := c) (y := y) (S1 := S1) (S2 := S2) (S3 := S3) (rows := rows)
    ⟨hcc, hok, hy, hLedger, hJoinG, hJoinKept, hgrp, hcan, hrows, hAdd y rows hrows, rfl⟩

end FlashVerify.Lane.Enc.K2Behind
