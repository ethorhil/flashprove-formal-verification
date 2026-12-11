import FlashVerify.Lane.Enc.K2Join

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Cw: `rowL` for every added row, checked in the circuit (lead audit fix)

`K2Join.add_of_fits` gets `addRowsG S3 grp rows = .ok (withRows S3 grp rows)` from upstream's
`madeRows_pass`, whose premises (`AddFits`: `fits`, `seatNew`/`seatOld`, `stored`, `make`, and `check`, stated at the front statement `S0` and carried to S3 by `checkAt`)
hold only for an honest frame. The lead's audit (docs/step4-status.md, 9 Nov) asks for them never
to be assumed in the end result. Here they are not needed:

* `RowL.circuit n`: one Bool cell per added row, each constrained to 1 (`n` = the number of made
  rows, a plan-fixed parameter; the rows are never unrolled). The gadget is a copy of Prox's
  `K12Front.values n 1` (lane/prox @ 824460f, `FlashVerify/Lane/Prox/K12Front.lean`), the same
  Bool-cells-bound-to-the-record pattern as Prox's `Bindings.checks`.
* `RowLTie c S g rows`: the cells are the bits of upstream's `ok (rowL S g r)`, one per row, in order.
* Sound against upstream: `rowL_of_cells` (every row passes `rowL`), then `add_of_rows`
  (`addRowsG_returns`: rows that pass `rowL` one by one are added; `rowL_withRow`: an added row does
  not turn the test on the next one). Complete: `rowL_of_addRowsG` (any yes of `addRowsG` passes
  `rowL` on every row, at the statement in front) and `cells_of_rowL` (then the tied cells meet the
  spec).
* `behind_of_rows'`: `K2Join.behind_of_rows` with `AddFits` replaced by the rowL cells (G23–G29)
  and SW-5's `Lt` row for the ledger (G31, `K2Join.ledger_of_lt`; `behind_of_rows` got G31 from
  `maskRows_zero`, which needs `AddFits`'s `check`/`checkAt`/`fits`/`seatNew`/`seatOld`). No `targetOk` at S3 is used, so
  the transport `TargetAlike x.st S3` (SW-3e, lane/enc-sw) is not a premise here.
-/

namespace FlashVerify.Lane.Enc.K2RowCheck
open FlashVerify.Draw (P P_eq)
open OnBytes
open _root_.Tw.K2 (SwIn SwOut switchBehind addRowsG dOf)
open VerifiableInference.Desc.Ground (ok rowsL rowL addRowP addRowsFrom addRowsP)
open FlashVerify.Lane.Enc.Rows (bit bit_one)
open FlashVerify.Lane.Enc.K2Join

/-! ## 1. The row: one Bool cell per added row, each 1 (after Prox's `K12Front.values`) -/

/-- Every cell is 1 (no count is unrolled). Copied from Prox's `K12Front.valuesMain` at `c = 1`. -/
def rowLMain (n : ℕ) (i : Var (ProvableVector field n) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach i fun x => x === .const 1

instance rowLElaborated (n : ℕ) :
    ElaboratedCircuit (F P) (ProvableVector field n) unit (rowLMain n) := by
  elaborate_circuit

/-- **The spec on the cells**: each is 1. -/
def RowLSpec {n : ℕ} (i : Vector (F P) n) : Prop := ∀ k : Fin n, i[k] = 1

theorem rowL_soundness (n : ℕ) :
    FormalAssertion.Soundness (F P) (rowLMain n) (fun _ => True) (fun i => RowLSpec i) := by
  circuit_proof_start [rowLMain]
  intro k
  have h := h_holds k
  simpa [← h_input, eval_vector] using h

theorem rowL_completeness (n : ℕ) :
    FormalAssertion.Completeness (F P) (rowLMain n) (fun _ => True) (fun i => RowLSpec i) := by
  circuit_proof_start [rowLMain]
  intro k
  simpa [← h_input, eval_vector] using h_spec k

/-- **The rowL row** (`n` Bool cells, one per added row, each constrained to 1). -/
def RowL.circuit (n : ℕ) : FormalAssertion (F P) (ProvableVector field n) where
  main := rowLMain n
  elaborated := rowLElaborated n
  Assumptions _ := True
  Spec i := RowLSpec i
  soundness := rowL_soundness n
  completeness := rowL_completeness n

/-! ## 2. The tie and soundness/completeness against upstream `rowL` -/

/-- **The cells are the bits of upstream's `rowL` on the added rows**, one per row, in order (so
`rows.length = n`). -/
def RowLTie {n : ℕ} (c : Vector (F P) n) (S : Statement) (g : ℕ) (rows : List Row) : Prop :=
  c.toList = rows.map fun r => bit (ok (rowL S g r))

theorem vector_all {n : ℕ} {c : Vector (F P) n} (h : RowLSpec c) : ∀ x ∈ c.toList, x = 1 := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact h ⟨k, by simpa using hk⟩

/-- **Every added row passes `rowL`** (soundness against upstream). -/
theorem rowL_of_cells {n : ℕ} {c : Vector (F P) n} {S : Statement} {g : ℕ} {rows : List Row}
    (h : RowLSpec c) (t : RowLTie c S g rows) : ∀ r ∈ rows, ok (rowL S g r) = true := by
  intro r hr
  apply bit_one
  apply vector_all h
  rw [t]
  exact List.mem_map_of_mem hr

/-- **Rows that pass `rowL` give the spec** at tied cells (completeness of the cells). -/
theorem cells_of_rowL {n : ℕ} {c : Vector (F P) n} {S : Statement} {g : ℕ} {rows : List Row}
    (h : ∀ r ∈ rows, ok (rowL S g r) = true) (t : RowLTie c S g rows) : RowLSpec c := by
  intro k
  have hm : c[k] ∈ c.toList := by simp
  rw [t] at hm
  obtain ⟨r, hr, e⟩ := List.mem_map.1 hm
  rw [← e, h r hr]
  rfl

/-- One more open row does not turn `rowL` (upstream `rowL_withRow`), so a run of `addRowsFrom`
that says yes passes `rowL` on every row at the state in front. -/
theorem rowL_of_addRowsFrom {L : Type} (g : ℕ) : ∀ (rows : List Row)
    (d d' : _root_.Desc.Plain.DState L), addRowsFrom g rows d = some d' →
    ∀ r ∈ rows, ok (rowL d.st g r) = true
  | [], _, _, _, r, hr => absurd hr List.not_mem_nil
  | row :: l, d, d', h, r, hr => by
    simp only [addRowsFrom] at h
    unfold addRowP at h
    by_cases h0 : ok (rowL d.st g row) = true
    · rw [if_pos h0, Option.bind_some] at h
      rcases List.mem_cons.1 hr with e | hr
      · rw [e]; exact h0
      · rw [← VerifiableInference.Desc.K2.Honest.Returns.rowL_withRow d.st g row r]
        exact rowL_of_addRowsFrom g l _ d' h r hr
    · rw [if_neg h0] at h
      cases h

/-- **Any yes of `addRowsG` passes `rowL` on every row** at the statement in front (completeness
against upstream: the honest cells are `bit true = 1`). -/
theorem rowL_of_addRowsG {S S' : Statement} {g : ℕ} {rows : List Row}
    (h : addRowsG S g rows = .ok S') : ∀ r ∈ rows, ok (rowL S g r) = true := by
  unfold addRowsG at h
  cases hp : addRowsP (dOf S) g rows with
  | none => rw [hp] at h; cases h
  | some d =>
    unfold addRowsP at hp
    split at hp
    · exact rowL_of_addRowsFrom g rows (dOf S) d hp
    · cases hp

/-- **The rows are added** [G23–G29] from the rowL cells and G32 (`rowsL`, SW-5's guard row). -/
theorem add_of_rows {n : ℕ} {c : Vector (F P) n} {S : Statement} {g : ℕ} {rows : List Row}
    (hc : RowLSpec c) (t : RowLTie c S g rows) (hg : ok (rowsL S g) = true) :
    addRowsG S g rows = .ok (Slice.withRows S g rows) :=
  VerifiableInference.Desc.K2.Honest.Returns.addRowsG_returns S g rows hg (rowL_of_cells hc t)

/-! ## 3. The step behind the sending, with the rowL cells in place of `AddFits` -/

open VerifiableInference.Desc.First.K2 (switchBehind_of outOf)
open FlashVerify.Lane.Enc.ReadOld FlashVerify.Lane.Enc.ReadOld.Sym FlashVerify.Lane.Enc.ReadOld.SymC
  FlashVerify.Lane.Enc.ReadOld.Glue

/-- **`switchBehind` from rows, without frame facts.** As `K2Join.behind_of_rows`, but `AddFits`
is gone: G31 comes from SW-5's `Lt` row where g has mask rows (`hLt`, as `ledger_of_lt`), and
G23–G29 from one rowL cell per made row (`RowL.circuit nR`, `hc`), tied (`hRowL`) to upstream's
`rowL` at `S3` on the rows made from the symbols that the readOld cells `out` pin. -/
theorem behind_of_rows' {i : SwIn}
    -- LOC (SW-1/SW-2)
    {e : Fmt.Entry} (hk : e.logN ≤ 32) {m nE nT : ℕ} {r : Fmt.Row} {xl : Loc.LocIn m (F P)}
    {ys : fields m (F P)} (hLoc : Loc.Spec e m nE nT xl ys) (hRep : Loc.Rep e m nE nT r xl i)
    -- the old main code's logN: a plan constant
    (hcode : (i.st.codes.base.getD i.old.code default).logN = e.logN)
    -- readOld (SW-3/SW-3b): the caller's items
    {pl : Array (ℕ × ℕ)} {cnt : ℕ} (av : ℕ → ℕ) (w : ℕ → ℕ → List UInt64) (left : List _root_.Tw.K2.Col)
    (hc : (List.range cnt).map av = OnBytes.listOfT i.drawn.poss)
    (hpl : placesOf i = some pl) (hS : ReadOld.staticOk i e.logN = true) (hG : g16Ok i pl = true)
    (hw : ∀ t ∈ treesOf pl, ∀ k, k < cnt → (w t k).length = widthAt i.book t)
    (ho : i.opened = (treesOf pl).flatMap (fun t =>
      (List.range cnt).map fun k => (keyAt i.firstTree i.book t, av k, w t k)) ++ left)
    (idx : ℕ → ℕ → ℕ) {NW : ℕ} (x : ℕ → Vector (F P) NW)
    (hx : ∀ slot, slot < cnt → ∀ t ∈ treesOf pl, ∀ q, q < widthAt i.book t →
      ∃ h : idx t q < NW, (x slot)[idx t q] = OnBytes.Slice.toF ((w t slot).getD q 0))
    (out : ℕ → RowsOut i.old.keptRows (F P))
    (hout : ∀ slot, slot < cnt → RowsSpec (selOf i pl idx) (OnBytes.Slice.readL i.old.gamma)
      (OnBytes.Slice.readL (i.old.gamma.take i.old.layout.h)) (x slot) (out slot))
    -- G31 (SW-5's Lt row, where g has mask rows)
    {a b : F P} (hLt : 0 < i.T.shape.maskRows → Rows.LtSpec ⟨a, b⟩ ∧ a = ((id0 i : ℕ) : F P) ∧
      b = ((i.st.oracles.size : ℕ) : F P) ∧ id0 i < P ∧ i.st.oracles.size < P)
    -- the joins (one row each; g's row has no member cell: the group is new)
    {xg : JCells 0 (F P)} (hJg : JSpec xg) (tJg : JTie xg (S1 i) i.grp (id0 i) false)
    (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (hJk : ∀ k (hk : k < (pairs i).length), JSpec (xk k) ∧
      JTie (xk k) (stAt i k) i.grp ((pairs i)[k]).1 ((pairs i)[k]).2.keptAgain)
    -- G32/G33 (SW-5)
    {nK nC nPr nPt : ℕ} {xr : Rows.Cells nK nC nPr nPt (F P)} (hR : Rows.Spec xr)
    (hTie : ∀ y : Array E, y.size = cnt * i.old.rows → Rows.Tie xr (S3 i) i.old i.T i.grp
      (keptIds i) (OnBytes.Positions.ofDraws e.logN i.drawn.poss) y)
    -- G23–G29: one rowL cell per made row (`nR` plan-fixed), tied at the symbols the cells pin
    {nR : ℕ} {cR : Vector (F P) nR} (hcR : RowLSpec cR)
    (hRowL : ∀ (y : Array E) (rows : List Row), y.size = cnt * i.old.rows →
      (∀ slot, slot < cnt → ∀ q, q < i.old.rows →
        OnBytes.Slice.readV y (slot * i.old.rows + q) = FlashVerify.E3.toE (rowAt (out slot) q)) →
      VerifiableInference.Desc.Own.swRows (S3 i) i.old i.T (id0 i) (keptIds i)
        (OnBytes.Positions.ofDraws e.logN i.drawn.poss) y = some rows →
      RowLTie cR (S3 i) i.grp rows) :
    ∃ y rows, VerifiableInference.Desc.Own.swRows (S3 i) i.old i.T (id0 i) (keptIds i)
        (OnBytes.Positions.ofDraws e.logN i.drawn.poss) y = some rows ∧
      switchBehind i = .ok (⟨OnBytes.Slice.withRows (S3 i) i.grp rows, bookOf i e.logN, left,
        outOf i (OnBytes.Positions.ofDraws e.logN i.drawn.poss)⟩ : SwOut) := by
  have hL : xl.logN.val = e.logN := Loc.logN_val hk hLoc.2.2.2.1
  obtain ⟨hok, -⟩ := Loc.loc_sound hk hLoc hRep hL
  obtain ⟨y, hy, hsz, hval⟩ := readOld_eq' (L := e.logN) (ds := i.drawn.poss) av w left hc hpl hS
    hG hw ho idx x hx out hout
  obtain ⟨hgrp, hcan, rows, hrows, -, -⟩ :=
    Rows.guards (g := i.ids.getD 0 noId) hR (hTie y hsz)
  have hLedger := ledger_of_lt hLt
  have hJ1 := joinG_g hJg tJg
  have hJ2 := joinG_kept nM xk hJk
  have hlt := (Tw.K2.rowsCan_iff_facts.1 hcan).oldCode
  rw [K2Behind.codes_S3 hLedger hJ1 hJ2] at hlt
  obtain ⟨c, hcc⟩ : ∃ c, i.st.codes.base[i.old.code]? = some c :=
    ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hcl : c.logN = e.logN := by rw [← hcode, getD_of_some hcc]
  have hAdd := add_of_rows hcR (hRowL y rows hsz hval hrows) hgrp
  refine ⟨y, rows, hrows, ?_⟩
  rw [← hcl] at hok hy hrows hcan ⊢
  exact switchBehind_of (c := c) (y := y) (S1 := S1 i) (S2 := S2 i) (S3 := S3 i) (rows := rows)
    ⟨hcc, hok, hy, hLedger, hJ1, hJ2, hgrp, hcan, hrows, hAdd, rfl⟩

end FlashVerify.Lane.Enc.K2RowCheck
