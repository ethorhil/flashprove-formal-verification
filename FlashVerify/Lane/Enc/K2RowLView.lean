import FlashVerify.Lane.Enc.K2RowLEval

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT5b: the read-back `RowsView` that `rowLTie_of_eval` needs

`K2RowLEval.rowLTie_of_eval` needs `RowsView x S g rows`: the context cells frame `S`, the group
cell is `g`, the row blocks are `rows` with targets framed out. Here:

* **Rows, no G16 cell** (`madeU`, `swRows_madeU`): `madeU S old T g anew pos` is upstream's
  `swRows` at the all-zero symbols `yZero pos old`, targets framed out. It is a function of
  `(S, old, T, g, anew, pos)` only. Any `y` for which `swRows … y = some rows` gives
  `madeU … = some (rows.map untarget)` (`swRows_some`: success does not depend on the symbols, only
  on their number; then `K2RowLEval.swRows_untarget`).
* **Context** (`frame_withRows`, `frame_closeLedgers`): the row frame (`rowStatementFrame`) does not
  see the rows a group holds nor the oracles' ledgers. So the frame of `S3 i` equals the frame of the
  switch's output statement `withRows (S3 i) i.grp rows` (any rows), and the frame of `S1 i` equals
  the frame of the input `i.st`.
* **Group** (`group_of_cell`): a group cell equal to the constant `g < P` reads back `g`.
* **Assembly** (`view_of_made`, `rowLTie_of_made`): the three premises give `RowsView` for every
  `y`, `rows` with `swRows … y = some rows`, hence the close's `hRowL` shape
  (`∀ y rows, … → swRows (S3 i) … y = some rows → RowLTie cR (S3 i) i.grp rows`).

Premise classes (lane note `docs/lane-notes/K2-CT5.md`): `hctx` (b), `hgrp` (a)+(c), `hcells` (a).
-/

namespace FlashVerify.Lane.Enc.K2RowLView
open FlashVerify.E3
open FlashVerify.Lane.Prox.PartState
open FlashVerify.Lane.Prox.Record
open FlashVerify.Lane.Prox.RecordFront
open FlashVerify.Lane.Enc.K2RowLEval
open VerifiableInference.Desc.Own (swRows)

variable {w : RowContextSize} {r : RowSize} {n : ℕ}

/-! ## 1. The made rows without targets, as a function of the plan and the record -/

theorem mapM_some_of {α β : Type} {f g : α → Option β}
    (h : ∀ a u, f a = some u → ∃ v, g a = some v) :
    ∀ (l : List α) (us : List β), l.mapM f = some us → ∃ vs, l.mapM g = some vs
  | [], _, _ => ⟨[], rfl⟩
  | a :: l, us, hu => by
    rw [List.mapM_cons] at hu
    obtain ⟨u, hfu, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨us', hus, -⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨v, hv⟩ := h a u hfu
    obtain ⟨vs, hvs⟩ := mapM_some_of h l us' hus
    refine ⟨v :: vs, ?_⟩
    rw [List.mapM_cons, hv, hvs]
    all_goals rfl

/-- The generator step of `swRows` succeeds or fails independently of the symbols. -/
theorem mapM_gen_some (W : OnBytes.SwitchFrame) (old : OnBytes.SingleRows) (all : Array ℕ)
    (sym sym' : ℕ → ℕ → OnBytes.E) (l : List ℕ) (gs : List (List OnBytes.Row))
    (h : l.mapM (fun x => do
      let i ← all.idxOf? x
      pure (OnBytes.switchGenerators W old x (sym i))) = some gs) :
    ∃ gs', l.mapM (fun x => do
      let i ← all.idxOf? x
      pure (OnBytes.switchGenerators W old x (sym' i))) = some gs' := by
  refine mapM_some_of ?_ l gs h
  intro x u hu
  obtain ⟨i, hi, -⟩ := Option.bind_eq_some_iff.1 hu
  exact ⟨_, Option.bind_eq_some_iff.2 ⟨i, hi, rfl⟩⟩

/-- **`swRows` succeeds at every symbol array of the right size** once it succeeds at one. -/
theorem swRows_some {S : OnBytes.Statement} {old : OnBytes.SingleRows} {T : OnBytes.SwitchTarget}
    {g : ℕ} {anew : Array ℕ} {pos : OnBytes.Positions} {y y' : Array OnBytes.E}
    {rows : List OnBytes.Row} (h : swRows S old T g anew pos y = some rows)
    (hy : y'.size = pos.all.size * old.rows) :
    ∃ rows', swRows S old T g anew pos y' = some rows' := by
  unfold swRows at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sm, hsm, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨gs', hgs'⟩ := mapM_gen_some W old pos.all _
    (fun i row => y'.getD (i * old.rows + row) OnBytes.zeroE) _ _ hgs
  refine ⟨c :: sm ++ gs'.flatten, ?_⟩
  unfold swRows
  refine Option.bind_eq_some_iff.2 ⟨(), ?_, ?_⟩
  · first
      | (simp [guard, hy]; done)
      | (simp [guard, hy]; rfl)
      | (unfold guard; split; rfl; rename_i hne; simp [hy] at hne)
  refine Option.bind_eq_some_iff.2 ⟨W, hW, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨c, hc, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨sm, hsm, ?_⟩
  exact Option.bind_eq_some_iff.2 ⟨gs', hgs', rfl⟩

/-- The all-zero symbols (only their number matters to `swRows` succeeding). -/
def yZero (pos : OnBytes.Positions) (old : OnBytes.SingleRows) : Array OnBytes.E :=
  Array.replicate (pos.all.size * old.rows) OnBytes.zeroE

theorem yZero_size (pos : OnBytes.Positions) (old : OnBytes.SingleRows) :
    (yZero pos old).size = pos.all.size * old.rows := by
  simp [yZero]

/-- **The made rows, targets framed out**: a function of `(S, old, T, g, anew, pos)` only (no
symbol `y`, so no G16 output cell). -/
def madeU (S : OnBytes.Statement) (old : OnBytes.SingleRows) (T : OnBytes.SwitchTarget) (g : ℕ)
    (anew : Array ℕ) (pos : OnBytes.Positions) : Option (List OnBytes.Row) :=
  (swRows S old T g anew pos (yZero pos old)).map (List.map untarget)

/-- **Any symbols that make rows make `madeU`'s rows**, targets framed out. -/
theorem swRows_madeU {S : OnBytes.Statement} {old : OnBytes.SingleRows} {T : OnBytes.SwitchTarget}
    {g : ℕ} {anew : Array ℕ} {pos : OnBytes.Positions} {y : Array OnBytes.E}
    {rows : List OnBytes.Row} (h : swRows S old T g anew pos y = some rows) :
    madeU S old T g anew pos = some (rows.map untarget) := by
  obtain ⟨rows0, h0⟩ := swRows_some h (yZero_size pos old)
  unfold madeU
  rw [h0, swRows_untarget h h0]
  all_goals rfl

/-! ## 2. The context: what the row frame does not see -/

theorem map_modify_of {α β : Type} (k : α → β) (a : Array α) (i : ℕ) (f : α → α)
    (hf : ∀ x, k (f x) = k x) : (a.modify i f).map k = a.map k := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_map, Array.getElem_modify]
    split
    · exact hf _
    · rfl

/-- One more row in a group does not change the row frame. -/
theorem frame_withRow (S : OnBytes.Statement) (g : ℕ) (row : OnBytes.Row) :
    rowStatementFrame (OnBytes.Slice.withRow S g row) = rowStatementFrame S := by
  have h := map_modify_of rowGroupFrame S.groups g
    (fun G => { G with rows := G.rows.push row }) (fun _ => rfl)
  unfold rowStatementFrame OnBytes.Slice.withRow
  simp only [h]
  all_goals rfl

/-- **The rows a switch adds do not change the row frame**: the frame of `S3 i` is the frame of the
switch's output statement `withRows (S3 i) i.grp rows`, whatever the rows. -/
theorem frame_withRows (g : ℕ) (l : List OnBytes.Row) :
    ∀ S : OnBytes.Statement,
      rowStatementFrame (OnBytes.Slice.withRows S g l) = rowStatementFrame S := by
  induction l with
  | nil => intro S; rfl
  | cons row l ih =>
    intro S
    show rowStatementFrame (OnBytes.Slice.withRows (OnBytes.Slice.withRow S g row) g l) = _
    rw [ih, frame_withRow]

/-- **Closing ledgers does not change the row frame** (so `S1 i` frames as `i.st`). -/
theorem frame_closeLedgers (l : List ℕ) :
    ∀ S : OnBytes.Statement,
      rowStatementFrame (OnBytes.Slice.closeLedgers S l) = rowStatementFrame S := by
  induction l with
  | nil => intro S; rfl
  | cons o l ih =>
    intro S
    have h := map_modify_of rowOracleFrame S.oracles o
      (fun x => { x with ledger := x.ledger.map fun e => { e with closed := true } }) (fun _ => rfl)
    show rowStatementFrame (OnBytes.Slice.closeLedgers { S with oracles := S.oracles.modify o (fun x => { x with ledger := x.ledger.map fun e => { e with closed := true } }) } l) = _
    rw [ih]
    unfold rowStatementFrame
    simp only [h]
    all_goals rfl

/-! ## 3. The group cell -/

theorem group_of_cell {x : RowContextCells w (F P)} {g : ℕ} (h : x.group = ((g : ℕ) : F P))
    (hg : g < P) : g = x.group.val := by
  rw [h, ZMod.val_natCast_of_lt hg]

/-! ## 4. Assembly: `RowsView`, then the close's `hRowL` shape -/

/-- **The read-back view** from the three premises, at every `y` that makes rows. -/
theorem view_of_made {x : EvalInput w r n (F P)} {S : OnBytes.Statement} {grp : ℕ}
    {old : OnBytes.SingleRows} {T : OnBytes.SwitchTarget} {g : ℕ} {anew : Array ℕ}
    {pos : OnBytes.Positions} {y : Array OnBytes.E} {rows : List OnBytes.Row}
    (hctx : rowStatementFrame S = rowStatementFrame (rowStatementAbs x.1))
    (hgrp : grp = x.1.group.val)
    (hcells : madeU S old T g anew pos = some (x.2.toList.map rowAbs))
    (h : swRows S old T g anew pos y = some rows) : RowsView x S grp rows :=
  ⟨hctx, hgrp, Option.some.inj ((swRows_madeU h).symm.trans hcells)⟩

/-- **`hRowL` from the circuit** (generic form; instantiate `S := S3 i`, `old := i.old`,
`T := i.T`, `g := id0 i`, `anew := keptIds i`, `pos := Positions.ofDraws e.logN i.drawn.poss`,
`grp := i.grp`, and drop the size/readV hypotheses of `hRowL`). -/
theorem rowLTie_of_made (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P)
    {x : EvalInput w r n (F P)} {d : ProverData (F P)} {c : Vector (F P) n}
    {S : OnBytes.Statement} {grp : ℕ} {old : OnBytes.SingleRows} {T : OnBytes.SwitchTarget}
    {g : ℕ} {anew : Array ℕ} {pos : OnBytes.Positions}
    (hc : K2RowCheck.RowLSpec c) (h : (rowsEval q hg hp n).circuit.Spec x () d)
    (hctx : rowStatementFrame S = rowStatementFrame (rowStatementAbs x.1))
    (hgrp : grp = x.1.group.val)
    (hcells : madeU S old T g anew pos = some (x.2.toList.map rowAbs)) :
    ∀ (y : Array OnBytes.E) (rows : List OnBytes.Row),
      swRows S old T g anew pos y = some rows → K2RowCheck.RowLTie c S grp rows :=
  fun _ _ hs => rowLTie_of_eval q hg hp hc h (view_of_made hctx hgrp hcells hs)

end FlashVerify.Lane.Enc.K2RowLView

#print axioms FlashVerify.Lane.Enc.K2RowLView.swRows_madeU
#print axioms FlashVerify.Lane.Enc.K2RowLView.frame_withRows
#print axioms FlashVerify.Lane.Enc.K2RowLView.frame_closeLedgers
#print axioms FlashVerify.Lane.Enc.K2RowLView.group_of_cell
#print axioms FlashVerify.Lane.Enc.K2RowLView.rowLTie_of_made
