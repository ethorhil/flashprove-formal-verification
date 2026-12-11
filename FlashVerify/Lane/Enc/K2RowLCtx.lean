import FlashVerify.Lane.Enc.K2RowLView
import FlashVerify.Lane.Enc.K2Join
import FlashVerify.Lane.Enc.K2Instances

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT5c: `hctx` and `hgrp` of `K2RowLView.rowLTie_of_made`

* **`hctx`, class (b)** (`frame_joinS`, `frame_S3`, `hctx_of_in`): a join changes the row frame
  only by inserting the joining message into the group's `members` (`joinF`); `kept`, the oracle's
  `groups` list and the ledger closing are framed out. So the frame of `S3 i` is the frame of the
  switch input `i.st` with the joins applied (`joinsF`, at `id0 i` then the kept ids). `hctx` is
  reduced to `hin`: the context cells frame `joinsF (rowStatementFrame i.st) i.grp (joinIds i)`.
  `hin` is a π fact (K2-close-ties "General route"): the input frame from the record core plus
  K2CloseSem's links (`codes_link`, `groups_link`, `Moved`), the ids from `id0_link`/π. It does
  not use the output statement (no circularity with `hRowL`).
* **`hgrp`, class (a)+(c)** (`rows_grp_le`, `grp_lt_P`, `hgrp_of_plan`): the group cell equals
  the plan constant `r.grp` (one equality in the circuit, class (a), as `K2Common.Grp.circuit`);
  `r.grp < P` at every K2 plan row by `decide` (class (c)); `i.grp = r.grp` is G35
  (`K2Common.rightGroup_iff`, Side's `grp` link, class (b)).
-/

namespace FlashVerify.Lane.Enc.K2RowLCtx
open FlashVerify.E3
open FlashVerify.Lane.Prox.PartState
open FlashVerify.Lane.Prox.Record
open FlashVerify.Lane.Enc.K2RowLEval
open FlashVerify.Lane.Enc.K2RowLView
open FlashVerify.Lane.Enc.K2Join (joinS id0 keptIds pairs stepS S1 S2 S3)
open _root_.Tw.K2 (SwIn)

variable {w : RowContextSize} {r : RowSize} {n : ℕ}

/-! ## 1. Array helpers -/

theorem modify_out {α : Type} (a : Array α) (i : ℕ) (f : α → α) (h : a.size ≤ i) :
    a.modify i f = a := by
  apply Array.ext
  · simp
  · intro j h1 _
    simp only [Array.getElem_modify h1]
    by_cases hij : i = j
    · simp only [Array.size_modify] at h1; omega
    · rw [if_neg hij]

theorem map_modify_comm {α β : Type} (k : α → β) (a : Array α) (i : ℕ) (f : α → α) (f' : β → β)
    (h : ∀ hi : i < a.size, k (f a[i]) = f' (k a[i])) :
    (a.modify i f).map k = (a.map k).modify i f' := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_map, Array.getElem_modify]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]; exact h _
    · rw [if_neg hij, if_neg hij]

/-! ## 2. A join on the row frame -/

/-- What a join leaves of a group in the row frame: the message inserted into `members`. -/
def memIns (o : ℕ) (G : OnBytes.Group) : OnBytes.Group :=
  { G with members := G.members.insertIdxIfInBounds (G.members.filter (· < o)).size o }

/-- A join, on the row frame. -/
def joinF (F : OnBytes.Statement) (g o : ℕ) : OnBytes.Statement :=
  { F with groups := F.groups.modify g (memIns o) }

/-- Joins in order, on the row frame. -/
def joinsF (F : OnBytes.Statement) (g : ℕ) (os : List ℕ) : OnBytes.Statement :=
  os.foldl (fun F o => joinF F g o) F

/-- **`joinS` acts on the row frame as `joinF`** (it reads only frame data: the group's members). -/
theorem frame_joinS (S : OnBytes.Statement) (g o : ℕ) (kept : Bool) :
    rowStatementFrame (joinS S g o kept) = joinF (rowStatementFrame S) g o := by
  unfold joinS
  cases hG : S.groups[g]? with
  | none =>
    have hs : (rowStatementFrame S).groups.size ≤ g := by
      show (S.groups.map rowGroupFrame).size ≤ g
      rw [Array.size_map]; exact Array.getElem?_eq_none_iff.1 hG
    unfold joinF
    rw [modify_out _ _ _ hs]
    all_goals rfl
  | some G =>
    have ho := map_modify_of rowOracleFrame S.oracles o
      (fun x => { x with groups := x.groups ++ [g] }) (fun _ => rfl)
    have hg := map_modify_comm rowGroupFrame S.groups g
      (fun G' => { G' with
        members := G'.members.insertIdxIfInBounds (G.members.filter (· < o)).size o
        kept := G'.kept.insertIdxIfInBounds (G.members.filter (· < o)).size kept })
      (memIns o) (fun hi => by
        have e : S.groups[g] = G := Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hG)
        rw [e]; rfl)
    unfold joinF OnBytes.Slice.withMessageInGroup rowStatementFrame
    simp only [ho, hg]
    all_goals rfl

theorem frame_foldl_stepS (g : ℕ) :
    ∀ (l : List (ℕ × OnBytes.KeptTarget)) (S : OnBytes.Statement),
      rowStatementFrame (l.foldl (stepS g) S) = joinsF (rowStatementFrame S) g (l.map Prod.fst)
  | [], _ => rfl
  | p :: l, S => by
    show rowStatementFrame (l.foldl (stepS g) (stepS g S p)) = _
    rw [frame_foldl_stepS g l]
    unfold stepS
    rw [frame_joinS]
    all_goals rfl

theorem frame_S1 (i : SwIn) : rowStatementFrame (S1 i) = rowStatementFrame i.st := by
  unfold S1
  split
  · exact frame_closeLedgers _ _
  · rfl

/-- The messages that join group `i.grp` before the rows are made: `g`'s, then the copies'. -/
def joinIds (i : SwIn) : List ℕ := id0 i :: (pairs i).map Prod.fst

/-- **The row frame of `S3 i`**: the switch input's frame with the joins applied. -/
theorem frame_S3 (i : SwIn) :
    rowStatementFrame (S3 i) = joinsF (rowStatementFrame i.st) i.grp (joinIds i) := by
  unfold S3 S2
  rw [frame_foldl_stepS, frame_joinS, frame_S1]
  all_goals rfl

/-- **`hctx` from `hin`** (class (b)): the context cells frame the joined input frame. -/
theorem hctx_of_in {x : EvalInput w r n (F P)} {i : SwIn}
    (hin : rowStatementFrame (rowStatementAbs x.1) =
      joinsF (rowStatementFrame i.st) i.grp (joinIds i)) :
    rowStatementFrame (S3 i) = rowStatementFrame (rowStatementAbs x.1) :=
  (frame_S3 i).trans hin.symm

/-! ## 3. The group: a plan constant below `P` -/

/-- The K2 plan's groups are 1, …, 25 (`K2Instances.rows_links`). -/
theorem rows_grp_le : ∀ q ∈ K2Instances.rows, q.grp ≤ 25 := by decide

/-- **Class (c)**: every K2 plan row's group is below `P`. -/
theorem grp_lt_P {q : K2Instances.Row} (hq : q ∈ K2Instances.rows) : q.grp < P := by
  have h25 : (25 : ℕ) < P := by
    rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num
  exact lt_of_le_of_lt (rows_grp_le q hq) h25

/-- **`hgrp`**: the group cell is the plan constant (circuit equality, class (a)), the plan
constant is below `P` (class (c)), and the switch's group is the plan's (G35, class (b)). -/
theorem hgrp_of_plan {x : EvalInput w r n (F P)} {i : SwIn} {q : K2Instances.Row}
    (hq : q ∈ K2Instances.rows) (hi : i.grp = q.grp)
    (hcell : x.1.group = ((q.grp : ℕ) : F P)) : i.grp = x.1.group.val := by
  rw [hi]; exact group_of_cell hcell (grp_lt_P hq)

/-! ## 4. `hRowL` with `hctx`, `hgrp` discharged; `hcells` still open -/

/-- The close's `hRowL` shape at the switch input `i`, from the rows gadget, `hin` (π), the group
cell (circuit + plan + G35) and `hcells` (the open recompute check). -/
theorem rowLTie_of_ctx (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P)
    {x : EvalInput w r n (F P)} {d : ProverData (F P)} {c : Vector (F P) n} {i : SwIn}
    {pos : OnBytes.Positions} {pr : K2Instances.Row}
    (hc : K2RowCheck.RowLSpec c) (h : (rowsEval q hg hp n).circuit.Spec x () d)
    (hin : rowStatementFrame (rowStatementAbs x.1) =
      joinsF (rowStatementFrame i.st) i.grp (joinIds i))
    (hpr : pr ∈ K2Instances.rows) (hi : i.grp = pr.grp)
    (hcell : x.1.group = ((pr.grp : ℕ) : F P))
    (hcells : madeU (S3 i) i.old i.T (id0 i) (keptIds i) pos = some (x.2.toList.map rowAbs)) :
    ∀ (y : Array OnBytes.E) (rows : List OnBytes.Row),
      VerifiableInference.Desc.Own.swRows (S3 i) i.old i.T (id0 i) (keptIds i) pos y = some rows →
      K2RowCheck.RowLTie c (S3 i) i.grp rows :=
  rowLTie_of_made q hg hp hc h (hctx_of_in hin) (hgrp_of_plan hpr hi hcell) hcells

end FlashVerify.Lane.Enc.K2RowLCtx

#print axioms FlashVerify.Lane.Enc.K2RowLCtx.frame_joinS
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.frame_S3
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.grp_lt_P
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.hgrp_of_plan
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.rowLTie_of_ctx
