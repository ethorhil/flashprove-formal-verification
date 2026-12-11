import FlashVerify.Lane.Enc.K2Plan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000

/-!
# K2-SZ: the sizes of the 25 K2 switches, as plan facts (class c)

The projection core `piK w` (`K2RecordCore`) is laid out for capacities
`w = ⟨mM, nT, NP, G, kk, K⟩`; CTQ1's option A adds per-stage parts (`G_j`, `O_j`, `T_j`, `Tg_j`).
This file states the plan side of their sizes, read from the written request
`proofSizedFull.request` through the same per-group projection as `K2Plan`
(`reqGroupAt … (aliveFrom … n)`, never `reqGroups` in full).

At the switch into group `n` (`n = 1 … 25`) the old rows are those of group `j = n - 1`
(`ReqFrame.close`: `batVerify`, then `foldVerify`; `Fold.foldOutput`). Upstream fixes:
* `layout.members` = `[g if j > 0] ++ (j's kept-anew copies) ++ (all of link j's messages)`
  (`Blk.join`, `joinOwn`): `membersOld j`;
* `layout.k = (grp j).k` (`Blk.must (layout.k == G.k)` in `ReqFrame.close`), `gamma.length = layout.k`
  (`foldRounds`), `layout.h = (grp j).h`, `masks = 2`;
* trees (`layTrees`): one per prover message (all link messages have leaf class 0 and the chain's
  code), so the old rows' messages sit in at most 3 trees (moments 0, 1, 2; `msg_facts`). The
  moment-0 tree holds `partsA j` parts (`g`, kept copies, own moment-0 messages, the fold mask), the
  moment-1/2 trees `ownAt j 1`, `ownAt j 2` parts;
* the switch into `n` sends `K2Plan.notices n` (`g`, `K` kept copies, own moment-0 messages) plus
  the fold mask, into one new tree; each admitted oracle gets `answers ≤ 1` sample rows
  (`Send.admit`: `rows.size == s.answers`; `K2Plan.answersMax_all`).

The run facts that tie the record's old rows to these plan numbers (members are exactly the list
above, groups per part `G = 1` because `Blk.join` joins each message once) are **not** proved here.
-/

namespace FlashVerify.Lane.Enc.K2Sizes
open OnBytes
open VerifiableInference.PlanWritten (proofSizedFull)

/-- The written request. -/
abbrev req : Params.ReqShape := proofSizedFull.request

/-- Group `j` of the request, by projection (no `reqGroups`). -/
def grp (j : Nat) : ReqGroup := (reqGroupAt req j (K2Plan.aliveFrom req 0 [] j)).1

theorem grp_target (n : Nat) : (grp n).target = K2Plan.target n := rfl

/-- Link `j`'s own messages. -/
def msgs (j : Nat) : List Params.ReqMessage := (req.link[j]?.map (·.messages)).getD []

/-- Link `j`'s messages of moment `m`. -/
def ownAt (j m : Nat) : Nat := ((msgs j).filter fun x => x.moment == m).length

/-- Group `j`'s kept-anew copies (sent at the switch into `j`; none at `j = 0`). -/
def keptOld (j : Nat) : Nat := (grp j).target.kept.size

/-- Old group `j`'s layout member count: `g` (not at `j = 0`), the kept copies, the link's
messages. -/
def membersOld (j : Nat) : Nat := (if j = 0 then 0 else 1) + keptOld j + (msgs j).length

/-- Parts of old group `j`'s moment-0 tree: `g`, the kept copies, the moment-0 messages, the fold
mask. -/
def partsA (j : Nat) : Nat := (if j = 0 then 0 else 1) + keptOld j + ownAt j 0 + 1

/-! ## Old rows (group `j = n - 1`, `j < 25`) -/

/-- `layout.k` (= `gamma.length`) of every old group is at most 8. -/
theorem k_le : ∀ j ∈ List.range 25, (grp j).k ≤ 8 := by decide +kernel

/-- `layout.h = 0` at every old group (the fresh mask has one row). -/
theorem h_zero : ∀ j ∈ List.range 25, (grp j).h = 0 := by decide +kernel

/-- At most 7 layout members. -/
theorem members_le : ∀ j ∈ List.range 25, membersOld j ≤ 7 := by decide +kernel

/-- At most 6 parts in the moment-0 tree. -/
theorem partsA_le : ∀ j ∈ List.range 25, partsA j ≤ 6 := by decide +kernel

/-- One message each at moments 1 and 2 (so the other two trees have one part each). -/
theorem later_le : ∀ j ∈ List.range 25, ownAt j 1 ≤ 1 ∧ ownAt j 2 ≤ 1 := by decide +kernel

/-- Every link message: moment ≤ 2, leaf class 0, the chain's code (one tree per prover
message, at most 3 trees per old group). -/
theorem msg_facts : ∀ j ∈ List.range 25, ∀ x ∈ msgs j,
    x.moment ≤ 2 ∧ x.leafClass = 0 ∧ x.shape.code = req.code := by decide +kernel

/-! ## The switch into `n = i + 1` -/

/-- At most 2 kept members (`K`), from `K2Plan.keptSizes_all`. -/
theorem kept_le : ∀ i ∈ List.range 25, (K2Plan.target (i + 1)).kept.size ≤ 2 := by
  intro i hi
  have h := congrArg List.length (K2Plan.keptSizes_all i hi)
  rw [List.length_map, Array.length_toList] at h
  rw [h]
  simp only [K2Plan.keptSizes]
  split <;> (try split) <;> simp

/-- At most 3 own (moment-0) messages sent at the switch. -/
theorem own_le : ∀ i ∈ List.range 25, (K2Plan.ownNotices (i + 1)).size ≤ 3 := by decide +kernel

/-- At most 5 notices besides the fold mask (`g`, kept, own): at most 6 new oracles. -/
theorem notices_le : ∀ i ∈ List.range 25, (K2Plan.notices (i + 1)).size ≤ 5 := by decide +kernel

/-- Every sent notice has leaf class 0 and the chain's code: one new tree per switch. -/
theorem notices_tree : ∀ i ∈ List.range 25, ∀ x ∈ (K2Plan.notices (i + 1)).toList,
    x.leafClass = 0 ∧ x.shape.code = req.code := by decide +kernel

/-! ## The chosen capacities (one uniform `w`) -/

/-- `|π|` at capacities `mM nT NP G kk K` (`K2RecordCore.nPi`). -/
def piCells (mM nT NP G kk K : Nat) : Nat :=
  46 + 11 * mM + nT * (6 + NP * (3 + G)) + 3 * kk + 11 * K

/-- The uniform capacities: `mM = 7, nT = 3, NP = 6, G = 1, kk = 8, K = 2`, 259 cells. -/
theorem piCells_w : piCells 7 3 6 1 8 2 = 259 := rfl

section AxCheck  -- axiom listing for the card check (K2-SZ)
#print axioms grp_target
#print axioms k_le
#print axioms h_zero
#print axioms members_le
#print axioms partsA_le
#print axioms later_le
#print axioms msg_facts
#print axioms kept_le
#print axioms own_le
#print axioms notices_le
#print axioms notices_tree
#print axioms piCells_w
end AxCheck

end FlashVerify.Lane.Enc.K2Sizes
