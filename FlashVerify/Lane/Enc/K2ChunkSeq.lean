import FlashVerify.Contract.Compose
import FlashVerify.Arm.Step
import Johnson.Top.H0.Tw.K2C.Kind

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 1: the K2 block as a sequence split by opening positions (chunk A)

Contract 16.2 rule 0: a Merkle opening is divisible for free, so chunk A (the K2 switch: SEND seed,
LOC) may be cut between opening positions. Contract section 5 ("two granularities, one device"): a
block cut into chunks is a sequence of its own, its last position carries the block's output, and
the block-level step follows by a lane lemma. This file is that sequence and that lemma, for any
block (`b : Block S Cl`; K2's is `codeSwitchKind p`), so K14/K15/CS position splits can reuse it.

`seq ft b lay m`, `m + 2` positions:
* position `0` (**rounds**): `pre s` and the block's rounds `rs` give `opened s rs []`;
* positions `1 … m` (**one opening position each**): `opened s rs acc` and the position's cells `c`
  (one column per opened group, laid out by `lay`) give `opened s rs (acc ++ [c])`: the cursor is
  `acc.length`, the partial data is `acc`;
* position `m + 1` (**close**): upstream's `blockStep ft b s (rs, colsOf lay acc)`, the columns read
  back from the cells group by group (`colsOf`), gives `post s'`.

The position steps only gather; every check (rounds, columns' key/position/width, `decide`) is
upstream's own `Block.step` at the close. So nothing is restated: `block_of_runs` gives the block's
step from a whole run, `runs_of_block` the converse (the honest cut schedule).
-/

namespace FlashVerify.Lane.Enc.K2ChunkSeq

open VerifiableInference.Desc
open FlashVerify.Contract


/-- The block's internal state between its positions. -/
inductive St (S : Type) where
  | pre (s : S)
  | opened (s : S) (rs : List Fmt.RoundView) (acc : List (List (F P)))
  | post (s : S)

/-- One opened group's place in a position's cells: its column key, its word width, its offset.
At an offset the cells are the position, then each word as two 32-bit limbs (low, high). -/
structure Slot where
  key : ℕ
  W : ℕ
  off : ℕ

/-- The word whose low limb is cell `j`. -/
def word (c : List (F P)) (j : ℕ) : UInt64 :=
  UInt64.ofNat ((c.getD j 0).val + 2 ^ 32 * (c.getD (j + 1) 0).val)

/-- One group's column, read back from a position's cells. -/
def colOf (g : Slot) (c : List (F P)) : OpenedColumn :=
  (g.key, (c.getD g.off 0).val, (List.range g.W).map fun q => word c (g.off + 1 + 2 * q))

/-- **The columns, group by group** (the order `Block.step` takes them): for each group, its
column at each position read so far. -/
def colsOf (lay : List Slot) (acc : List (List (F P))) : List OpenedColumn :=
  lay.flatMap fun g => acc.map (colOf g)

variable {S Cl : Type}

/-- The step of the split block. -/
def stepAt (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m k : ℕ) (st : St S)
    (w : List Fmt.RoundView × List (F P)) : Option (St S) :=
  if k = 0 then
    match st with
    | .pre s => some (.opened s w.1 [])
    | _ => none
  else if k ≤ m then
    match st with
    | .opened s rs acc => some (.opened s rs (acc ++ [w.2]))
    | _ => none
  else if k = m + 1 then
    match st with
    | .opened s rs acc =>
      if FlashVerify.Arm.wordsOK rs (colsOf lay acc) then
        (blockStep ft b s (rs, colsOf lay acc)).map .post
      else none
    | _ => none
  else none

/-- **The block split by opening positions**: rounds, `m` positions, close. -/
def seq (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m : ℕ) : SeqSpec where
  σ := St S
  ω _ := List Fmt.RoundView × List (F P)
  step := stepAt ft b lay m
  len := m + 2
  inh _ := ⟨([], [])⟩

variable (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m : ℕ)

theorem len_seq : (seq ft b lay m).len = m + 2 := rfl

/-- **One position step** (`1 ≤ k ≤ m`): the position's cells are appended. -/
theorem step_mid {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ m) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P))) (w : List Fmt.RoundView × List (F P)) :
    (seq ft b lay m).step k (.opened s rs acc) w = some (.opened s rs (acc ++ [w.2])) := by
  simp only [seq, stepAt, if_neg (show k ≠ 0 by omega), if_pos h2]

/-- At a position step only an opened state goes on. -/
theorem step_mid_inv {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ m) {st st' : St S}
    {w : List Fmt.RoundView × List (F P)} (h : (seq ft b lay m).step k st w = some st') :
    ∃ s rs acc, st = .opened s rs acc ∧ st' = .opened s rs (acc ++ [w.2]) := by
  change stepAt ft b lay m k st w = some st' at h
  simp only [stepAt, if_neg (show k ≠ 0 by omega), if_pos h2] at h
  cases st with
  | pre s => cases h
  | opened s rs acc => exact ⟨s, rs, acc, rfl, (Option.some.inj h).symm⟩
  | post s => cases h

/-- **The close** (`k = m + 1`): the block's words below the prime (`Arm.wordsOK` on the rounds and
the gathered columns, as `Arm.armStepB` asks), then upstream's block step on the gathered columns. -/
theorem step_close_if {k : ℕ} (hk : k = m + 1) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P))) (w : List Fmt.RoundView × List (F P)) :
    (seq ft b lay m).step k (.opened s rs acc) w =
      if FlashVerify.Arm.wordsOK rs (colsOf lay acc) then
        (blockStep ft b s (rs, colsOf lay acc)).map .post
      else none := by
  simp only [seq, stepAt, if_neg (show k ≠ 0 by omega), if_neg (show ¬ k ≤ m by omega), if_pos hk]

/-- **The close, words below the prime**: given `wordsOK`, the close is upstream's block step on the
gathered columns. -/
theorem step_close {k : ℕ} (hk : k = m + 1) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P))) (w : List Fmt.RoundView × List (F P))
    (hw : FlashVerify.Arm.wordsOK rs (colsOf lay acc) = true) :
    (seq ft b lay m).step k (.opened s rs acc) w = (blockStep ft b s (rs, colsOf lay acc)).map .post := by
  rw [step_close_if ft b lay m hk, if_pos hw]

/-- **A close that goes on had its words below the prime.** -/
theorem step_close_words {k : ℕ} (hk : k = m + 1) {s : S} {rs : List Fmt.RoundView}
    {acc : List (List (F P))} {w : List Fmt.RoundView × List (F P)} {st' : St S}
    (h : (seq ft b lay m).step k (.opened s rs acc) w = some st') :
    FlashVerify.Arm.wordsOK rs (colsOf lay acc) = true ∧
      (blockStep ft b s (rs, colsOf lay acc)).map .post = some st' := by
  rw [step_close_if ft b lay m hk] at h
  by_cases hw : FlashVerify.Arm.wordsOK rs (colsOf lay acc) = true
  · rw [if_pos hw] at h; exact ⟨hw, h⟩
  · rw [if_neg hw] at h; cases h

/-- **A run over positions `k … k + n − 1`** (all opening positions) appends their cells. -/
theorem run_mid (ws : ∀ j, (seq ft b lay m).ω j) (s : S) (rs : List Fmt.RoundView) :
    ∀ (n k : ℕ) (acc : List (List (F P))), 1 ≤ k → k + n ≤ m + 1 →
      (seq ft b lay m).runFrom ws k n (.opened s rs acc) =
        some (.opened s rs (acc ++ (List.range n).map fun i => (ws (k + i)).2))
  | 0, _, acc, _, _ => by simp [SeqSpec.runFrom]
  | n + 1, k, acc, h1, h2 => by
    show ((seq ft b lay m).step k (.opened s rs acc) (ws k)).bind _ = _
    rw [step_mid ft b lay m h1 (by omega)]
    show (seq ft b lay m).runFrom ws (k + 1) n (.opened s rs (acc ++ [(ws k).2])) = _
    rw [run_mid ws s rs n (k + 1) _ (by omega) (by omega), List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc]
    simp only [Nat.add_zero, List.singleton_append, Function.comp_def, Nat.succ_eq_add_one]
    rw [show (fun i => (ws (k + 1 + i)).2) = (fun x => (ws (k + (x + 1))).2) from
      funext fun i => by rw [Nat.add_assoc, Nat.add_comm 1 i]]

/-- **Rows ⇒ block** (the lane lemma of contract section 5): a whole run of the split block from
`pre s` to `post s'` is upstream's step of the block from `s` to `s'`, on the rounds of position 0
and the columns gathered at positions `1 … m`, whose words are below the prime (`Arm.wordsOK`). -/
theorem block_of_runs {s s' : S} (h : (seq ft b lay m).Runs (.pre s) (.post s')) :
    ∃ rs acc, acc.length = m ∧ FlashVerify.Arm.wordsOK rs (colsOf lay acc) = true ∧
      blockStep ft b s (rs, colsOf lay acc) = some s' := by
  obtain ⟨ws, hw⟩ := h
  change (seq ft b lay m).runFrom ws 0 (m + 2 - 0) (.pre s) = some (.post s') at hw
  rw [show m + 2 - 0 = 1 + (m + 1) by omega, SeqSpec.runFrom_add] at hw
  have h0 : (seq ft b lay m).runFrom ws 0 1 (.pre s) = some (.opened s (ws 0).1 []) := by
    show ((seq ft b lay m).step 0 (.pre s) (ws 0)).bind _ = _
    show (stepAt ft b lay m 0 (.pre s) (ws 0)).bind _ = _
    simp [stepAt, SeqSpec.runFrom]
  rw [h0, Option.bind_some, show 0 + 1 = 1 by rfl, SeqSpec.runFrom_add,
    run_mid ft b lay m ws s _ m 1 [] le_rfl (by omega), Option.bind_some] at hw
  change ((seq ft b lay m).step (1 + m) _ (ws (1 + m))).bind _ = _ at hw
  rw [List.nil_append] at hw
  cases hst : (seq ft b lay m).step (1 + m)
      (.opened s (ws 0).1 ((List.range m).map fun i => (ws (1 + i)).2)) (ws (1 + m)) with
  | none => rw [hst] at hw; cases hw
  | some st' =>
    rw [hst] at hw
    have e : st' = .post s' := Option.some.inj hw
    subst e
    obtain ⟨hwd, hb⟩ := step_close_words ft b lay m (by omega) hst
    refine ⟨(ws 0).1, (List.range m).map fun i => (ws (1 + i)).2, by simp, hwd, ?_⟩
    cases hb' : blockStep ft b s ((ws 0).1, colsOf lay ((List.range m).map fun i => (ws (1 + i)).2)) with
    | none => rw [hb'] at hb; cases hb
    | some s'' =>
      rw [hb'] at hb
      simp only [Option.map_some, Option.some.injEq, St.post.injEq] at hb
      rw [hb]

/-- **Block ⇒ a run** (the honest schedule): upstream's step on the rounds `rs` and the columns of
cells `acc` (one entry per position) is a whole run of the split block. -/
theorem runs_of_block {s s' : S} (rs : List Fmt.RoundView) (acc : List (List (F P)))
    (hl : acc.length = m) (hwd : FlashVerify.Arm.wordsOK rs (colsOf lay acc) = true)
    (h : blockStep ft b s (rs, colsOf lay acc) = some s') :
    (seq ft b lay m).Runs (.pre s) (.post s') := by
  let ws : ∀ j, (seq ft b lay m).ω j := fun j => (rs, acc.getD (j - 1) [])
  refine ⟨ws, ?_⟩
  change (seq ft b lay m).runFrom ws 0 (m + 2 - 0) (.pre s) = some (.post s')
  rw [show m + 2 - 0 = 1 + (m + 1) by omega, SeqSpec.runFrom_add]
  have h0 : (seq ft b lay m).runFrom ws 0 1 (.pre s) = some (.opened s rs []) := by
    show (stepAt ft b lay m 0 (.pre s) (ws 0)).bind _ = _
    simp [stepAt, SeqSpec.runFrom, ws]
  rw [h0, Option.bind_some, show 0 + 1 = 1 by rfl, SeqSpec.runFrom_add,
    run_mid ft b lay m ws s rs m 1 [] le_rfl (by omega), Option.bind_some]
  have hacc : ([] ++ (List.range m).map fun i => (ws (1 + i)).2) = acc := by
    rw [List.nil_append]
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, ws, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ h2]
  rw [hacc]
  show ((seq ft b lay m).step (1 + m) _ (ws (1 + m))).bind _ = _
  rw [step_close ft b lay m (by omega) _ _ _ _ hwd, h]
  rfl

/-! ## The cut schedule at a chunk cap (contract 16.2 rule 0: positions split for free) -/

/-- Cut `k` of the schedule with `c` position chunks of at most `cap` positions (`m ≤ c · cap`):
chunk `0` is the rounds, chunks `1 … c` the positions, chunk `c + 1` the close. -/
def capPos (m cap c k : ℕ) : ℕ :=
  if k = 0 then 0 else if k ≤ c + 1 then min (1 + (k - 1) * cap) (m + 1) else m + 2

/-- **The schedule at a cap** (the cap is a parameter, never a literal). -/
def capCuts (m cap c : ℕ) (hc : m ≤ c * cap) : Cuts (seq ft b lay m) (c + 2) where
  pos := capPos m cap c
  zero := by simp [capPos]
  last := by
    show capPos m cap c (c + 2) = m + 2
    simp [capPos]
  mono k hk := by
    unfold capPos
    by_cases h0 : k = 0
    · subst h0; simp <;> (try split_ifs) <;> omega
    · rw [if_neg h0, if_neg (by omega : k + 1 ≠ 0)]
      by_cases h1 : k + 1 ≤ c + 1
      · rw [if_pos (by omega : k ≤ c + 1), if_pos h1]
        have : (k - 1) * cap ≤ (k + 1 - 1) * cap := Nat.mul_le_mul_right _ (by omega)
        omega
      · rw [if_neg h1]
        split_ifs <;> omega

/-- A position chunk of the schedule (`1 ≤ i ≤ c`) starts after the rounds and ends by the close. -/
theorem capPos_mid (m cap c : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ c) :
    1 ≤ capPos m cap c i ∧ capPos m cap c i ≤ capPos m cap c (i + 1) ∧
      capPos m cap c (i + 1) ≤ m + 1 := by
  unfold capPos
  rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i + 1 ≠ 0), if_pos (by omega : i ≤ c + 1),
    if_pos (by omega : i + 1 ≤ c + 1)]
  have : (i - 1) * cap ≤ (i + 1 - 1) * cap := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The last position chunk ends at the close: every position is in some chunk. -/
theorem capPos_close (m cap c : ℕ) (hc : m ≤ c * cap) : capPos m cap c (c + 1) = m + 1 := by
  unfold capPos
  rw [if_neg (by omega), if_pos le_rfl]
  have : c * cap = (c + 1 - 1) * cap := by rw [Nat.add_sub_cancel]
  omega

/-! ## K2's instance -/

open VerifiableInference.Desc.First.K2 (P2 codeSwitchKind)

/-- **Chunk A's sequence**: the K2 switch at the plan's numbers `p`, split by its `m` opening
positions, the opened groups laid out by `lay`. -/
abbrev k2Seq {Cl' : Type} (ft : ℕ) (p : P2) (lay : List Slot) (m : ℕ) : SeqSpec :=
  seq ft (codeSwitchKind (Cl := Cl') p) lay m

end FlashVerify.Lane.Enc.K2ChunkSeq
