import FlashVerify.Lane.Prox.PartState

/-!
# K12-COIN: K12's declared coins (Δ-free claim design, card K12-COIN)

K12's side of `decl` (4.4's `CutW.declC`, blob 0 = `declH`):

* `StageC`: the coins one recorded K12 stage drew that act on the claim form `c`
  (upstream `Johnson/Desc/K12/Join.lean`): `γ_s` (`k_s` values, `foldJ`/`H2K.foldE`), `ε_s`
  (the fold's last coin), `θ_s` (the switch's CS element, `switchJ`/`H2K.switchE`, used as the
  batching coefficient behind the switch). Stage 0 also carries `x_bat` (`batJ`/`H2K.batE`,
  the batching before stage 0's fold): `bat = some x` for stage 0, `none` after. SEND-seed
  positions and the mask notices' elements do not act on `c` and are not declared.
* `StageH`: Prox's hist record of a K12 stage (4.4's `Hist.stages` entry); `coins` reads it.
* `Layout`: the plan-fixed K12 block inside the declC cells (E3 elements, 3 cells each):
  E-index 0 = `x_bat`, then per stage `s`: `γ_s` (`k_s`), `ε_s`, `θ_s`.
* `stageAt L cells j`: stage `j`'s coins read from the declC cells (spec function).
  `stageAt_inj`: equal reads give equal cells at every position the reader uses;
  `shift_next`: the stage records are contiguous (no two stages read the same cell).
* `drawnAt`: the same reader on a stage's own drawn-coin cells (local layout);
  `drawn_eq_stageAt`: equal cells at the plan-fixed offsets give equal records.

Batch's `StageSplit` (draft/batch-claim 7d6cfac7, `ClaimIfaceInst.lean:44`), not on this branch:
`StageSplit.byIndex StageC StageH coins : StageSplit (Nat → StageC) StageH`, with the declC stage
blob `sc := stageAt L declCells` (`ext` is `funext`, already Batch's).
-/

namespace FlashVerify.Lane.Prox.K12Coins

open FlashVerify.E3

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- **K12's per-stage coin record** (Batch's `StageSplit.C`, 4.4's `StageC`). -/
structure StageC where
  /-- `x_bat` for stage 0 (the batching before the first fold), `none` for later stages -/
  bat : Option OnBytes.E
  /-- the fold's coins `γ_s`, `k_s` of them -/
  gamma : List OnBytes.E
  /-- the fold's scale `ε_s` -/
  eps : OnBytes.E
  /-- the switch's CS element `θ_s` (coefficient of the batching behind the switch) -/
  theta : OnBytes.E

/-- **A recorded K12 stage** (Prox's `StageH`): the coins the stage drew. -/
structure StageH where
  drawn : StageC

/-- The coins a recorded K12 stage drew (Batch's `StageSplit.coins`, 4.4's `stageCoins`). -/
def coins (st : StageH) : StageC := st.drawn

/-! ## The plan-fixed block layout -/

/-- One K12 test's coin block in the declC cells: its first cell and `k_s` per drawing stage
(the stages with a fold and a switch; `proof_1_2`: `[1, 4, 3, 3, 4]`). -/
structure Layout where
  base : Nat
  ks : List Nat

/-- E-index (inside the block) of stage `j`'s first `γ`. -/
def start (ks : List Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => start ks j + (ks.getD j 0 + 2)

/-- E's of a stage record before its `γ`s: `x_bat` for stage 0. -/
def lead : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

/-- E-index where stage `j`'s record starts (`x_bat` for stage 0). -/
def shift (ks : List Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => start ks (j + 1)

/-- E's in stage `j`'s record. -/
def localW (ks : List Nat) (j : Nat) : Nat := lead j + ks.getD j 0 + 2

/-- E's in the whole block. -/
def blockLen (L : Layout) : Nat := start L.ks L.ks.length

theorem shift_lead (ks : List Nat) (j : Nat) : shift ks j + lead j = start ks j := by
  cases j with
  | zero => rfl
  | succ j => simp only [shift, lead, Nat.add_zero]

/-- Stage records are contiguous: stage `j + 1`'s starts where stage `j`'s ends. -/
theorem shift_next (ks : List Nat) (j : Nat) : shift ks j + localW ks j = shift ks (j + 1) := by
  have h := shift_lead ks j
  show shift ks j + (lead j + ks.getD j 0 + 2) = start ks j + (ks.getD j 0 + 2)
  omega

/-! ## Readers -/

/-- Three cells from cell `q` on. -/
def cellsAt (c : Nat → F P) (q : Nat) : Ext (F P) := ⟨c q, c (q + 1), c (q + 2)⟩

/-- The E3 element at E-index `e` after cell `o`, as upstream's canonical words. -/
def eAt (c : Nat → F P) (o e : Nat) : OnBytes.E := PartState.element (cellsAt c (o + 3 * e))

/-- A stage record from its E's `f 0, f 1, …` (local indices). -/
def recOf (f : Nat → OnBytes.E) (j k : Nat) : StageC where
  bat := if j = 0 then some (f 0) else none
  gamma := List.ofFn fun i : Fin k => f (lead j + i.val)
  eps := f (lead j + k)
  theta := f (lead j + k + 1)

/-- **Stage `j`'s declared coins**, read from the declC cells (spec function). -/
def stageAt (L : Layout) (c : Nat → F P) (j : Nat) : StageC :=
  recOf (fun e => eAt c L.base (shift L.ks j + e)) j (L.ks.getD j 0)

/-- Stage `j`'s drawn coins, read from the stage's own drawn-coin cells (local layout:
`x_bat` first for stage 0, then `γ`s, `ε`, `θ`). -/
def drawnAt (ks : List Nat) (d : Nat → F P) (j : Nat) : StageC :=
  recOf (fun e => eAt d 0 e) j (ks.getD j 0)

/-! ## Injectivity -/

/-- Upstream's canonical words determine the three cells. -/
theorem element_inj {x y : Ext (F P)} (h : PartState.element x = PartState.element y) :
    x = y := by
  have h1 : toE x = toE y := by
    rw [← PartState.element_read x, ← PartState.element_read y, h]
  cases x with
  | mk a b c =>
    cases y with
    | mk a' b' c' =>
      unfold toE at h1
      injection h1 with h0 h1 h2
      subst h0 h1 h2
      rfl

/-- A record determines every E it reads. -/
theorem recOf_inj {f g : Nat → OnBytes.E} {j k : Nat} (h : recOf f j k = recOf g j k) :
    ∀ e, e < lead j + k + 2 → f e = g e := by
  intro e he
  have hg : List.ofFn (fun i : Fin k => f (lead j + i.val)) =
      List.ofFn (fun i : Fin k => g (lead j + i.val)) := congrArg StageC.gamma h
  have hε : f (lead j + k) = g (lead j + k) := congrArg StageC.eps h
  have hθ : f (lead j + k + 1) = g (lead j + k + 1) := congrArg StageC.theta h
  rcases Nat.lt_or_ge e (lead j) with hl | hl
  · cases j with
    | zero =>
      have he0 : e = 0 := by simp only [lead] at hl; omega
      subst he0
      have hb : some (f 0) = some (g 0) := by
        have := congrArg StageC.bat h
        simpa [recOf] using this
      simpa using hb
    | succ j' => simp only [lead] at hl; omega
  · obtain ⟨i, rfl⟩ : ∃ i, e = lead j + i := ⟨e - lead j, by omega⟩
    rcases Nat.lt_or_ge i k with hi | hi
    · have hl := congrArg (fun l : List OnBytes.E => l[i]?) hg
      first
        | exact congrFun (List.ofFn_inj.mp hg) ⟨i, hi⟩
        | simpa [hi] using hl
    · rcases (show i = k ∨ i = k + 1 by omega) with rfl | rfl
      · exact hε
      · exact hθ

/-- **`stageAt` is injective on the fields Prox reads**: equal stage-`j` reads give equal cells
at every E of stage `j`'s record. -/
theorem stageAt_inj {L : Layout} {c c' : Nat → F P} {j : Nat}
    (h : stageAt L c j = stageAt L c' j) :
    ∀ e, e < localW L.ks j →
      cellsAt c (L.base + 3 * (shift L.ks j + e)) = cellsAt c' (L.base + 3 * (shift L.ks j + e)) :=
  fun e he => element_inj (recOf_inj h e he)

/-- All stages: equal declared stage coins give equal cells on the whole block. -/
theorem stageAt_inj_all {L : Layout} {c c' : Nat → F P}
    (h : ∀ j, stageAt L c j = stageAt L c' j) (j e : Nat) (he : e < localW L.ks j) :
    cellsAt c (L.base + 3 * (shift L.ks j + e)) = cellsAt c' (L.base + 3 * (shift L.ks j + e)) :=
  stageAt_inj (h j) e he

/-! ## Equal cells give equal records -/

theorem recOf_congr {f g : Nat → OnBytes.E} {j k : Nat}
    (h : ∀ e, e < lead j + k + 2 → f e = g e) : recOf f j k = recOf g j k := by
  have hg : List.ofFn (fun i : Fin k => f (lead j + i.val)) =
      List.ofFn (fun i : Fin k => g (lead j + i.val)) :=
    congrArg List.ofFn (funext fun i => h _ (by have := i.isLt; omega))
  unfold recOf
  rw [h 0 (by omega), hg, h (lead j + k) (by omega), h (lead j + k + 1) (by omega)]

theorem eAt_congr {d c : Nat → F P} {o s w e : Nat}
    (h : ∀ q, q < 3 * w → d q = c (o + 3 * s + q)) (he : e < w) :
    eAt d 0 e = eAt c o (s + e) := by
  have h0 := h (3 * e) (by omega)
  have h1 := h (3 * e + 1) (by omega)
  have h2 := h (3 * e + 2) (by omega)
  have e0 : o + 3 * (s + e) = o + 3 * s + 3 * e := by omega
  unfold eAt cellsAt
  rw [e0, Nat.zero_add, h0, h1, h2, Nat.add_assoc (o + 3 * s) (3 * e) 1,
    Nat.add_assoc (o + 3 * s) (3 * e) 2]

/-- **Drawn = declared by cells**: if the stage's drawn-coin cells equal the declC cells at the
plan-fixed offsets (`L.base + 3 * shift L.ks j + q`), the drawn record is `stageAt`. -/
theorem drawn_eq_stageAt {L : Layout} {d c : Nat → F P} {j : Nat}
    (h : ∀ q, q < 3 * localW L.ks j → d q = c (L.base + 3 * shift L.ks j + q)) :
    drawnAt L.ks d j = stageAt L c j := by
  unfold drawnAt stageAt
  exact recOf_congr fun e he => eAt_congr h he

end FlashVerify.Lane.Prox.K12Coins
