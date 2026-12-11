import FlashVerify.Lane.Enc.K2ChunkSeq
import FlashVerify.Arm.Step

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 1C: the split K2 block with the chain carry (SW-DUTY step 1, ruling (c))

`K2ChunkSeq.seq` with the chain carry beside the block state (`docs/lane-notes/SW-DUTY.md`
sections 2, 5, 7 and 8). The local state is `St S × ChainCarry × OpenPlan`: the block state, the
carry, and the slot plan position 0 fixed (empty before position 0 and after the close).

* position `0` (**rounds**): Head's `readRounds` on the carry, as in `Arm.armStepB`; it fixes the
  slot plan `slotPlan X cr.roots b.rounds (vs.map (·.drawn)) w.rounds` (one slot per owed column,
  group-major: each group's `m` positions in a row), checks it has `lay.length * m` slots and keeps
  it; `pre s, cr` goes to `opened s vs [], cr', plan`;
* positions `1 … m` (**one opening position each**, position `1 + i`): the position's leaves (one
  per group of `lay`) pass `slotOK` against the plan's slots `g * m + i` (its own slice of the
  openings), and its cells read back by `lay` (`colOf`) ARE those leaves' columns; the cells are
  appended (`posOK`);
* the close `m + 1`: upstream's `blockStep` on `colsOf lay acc`, the carry kept, the plan dropped.

The witness at every position is `BlockWit × List (F P)`: position `0` reads the `BlockWit`'s
rounds, position `1 + i` its leaves and the cells.

`blockC_of_run`: a whole run is `Arm.armStepB` at block `k` on `blockWitOf lay m ws` (position 0's
rounds, the positions' leaves in plan order). No hypothesis ties cells to leaves: each position
checks its own leaves and its cells are their columns, so `colsOf lay acc` is the columns of the
checked leaves (`cols_eq`), and the per-position `slotOK` facts recompose to `armStepB`'s single
`opensOK` (`opensOK_of_positions`, via `forall₂_grid` and `opensOK_of_forall₂`).
-/

namespace FlashVerify.Lane.Enc.K2ChunkSeqC

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Lane.Enc.K2ChunkSeq

variable {S Cl : Type}

/-- The slot plan position 0 fixes and the opening positions read. -/
abbrev OpenPlan : Type := List FlashVerify.Arm.Slot

/-! ### Group-major grids -/

/-- A list of `G` groups of `m` entries each, group by group: entry `(g, i)` is `f g i`. -/
def grid {β : Type} (G m : ℕ) (f : ℕ → ℕ → β) : List β :=
  (List.range G).flatMap fun g => (List.range m).map fun i => f g i

/-- Indexing a `flatMap` whose pieces all have length `m`. -/
theorem getElem?_flatMap_unif {α β : Type} (f : α → List β) (m : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = m) → ∀ (g i : ℕ), i < m →
      (l.flatMap f)[g * m + i]? = l[g]?.bind fun a => (f a)[i]?
  | [], _, _, _, _ => by simp
  | a :: l, hl, 0, i, hi => by
    have ha : i < (f a).length := by rw [hl a (by simp)]; exact hi
    show ((a :: l).flatMap f)[0 * m + i]? = (f a)[i]?
    rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_append_left ha]
  | a :: l, hl, g + 1, i, hi => by
    have ha : (f a).length = m := hl a (by simp)
    have hle : (f a).length ≤ (g + 1) * m + i := by rw [ha, Nat.add_one_mul]; omega
    rw [List.flatMap_cons, List.getElem?_append_right hle, ha,
      show (g + 1) * m + i - m = g * m + i by rw [Nat.add_one_mul]; omega]
    exact getElem?_flatMap_unif f m l (fun x hx => hl x (by simp [hx])) g i hi

/-- The length of a `flatMap` whose pieces all have length `m`. -/
theorem length_flatMap_unif {α β : Type} (f : α → List β) (m : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = m) → (l.flatMap f).length = l.length * m
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.flatMap_cons, List.length_append, hl a (by simp),
      length_flatMap_unif f m l (fun x hx => hl x (by simp [hx])), List.length_cons,
      Nat.add_one_mul]
    exact Nat.add_comm _ _

theorem length_grid {β : Type} (G m : ℕ) (f : ℕ → ℕ → β) : (grid G m f).length = G * m := by
  unfold grid
  rw [length_flatMap_unif (fun g => (List.range m).map fun i => f g i) m (List.range G)
    (fun _ _ => by simp), List.length_range]

theorem getElem?_grid {β : Type} (G m : ℕ) (f : ℕ → ℕ → β) {g i : ℕ} (hg : g < G) (hi : i < m) :
    (grid G m f)[g * m + i]? = some (f g i) := by
  unfold grid
  rw [getElem?_flatMap_unif (fun g => (List.range m).map fun i => f g i) m (List.range G)
    (fun _ _ => by simp) g i hi]
  simp only [List.getElem?_range hg, List.getElem?_range hi, List.getElem?_map, Option.bind_some,
    Option.map_some]

/-- Two lists of `G * m` entries agreeing at every `(g, i)` are equal. -/
theorem ext_grid {β : Type} {G m : ℕ} {l₁ l₂ : List β} (h₁ : l₁.length = G * m)
    (h₂ : l₂.length = G * m) (h : ∀ g i, g < G → i < m → l₁[g * m + i]? = l₂[g * m + i]?) :
    l₁ = l₂ := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < G * m
  · have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [← Nat.div_add_mod' n m]
    exact h _ _ ((Nat.div_lt_iff_lt_mul hm).mpr hn) (Nat.mod_lt n hm)
  · have e₁ : l₁[n]? = none := List.getElem?_eq_none (by rw [h₁]; exact Nat.not_lt.mp hn)
    have e₂ : l₂[n]? = none := List.getElem?_eq_none (by rw [h₂]; exact Nat.not_lt.mp hn)
    rw [e₁, e₂]

/-- `Forall₂` from equal lengths and the relation at every common index. -/
theorem forall₂_of_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ (n : Nat) a c, l₁[n]? = some a → l₂[n]? = some c → R a c) → List.Forall₂ R l₁ l₂
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, [], hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | a :: l₁, c :: l₂, hl, H =>
    List.Forall₂.cons (H 0 a c rfl rfl)
      (forall₂_of_getElem? (l₁ := l₁) (l₂ := l₂) (by simp only [List.length_cons] at hl; omega)
        fun n x y hx hy => H (n + 1) x y hx hy)

/-- **Recomposition, the grid step** (SW-DUTY section 8): a group-major plan `P` of `G * m`
entries, and for every position `i` and group `g` the relation between the plan's entry `g * m + i`
and the entry `f g i` that position `i` checked, give `Forall₂` over the whole plan and the whole
grid of checked entries. -/
theorem forall₂_grid {α β : Type} {R : α → β → Prop} {G m : ℕ} {P : List α}
    {f : ℕ → ℕ → β} (hP : P.length = G * m)
    (h : ∀ g i, g < G → i < m → ∃ p, P[g * m + i]? = some p ∧ R p (f g i)) :
    List.Forall₂ R P (grid G m f) := by
  refine forall₂_of_getElem? (by rw [hP, length_grid]) fun n a c ha hc => ?_
  by_cases hn : n < G * m
  · have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hg : n / m < G := (Nat.div_lt_iff_lt_mul hm).mpr hn
    have hi : n % m < m := Nat.mod_lt n hm
    rw [← Nat.div_add_mod' n m] at ha hc
    obtain ⟨p, hp, hr⟩ := h _ _ hg hi
    rw [getElem?_grid G m f hg hi] at hc
    rw [hp] at ha
    cases ha
    cases hc
    exact hr
  · have e : P[n]? = none := List.getElem?_eq_none (by rw [hP]; exact Nat.not_lt.mp hn)
    rw [e] at ha
    cases ha

/-- **Recomposition, the length step**: `Forall₂` of `slotOK` over the plan is `opensOK` (the
converse of `Arm.opensOK_spec`; the length fact is `Forall₂`'s). -/
theorem opensOK_of_forall₂ {X : FlashVerify.Arm.BCtx} {roots : List ByteArray}
    {ds : List Fmt.DeclaredRound} {drs : List Fmt.Drawn} {wr : List (List Fmt.ItemValue × ℕ)}
    {ls : List OpenedLeaf}
    (h : List.Forall₂ (fun p l => FlashVerify.Arm.slotOK X p l = true)
      (FlashVerify.Arm.slotPlan X roots ds drs wr) ls) :
    FlashVerify.Arm.opensOK X roots ds drs wr ls = true := by
  have key : ∀ {pl : OpenPlan} {ls : List OpenedLeaf},
      List.Forall₂ (fun p l => FlashVerify.Arm.slotOK X p l = true) pl ls →
        ls.length = pl.length ∧ ∀ q ∈ pl.zip ls, FlashVerify.Arm.slotOK X q.1 q.2 = true := by
    intro pl ls h
    induction h with
    | nil => exact ⟨rfl, fun _ hq => by simp at hq⟩
    | cons hab _ ih =>
      obtain ⟨hlen, hall⟩ := ih
      refine ⟨by simp [hlen], fun q hq => ?_⟩
      rw [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hab
      · exact hall q hq
  obtain ⟨hlen, hall⟩ := key h
  simp only [FlashVerify.Arm.opensOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨hlen, hall⟩

/-! ### What an opening position checks -/

/-- The leaf a position gives for a group it does not supply (the checks then fail or bind it). -/
def noLeaf : OpenedLeaf := ⟨0, 0, [], ByteArray.empty, []⟩

/-- **Position `1 + i`'s check** (its own slice of the openings): its cells read back by `lay` are
exactly the columns of its leaves (`ls.getD g`, one per group `g` of `lay`), and each of those
leaves passes `slotOK` against the plan's slot `g * m + i`. -/
def posOK (X : FlashVerify.Arm.BCtx) (lay : List Slot) (m i : ℕ) (pl : OpenPlan)
    (ls : List OpenedLeaf) (c : List (F P)) : Bool :=
  decide ((lay.map fun sl => colOf sl c) =
      (List.range lay.length).map fun g => FlashVerify.Arm.colOfLeaf (ls.getD g noLeaf)) &&
    (List.range lay.length).all fun g =>
      (pl[g * m + i]?).any fun p => FlashVerify.Arm.slotOK X p (ls.getD g noLeaf)

theorem posOK_spec {X : FlashVerify.Arm.BCtx} {lay : List Slot} {m i : ℕ} {pl : OpenPlan}
    {ls : List OpenedLeaf} {c : List (F P)} (h : posOK X lay m i pl ls c = true) :
    (lay.map fun sl => colOf sl c) =
        (List.range lay.length).map (fun g => FlashVerify.Arm.colOfLeaf (ls.getD g noLeaf)) ∧
      ∀ g < lay.length, ∃ p, pl[g * m + i]? = some p ∧
        FlashVerify.Arm.slotOK X p (ls.getD g noLeaf) = true := by
  simp only [posOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun g hg => ?_⟩
  have h2 := h.2 g hg
  cases hp : pl[g * m + i]? with
  | none => rw [hp] at h2; simp at h2
  | some p => rw [hp] at h2; exact ⟨p, rfl, h2⟩

/-- One group's column, from a position's cell check. -/
theorem cell_at {lay : List Slot} {c : List (F P)} {ls : List OpenedLeaf}
    (h : (lay.map fun sl => colOf sl c) =
      (List.range lay.length).map fun g => FlashVerify.Arm.colOfLeaf (ls.getD g noLeaf))
    {g : ℕ} (hg : g < lay.length) :
    colOf lay[g] c = FlashVerify.Arm.colOfLeaf (ls.getD g noLeaf) := by
  have h' := congrArg (fun l : List OpenedColumn => l[g]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hg, List.getElem?_range hg,
    Option.map_some, Option.some.injEq] at h'
  exact h'

/-- The cells of positions `1 … m`, in order. -/
def cellsAt (ws : ℕ → BlockWit × List (F P)) (m : ℕ) : List (List (F P)) :=
  (List.range m).map fun i => (ws (1 + i)).2

/-- The leaves of positions `1 … m` in plan order (group-major): group `g`'s leaf at position
`1 + i` is entry `g * m + i`. -/
def leavesOf (G m : ℕ) (ws : ℕ → BlockWit × List (F P)) : List OpenedLeaf :=
  grid G m fun g i => ((ws (1 + i)).1.leaves).getD g noLeaf

/-- The block witness a run hands `Arm.armStepB`: position 0's rounds, the positions' leaves. -/
def blockWitOf (lay : List Slot) (m : ℕ) (ws : ℕ → BlockWit × List (F P)) : BlockWit :=
  ⟨(ws 0).1.rounds, leavesOf lay.length m ws⟩

/-- **The cells are the checked leaves' columns, by construction**: if every position's cells read
back to its leaves' columns, the close's `colsOf lay acc` is the columns of `leavesOf`. -/
theorem cols_eq (lay : List Slot) (m : ℕ) (ws : ℕ → BlockWit × List (F P))
    (hcell : ∀ i < m, (lay.map fun sl => colOf sl (ws (1 + i)).2) =
      (List.range lay.length).map fun g =>
        FlashVerify.Arm.colOfLeaf (((ws (1 + i)).1.leaves).getD g noLeaf)) :
    colsOf lay (cellsAt ws m) = (leavesOf lay.length m ws).map FlashVerify.Arm.colOfLeaf := by
  refine ext_grid (G := lay.length) (m := m) ?_ ?_ fun g i hg hi => ?_
  · exact length_flatMap_unif (fun sl => (cellsAt ws m).map (colOf sl)) m lay
      (fun _ _ => by simp [cellsAt])
  · rw [List.length_map]
    exact length_grid _ _ _
  · have hC := getElem?_flatMap_unif (fun sl => (cellsAt ws m).map (colOf sl)) m lay
      (fun _ _ => by simp [cellsAt]) g i hi
    rw [List.getElem?_eq_getElem hg, Option.bind_some] at hC
    simp only [cellsAt, List.getElem?_map, List.getElem?_range hi, Option.map_some] at hC
    have hC' : (colsOf lay (cellsAt ws m))[g * m + i]? = some (colOf lay[g] (ws (1 + i)).2) := hC
    have hL : ((leavesOf lay.length m ws).map FlashVerify.Arm.colOfLeaf)[g * m + i]? =
        some (FlashVerify.Arm.colOfLeaf (((ws (1 + i)).1.leaves).getD g noLeaf)) := by
      rw [List.getElem?_map]
      unfold leavesOf
      rw [getElem?_grid _ _ _ hg hi, Option.map_some]
    rw [hC', hL, cell_at (hcell i hi) hg]

/-- **The recomposition** (SW-DUTY section 8): the plan has `lay.length * m` slots, and every
opening position `1 + i` passed `posOK` on the plan; then `armStepB`'s single `opensOK` holds over
all the positions' leaves in plan order. -/
theorem opensOK_of_positions {X : FlashVerify.Arm.BCtx} {roots : List ByteArray}
    {ds : List Fmt.DeclaredRound} {drs : List Fmt.Drawn} {wr : List (List Fmt.ItemValue × ℕ)}
    {lay : List Slot} {m : ℕ} {ws : ℕ → BlockWit × List (F P)}
    (hlen : (FlashVerify.Arm.slotPlan X roots ds drs wr).length = lay.length * m)
    (hpos : ∀ i < m, posOK X lay m i (FlashVerify.Arm.slotPlan X roots ds drs wr)
      (ws (1 + i)).1.leaves (ws (1 + i)).2 = true) :
    FlashVerify.Arm.opensOK X roots ds drs wr (leavesOf lay.length m ws) = true := by
  have hf : List.Forall₂ (fun p l => FlashVerify.Arm.slotOK X p l = true)
      (FlashVerify.Arm.slotPlan X roots ds drs wr) (leavesOf lay.length m ws) :=
    forall₂_grid hlen fun g i hg hi => (posOK_spec (hpos i hi)).2 g hg
  exact opensOK_of_forall₂ hf

/-- Splitting off the first cells of a run of positions. -/
theorem cells_succ (ws : ℕ → BlockWit × List (F P)) (k n : ℕ) (acc : List (List (F P))) :
    acc ++ [(ws k).2] ++ (List.range n).map (fun i => (ws (k + 1 + i)).2) =
      acc ++ (List.range (n + 1)).map fun i => (ws (k + i)).2 := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc]
  simp only [Nat.add_zero, List.singleton_append, Function.comp_def, Nat.succ_eq_add_one]
  rw [show (fun i => (ws (k + 1 + i)).2) = (fun x => (ws (k + (x + 1))).2) from
    funext fun i => by rw [Nat.add_assoc, Nat.add_comm 1 i]]

/-! ### The sequence -/

/-- Position 0's step: the carry reads the block's rounds (`readRounds`), as in `Arm.armStepB`;
the slot plan is fixed from the rounds and kept, and must have `lay.length * m` slots. -/
def step0 (X : FlashVerify.Arm.BCtx) (lab : ℕ) (b : Block S Cl) (lay : List Slot) (m : ℕ) :
    St S → ChainCarry → BlockWit → Option (St S × ChainCarry × OpenPlan)
  | .pre s, cr, w =>
    match FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds w.rounds with
    | none => none
    | some (vs, cr') =>
      if (FlashVerify.Arm.slotPlan X cr.roots b.rounds (vs.map (·.drawn)) w.rounds).length =
          lay.length * m then
        some (.opened s vs [], cr',
          FlashVerify.Arm.slotPlan X cr.roots b.rounds (vs.map (·.drawn)) w.rounds)
      else none
  | _, _, _ => none

/-- An opening position's step (position `1 + i`): `posOK`, then its cells are appended. -/
def stepMid (X : FlashVerify.Arm.BCtx) (lay : List Slot) (m i : ℕ) :
    St S × ChainCarry × OpenPlan → BlockWit × List (F P) → Option (St S × ChainCarry × OpenPlan)
  | (.opened s rs acc, cr, pl), w =>
    if posOK X lay m i pl w.1.leaves w.2 then some (.opened s rs (acc ++ [w.2]), cr, pl) else none
  | _, _ => none

/-- The close: the block's words below the prime (`Arm.wordsOK` on the rounds and the gathered
columns, as `Arm.armStepB` asks), then upstream's block step on the gathered columns; the carry
kept, the plan dropped.

**Layer.** `wordsOK` is checked BY THIS SPEC. ~~No circuit concludes it yet: `CloseG.sound`
concludes `blockStep` only.~~ **Struck (ruling 173, enc/row2-wordsok):** `CloseG.sound` now concludes
`wordsOK` for **`K2ChunkSeq.seq`**, whose close checks it too; that is the spec the chunk family runs.
**This sequence `seqC` has no consumer** (register row "`seqC` has no consumer", DEAD CODE), so a run
of THIS spec is tied to no circuit, and it must never be read as discharging `wordsOK`. -/
def stepClose (ft : ℕ) (b : Block S Cl) (lay : List Slot) :
    St S × ChainCarry × OpenPlan → Option (St S × ChainCarry × OpenPlan)
  | (.opened s rs acc, cr, _) =>
    if FlashVerify.Arm.wordsOK rs (colsOf lay acc) then
      (blockStep ft b s (rs, colsOf lay acc)).map fun t => (St.post t, cr, ([] : OpenPlan))
    else none
  | _ => none

/-- The step of the split block with the carry. -/
def stepC (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m : ℕ) (X : FlashVerify.Arm.BCtx)
    (lab : ℕ) (k : ℕ) (x : St S × ChainCarry × OpenPlan) (w : BlockWit × List (F P)) :
    Option (St S × ChainCarry × OpenPlan) :=
  if k = 0 then step0 X lab b lay m x.1 x.2.1 w.1
  else if k ≤ m then stepMid X lay m (k - 1) x w
  else if k = m + 1 then stepClose ft b lay x
  else none

/-- **The block split by opening positions, with the chain carry**: rounds (reading the carry,
fixing the plan), `m` opening positions (each checking its own openings), close. -/
def seqC (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m : ℕ) (X : FlashVerify.Arm.BCtx)
    (lab : ℕ) : SeqSpec where
  σ := St S × ChainCarry × OpenPlan
  ω _ := BlockWit × List (F P)
  step := stepC ft b lay m X lab
  len := m + 2
  inh _ := ⟨(BlockWit.mk [] [], [])⟩

/-- One step is a run of length one. -/
theorem runFrom_one (Q : SeqSpec) (ws : ∀ j, Q.ω j) (k : ℕ) (x : Q.σ) :
    Q.runFrom ws k 1 x = Q.step k x (ws k) := by
  show (Q.step k x (ws k)).bind (Q.runFrom ws (k + 1) 0) = _
  cases Q.step k x (ws k) <;> rfl

variable (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m : ℕ) (X : FlashVerify.Arm.BCtx) (lab : ℕ)

theorem len_seqC : (seqC ft b lay m X lab).len = m + 2 := rfl

/-- **Position 0** is `step0` on the state and the carry. -/
theorem step_zeroC (st : St S) (cr : ChainCarry) (pl : OpenPlan) (w : BlockWit × List (F P)) :
    (seqC ft b lay m X lab).step 0 (st, cr, pl) w = step0 X lab b lay m st cr w.1 := by
  show stepC ft b lay m X lab 0 (st, cr, pl) w = _
  unfold stepC
  exact if_pos rfl

/-- Position 0 taken apart: from `pre s`, the carry read the rounds, the plan is the rounds' slot
plan with `lay.length * m` slots, and the state is `opened s vs []`. -/
theorem step0_inv {s : S} {st' : St S} {cr cr' : ChainCarry} {pl : OpenPlan} {w : BlockWit}
    (h : step0 X lab b lay m (.pre s) cr w = some (st', cr', pl)) :
    ∃ vs, FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds w.rounds = some (vs, cr') ∧
      pl = FlashVerify.Arm.slotPlan X cr.roots b.rounds (vs.map (·.drawn)) w.rounds ∧
      pl.length = lay.length * m ∧ st' = .opened s vs [] := by
  simp only [step0] at h
  cases hr : FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds w.rounds with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨vs, c₁⟩ := p
    simp only [hr] at h
    split at h
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      -- `cases hr : readRounds …` also generalized the goal's `readRounds …` to `some (vs, c₁)`,
      -- so the first conjunct is closed by `rfl`, not `hr`.
      exact ⟨vs, rfl, rfl, hl, rfl⟩
    · cases h

/-- Position 0, the honest direction. -/
theorem step0_of {s : S} {cr cr' : ChainCarry} {w : BlockWit} {vs : List Fmt.RoundView}
    (hr : FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds w.rounds = some (vs, cr'))
    (hl : (FlashVerify.Arm.slotPlan X cr.roots b.rounds (vs.map (·.drawn)) w.rounds).length =
      lay.length * m) :
    step0 X lab b lay m (.pre s) cr w = some (.opened s vs [], cr',
      FlashVerify.Arm.slotPlan X cr.roots b.rounds (vs.map (·.drawn)) w.rounds) := by
  simp only [step0, hr, if_pos hl]

/-- **One position step** (`1 ≤ k ≤ m`), the honest direction: if the position's leaves and cells
pass `posOK`, its cells are appended, the carry and the plan kept. -/
theorem step_midC {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ m) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P))) (cr : ChainCarry) (pl : OpenPlan) (w : BlockWit × List (F P))
    (hp : posOK X lay m (k - 1) pl w.1.leaves w.2 = true) :
    (seqC ft b lay m X lab).step k (St.opened s rs acc, cr, pl) w =
      some (St.opened s rs (acc ++ [w.2]), cr, pl) := by
  show stepC ft b lay m X lab k (St.opened s rs acc, cr, pl) w = _
  unfold stepC
  rw [if_neg (by omega : k ≠ 0), if_pos h2]
  simp only [stepMid, if_pos hp]

/-- A position step from an opened state: the cells appended, the carry and plan kept, and the
position passed `posOK`. -/
theorem step_midC_opened {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m) {s : S} {rs : List Fmt.RoundView}
    {acc : List (List (F P))} {cr : ChainCarry} {pl : OpenPlan} {w : BlockWit × List (F P)}
    {y : St S × ChainCarry × OpenPlan}
    (h : (seqC ft b lay m X lab).step k (St.opened s rs acc, cr, pl) w = some y) :
    y = (St.opened s rs (acc ++ [w.2]), cr, pl) ∧ posOK X lay m (k - 1) pl w.1.leaves w.2 = true := by
  change stepC ft b lay m X lab k (St.opened s rs acc, cr, pl) w = some y at h
  unfold stepC at h
  rw [if_neg (by omega : k ≠ 0), if_pos hk2] at h
  simp only [stepMid] at h
  split at h
  · rename_i hp
    exact ⟨(Option.some.inj h).symm, hp⟩
  · cases h

/-- At a position step only an opened state goes on; carry and plan kept, `posOK` passed. -/
theorem step_midC_inv {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m) {st st' : St S} {cr cr' : ChainCarry}
    {pl pl' : OpenPlan} {w : BlockWit × List (F P)}
    (h : (seqC ft b lay m X lab).step k (st, cr, pl) w = some (st', cr', pl')) :
    ∃ s rs acc, st = .opened s rs acc ∧ st' = .opened s rs (acc ++ [w.2]) ∧ cr' = cr ∧
      pl' = pl ∧ posOK X lay m (k - 1) pl w.1.leaves w.2 = true := by
  cases st with
  | opened s rs acc =>
    obtain ⟨hy, hp⟩ := step_midC_opened ft b lay m X lab hk1 hk2 h
    simp only [Prod.mk.injEq] at hy
    exact ⟨s, rs, acc, rfl, hy.1, hy.2.1, hy.2.2, hp⟩
  | pre s =>
    change stepC ft b lay m X lab k (St.pre s, cr, pl) w = _ at h
    unfold stepC at h
    rw [if_neg (by omega : k ≠ 0), if_pos hk2,
      show stepMid X lay m (k - 1) (St.pre s, cr, pl) w = none from rfl] at h
    cases h
  | post s =>
    change stepC ft b lay m X lab k (St.post s, cr, pl) w = _ at h
    unfold stepC at h
    rw [if_neg (by omega : k ≠ 0), if_pos hk2,
      show stepMid X lay m (k - 1) (St.post s, cr, pl) w = none from rfl] at h
    cases h

/-- **The close** (`k = m + 1`): the words test, then upstream's block step on the gathered
columns, the carry kept, the plan dropped. -/
theorem step_closeC {k : ℕ} (hk : k = m + 1) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P))) (cr : ChainCarry) (pl : OpenPlan) (w : BlockWit × List (F P)) :
    (seqC ft b lay m X lab).step k (St.opened s rs acc, cr, pl) w =
      if FlashVerify.Arm.wordsOK rs (colsOf lay acc) then
        (blockStep ft b s (rs, colsOf lay acc)).map fun t => (St.post t, cr, ([] : OpenPlan))
      else none := by
  show stepC ft b lay m X lab k (St.opened s rs acc, cr, pl) w = _
  unfold stepC
  rw [if_neg (by omega : k ≠ 0), if_neg (by omega : ¬ k ≤ m), if_pos hk]
  rfl

/-- **A run over positions `k … k + n − 1`** (all opening positions) appends their cells, keeps the
carry and the plan, and every one of them passed `posOK`. -/
theorem run_midC_inv (ws : ℕ → BlockWit × List (F P)) (s : S) (rs : List Fmt.RoundView)
    (cr : ChainCarry) (pl : OpenPlan) :
    ∀ (n k : ℕ) (acc : List (List (F P))) (x : St S × ChainCarry × OpenPlan), 1 ≤ k →
      k + n ≤ m + 1 →
      (seqC ft b lay m X lab).runFrom ws k n (St.opened s rs acc, cr, pl) = some x →
      x = (St.opened s rs (acc ++ (List.range n).map fun i => (ws (k + i)).2), cr, pl) ∧
        ∀ i < n, posOK X lay m (k + i - 1) pl (ws (k + i)).1.leaves (ws (k + i)).2 = true
  | 0, k, acc, x, _, _, h => by
    have h' : some (St.opened s rs acc, cr, pl) = some x := h
    refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [List.range_zero, List.map_nil, List.append_nil]
    exact (Option.some.inj h').symm
  | n + 1, k, acc, x, h1, h2, h => by
    change ((seqC ft b lay m X lab).step k (St.opened s rs acc, cr, pl) (ws k)).bind
      ((seqC ft b lay m X lab).runFrom ws (k + 1) n) = some x at h
    cases h0 : (seqC ft b lay m X lab).step k (St.opened s rs acc, cr, pl) (ws k) with
    | none => simp [h0] at h
    | some y =>
      rw [h0, Option.bind_some] at h
      obtain ⟨rfl, hp⟩ := step_midC_opened ft b lay m X lab h1 (by omega) h0
      obtain ⟨hx, hall⟩ :=
        run_midC_inv ws s rs cr pl n (k + 1) (acc ++ [(ws k).2]) x (by omega) (by omega) h
      refine ⟨by rw [hx, cells_succ], fun i hi => ?_⟩
      rcases i with _ | i
      · exact hp
      · rw [show k + (i + 1) = k + 1 + i by omega]
        exact hall i (by omega)

/-- **Rows ⇒ the arm's step** (SW-DUTY step 1, ruling (c)): a whole run of the split block with
the carry, from `(pre s, cr, _)` to `(post s', cr', _)`, is `Arm.armStepB` at block `k`
(`bs[k]? = some b`) on `blockWitOf lay m ws`: position 0's rounds and the opening positions'
leaves in plan order. No hypothesis ties the cells to the leaves.

**`wordsOK` (`armStepB`'s 7th conjunct) comes from the SPEC, not from a circuit**: `stepClose`
checks it, so a run carries it. ~~No circuit concludes it yet.~~ **Struck (ruling 173):** the close
gadget concludes it for `K2ChunkSeq.seq`, not for `seqC`; `seqC` has no consumer (register row,
DEAD CODE), so this theorem is tied to no circuit. -/
theorem blockC_of_run {bs : List (Block S Cl)} {k : ℕ} (hb : bs[k]? = some b) {s s' : S}
    {cr cr' : ChainCarry} {pl pl' : OpenPlan} (ws : ℕ → BlockWit × List (F P))
    (hw : (seqC ft b lay m X lab).runFrom ws 0 (m + 2) (St.pre s, cr, pl) =
      some (St.post s', cr', pl')) :
    FlashVerify.Arm.armStepB X lab ft bs k (s, cr) (blockWitOf lay m ws) = some (s', cr') := by
  rw [show m + 2 = 1 + (m + 1) by omega, SeqSpec.runFrom_add, show (0 : ℕ) + 1 = 1 from rfl,
    runFrom_one] at hw
  -- Case on the step at the spec's state type `(seqC …).σ` (as in `run_midC_inv`), not on `step0`:
  -- `step0`'s `Option (St S × …)` does not match `hw`'s `Option.bind` at `σ` up to instances.
  cases h0' : (seqC ft b lay m X lab).step 0 (St.pre s, cr, pl) (ws 0) with
  | none => simp [h0'] at hw
  | some y =>
    rw [h0', Option.bind_some] at hw
    have h0 : step0 X lab b lay m (St.pre s) cr (ws 0).1 = some y :=
      (step_zeroC ft b lay m X lab (St.pre s) cr pl (ws 0)).symm.trans h0'
    obtain ⟨st₁, c₁, pl₁⟩ := y
    obtain ⟨vs, hr, hpl, hlen, rfl⟩ := step0_inv b lay m X lab h0
    rw [SeqSpec.runFrom_add] at hw
    cases h1 : (seqC ft b lay m X lab).runFrom ws 1 m (St.opened s vs [], c₁, pl₁) with
    | none => simp [h1] at hw
    | some y =>
      obtain ⟨rfl, hall⟩ :=
        run_midC_inv ft b lay m X lab ws s vs c₁ pl₁ m 1 [] y (Nat.le_refl 1) (by omega) h1
      rw [h1, Option.bind_some, runFrom_one,
        step_closeC ft b lay m X lab (k := 1 + m) (by omega), List.nil_append] at hw
      have hpos : ∀ i < m, posOK X lay m i pl₁ (ws (1 + i)).1.leaves (ws (1 + i)).2 = true :=
        fun i hi => by
          have h := hall i hi
          rwa [Nat.add_sub_cancel_left] at h
      have hcols : colsOf lay (cellsAt ws m) =
          (leavesOf lay.length m ws).map FlashVerify.Arm.colOfLeaf :=
        cols_eq lay m ws fun i hi => (posOK_spec (hpos i hi)).1
      have hops : FlashVerify.Arm.opensOK X cr.roots b.rounds (vs.map (·.drawn)) (ws 0).1.rounds
          (leavesOf lay.length m ws) = true := by
        subst hpl
        exact opensOK_of_positions (ws := ws) hlen hpos
      change (if FlashVerify.Arm.wordsOK vs (colsOf lay (cellsAt ws m)) = true then
        (blockStep ft b s (vs, colsOf lay (cellsAt ws m))).map
          (fun t => (St.post t, c₁, ([] : OpenPlan))) else none) = some (St.post s', cr', pl') at hw
      by_cases hwo : FlashVerify.Arm.wordsOK vs (colsOf lay (cellsAt ws m)) = true
      swap
      · rw [if_neg hwo] at hw
        exact absurd hw (by simp)
      rw [if_pos hwo] at hw
      rw [hcols] at hw hwo
      cases hbs : blockStep ft b s (vs, (leavesOf lay.length m ws).map FlashVerify.Arm.colOfLeaf) with
      | none => simp [hbs] at hw
      | some s₂ =>
        rw [hbs] at hw
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, St.post.injEq] at hw
        obtain ⟨rfl, rfl, -⟩ := hw
        exact (FlashVerify.Arm.armStepB_eq_some X lab ft bs k _ _ _ _ _).mpr
          ⟨b, vs, hb, hr, hops, hwo, hbs⟩

/-- **`Runs` form.** A whole run gives `Arm.armStepB` at block `k` on some block witness. -/
theorem blockC_of_runs {bs : List (Block S Cl)} {k : ℕ} (hb : bs[k]? = some b) {s s' : S}
    {cr cr' : ChainCarry} {pl pl' : OpenPlan}
    (h : (seqC ft b lay m X lab).Runs (St.pre s, cr, pl) (St.post s', cr', pl')) :
    ∃ w, FlashVerify.Arm.armStepB X lab ft bs k (s, cr) w = some (s', cr') := by
  obtain ⟨ws, hw⟩ := h
  change (seqC ft b lay m X lab).runFrom ws 0 (m + 2 - 0) (St.pre s, cr, pl) = _ at hw
  rw [Nat.sub_zero] at hw
  exact ⟨_, blockC_of_run ft b lay m X lab hb ws hw⟩

end FlashVerify.Lane.Enc.K2ChunkSeqC
