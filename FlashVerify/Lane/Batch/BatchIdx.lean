import OnBytes.Slice.BlkCalls
import OnBytes.Slice.BlkCsRows
import OnBytes.Iop.ReqRows

/-!
# Batch indices of a link's rows: the layout, its kinds and its counts (Δ required change 2)

The rows that a proximity test batches (`Blk.beginRun`, `OnBytes/Iop/Ground.lean:1376-1388`, as
`OnBytes.Slice.runRows` by `OnBytes.Slice.beginRun_inv`) are, at a chain link `l ≥ 1`,

  carried :: olds ++ [door] ++ memberSamples ++ (generator blocks).flatten

where `carried`, `olds`, the blocks come from `switchRows` (`Cs.lean:512-521`) and `door` is the
link's equation row (`ReqRows.row`, laid by `ChainCheck.close`). This file proves

* **kinds** (`switchRows_kindsOk`, `reqRow_kind`, `form_kind`): the carried row and the old kept
  sample rows are `.plain`, generator rows `.generator`, the door row `.plain`, member sample rows
  `.sample`, all as facts of the code that builds them (no hypothesis);
* **counts in code**: `O` (old samples) is the sum of the kept members' `sampleRows.size`
  (`switchOldSamples_length`), `= Σ shape.answers` once each was admitted (`admit_fit`);
  `N` likewise over the group's members (`memberSamples_size`, `nOf_eq`); `R`, the length of each
  generator block, is `1 + Σ kept members' shape.mainRows + old.masks` (`switchGenerators_length`,
  `switchFrame_keptSum`), which is `old.rows` for the fold's output (`foldOutput_keptRows`,
  `foldOutput_masks`);
* **indices** (`Laid.*`, `link_layout`): carried at 0, old sample i at `1 + i`, door at `O + 1`,
  member sample j at `P + j`, generator (t, r) at `P + N + t·R + r`, `P = O + 2`.

The one premise not discharged here is `LaidLink`: the group's open rows at `beginRun` are exactly
the switch's rows followed by the door row (a trace of `ReqFrame.first … ChainCheck.close` through
`Blk`; a public-code fact).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.BatchIdx

open OnBytes

/-! ## 1. Row builders keep the kind -/

@[simp] theorem kind_addForm (r : Row) (o : Nat) (c : Form) : (r.addForm o c).kind = r.kind := rfl
@[simp] theorem kind_addUnit (r : Row) (o : Nat) (p : Part) (i : Nat) (e : E) :
    (r.addUnit o p i e).kind = r.kind := rfl
@[simp] theorem kind_addRun (r : Row) (o : Nat) (p : Part) (a b : Nat) (c : Coeffs) :
    (r.addRun o p a b c).kind = r.kind := rfl
@[simp] theorem kind_add (r : Row) (o : Nat) (p : Part) (v : Tensor) :
    (r.add o p v).kind = r.kind := rfl

theorem foldl_kind {α : Type} (f : Row → α → Row) (hf : ∀ r a, (f r a).kind = r.kind) :
    ∀ (l : List α) (r : Row), (l.foldl f r).kind = r.kind
  | [], _ => rfl
  | a :: l, r => by rw [List.foldl_cons, foldl_kind f hf l, hf]

theorem foldlM_kind {α : Type} (f : Row → α → Option Row)
    (hf : ∀ r a r', f r a = some r' → r'.kind = r.kind) :
    ∀ (l : List α) (r r' : Row), l.foldlM f r = some r' → r'.kind = r.kind
  | [], r, r', h => by
    rw [List.foldlM_nil] at h
    cases h
    rfl
  | a :: l, r, r', h => by
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    rw [foldlM_kind f hf l r1 r' h2, hf r a r1 h1]

theorem kind_switchAddRestE (row : Row) (g : Nat) (part : Part) (pieces : List SwitchPiece)
    (coeff : Array E) : (switchAddRestE row g part pieces coeff).kind = row.kind := by
  unfold switchAddRestE
  -- `exact` unifies `f` with `fun x _ => x`; `apply` lets it be inferred from the goal.
  apply foldl_kind
  intro _ _
  rfl

theorem kind_switchAddRestF (row : Row) (g : Nat) (part : Part) (pieces : List SwitchPiece)
    (coeff : Array F) : (switchAddRestF row g part pieces coeff).kind = row.kind := by
  unfold switchAddRestF
  -- `exact` unifies `f` with `fun x _ => x`; `apply` lets it be inferred from the goal.
  apply foldl_kind
  intro _ _
  rfl

theorem kind_switchAddKept (row : Row) (pad : List PadPlace) (anew g : Nat) (restPart : Part)
    (places : SwitchPlaces) (oldPadAt : Nat) (c : Form) :
    (switchAddKept row pad anew g restPart places oldPadAt c).kind = row.kind := by
  unfold switchAddKept
  apply foldl_kind
  intro _ _
  rfl

theorem kind_addKept (W : SwitchFrame) (row : Row) (k : KeptPlace) (c : Form) :
    (W.addKept row k c).kind = row.kind := by
  unfold SwitchFrame.addKept
  exact kind_switchAddKept _ _ _ _ _ _ _ _

/-! ## 2. Generic `Option` list lemmas -/

theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → l'.length = l.length
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | x :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_length f l bs hbs]

theorem mapM_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h, y, hy => by
    rw [List.mapM_nil] at h
    cases h
    cases hy
  | x :: l, l', h, y, hy => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., hb⟩
    · obtain ⟨z, hz, hfz⟩ := mapM_mem f l bs hbs y hy
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

theorem mapM_sum {α β : Type} (f : α → Option β) (w : α → Nat) (v : β → Nat)
    (hf : ∀ x y, f x = some y → v y = w x) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → (l'.map v).sum = (l.map w).sum
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | x :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp only [List.map_cons, List.sum_cons, hf x b hb, mapM_sum f w v hf l bs hbs]

/-- A fold that pushes one element per step: the first component grows by `w a` per element. -/
theorem foldl_len {α β : Type} (step : List α × Nat → β → List α × Nat) (w : β → Nat)
    (hs : ∀ s b, (step s b).1.length = s.1.length + w b) :
    ∀ (l : List β) (s : List α × Nat), (l.foldl step s).1.length = s.1.length + (l.map w).sum
  | [], s => by simp
  | b :: l, s => by
    rw [List.foldl_cons, foldl_len step w hs l, hs, List.map_cons, List.sum_cons]
    omega

theorem foldl_inv {σ β : Type} (P : σ → Prop) (step : σ → β → σ) (hs : ∀ s b, P s → P (step s b)) :
    ∀ (l : List β) (s : σ), P s → P (l.foldl step s)
  | [], _, h => h
  | b :: l, s, h => by
    rw [List.foldl_cons]
    exact foldl_inv P step hs l _ (hs s b h)

/-! ## 3. The switch's rows: shape, kinds, lengths -/

/-- `switchRows`, written out: the carried row, the old kept samples, then one block of generator
rows per draw, the draws in the order drawn (each with its symbols `symAtB`). -/
theorem switchRows_layout (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : Nat)
    (anew : Array Nat) (pos : Positions) (y : Array E) (rs : List Row)
    (h : switchRows S old T g anew pos y = some rs) :
    ∃ W carried olds, switchFrame S old T g anew = some W ∧ switchCarried W old = some carried ∧
      switchOldSamples S W = some olds ∧
      rs = carried :: olds ++
        (pos.draws.toList.map fun x => switchGenerators W old x (Slice.symAtB old pos y x)).flatten := by
  unfold switchRows at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨-, -, W, hW, c, hc, sm, hs, gs, hg, rfl⟩ := h
  have hgs := Slice.mapM_index pos.indexOf
    (fun x i => switchGenerators W old x fun row => y.getD (i * old.rows + row) zeroE) _ _ hg
  refine ⟨W, c, sm, hW, hc, hs, ?_⟩
  rw [hgs]
  rfl

theorem switchCarried_kind (W : SwitchFrame) (old : SingleRows) (r : Row)
    (h : switchCarried W old = some r) : r.kind = .plain := by
  unfold switchCarried at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨b, hb, rfl⟩ := h
  rw [← Array.foldlM_toList] at hb
  have hbk := foldlM_kind _ (fun r f r' h => by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, -, rfl⟩ := h
    exact kind_addKept _ _ _ _) _ _ _ hb
  show (List.foldl _ b (List.range old.masks)).kind = RowKind.plain
  rw [foldl_kind _ (fun _ _ => kind_switchAddRestE _ _ _ _ _), hbk]
  rfl

theorem switchOldSamples_kind (S : Statement) (W : SwitchFrame) (l : List Row)
    (h : switchOldSamples S W = some l) : ∀ r ∈ l, r.kind = .plain := by
  unfold switchOldSamples at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ls, hls, rfl⟩ := h
  intro r hr
  obtain ⟨l1, hl1, hr1⟩ := List.mem_flatten.1 hr
  obtain ⟨k, -, hk⟩ := mapM_mem _ _ _ hls l1 hl1
  obtain ⟨s, -, hs⟩ := mapM_mem _ _ _ hk r hr1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hs
  obtain ⟨c, -, rfl⟩ := hs
  show (W.addKept {} k c).kind = RowKind.plain
  rw [kind_addKept]

/-- O in code: the old kept samples are as many as the kept members' sample rows. -/
theorem switchOldSamples_length (S : Statement) (W : SwitchFrame) (l : List Row)
    (h : switchOldSamples S W = some l) :
    l.length = (W.kept.map fun k => (S.oracles.getD k.old default).sampleRows.size).sum := by
  unfold switchOldSamples at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ls, hls, rfl⟩ := h
  rw [List.length_flatten]
  refine mapM_sum _ _ List.length (fun k l' hk => ?_) _ _ hls
  rw [mapM_length _ _ _ hk, Array.length_toList]

theorem switchGenerators_kind (W : SwitchFrame) (old : SingleRows) (x : Nat) (sy : Nat → E) :
    ∀ r ∈ switchGenerators W old x sy, r.kind = .generator := by
  intro r hr
  unfold switchGenerators at hr
  simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.mem_map] at hr
  rcases hr with (rfl | hr) | ⟨j, -, rfl⟩
  · rfl
  · refine foldl_inv (fun s : List Row × Nat => ∀ r ∈ s.1, r.kind = .generator) _ ?_ _ _
      (by intro r hr; cases hr) r hr
    intro s k hs
    refine foldl_inv (fun s : List Row × Nat => ∀ r ∈ s.1, r.kind = .generator) _ ?_ _ _ hs
    intro s b hs r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact hs r hr
  · rfl

/-- R in code: each draw gives `1 + Σ kept rows + masks` generator rows. -/
theorem switchGenerators_length (W : SwitchFrame) (old : SingleRows) (x : Nat) (sy : Nat → E) :
    (switchGenerators W old x sy).length = 1 + (W.kept.map (·.rows)).sum + old.masks := by
  unfold switchGenerators
  simp only [List.length_cons, List.length_append, List.length_reverse, List.length_map,
    List.length_range]
  rw [foldl_len _ (·.rows) (fun s k => by
    rw [foldl_len _ (fun _ => 1) (fun s b => by simp)]
    simp)]
  simp
  omega

/-- The kinds the layout fixes (the labelling guard of batch-indices-todo §2 caveat 2). -/
def KindsOk (carried : Row) (olds gens : List Row) : Prop :=
  carried.kind = .plain ∧ (∀ r ∈ olds, r.kind = .plain) ∧ (∀ r ∈ gens, r.kind = .generator)

/-- `kindsOk` is a fact of the switch's code: whatever `switchRows` returns has the kinds. -/
theorem switchRows_kindsOk (S : Statement) (old : SingleRows) (W : SwitchFrame) (pos : Positions)
    (y : Array E) (carried : Row) (olds : List Row)
    (hc : switchCarried W old = some carried) (ho : switchOldSamples S W = some olds) :
    KindsOk carried olds
      (pos.draws.toList.map fun x => switchGenerators W old x (Slice.symAtB old pos y x)).flatten := by
  refine ⟨switchCarried_kind W old carried hc, switchOldSamples_kind S W olds ho, ?_⟩
  intro r hr
  obtain ⟨b, hb, hrb⟩ := List.mem_flatten.1 hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
  exact switchGenerators_kind W old x _ r hrb

/-! ## 4. The door row and the member sample rows -/

theorem addTerms_kind (R : ReqRows) (f : ReqFrame) (S : Statement) :
    ∀ (ts : List ReqTerm) (row r : Row), R.addTerms f S ts row = some r → r.kind = row.kind
  | [], row, r, h => by
    simp only [ReqRows.addTerms, Option.some.injEq] at h
    rw [h]
  | t :: ts, row, r, h => by
    simp only [ReqRows.addTerms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, -, o, -, c, -, h⟩ := h
    rw [addTerms_kind R f S ts _ r h]
    rfl

/-- The door row (the link's equation, laid by `ChainCheck.close`) is `.plain`. -/
theorem reqRow_kind (R : ReqRows) (f : ReqFrame) (eq : ReqEquation) (c c' : Ctx) (row : Row)
    (h : (R.row f eq).Yields c row c') : row.kind = .plain := by
  unfold ReqRows.row at h
  obtain ⟨S, c1, -, h⟩ := (Blk.yields_bind _ _ _ _ _).1 h
  obtain ⟨r0, c2, h2, h⟩ := (Blk.yields_bind _ _ _ _ _).1 h
  obtain ⟨h0, -⟩ := (Blk.yields_get _ _ _ _).1 h2
  have hk : r0.kind = .plain := (addTerms_kind R f S _ _ _ h0).trans rfl
  split at h
  · obtain ⟨rfl, -⟩ := (Blk.yields_pure _ _ _ _).1 h
    exact hk
  · obtain ⟨_, _, -, h⟩ := (Blk.yields_bind _ _ _ _ _).1 h
    obtain ⟨_, _, -, h⟩ := (Blk.yields_bind _ _ _ _ _).1 h
    obtain ⟨_, _, -, h⟩ := (Blk.yields_bind _ _ _ _ _).1 h
    obtain ⟨_, _, -, h⟩ := (Blk.yields_bind _ _ _ _ _).1 h
    obtain ⟨_, _, -, h⟩ := (Blk.yields_bind _ _ _ _ _).1 h
    obtain ⟨rfl, -⟩ := (Blk.yields_pure _ _ _ _).1 h
    exact hk

/-- Member sample rows are `.sample` (`Send.form`). -/
theorem form_kind (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (answer : Nat) (r : Row) (h : Send.form codes s o seed answer = some r) : r.kind = .sample := by
  unfold Send.form at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨places, -, rfl⟩ := h
  split <;> (try split) <;> (try simp only [kind_add]) <;>
    (rw [foldl_kind]; intro _ _; rfl)

/-! ## 5. Member samples: N in code -/

/-- The member sample rows, as `runRows` (= `beginRun`) takes them. -/
def memberSamples (S : Statement) (G : Group) : Array Row :=
  G.members.foldl (fun a o => a ++ ((S.oracles[o]?).map (·.sampleRows)).getD #[]) #[]

theorem runRows_eq (S : Statement) (G : Group) :
    Slice.runRows S G = G.rows.filter (·.kind == .plain) ++ memberSamples S G ++
      G.rows.filter (·.kind == .generator) := rfl

theorem foldl_append_size (g : Nat → Array Row) :
    ∀ (l : List Nat) (a : Array Row),
      (l.foldl (fun a o => a ++ g o) a).size = a.size + (l.map fun o => (g o).size).sum
  | [], a => by simp
  | o :: l, a => by
    rw [List.foldl_cons, foldl_append_size g l, Array.size_append, List.map_cons, List.sum_cons]
    omega

/-- N in code: the member sample rows are as many as the members' sample rows. -/
theorem memberSamples_size (S : Statement) (G : Group) :
    (memberSamples S G).size =
      (G.members.toList.map fun o => ((S.oracles[o]?).map (·.sampleRows.size)).getD 0).sum := by
  unfold memberSamples
  rw [← Array.foldl_toList, foldl_append_size]
  simp only [List.size_toArray, List.length_nil, Nat.zero_add]
  congr 1
  refine List.map_congr_left fun o _ => ?_
  cases S.oracles[o]? <;> rfl

/-- The sample rows of every listed message are as many as its shape counts answers. -/
def SamplesFit (S : Statement) (os : List Nat) : Prop :=
  ∀ o ∈ os, ∃ x, S.oracles[o]? = some x ∧ x.sampleRows.size = x.shape.answers

/-- N as plan data: the members' `shape.answers`, summed. -/
def nOf (S : Statement) (G : Group) : Nat :=
  (G.members.toList.map fun o => ((S.oracles[o]?).map (·.shape.answers)).getD 0).sum

theorem nOf_eq (S : Statement) (G : Group) (hfit : SamplesFit S G.members.toList) :
    (memberSamples S G).size = nOf S G := by
  rw [memberSamples_size]
  unfold nOf
  congr 1
  refine List.map_congr_left fun o ho => ?_
  obtain ⟨x, hx, hn⟩ := hfit o ho
  simp [hx, hn]

/-- `Send.admit` leaves the message with as many sample rows as its shape counts answers. -/
theorem admit_fit (o : Nat) (rows : Array Row) (c c' : Ctx)
    (h : (Send.admit o rows).Yields c () c') :
    ∃ x, c'.st.oracles[o]? = some x ∧ x.sampleRows.size = x.shape.answers := by
  obtain ⟨x, places, hx, -, -, hn, -, rfl⟩ := Slice.admit_inv o rows c c' h
  have ho : o < c.st.oracles.size := by
    rcases Nat.lt_or_ge o c.st.oracles.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hx
      cases hx
  -- the structure instance must stay on one line inside `refine ⟨…⟩`, or the parser stops at the
  -- second field (a known pitfall in this repo).
  refine ⟨{ x with sampled := true, sampleRows := rows, pad := (places.map fun p => (p.part, p.index)), ledger := Slice.freshLedger c.st.codes x.shape }, ?_, hn⟩
  simp only [Slice.admitted, Array.getElem?_modify, if_true, hx, Option.map_some]

/-! ## 6. O and R as plan data -/

/-- The kept-rows count, exactly as `foldOutput` writes it (`Fold.lean:342-345`). -/
def keptRowsOf (S : Statement) (L : GroupLayout) : Nat :=
  (List.range L.members.size).foldl (fun n i =>
    if L.kept.getD i false then
      n + ((S.oracles[L.members.getD i noId]?).map (·.shape.mainRows)).getD 0
    else n) 0

theorem foldOutput_keptRows (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat)
    (eps : E) (gamma : List E) (claim : E) :
    (foldOutput S F row fresh eps gamma claim).keptRows = keptRowsOf S F.layout := rfl

theorem foldOutput_masks (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat)
    (eps : E) (gamma : List E) (claim : E) :
    (foldOutput S F row fresh eps gamma claim).masks = 2 := rfl

theorem foldOutput_layout (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat)
    (eps : E) (gamma : List E) (claim : E) :
    (foldOutput S F row fresh eps gamma claim).layout = F.layout := rfl


/-! §7-§9 were first drafted unchecked; they now build (13 Nov 2026, local lake build, no sorry,
standard axioms only). -/

/-! ## 7. O and R: from the switch frame to the plan data -/

theorem switchFrame_kept (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : Nat)
    (anew : Array Nat) (W : SwitchFrame) (h : switchFrame S old T g anew = some W) :
    W.kept.map (·.old) = (switchKept old).toList ∧
    W.kept.map (·.rows) =
      (switchKept old).toList.map fun o => (S.oracles.getD o default).shape.mainRows := by
  unfold switchFrame at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨code, -, zk, -, nc, -, -, -, rfl⟩ := h
  simp only [List.map_map]
  constructor <;> apply List.ext_getElem <;> simp [Array.getD_eq_getD_getElem?] <;>
    intro i h1 _ <;> simp [Array.getElem?_eq_getElem h1]

theorem foldl_if_sum (p : Nat → Bool) (f : Nat → Nat) : ∀ (l : List Nat) (a : Nat),
    l.foldl (fun n i => if p i then n + f i else n) a =
      a + (l.map fun i => if p i then f i else 0).sum
  | [], a => by simp
  | i :: l, a => by
    rw [List.foldl_cons, foldl_if_sum p f l, List.map_cons, List.sum_cons]
    cases p i <;> simp [Nat.add_assoc]

theorem range_sum_zip (w : Nat → Nat) : ∀ (ms : List Nat) (ks : List Bool),
    ((List.range ms.length).map fun i => if ks.getD i false then w (ms.getD i noId) else 0).sum =
      ((((ms.zip ks).filter (·.2)).map (·.1)).map w).sum
  | [], ks => by simp
  | m :: ms, [] => by simp
  | m :: ms, k :: ks => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have ih := range_sum_zip w ms ks
    simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ] at ih ⊢
    rw [ih]
    cases k <;> simp

/-- R's kept part in code: the frame's kept rows add up to the fold's `keptRows` formula. -/
theorem switchFrame_keptSum (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : Nat)
    (anew : Array Nat) (W : SwitchFrame) (h : switchFrame S old T g anew = some W)
    (hdef : ∀ o, ¬ o < S.oracles.size → (default : Oracle).shape.mainRows = 0) :
    (W.kept.map (·.rows)).sum = keptRowsOf S old.layout := by
  rw [(switchFrame_kept S old T g anew W h).2]
  unfold keptRowsOf
  rw [foldl_if_sum, Nat.zero_add]
  have e1 : ∀ i, old.layout.kept.getD i false = old.layout.kept.toList.getD i false := by
    intro i; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have e2 : ∀ i, old.layout.members.getD i noId = old.layout.members.toList.getD i noId := by
    intro i; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [e1, e2, ← Array.length_toList]
  have e3 : ∀ o, ((S.oracles[o]?).map (·.shape.mainRows)).getD 0 =
      (S.oracles.getD o default).shape.mainRows := by
    intro o
    rcases Nat.lt_or_ge o S.oracles.size with ho | ho
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ho]
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none ho, hdef o (by omega)]
  simp only [e3]
  rw [range_sum_zip (fun o => (S.oracles.getD o default).shape.mainRows)]
  simp [switchKept, Array.toList_zip]

/-- O in code, as plan data: the old kept samples count the kept members' answers. -/
def oOf (S : Statement) (old : SingleRows) : Nat :=
  ((switchKept old).toList.map fun o => ((S.oracles[o]?).map (·.shape.answers)).getD 0).sum

theorem olds_length (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : Nat)
    (anew : Array Nat) (W : SwitchFrame) (h : switchFrame S old T g anew = some W) (l : List Row)
    (hl : switchOldSamples S W = some l) (hfit : SamplesFit S (switchKept old).toList) :
    l.length = oOf S old := by
  rw [switchOldSamples_length S W l hl]
  have e : (W.kept.map fun k => (S.oracles.getD k.old default).sampleRows.size) =
      (W.kept.map (·.old)).map fun o => (S.oracles.getD o default).sampleRows.size := by
    rw [List.map_map]; rfl
  rw [e, (switchFrame_kept S old T g anew W h).1]
  unfold oOf
  congr 1
  refine List.map_congr_left fun o ho => ?_
  obtain ⟨x, hx, hn⟩ := hfit o ho
  simp [Array.getD_eq_getD_getElem?, hx, hn]

/-! ## 8. The indices -/

/-- A chain link's batched rows, by part. -/
structure Laid where
  carried : Row
  olds : List Row
  door : Row
  samples : List Row
  blocks : List (List Row)

def Laid.pre (L : Laid) : List Row := L.carried :: L.olds ++ [L.door]

def Laid.rows (L : Laid) : List Row := L.pre ++ (L.samples ++ L.blocks.flatten)

/-- The number of plain rows: carried, old samples, door. -/
def Laid.P (L : Laid) : Nat := L.olds.length + 2

theorem Laid.pre_length (L : Laid) : L.pre.length = L.P := by
  simp [Laid.pre, Laid.P]

/-- (2) The carried row is at index 0. -/
theorem Laid.at_carried (L : Laid) : L.rows[0]? = some L.carried := rfl

/-- The old kept sample i is at index 1 + i. -/
theorem Laid.at_old (L : Laid) (i : Nat) (hi : i < L.olds.length) :
    L.rows[1 + i]? = L.olds[i]? := by
  simp only [Laid.rows, Laid.pre, List.cons_append, List.append_assoc]
  rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hi]

/-- The door row is at index O + 1. -/
theorem Laid.at_door (L : Laid) : L.rows[L.olds.length + 1]? = some L.door := by
  simp only [Laid.rows, Laid.pre, List.cons_append, List.append_assoc, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- (3) Member sample j is at index P + j. -/
theorem Laid.at_sample (L : Laid) (j : Nat) (hj : j < L.samples.length) :
    L.rows[L.P + j]? = L.samples[j]? := by
  unfold Laid.rows
  rw [List.getElem?_append_right (by rw [L.pre_length]; omega), L.pre_length,
    Nat.add_sub_cancel_left, List.getElem?_append_left hj]

theorem flatten_getElem? (R : Nat) : ∀ (bs : List (List Row)), (∀ b ∈ bs, b.length = R) →
    ∀ t r, r < R → bs.flatten[t * R + r]? = (bs[t]?).bind (·[r]?)
  | [], _, t, r, _ => by simp
  | b :: bs, hR, 0, r, hr => by
    have hb := hR b (List.mem_cons_self ..)
    rw [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by omega)]
    rfl
  | b :: bs, hR, t + 1, r, hr => by
    have hb := hR b (List.mem_cons_self ..)
    have hR' : ∀ b ∈ bs, b.length = R := fun b h => hR b (List.mem_cons_of_mem _ h)
    rw [List.flatten_cons, Nat.succ_mul]
    generalize hm : t * R = m
    rw [List.getElem?_append_right (by omega), hb,
      show m + R + r - R = m + r by omega, ← hm, flatten_getElem? R bs hR' t r hr]
    rfl

theorem flatten_length (R : Nat) : ∀ (bs : List (List Row)), (∀ b ∈ bs, b.length = R) →
    bs.flatten.length = bs.length * R
  | [], _ => by simp
  | b :: bs, hR => by
    rw [List.flatten_cons, List.length_append, hR b (List.mem_cons_self ..),
      flatten_length R bs (fun b h => hR b (List.mem_cons_of_mem _ h)), List.length_cons,
      Nat.succ_mul]
    omega

/-- (4) Generator row r of draw t is at index P + N + t·R + r. -/
theorem Laid.at_gen (L : Laid) (R : Nat) (hR : ∀ b ∈ L.blocks, b.length = R) (t r : Nat)
    (hr : r < R) :
    L.rows[L.P + L.samples.length + t * R + r]? = (L.blocks[t]?).bind (·[r]?) := by
  unfold Laid.rows
  rw [List.getElem?_append_right (by rw [L.pre_length]; omega), L.pre_length,
    show L.P + L.samples.length + t * R + r - L.P = L.samples.length + (t * R + r) by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    flatten_getElem? R L.blocks hR t r hr]

/-- (1) The row count: P + N + (number of draws)·R. -/
theorem Laid.length_rows (L : Laid) (R : Nat) (hR : ∀ b ∈ L.blocks, b.length = R) :
    L.rows.length = L.P + L.samples.length + L.blocks.length * R := by
  unfold Laid.rows
  rw [List.length_append, List.length_append, L.pre_length, flatten_length R L.blocks hR]
  omega

/-! ## 9. The link's layout at `beginRun` -/

/-- The one premise left open: at `beginRun`, the group's open rows are the switch's rows (laid by
`switchAdmit`), then the door row (laid by `ChainCheck.close`), and nothing else. -/
def LaidLink (G : Group) (rs : List Row) (door : Row) : Prop := G.rows.toList = rs ++ [door]

theorem filter_layout (carried door : Row) (olds gF : List Row)
    (hk : KindsOk carried olds gF) (hdoor : door.kind = .plain) :
    (carried :: olds ++ gF ++ [door]).filter (·.kind == .plain) = carried :: olds ++ [door] ∧
    (carried :: olds ++ gF ++ [door]).filter (·.kind == .generator) = gF := by
  obtain ⟨h1, h2, h3⟩ := hk
  have a : olds.filter (·.kind == .plain) = olds :=
    List.filter_eq_self.2 fun r hr => by simp [h2 r hr]
  have b : gF.filter (·.kind == .plain) = [] :=
    List.filter_eq_nil_iff.2 fun r hr => by simp [h3 r hr]
  have c : olds.filter (·.kind == .generator) = [] :=
    List.filter_eq_nil_iff.2 fun r hr => by simp [h2 r hr]
  have d : gF.filter (·.kind == .generator) = gF :=
    List.filter_eq_self.2 fun r hr => by simp [h3 r hr]
  constructor
  · simp [List.filter_append, List.filter_cons, h1, hdoor, a, b]
  · simp [List.filter_append, List.filter_cons, h1, hdoor, c, d]

/-- **The layout of a chain link's batch**: the rows `beginRun` hands to the batching are, in this
order, the carried row, the old kept samples, the door row, the member samples, the generator
blocks of the draws (one per draw, in the order drawn). -/
theorem link_layout (c : Ctx) (g : Nat) (input : RunInput) (c' : Ctx)
    (hb : (Blk.beginRun g).Yields c input c')
    (S0 : Statement) (old : SingleRows) (T : SwitchTarget) (gs : Nat) (anew : Array Nat)
    (pos : Positions) (y : Array E) (rs : List Row) (door : Row)
    (hsw : switchRows S0 old T gs anew pos y = some rs)
    (hlaid : ∀ G, c.st.groups[g]? = some G → LaidLink G rs door)
    (hdoor : door.kind = .plain) :
    ∃ G W carried olds, c.st.groups[g]? = some G ∧ switchFrame S0 old T gs anew = some W ∧
      switchCarried W old = some carried ∧ switchOldSamples S0 W = some olds ∧
      input.rows.toList = (Laid.mk carried olds door (memberSamples c.st G).toList
        (pos.draws.toList.map fun x =>
          switchGenerators W old x (Slice.symAtB old pos y x))).rows := by
  obtain ⟨G, L, hG, -, -, -, rfl, -⟩ := Slice.beginRun_inv g input c c' hb
  obtain ⟨W, carried, olds, hW, hc, ho, rfl⟩ := switchRows_layout S0 old T gs anew pos y rs hsw
  refine ⟨G, W, carried, olds, hG, hW, hc, ho, ?_⟩
  have hk := switchRows_kindsOk S0 old W pos y carried olds hc ho
  obtain ⟨e1, e2⟩ := filter_layout carried door olds _ hk hdoor
  have hl := hlaid G hG
  unfold LaidLink at hl
  show (Slice.runRows c.st G).toList = _
  rw [runRows_eq]
  simp only [Array.toList_append, Array.toList_filter, hl]
  rw [e1, e2]
  simp [Laid.rows, Laid.pre]

/-- **The plan's numbers, tied to the code.** With `LaidLink`, the members' and the kept members'
sample rows as many as their shapes count answers (`SamplesFit`, from `Send.admit`: `admit_fit`)
and the old rows' `keptRows` as the fold writes it (`foldOutput_keptRows`): the link's rows are
`P + N + poss·R` with `P = O + 2`, `O = oOf`, `N = nOf`, `R = old.rows`, `poss = pos.draws.size`,
and the carried row, the door, sample j and generator (t, r) are at 0, O + 1, P + j,
P + N + t·R + r. -/
theorem link_indices (c : Ctx) (g : Nat) (input : RunInput) (c' : Ctx)
    (hb : (Blk.beginRun g).Yields c input c')
    (S0 : Statement) (old : SingleRows) (T : SwitchTarget) (gs : Nat) (anew : Array Nat)
    (pos : Positions) (y : Array E) (rs : List Row) (door : Row)
    (hsw : switchRows S0 old T gs anew pos y = some rs)
    (hlaid : ∀ G, c.st.groups[g]? = some G → LaidLink G rs door)
    (hdoor : door.kind = .plain)
    (hfitK : SamplesFit S0 (switchKept old).toList)
    (hfitM : ∀ G, c.st.groups[g]? = some G → SamplesFit c.st G.members.toList)
    (hkr : old.keptRows = keptRowsOf S0 old.layout)
    (hdef : ∀ o, ¬ o < S0.oracles.size → (default : Oracle).shape.mainRows = 0) :
    ∃ (G : Group) (W : SwitchFrame) (carried : Row) (olds : List Row),
      c.st.groups[g]? = some G ∧ switchFrame S0 old T gs anew = some W ∧
      switchCarried W old = some carried ∧
      -- `olds` must be tied to the switch's OWN old-sample rows, or this theorem says only
      -- that SOME rows sit at those indices and their `.plain` kind cannot be derived.
      switchOldSamples S0 W = some olds ∧
      olds.length = oOf S0 old ∧
      input.rows.size = (oOf S0 old + 2) + nOf c.st G + pos.draws.size * old.rows ∧
      input.rows.toList[0]? = some carried ∧
      (∀ i < olds.length, input.rows.toList[1 + i]? = olds[i]?) ∧
      input.rows.toList[oOf S0 old + 1]? = some door ∧
      (∀ j < nOf c.st G,
        input.rows.toList[(oOf S0 old + 2) + j]? = (memberSamples c.st G).toList[j]?) ∧
      (∀ t (ht : t < pos.draws.size), ∀ r < old.rows,
        input.rows.toList[(oOf S0 old + 2) + nOf c.st G + t * old.rows + r]? =
          (switchGenerators W old pos.draws[t] (Slice.symAtB old pos y pos.draws[t]))[r]?) := by
  obtain ⟨G, W, carried, olds, hG, hW, hc, ho, hrows⟩ :=
    link_layout c g input c' hb S0 old T gs anew pos y rs door hsw hlaid hdoor
  have hO := olds_length S0 old T gs anew W hW olds ho hfitK
  have hN : (memberSamples c.st G).toList.length = nOf c.st G := by
    rw [Array.length_toList]; exact nOf_eq c.st G (hfitM G hG)
  have hR : ∀ b ∈ (pos.draws.toList.map fun x =>
      switchGenerators W old x (Slice.symAtB old pos y x)), b.length = old.rows := by
    intro b hb'
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb'
    rw [switchGenerators_length, switchFrame_keptSum S0 old T gs anew W hW hdef, ← hkr]
    rfl
  set L := Laid.mk carried olds door (memberSamples c.st G).toList
    (pos.draws.toList.map fun x => switchGenerators W old x (Slice.symAtB old pos y x)) with hL
  have hP : L.P = oOf S0 old + 2 := by simp [Laid.P, hL, hO]
  refine ⟨G, W, carried, olds, hG, hW, hc, ho, hO, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Array.length_toList, hrows, L.length_rows old.rows hR, hP]
    simp [hL, hN]
  · rw [hrows]; exact L.at_carried
  · intro i hi; rw [hrows]; exact L.at_old i hi
  · rw [hrows, ← hO]; exact L.at_door
  · intro j hj
    rw [hrows, ← hP]
    exact L.at_sample j (by simp [hL, hN, hj])
  · intro t ht r hr
    rw [hrows, ← hP, show nOf c.st G = L.samples.length by simp [hL, hN],
      L.at_gen old.rows hR t r hr]
    simp [hL, List.getElem?_map, ht]

end FlashVerify.Lane.Batch.BatchIdx
