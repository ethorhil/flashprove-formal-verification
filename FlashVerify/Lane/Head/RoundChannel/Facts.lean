import FlashVerify.Lane.Head.RoundChannel.Spec
import FlashVerify.Merkle.Grid
import Fmt.Rules6Draws
import Fmt.ParsedReadCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1, stage 2a: the value-level facts of the round-channel spec

Card RC-1 stage 2a (Head lane). One theorem per `…Fact` of `RoundChannel/Spec.lean`, named after
it (`stepOfReady : StepOfReadyFact`, …). The circuits (`RoundReader`, `TreeReader`) are stage 2b.

* §1 `stepOfReady` (Prox's K12-8 T3), `readyOfStep`, `fitsAppend`, `colsMatchAppend`.
* §2 `fitsCons`, `viewShape`, `drawCounts`, `fitOne` (from `fitsOne_drawRound`: a round's view at
  `Fmt.drawRound` fits, for any row of words).
* §3 `readOfSpec`, `fitsOfRead`.
* §4 `groupsCons`, `treeMatch` (from `colsOf_shape_of_slots`), `storedMatch`, `storedIdx`,
  `storedGroups`, `slotsSplit`, `rangeAppend`, `rangeWhole`, `groupNodup`, `grouped`, `columnAt`.
* §5 `openedIdx`, `openedLeaf`; §6 `readyOfReads`; §7 `carryCutUnique`.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.Transcript.Call (wordsBA)
open VerifiableInference.Desc (Block OpenedColumn roundsFit groupsOf regroup noDigest itemOf
  drawsMarkedNonzeroHaveNonzeroWords)

/-! ## 1. The block's reads -/

/-- **K12-8 T3.** Ready, and `decide` accepts: the step succeeds and takes every column. -/
theorem stepOfReady : StepOfReadyFact := by
  intro S Cl ft b s s' w hr hd
  obtain ⟨hf, hc⟩ := hr
  have hc' : w.2.map colShape = wantCols ft b.rounds w.1 := hc
  have hlen : w.2.length = (wantCols ft b.rounds w.1).length := by
    rw [← hc', List.length_map]
  apply Compose.blockStep_eq_some.2
  apply VerifiableInference.Desc.Block.step_ok.2
  refine ⟨hf, ?_, ?_, hlen⟩
  · rw [List.take_length]; exact hc
  · rw [List.take_length]; exact hd

theorem readyOfStep : ReadyOfStepFact := by
  intro S Cl ft b s s' w h
  obtain ⟨h1, h2, h3, -⟩ :=
    VerifiableInference.Desc.Block.step_ok.1 (Compose.blockStep_eq_some.1 h)
  rw [List.take_length] at h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

theorem roundsFit_append' : ∀ (ds₁ ds₂ : List Fmt.DeclaredRound) (rs₁ rs₂ : List Fmt.RoundView),
    rs₁.length = ds₁.length →
      roundsFit (ds₁ ++ ds₂) (rs₁ ++ rs₂) = (roundsFit ds₁ rs₁ && roundsFit ds₂ rs₂)
  | [], _, [], _, _ => by simp [roundsFit]
  | _ :: ds₁, ds₂, _ :: rs₁, rs₂, h => by
    simp only [List.cons_append, roundsFit]
    rw [roundsFit_append' ds₁ ds₂ rs₁ rs₂ (by simpa using h)]
    simp only [Bool.and_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem fitsAppend : FitsAppendFact := by
  intro ds₁ ds₂ rs₁ rs₂ h
  unfold Fits
  rw [roundsFit_append' ds₁ ds₂ rs₁ rs₂ h, Bool.and_eq_true]

theorem groupsOf_nil (ft : ℕ) (Rs : List Fmt.Drawn) : groupsOf ft [] Rs = [] := by
  cases Rs <;> rfl

theorem groupsOf_append (ft : ℕ) : ∀ (ds₁ ds₂ : List Fmt.DeclaredRound) (R₁ R₂ : List Fmt.Drawn),
    R₁.length = ds₁.length →
      groupsOf ft (ds₁ ++ ds₂) (R₁ ++ R₂) = groupsOf ft ds₁ R₁ ++ groupsOf ft ds₂ R₂
  | [], _, [], _, _ => by simp [groupsOf_nil]
  | _ :: ds₁, ds₂, _ :: R₁, R₂, h => by
    simp only [List.cons_append, groupsOf]
    rw [groupsOf_append ft ds₁ ds₂ R₁ R₂ (by simpa using h)]
    simp only [List.append_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem colsMatchAppend : ColsMatchAppendFact := by
  intro ft ds₁ ds₂ rs₁ rs₂ c₁ c₂ h h₁ h₂
  unfold ColsMatch wantCols at *
  rw [List.map_append, List.map_append,
    groupsOf_append ft ds₁ ds₂ _ _ (by rw [List.length_map]; exact h), List.flatMap_append, h₁, h₂]

/-! ## 2. One round -/

theorem fitsCons : FitsConsFact := by
  intro d ds r rs
  simp only [Fits, FitsOne, roundsFit, Bool.and_true]
  rw [Bool.and_eq_true]

theorem viewShape : ViewShapeFact := by
  intro d r
  simp only [FitsOne, roundsFit, Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, fun t ht => by simpa [or_assoc] using h6 t ht, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, fun t ht => by simpa [or_assoc] using h6 t ht⟩, h7⟩

theorem drawCounts : DrawCountsFact := by
  intro e sealed c
  simp [drawnOf]

/-! ### `Fmt.drawRound` fits (any row of words) -/

theorem drawNZ_ne (f : Fmt.Fld) (r : Fmt.Row) (c : ℕ) : (Fmt.drawNZ f r c).1 ≠ (0, 0, 0) := by
  unfold Fmt.drawNZ Fmt.Dr.bind
  by_cases h1 : (Fmt.drawE f r c).1 = (0, 0, 0)
  · simp only [h1, if_true, Fmt.Dr.pure]
    split_ifs with h2
    · simp
    · exact h2
  · simp only [h1, if_false, Fmt.Dr.pure]
    exact h1

theorem readAll_nz (f : Fmt.Fld) : ∀ (ds : List Fmt.Draw) (r : Fmt.Row) (c : ℕ),
    ∀ p ∈ ds.zip (Fmt.readAll f ds r c).1, p.1 = .elemNZ → p.2 ≠ .ext (0, 0, 0)
  | [], _, _ => by simp
  | d :: ds, r, c => by
    intro p hp hd
    have e : (Fmt.readAll f (d :: ds) r c).1 =
        (d.read f r c).1 :: (Fmt.readAll f ds r (d.read f r c).2).1 := rfl
    rw [e, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only at hd
      subst hd
      intro h
      exact drawNZ_ne f r c (Fmt.Val.ext.inj h)
    · exact readAll_nz f ds r _ p hp hd

theorem drawElems_nz (f : Fmt.Fld) (e : Fmt.Entry) (k : Fmt.Kind) (r : Fmt.Row) (c : ℕ) :
    (((Fmt.dsElems e k).zip (Fmt.drawElems f e k r c).1).all fun x =>
      x.1 != .elemNZ || x.2 != (0, 0, 0)) = true := by
  rw [List.all_eq_true]
  rintro ⟨a, b⟩ hab
  have h := readAll_nz f (Fmt.dsElems e k) r c
  rw [Fmt.readAll_dsElems, List.zip_map_right] at h
  have h' := h (a, Fmt.Val.ext b) (List.mem_map.2 ⟨(a, b), hab, rfl⟩)
  by_cases ha : a = .elemNZ
  · have hb : b ≠ (0, 0, 0) := fun hb => h' ha (by rw [hb])
    simp [hb]
  · simp [ha]

theorem times_flatten_len {α : Type} (x : Fmt.Dr (List α)) (m : ℕ)
    (hx : ∀ r c, (x r c).1.length = m) :
    ∀ (n : ℕ) (r : Fmt.Row) (c : ℕ), ((x.times n r c).1.flatten).length = n * m
  | 0, _, _ => by simp [Fmt.Dr.times, Fmt.Dr.pure]
  | n + 1, r, c => by
    show ((x r c).1 :: (x.times n r (x r c).2).1).flatten.length = (n + 1) * m
    rw [List.flatten_cons, List.length_append, hx, times_flatten_len x m hx n r _, Nat.succ_mul,
      Nat.add_comm]

theorem drawSeedL_len (f : Fmt.Fld) (v : ℕ) (r : Fmt.Row) (c : ℕ) :
    (Fmt.drawSeedL f v r c).1.length = v + 1 := by
  simp only [Fmt.drawSeedL, Fmt.drawSeed, Fmt.Dr.bind, Fmt.Dr.pure, List.length_append,
    Fmt.times_len, List.length_singleton]

theorem drawElems_len (f : Fmt.Fld) (e : Fmt.Entry) (k : Fmt.Kind) (r : Fmt.Row) (c : ℕ)
    (hE : e.drawNZ ≤ e.drawE) : (Fmt.drawElems f e k r c).1.length = e.drawE := by
  unfold Fmt.drawElems
  split_ifs
  · simp only [Fmt.drawSeeds, Fmt.Dr.bind, Fmt.Dr.pure, List.length_append, Fmt.times_len,
      times_flatten_len _ _ (drawSeedL_len f _)]
    have hd := Nat.div_add_mod (e.drawE - e.drawNZ) e.drawNZ
    generalize (e.drawE - e.drawNZ) / e.drawNZ = q at *
    generalize (e.drawE - e.drawNZ) % e.drawNZ = t at *
    rw [Nat.mul_succ]
    omega
  · simp only [Fmt.drawPlainNZ, Fmt.Dr.bind, Fmt.Dr.pure, List.length_append, Fmt.times_len]
    omega

theorem tritsOf_vals : ∀ (ws : List UInt64) (n : ℕ), ∀ t ∈ Fmt.tritsOf ws n, t = -1 ∨ t = 0 ∨ t = 1
  | [], _ => by simp [Fmt.tritsOf]
  | w :: ws, n => by
    intro t ht
    simp only [Fmt.tritsOf, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨j, -, rfl⟩ | ht
    · unfold Fmt.tritAt
      split_ifs <;> simp
    · exact tritsOf_vals ws (n - 32) t ht

theorem tritsOf_len : ∀ (ws : List UInt64) (n : ℕ), ws.length = (n + 31) / 32 →
    (Fmt.tritsOf ws n).length = n
  | [], n, h => by simp at h; simp [Fmt.tritsOf]; omega
  | w :: ws, n, h => by
    simp only [List.length_cons] at h
    simp only [Fmt.tritsOf, List.length_append, List.length_map, List.length_range]
    rw [tritsOf_len ws (n - 32) (by omega)]
    omega

/-- The items without roots, as items. -/
theorem items_view (d : Fmt.DeclaredRound) (vals : List Fmt.ItemValue) (hi : ItemsCut d vals)
    (dr : Fmt.Drawn) :
    (roundViewOf vals dr).vals.map itemOf = d.items.filter (· != Fmt.Item.root) := by
  rw [← hi]
  show (vals.filter _).map itemOf = _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  cases v <;> rfl

/-- **A round's view at `Fmt.drawRound` fits** (any row): items of the entry's cut, a known kind,
a counted plan entry. -/
theorem fitsOne_drawRound (d : Fmt.DeclaredRound) (k : Fmt.Kind) (vals : List Fmt.ItemValue)
    (row : Fmt.Row) (hk : KindOf d k) (hi : ItemsCut d vals) (hc : DrawsCounted d) :
    FitsOne d (roundViewOf vals (Fmt.drawRound .two d.entry k row)) := by
  apply (viewShape d _).2
  refine ⟨items_view d vals hi _, ?_, Fmt.drawRound_len _ _ _ _, ?_, Fmt.drawRound_lt _ _ _ _, ?_,
    ?_⟩
  · exact drawElems_len _ _ _ _ _ hc
  · show (Fmt.tritsOf _ d.entry.trits).length = d.entry.trits
    exact tritsOf_len _ _ (Fmt.times_len _ _ _ _)
  · intro t ht
    exact tritsOf_vals _ _ t ht
  · show (Fmt.kindOf d.entry.name).any _ = true
    rw [hk]
    exact drawElems_nz _ _ _ _ _

theorem fitOne : FitOneFact := by
  intro d k m vals hk hok hi hc
  obtain ⟨blocks, -, hdr⟩ := hok
  unfold viewOf
  rw [hdr]
  exact fitsOne_drawRound d k vals _ hk hi hc

/-! ## 3. The round channel at the chunk -/

theorem val_add_one_of_ne {r : F P} (hne : r + 1 ≠ 0) : (r + 1).val = r.val + 1 := by
  have hrl := ZMod.val_lt r
  rw [ZMod.val_add, ZMod.val_one]
  apply Nat.mod_eq_of_lt
  by_contra hc
  have he : r.val + 1 = P := by omega
  apply hne
  rw [← ZMod.natCast_zmod_val r, show ((r.val : ℕ) : F P) + 1 = ((r.val + 1 : ℕ) : F P) by
    push_cast; rfl, he, ZMod.natCast_self]

theorem readOfSpec : ReadOfSpecFact := by
  intro lab d k x m vals x' c hs hc
  obtain ⟨ok, kind, ⟨hlab, hr, hrho⟩, cut, spelled, hnext, noWrap⟩ := hs
  obtain ⟨hcrho, hcr⟩ := hc
  obtain ⟨blocks, hq, hdr⟩ := ok
  have hq' : Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, c.rho, c.round⟩ (messageBytesOf vals)
      k d.entry.work (wordOf m.nonce).toNat (callsOf d k) =
        some (⟨lab, wordsBA (m.next.toList.map wordOf), m.r.val + 1⟩, blocks) := by
    rw [hcrho, hcr, spelled, ← hlab, ← hrho, ← hr]
    exact hq
  refine ⟨⟨wordsBA (m.next.toList.map wordOf), m.r.val + 1, c.roots ++ rootsOf vals, c.work⟩, ?_,
    ?_, rfl, rfl⟩
  · have kind' : Fmt.kindOf d.entry.name = some k := kind
    have cut' : vals.map itemOf = d.items := cut
    unfold readRound
    simp only [kind', cut', if_true, hq']
    simp only [viewOf, hdr]
  · subst hnext
    refine ⟨rfl, ?_⟩
    show m.r.val + 1 = (m.r + 1).val
    rw [val_add_one_of_ne (by rw [hr]; exact noWrap)]

theorem fitsOne_of_readRound {lab : ℕ} {c c' : ChainCarry} {d : Fmt.DeclaredRound}
    {w : List Fmt.ItemValue × ℕ} {r : Fmt.RoundView} (h : readRound lab c d w = some (r, c'))
    (hc : DrawsCounted d) : FitsOne d r := by
  unfold readRound at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · rename_i hi
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact fitsOne_drawRound d k w.1 _ hk hi hc
    · cases h

theorem fitsOfRead : FitsOfReadFact := by
  intro lab c c' ds
  induction ds generalizing c with
  | nil =>
    intro ws rs h _
    cases ws with
    | nil =>
      simp only [readRounds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    | cons => simp [readRounds] at h
  | cons d ds ih =>
    intro ws rs h hc
    cases ws with
    | nil => simp [readRounds] at h
    | cons w ws =>
      simp only [readRounds, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨r, c1⟩, h1, ⟨rs', c2⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact (fitsCons d ds r rs').2 ⟨fitsOne_of_readRound h1 (hc d (by simp)),
        ih c1 ws rs' h3 (fun d' hd' => hc d' (by simp [hd']))⟩

/-! ## 4. Positions and the column match -/

theorem groupsCons : GroupsConsFact := by
  intro ft d ds R Rs
  simp only [groupsOf, roundGroups, treeWant, readPositions, List.append_assoc]

theorem storedGroups : StoredGroupsFact := by
  intro ft d dr
  rfl

/-- Flags at the first slot of each run of positions pick the positions without repeats. -/
theorem filter_destutter {β : Type} (p : β → Bool) (g : β → ℕ) : ∀ (sl : List β) (a : ℕ),
    (∀ h : 0 < sl.length, p sl[0] = true ↔ a ≠ g sl[0]) →
    (∀ (j : ℕ) (hj : j + 1 < sl.length), p sl[j + 1] = true ↔ g sl[j] ≠ g sl[j + 1]) →
    a :: (sl.filter p).map g = List.destutter' (· ≠ ·) a (sl.map g)
  | [], _, _, _ => by simp
  | b :: l, a, h0, hs => by
    rw [List.map_cons, List.destutter'_cons]
    have hb : p b = true ↔ a ≠ g b := by simpa using h0 (by simp)
    have hl0 : ∀ h : 0 < l.length, p l[0] = true ↔ g b ≠ g l[0] := fun h => by
      simpa using hs 0 (by simp; omega)
    have hls : ∀ (j : ℕ) (hj : j + 1 < l.length), p l[j + 1] = true ↔ g l[j] ≠ g l[j + 1] :=
      fun j hj => by simpa using hs (j + 1) (by simp; omega)
    have ih := filter_destutter p g l (g b) hl0 hls
    by_cases hab : a ≠ g b
    · rw [if_pos hab, List.filter_cons_of_pos (hb.2 hab), List.map_cons, ih]
    · rw [if_neg hab, List.filter_cons_of_neg (fun h => hab (hb.1 h))]
      rw [show a = g b from not_not.1 hab]
      exact ih

/-- **Slots give the columns owed at their positions** (key, depth, drawn positions). -/
theorem colsOf_shape_of_slots {W key a : ℕ} {ps : List ℕ} {sl : List (ColCells W (F P))}
    (h : SlotsOK key a ps sl) :
    (colsOf sl).map colShape = (Fmt.listOf (ps.map (· % 2 ^ a))).map fun x => (key, x, W) := by
  have hpos : (sl.filter fun c => flagOf c.present).map (fun c => c.pos.val) =
      (sl.map fun c => c.pos.val).destutter (· ≠ ·) := by
    cases sl with
    | nil => rfl
    | cons b l =>
      have hb : flagOf b.present = true := (h.first 0 (by simp)).2 (Or.inl rfl)
      rw [List.filter_cons_of_pos (p := fun c : ColCells W (F P) => flagOf c.present) hb, List.map_cons, List.map_cons, List.destutter_cons']
      apply filter_destutter (fun c => flagOf c.present) (fun c => c.pos.val) l b.pos.val
      · intro hl
        have := h.first 1 (by simp; omega)
        simpa using this
      · intro j hj
        have := h.first (j + 2) (by simp; omega)
        simpa using this
  rw [Merkle.listOf_eq_of_mem h.sorted h.mem, ← hpos]
  unfold colsOf
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro c hc
  have hc' := (List.mem_filter.1 hc).1
  simp [colShape, colOf, h.key c hc']

theorem treeMatch : TreeMatchFact := fun _ _ _ _ h => colsOf_shape_of_slots h

theorem storedMatch : StoredMatchFact := by
  intro cfg statement root s dr N sl salts m h
  exact colsOf_shape_of_slots h.slots

theorem slotsSplit : SlotsSplitFact := by
  intro W sl j
  unfold colsOf
  rw [← List.map_append, ← List.filter_append, List.take_append_drop]

theorem rangeAppend : RangeAppendFact := by
  intro g lo mid hi c₁ c₂ h1 h2 r1 r2
  unfold RangeMatch at *
  rw [List.map_append, r1, r2, show hi - lo = (mid - lo) + (hi - mid) by omega, List.take_add,
    List.drop_drop, show lo + (mid - lo) = mid by omega]

theorem rangeWhole : RangeWholeFact := by
  intro g cs
  simp [RangeMatch]

theorem nodup_map_listOf {γ : Type} (l : List ℕ) (f : ℕ → γ × ℕ × ℕ) (hf : ∀ x, (f x).2.1 = x) :
    (((Fmt.listOf l).map f).map fun y => y.2.1).Nodup := by
  rw [List.map_map]
  have : ((Fmt.listOf l).map ((fun y => y.2.1) ∘ f)) = Fmt.listOf l := by
    conv_rhs => rw [← List.map_id (Fmt.listOf l)]
    apply List.map_congr_left
    intro x _
    exact hf x
  rw [this]
  exact (Fmt.listOf_incr l).imp fun h => Nat.ne_of_lt h

theorem groupNodup : GroupNodupFact := by
  intro ft ds
  induction ds with
  | nil => intro Rs g hg; simp [groupsOf_nil] at hg
  | cons d ds ih =>
    intro Rs g hg
    cases Rs with
    | nil => simp [groupsOf] at hg
    | cons R Rs =>
      simp only [groupsOf, List.mem_append, List.mem_map] at hg
      rcases hg with (⟨s, -, rfl⟩ | ⟨o, -, rfl⟩) | hg
      · exact nodup_map_listOf _ _ fun _ => rfl
      · exact nodup_map_listOf _ _ fun _ => rfl
      · exact ih Rs g hg

theorem regroup_shape : ∀ (gs : List (List (ℕ × ℕ × ℕ))) (cols : List OpenedColumn),
    cols.map colShape = gs.flatten →
    (regroup (gs.map (·.length)) cols).map (fun g => g.map (·.1)) =
        gs.map (fun g => g.map fun y => y.2.1) ∧
      (regroup (gs.map (·.length)) cols).flatten = cols.map fun c => (c.2.1, c.2.2)
  | [], cols, h => by
    have : cols = [] := by simpa using h
    subst this
    simp [regroup]
  | g :: gs, cols, h => by
    rw [List.flatten_cons] at h
    have h1 : (cols.take g.length).map colShape = g := by
      rw [List.map_take, h, List.take_left']
      rfl
    have h2 : (cols.drop g.length).map colShape = gs.flatten := by
      rw [List.map_drop, h, List.drop_left']
      rfl
    obtain ⟨ih1, ih2⟩ := regroup_shape gs (cols.drop g.length) h2
    simp only [List.map_cons, regroup, List.flatten_cons]
    refine ⟨?_, ?_⟩
    · rw [ih1]
      congr 1
      conv_rhs => rw [← h1]
      simp only [List.map_map]
      rfl
    · rw [ih2, ← List.map_append, List.take_append_drop]

theorem grouped : GroupedFact := by
  intro ft ds rs cols h
  exact regroup_shape _ cols (by rw [h, wantCols, List.flatMap_id])

theorem columnAt : ColumnAtFact := by
  intro g x ws hnd hmem
  induction g with
  | nil => simp at hmem
  | cons y g ih =>
    unfold ColumnAt
    rw [List.find?_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hy : y.1 = x
    · simp only [hy, beq_self_eq_true]
      rcases List.mem_cons.1 hmem with h | h
      · rw [h]
      · exact absurd (List.mem_map.2 ⟨_, h, rfl⟩) (hy ▸ hnd.1)
    · have hf : (y.1 == x) = false := by simpa using hy
      rw [hf]
      rcases List.mem_cons.1 hmem with h | h
      · exact absurd (by rw [← h]) hy
      · exact ih hnd.2 h

/-! ## 5. The forest channel at the chunk -/

theorem vec_mem {α : Type} {N : ℕ} {v : Vector α N} {a : α} :
    a ∈ v.toList ↔ ∃ j : Fin N, v[j] = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by simpa using hi⟩, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, by simp, by simp⟩

theorem slots_idx {W : ℕ} {key a : ℕ} {ps : List ℕ} {N : ℕ} {sl : Vector (ColCells W (F P)) N}
    {ys : Fin N → ℕ} (hpos : ∀ j : Fin N, ys j = (sl[j]).pos.val)
    (hs : SlotsOK key a ps sl.toList) :
    ∀ x, x ∈ Fmt.listOf (ps.map (· % 2 ^ a)) ↔ ∃ j : Fin N, ys j = x := by
  intro x
  rw [Fmt.listOf_mem, ← hs.mem x, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨j, rfl⟩ := vec_mem.1 hc
    exact ⟨j, hpos j⟩
  · rintro ⟨j, rfl⟩
    exact ⟨sl[j], vec_mem.2 ⟨j, rfl⟩, (hpos j).symm⟩

theorem openedIdx : OpenedIdxFact := by
  intro cfg start root sh key dr N sl salts m ht hs x
  exact slots_idx ht.pos hs x

theorem storedIdx : StoredIdxFact := by
  intro cfg statement root s dr N sl salts m h x
  exact slots_idx h.opened.pos h.slots x

theorem openedLeaf : OpenedLeafFact := by
  intro cfg start root sh N sl salts m ht c hc
  unfold colsOf at hc
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
  obtain ⟨j, rfl⟩ := vec_mem.1 (List.mem_filter.1 hs).1
  exact ⟨j, ht.pos j, ht.leaf j⟩

/-! ## 6. A block's reads together -/

theorem readyOfReads : ReadyOfReadsFact := by
  intro lab ft ds c ws w c' h hc
  exact ⟨fitsOfRead lab c c' ds ws w.1 h.rounds hc, h.cols⟩

/-! ## 7. Cut state -/

theorem carryCutUnique : CarryCutUniqueFact := by
  intro R x c c' h h'
  obtain ⟨a1, a2, -, a4, a5⟩ := h
  obtain ⟨b1, b2, -, b4, b5⟩ := h'
  cases c
  cases c'
  simp only [ChainCarry.mk.injEq]
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a4.trans b4.symm, a5.trans b5.symm⟩

end FlashVerify.Lane.Head.RoundChannel
