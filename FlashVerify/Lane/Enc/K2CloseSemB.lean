import FlashVerify.Lane.Enc.K2CloseSem

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT4b: the sampled lemma and the link side's behind part (semantics)

* `samp_of_pre`, `hsamp_link`: after the sending, every new message whose notice has answers is
  sampled (induction over `sampleLoop`: `admitted` sets `sampled`, every other message keeps it).
  `hsamp_link` is `tJg_link`'s `hsamp`, from the plan fact that g's target shape has answers.
* `firstBehind_ok`, `behindF_link`: `side_link`'s `behindF` (Q3): F7–F9 and the own messages' joins
  (G17–G22) succeed behind every rest, from the sending (`Moved`, the sampled lemma), the state
  after `switchBehind` (`BehindIs`: G31 ledger, joins of g and the copies, `addRowsG` keep the new
  group's codes, `inRun = false`, members below the own messages' numbers, and every message's
  shape and sampled flag) and plan facts on the link's own messages (`OwnOk`). `w.opened = []` is
  CT3's; G35 is `group_link`.

Soundness rule: function laws of upstream's step functions only; no honest-run fact.
-/

namespace FlashVerify.Lane.Enc.K2CloseSemB

open VerifiableInference.Desc
open OnBytes
open OnBytes.Params (ReqMessage)
open Tw.K2 (Par9 S9 Front SwOut SwIn switchNotices firstFront)
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Enc.K2ChunkClose (RestPre)
open FlashVerify.Lane.Enc.K2CloseSem

/-! ## 1. The sampled lemma -/

/-- The message `o` is sampled (where it is there). -/
abbrev Samp (U : Statement) (o : ℕ) : Prop := ∀ y, U.oracles[o]? = some y → y.sampled = true

theorem admitted_samp {U : Statement} {o : ℕ} {s : OracleShape} {pl}
    {rows : Array Row} {o' : ℕ} (h : o = o' ∨ Samp U o') :
    Samp (OnBytes.Slice.admitted U o s pl rows) o' := by
  intro y hy
  by_cases e : o = o'
  · subst e
    cases hx : U.oracles[o]? with
    | none => simp [OnBytes.Slice.admitted, Array.getElem?_modify, hx] at hy
    | some x =>
      rw [OnBytes.Slice.admitted_same U o s pl rows x hx] at hy
      cases hy
      rfl
  · rw [OnBytes.Slice.admitted_other U o s pl rows o' e] at hy
    exact (h.resolve_left e) y hy

theorem admitP_samp {L : Type} {d d' : Desc.Plain.DState L} {o : ℕ} {rows : Array Row}
    (h : VerifiableInference.Desc.Ground.admitP d o rows = some d') (o' : ℕ)
    (ho : o = o' ∨ Samp d.st o') : Samp d'.st o' := by
  unfold VerifiableInference.Desc.Ground.admitP at h
  split at h
  · obtain ⟨x, -, h⟩ := VerifiableInference.Desc.First.K2.optBind h
    obtain ⟨places, -, h⟩ := VerifiableInference.Desc.First.K2.optBind h
    cases h
    exact admitted_samp ho
  · cases h

/-- **The loop that admits the sampled messages** samples every message it is handed and keeps the
sampled ones sampled. -/
theorem loop_samp {L : Type} {p} {codes} {seeds} :
    ∀ (l : List (ℕ × OracleShape)) (ys : List E) (d d' : Desc.Plain.DState L) (left : List E)
      (o : ℕ), (o ∈ l.map Prod.fst ∨ Samp d.st o) →
      Desc.Plain.sampleLoop Desc.Plain.groundG p codes seeds l ys d = some (d', left) →
      Samp d'.st o
  | [], ys, d, d', left, o, ho, h => by
    cases h
    rcases ho with ho | ho
    · simp at ho
    · exact ho
  | (o1, s) :: l, ys, d, d', left, o, ho, h => by
    unfold Desc.Plain.sampleLoop at h
    split at h
    · cases h
    · rename_i rows ys' _
      split at h
      · cases h
      · rename_i d1 h1
        refine loop_samp (p := p) (codes := codes) (seeds := seeds) l ys' d1 d' left o ?_ h
        by_cases e : o1 = o
        · exact Or.inr (admitP_samp h1 o (Or.inl e))
        · rcases ho with ho | ho
          · simp only [List.map_cons, List.mem_cons] at ho
            rcases ho with ho | ho
            · exact absurd ho.symm e
            · exact Or.inl ho
          · exact Or.inr (admitP_samp h1 o (Or.inr ho))

theorem mapM_len {α β : Type} (f : α → Option β) : ∀ (l : List α) (ks : List β),
    l.mapM f = some ks → ks.length = l.length
  | [], ks, h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, ks, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        simp [mapM_len f l bs hl]

/-- **The sending samples** every new message whose notice has answers. -/
theorem sendP_samp {L : Type} {p} {own : Bool} {d : Desc.Plain.DState L}
    {sent : Array OracleNotice} {r₁ r₂ : Fmt.RoundView}
    {x : Array ℕ × List E × List E × ℕ × Desc.Plain.DState L}
    (h : Desc.Plain.sendP Desc.Plain.groundG p own d sent r₁ r₂ = some x) (k : ℕ)
    (n : OracleNotice) (hk : sent[k]? = some n) (hn : n.shape.answers ≠ 0) :
    Samp x.2.2.2.2.st (d.st.oracles.size + k) := by
  obtain ⟨hklt, -⟩ := Array.getElem?_eq_some_iff.1 hk
  unfold Desc.Plain.sendP at h
  obtain ⟨⟨ids, d₁⟩, h1, h⟩ := VerifiableInference.Desc.First.K2.optBind h
  dsimp only at h
  obtain ⟨shapes, hsh, h⟩ := VerifiableInference.Desc.First.K2.optBind h
  obtain ⟨seeds, -, h⟩ := VerifiableInference.Desc.First.K2.optBind h
  obtain ⟨an, -, h⟩ := VerifiableInference.Desc.First.K2.optBind h
  split at h
  · obtain ⟨⟨d₂, left⟩, h2, h⟩ := VerifiableInference.Desc.First.K2.optBind h
    dsimp only at h
    split at h
    · cases h
      have hr : VerifiableInference.Desc.Ground.recvP p.firstTree d sent = some (ids, d₁) := h1
      unfold VerifiableInference.Desc.Ground.recvP at hr
      split at hr
      · obtain ⟨lay, -, e⟩ := Option.map_eq_some_iff.1 hr
        cases e
        have hlen := mapM_len _ _ _ hsh
        refine loop_samp _ _ _ _ _ _ (Or.inl ?_) h2
        rw [List.map_fst_zip (Nat.le_of_eq hlen.symm)]
        refine List.mem_filter.2 ⟨?_, ?_⟩
        · simp only [Array.toList_map, Array.toList_range, List.mem_map, List.mem_range]
          exact ⟨k, hklt, Nat.add_comm _ _⟩
        · simp [OnBytes.Slice.stSent_new, hk, hn]
      · cases hr
    · cases h
  · cases h

/-- **The sampled lemma at the sending of a switch**: new message number `n0 + k`, whose notice
has answers, is sampled in the switch input. -/
theorem samp_of_pre {Q : Par9} {s : S9} {x : Front} {rS rL : Fmt.RoundView} {roots K : ℕ}
    (r : RestPre Q s x rS rL roots K) (cols : List Tw.K2.Col) (k : ℕ) (n : OracleNotice)
    (hk : (switchNotices x.T x.others)[k]? = some n) (hn : n.shape.answers ≠ 0) :
    Samp (r.args cols).st (x.st.oracles.size + k) := by
  obtain ⟨h⟩ := r.send
  have hp := (Send.spec_iff _ _ _ _ _ _ _ _).1 ⟨h⟩
  exact sendP_samp hp k n hk hn

/-- **`hsamp` of `tJg_link`**: g is sampled after the sending. Premise (c): g's target shape (the
link's group's target in the frame) has answers. -/
theorem hsamp_link {Q : Par9} {s : S} {x : Front} {rS rL : Fmt.RoundView} {roots K : ℕ}
    (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col)
    (hT : ∀ G, s.check.frame.groups[s.check.frame.link]? = some G → G.target.shape.answers ≠ 0) :
    ∀ y, (pre.args cols).st.oracles[s.st.oracles.size]? = some y → y.sampled = true := by
  have F := frontIs_of front
  have hn0 : x.st.oracles.size = s.st.oracles.size := congrArg (·.oracles.size) F.st
  obtain ⟨G, hG, hxT⟩ := F.hasG
  have hans : x.T.shape.answers ≠ 0 := by rw [hxT]; exact hT G hG
  have h0 : (switchNotices x.T x.others)[0]? = some ⟨x.T.shape, x.T.leafClass⟩ := by
    unfold switchNotices
    rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
    all_goals simp
  have := samp_of_pre pre cols 0 _ h0 hans
  rw [hn0, Nat.add_zero] at this
  exact this

/-! ## 2. Steps behind the sending: what they keep -/

/-- A group's code, mask code, run flag and members. -/
def gv (G : Group) : ℕ × ℕ × Bool × Array ℕ := (G.code, G.maskCode, G.inRun, G.members)

/-- The group `gi` is there with codes `fc`, `mc`, in no run, all members below `c`. -/
abbrev GI (U : Statement) (gi fc mc c : ℕ) : Prop :=
  ∃ G : Group, U.groups[gi]? = some G ∧ G.code = fc ∧ G.maskCode = mc ∧ G.inRun = false ∧
    ∀ o ∈ G.members, o < c

theorem GI_of_gv {U U' : Statement} {gi fc mc c : ℕ}
    (e : (U'.groups[gi]?).map gv = (U.groups[gi]?).map gv) (h : GI U gi fc mc c) :
    GI U' gi fc mc c := by
  obtain ⟨G, hG, h1, h2, h3, h4⟩ := h
  rw [hG] at e
  obtain ⟨G', hG', e'⟩ := Option.map_eq_some_iff.1 e
  simp only [gv, Prod.mk.injEq] at e'
  obtain ⟨c1, c2, c3, c4⟩ := e'
  exact ⟨G', hG', c1.trans h1, c2.trans h2, c3.trans h3, fun o ho => h4 o (by rw [← c4]; exact ho)⟩

theorem mem_iib {α : Type} {xs : Array α} {i : ℕ} {a b : α}
    (h : a ∈ xs.insertIdxIfInBounds i b) : a = b ∨ a ∈ xs := by
  unfold Array.insertIdxIfInBounds at h
  split at h
  · exact Array.mem_insertIdx.1 h
  · exact Or.inr h

theorem wmig_msg (U : Statement) (g o : ℕ) (k : Bool) (G : Group) (o' : ℕ) :
    ((OnBytes.Slice.withMessageInGroup U g o k G).oracles[o']?).map
        (fun y => (y.shape, y.sampled)) =
      (U.oracles[o']?).map (fun y => (y.shape, y.sampled)) := by
  simp only [OnBytes.Slice.withMessageInGroup, Array.getElem?_modify]
  split <;> (cases U.oracles[o']? <;> rfl)

theorem join_inv {U U' : Statement} {g o : ℕ} {k : Bool} (h : Tw.K2.joinG U g o k = .ok U') :
    ∃ G0, U.groups[g]? = some G0 ∧ U' = OnBytes.Slice.withMessageInGroup U g o k G0 := by
  unfold Tw.K2.joinG at h
  split at h
  · rename_i d hd
    cases h
    unfold VerifiableInference.Desc.Ground.joinP at hd
    split at hd
    · obtain ⟨G0, hG0, e⟩ := Option.map_eq_some_iff.1 hd
      subst e
      exact ⟨G0, hG0, rfl⟩
    · cases hd
  · cases h

/-- A join keeps `GI` (the joined number below `c`) and every message's shape and sampled flag. -/
theorem GI_join {U U' : Statement} {g o : ℕ} {k : Bool} {gi fc mc c : ℕ}
    (h : Tw.K2.joinG U g o k = .ok U') (ho : o < c) (hI : GI U gi fc mc c) :
    GI U' gi fc mc c ∧ ∀ o' : ℕ, (U'.oracles[o']?).map (fun y => (y.shape, y.sampled)) =
      (U.oracles[o']?).map (fun y => (y.shape, y.sampled)) := by
  obtain ⟨G0, hG0, rfl⟩ := join_inv h
  refine ⟨?_, wmig_msg U g o k G0⟩
  obtain ⟨G, hG, h1, h2, h3, h4⟩ := hI
  by_cases e : g = gi
  · rw [e] at hG0
    have e2 : G0 = G := Option.some.inj (hG0.symm.trans hG)
    rw [e, e2]
    refine ⟨_, OnBytes.Slice.joined_group U gi o k G hG, h1, h2, h3, fun o' ho' => ?_⟩
    rcases mem_iib ho' with rfl | h'
    · exact ho
    · exact h4 o' h'
  · refine ⟨G, ?_, h1, h2, h3, h4⟩
    simp [OnBytes.Slice.withMessageInGroup, Array.getElem?_modify, e, hG]

theorem GI_joins {α : Type} (fo : α → ℕ) (fk : α → Bool) (g gi fc mc c : ℕ) :
    ∀ (l : List α) (U U' : Statement),
      l.foldlM (fun U a => Tw.K2.joinG U g (fo a) (fk a)) U = .ok U' → GI U gi fc mc c →
      (∀ a ∈ l, fo a < c) →
      GI U' gi fc mc c ∧ ∀ o : ℕ, (U'.oracles[o]?).map (fun y => (y.shape, y.sampled)) =
        (U.oracles[o]?).map (fun y => (y.shape, y.sampled))
  | [], U, U', h, hI, _ => by
    cases h
    exact ⟨hI, fun _ => rfl⟩
  | a :: l, U, U', h, hI, hl => by
    simp only [List.foldlM_cons] at h
    cases h1 : Tw.K2.joinG U g (fo a) (fk a) with
    | error e => rw [h1] at h; cases h
    | ok U1 =>
      rw [h1] at h
      obtain ⟨k1, k2⟩ := GI_join h1 (hl a List.mem_cons_self) hI
      obtain ⟨k3, k4⟩ := GI_joins fo fk g gi fc mc c l U1 U' h k1
        (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      exact ⟨k3, fun o => (k4 o).trans (k2 o)⟩

theorem ledger_keeps {U U' : Statement} {o : ℕ} (h : Tw.K2.closeLedgerG U o = .ok U') :
    U'.groups = U.groups ∧ ∀ o' : ℕ, (U'.oracles[o']?).map (fun y => (y.shape, y.sampled)) =
      (U.oracles[o']?).map (fun y => (y.shape, y.sampled)) := by
  unfold Tw.K2.closeLedgerG at h
  split at h
  · rename_i d hd
    unfold VerifiableInference.Desc.Ground.closeLedgerP at hd
    split at hd
    · cases hd
      cases h
      refine ⟨rfl, fun o' => ?_⟩
      show ((OnBytes.Slice.closeLedgers U [o]).oracles[o']?).map _ = _
      simp only [OnBytes.Slice.closeLedgers, List.foldl_cons, List.foldl_nil, Array.getElem?_modify]
      split <;> (cases U.oracles[o']? <;> rfl)
    · cases hd
  · cases h

theorem ledger_step {b : Prop} [Decidable b] {U U1 : Statement} {o : ℕ}
    (h : (if b then Tw.K2.closeLedgerG U o else .ok U) = .ok U1) :
    U1.groups = U.groups ∧ ∀ o' : ℕ, (U1.oracles[o']?).map (fun y => (y.shape, y.sampled)) =
      (U.oracles[o']?).map (fun y => (y.shape, y.sampled)) := by
  split at h
  · exact ledger_keeps h
  · cases h
    exact ⟨rfl, fun _ => rfl⟩

theorem withRow_grp (U : Statement) (g : ℕ) (row : Row) (g' : ℕ) :
    ((OnBytes.Slice.withRow U g row).groups[g']?).map gv = (U.groups[g']?).map gv := by
  simp only [OnBytes.Slice.withRow, Array.getElem?_modify]
  split <;> (cases U.groups[g']? <;> rfl)

theorem rowsFrom_keep {L : Type} (g : ℕ) : ∀ (l : List Row) (d d' : Desc.Plain.DState L),
    VerifiableInference.Desc.Ground.addRowsFrom g l d = some d' →
    d'.st.oracles = d.st.oracles ∧ ∀ g' : ℕ, (d'.st.groups[g']?).map gv = (d.st.groups[g']?).map gv
  | [], d, d', h => by
    simp only [VerifiableInference.Desc.Ground.addRowsFrom] at h
    cases h
    exact ⟨rfl, fun _ => rfl⟩
  | row :: l, d, d', h => by
    simp only [VerifiableInference.Desc.Ground.addRowsFrom] at h
    cases h1 : VerifiableInference.Desc.Ground.addRowP d g row with
    | none => rw [h1] at h; cases h
    | some d1 =>
      rw [h1] at h
      have k := rowsFrom_keep g l d1 d' h
      unfold VerifiableInference.Desc.Ground.addRowP at h1
      split at h1
      · cases h1
        exact ⟨k.1, fun g' => (k.2 g').trans (withRow_grp _ _ _ g')⟩
      · cases h1

theorem rows_keep {U U' : Statement} {g : ℕ} {rows : List Row}
    (h : Tw.K2.addRowsG U g rows = .ok U') :
    U'.oracles = U.oracles ∧ ∀ g' : ℕ, (U'.groups[g']?).map gv = (U.groups[g']?).map gv := by
  unfold Tw.K2.addRowsG at h
  split at h
  · rename_i d hd
    cases h
    unfold VerifiableInference.Desc.Ground.addRowsP at hd
    split at hd
    · exact rowsFrom_keep g rows _ _ hd
    · cases hd
  · cases h

/-! ## 3. The own messages' joins (G17–G22) -/

/-- **A join's eight clauses hold** (G17–G22). -/
theorem joinG_ok {U : Statement} {g o : ℕ} {kept : Bool} {G : Group} {y : OnBytes.Oracle}
    (hG : U.groups[g]? = some G) (hy : U.oracles[o]? = some y) (hs : y.sampled = true)
    (hr : G.inRun = false) (hc : y.shape.mainRows = 0 ∨ y.shape.code = G.code)
    (hm : y.shape.maskRows = 0 ∨ y.shape.maskCode = G.maskCode)
    (hn : G.members.contains o = false) (hk : kept = true → 0 < y.shape.mainRows) :
    Tw.K2.joinG U g o kept = .ok (OnBytes.Slice.withMessageInGroup U g o kept G) := by
  have hok : VerifiableInference.Desc.Ground.ok
      (VerifiableInference.Desc.Ground.joinL U g o kept) = true := by
    -- `simp` turns `G.members.contains o` into `o ∈ G.members`; `hn` stays in the `contains` form
    have hn' : o ∉ G.members := fun h => by
      rw [Array.contains_eq_true_of_mem h] at hn
      cases hn
    cases kept
    · rcases hc with h1 | h1 <;> rcases hm with h2 | h2 <;>
        simp [VerifiableInference.Desc.Ground.ok, VerifiableInference.Desc.Ground.joinL,
          VerifiableInference.Desc.Ground.has, hG, hy, hs, hr, hn', h1, h2]
    · have hp := hk rfl
      have h1 : y.shape.code = G.code := hc.elim (fun h => absurd h (by omega)) id
      rcases hm with h2 | h2 <;>
        simp [VerifiableInference.Desc.Ground.ok, VerifiableInference.Desc.Ground.joinL,
          VerifiableInference.Desc.Ground.has, hG, hy, hs, hr, hn', h1, h2, hp]
  have hok' : VerifiableInference.Desc.Ground.ok
      (VerifiableInference.Desc.Ground.joinL (Tw.K2.dOf U).st g o kept) = true := hok
  have hG' : (Tw.K2.dOf U).st.groups[g]? = some G := hG
  have e : VerifiableInference.Desc.Ground.joinP (Tw.K2.dOf U) g o kept =
      some { Tw.K2.dOf U with st := OnBytes.Slice.withMessageInGroup U g o kept G } := by
    unfold VerifiableInference.Desc.Ground.joinP
    rw [if_pos hok', hG']
    try rfl
  unfold Tw.K2.joinG
  rw [e]
  try rfl

/-- What a pair (own message, its number) needs at the state in front of its join. -/
abbrev Fit (U : Statement) (fc mc : ℕ) (q : ReqMessage × ℕ) : Prop :=
  ∃ sh : OracleShape, (U.oracles[q.2]?).map (fun y => (y.shape, y.sampled)) = some (sh, true) ∧
    (sh.mainRows = 0 ∨ sh.code = fc) ∧ (sh.maskRows = 0 ∨ sh.maskCode = mc) ∧
    (0 < q.1.life → 0 < sh.mainRows)

theorem fit_of {U U' : Statement} {fc mc : ℕ} {q : ReqMessage × ℕ}
    (e : ∀ o : ℕ, (U'.oracles[o]?).map (fun y => (y.shape, y.sampled)) =
      (U.oracles[o]?).map (fun y => (y.shape, y.sampled))) (h : Fit U fc mc q) :
    Fit U' fc mc q := by
  obtain ⟨sh, h1, h2⟩ := h
  exact ⟨sh, (e q.2).trans h1, h2⟩

/-- **The own messages' joins succeed** (consecutive numbers from `c`, all members below `c`). -/
theorem joins_ok (gi fc mc : ℕ) : ∀ (l : List (ReqMessage × ℕ)) (c : ℕ) (U : Statement)
    (G : Group), U.groups[gi]? = some G → G.code = fc → G.maskCode = mc → G.inRun = false →
    (∀ o ∈ G.members, o < c) → (∀ k q, l[k]? = some q → q.2 = c + k ∧ Fit U fc mc q) →
    ∃ U', l.foldlM (fun U y => Tw.K2.joinG U gi y.2 (decide (0 < y.1.life))) U = .ok U'
  | [], _, U, _, _, _, _, _, _, _ => ⟨U, rfl⟩
  | q :: l, c, U, G, hG, hc, hm, hr, hmem, hl => by
    obtain ⟨hq2, sh, hsh, hfc, hfm, hfk⟩ := hl 0 q rfl
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hsh
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst e1
    have hn : G.members.contains q.2 = false := by
      cases hct : G.members.contains q.2
      · rfl
      · have := hmem _ (Array.mem_of_contains_eq_true hct)
        omega
    have hj := joinG_ok (kept := decide (0 < q.1.life)) hG hy e2 hr (by rw [hc]; exact hfc)
      (by rw [hm]; exact hfm) hn (fun hk => hfk (of_decide_eq_true hk))
    simp only [List.foldlM_cons]
    rw [hj]
    exact joins_ok gi fc mc l (c + 1) _ _
      (OnBytes.Slice.joined_group U gi q.2 (decide (0 < q.1.life)) G hG) hc hm hr
      (fun o ho => by
        rcases mem_iib ho with rfl | h'
        · omega
        · have := hmem o h'
          omega)
      (fun k q' hk => by
        obtain ⟨e1, hf⟩ := hl (k + 1) q' (by simpa using hk)
        exact ⟨by omega, fit_of (wmig_msg U gi q.2 _ G) hf⟩)

/-! ## 4. The behind part at a link (F7–F9, G17–G22) -/

/-- **Plan facts on the link's own messages** (class (c)): answers (so they are sampled), main and
mask codes the frame shape's or no such rows, a life only with main rows. -/
structure OwnOk (f : ReqFrame) (m : ReqMessage) : Prop where
  answers : m.shape.answers ≠ 0
  code : m.shape.mainRows = 0 ∨ m.shape.code = f.shape.code
  mask : m.shape.maskRows = 0 ∨ m.shape.maskCode = f.shape.maskCode
  life : 0 < m.life → 0 < m.shape.mainRows

/-- The rest without its behind part. -/
def preOf {Q : Par9} {s : S9} {x : Front} {rS rL : Fmt.RoundView} {cols : List Tw.K2.Col}
    {w : SwOut} {roots K : ℕ} (r : K2Common.Rest Q s x rS rL cols w roots K) :
    RestPre Q s x rS rL roots K :=
  ⟨r.ids, r.sd, r.an, r.took, r.d, r.keptK, r.target, r.send, r.took_le, r.trees, r.roots_eq⟩

theorem ext_val {ids : Array ℕ} {N n0 a b v : ℕ} (hids : ids = (Array.range N).map (· + n0))
    (h : v ∈ ids.extract a b) : ∃ j, v = a + j + n0 ∧ a + j < b := by
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.1 h
  rw [Array.getElem?_extract] at hj
  split at hj
  · rename_i h1
    have h2 := Nat.min_le_left b ids.size
    rw [hids, Array.getElem?_map, Array.getElem?_range] at hj
    split at hj
    · exact ⟨j, (Option.some.inj hj).symm, by omega⟩
    · cases hj
  · cases hj

theorem ns_own {T : SwitchTarget} {own : List ReqMessage} {mk : OracleNotice} {k : ℕ}
    {m : ReqMessage} (hm : own[k]? = some m) :
    (switchNotices T (ReqFrame.notices own ++ #[mk]))[1 + T.kept.size + k]? =
      some ⟨m.shape, m.leafClass⟩ := by
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hm
  unfold switchNotices ReqFrame.notices
  rw [Array.getElem?_append_right (by simp <;> omega),
    Array.getElem?_append_left (by simp <;> omega)]
  simp [hm]

theorem msg_at {U : Statement} {o : ℕ} {sh : OracleShape}
    (hs : (U.oracles[o]?).map (·.shape) = some sh) (hp : Samp U o) :
    (U.oracles[o]?).map (fun y => (y.shape, y.sampled)) = some (sh, true) := by
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hs
  rw [hy, ← e]
  show some (y.shape, y.sampled) = _
  rw [hp y hy]

/-- **F7–F9 and the own messages' joins succeed behind every rest at a link.** Premises: the front
(`side_link`'s `front`), plan facts `OwnOk` on the frame's own messages (c). -/
theorem firstBehind_ok {Q : Par9} {s : S} {x : Front} {rS rL : Fmt.RoundView}
    {cols : List Tw.K2.Col} {w : SwOut} {roots K : ℕ}
    (front : firstFront s.st s.check.frame = .ok x)
    (hown : ∀ m ∈ s.check.frame.atMoment 0, OwnOk s.check.frame m)
    (r : K2Common.Rest Q (K2ChainFirst.s9 s) x rS rL cols w roots K) :
    ∃ R, Tw.K2.firstBehind w.st x w.out [] = .ok R := by
  have F := frontIs_of front
  have M := moved_of_pre (preOf r) cols
  have hb : Tw.K2.switchBehind ((preOf r).args cols) = .ok w := r.behind
  obtain ⟨cd, yv, S1, S2, S3, rows, B⟩ := VerifiableInference.Desc.First.K2.switchBehind_inv hb
  have hxg : x.f.group = s.st.groups.size := congrArg (·.group) F.fr
  have hn0 : x.st.oracles.size = s.st.oracles.size := congrArg (·.oracles.size) F.st
  have hKt : ((preOf r).args cols).T.kept.size = x.T.kept.size := rfl
  obtain ⟨mk, hothers⟩ : ∃ mk, x.others = ReqFrame.notices x.own ++ #[mk] :=
    ⟨foldMaskNotice (s.check.frame.foldShape s.check.frame.link {}), by rw [F.others, F.own]⟩
  have hoth : x.others.size = x.own.length + 1 := by rw [hothers]; simp [ReqFrame.notices]
  -- the numbers behind the switch
  have hO : w.out.others = ((preOf r).args cols).ids.extract (1 + x.T.kept.size)
      ((preOf r).args cols).ids.size := (congrArg (·.others) B.hOut).trans rfl
  have hF7 : w.out.others.size = x.others.size := by
    rw [hO, Array.size_extract, Nat.min_self, M.ids, Array.size_map, Array.size_range,
      notices_size]
    omega
  have hlt : x.own.length < w.out.others.size := by rw [hF7, hoth]; omega
  have hmin : min x.own.length w.out.others.size = x.own.length :=
    Nat.min_eq_left (Nat.le_of_lt hlt)
  have hmine : ∀ (k v : ℕ), (w.out.others.extract 0 x.own.length)[k]? = some v →
      k < x.own.length ∧ v = x.st.oracles.size + (1 + x.T.kept.size + k) := by
    intro k v h
    rw [Array.getElem?_extract] at h
    split at h
    · rename_i h1
      rw [hO, Array.getElem?_extract] at h
      split at h
      · rw [M.ids, Array.getElem?_map, Array.getElem?_range] at h
        split at h
        · have e : 1 + x.T.kept.size + (0 + k) + x.st.oracles.size = v := Option.some.inj h
          have := Nat.min_le_left x.own.length w.out.others.size
          constructor <;> omega
        · cases h
      · cases h
    · cases h
  -- the new group behind the switch (G31, g's and the copies' joins, the rows)
  have hGi : GI ((preOf r).args cols).st x.f.group s.check.frame.shape.code
      s.check.frame.shape.maskCode (x.st.oracles.size + 1 + x.T.kept.size) := by
    refine ⟨{ code := s.check.frame.shape.code, maskCode := s.check.frame.shape.maskCode }, ?_,
      rfl, rfl, rfl, fun o ho => ?_⟩
    · rw [groups_link front (preOf r) cols, hxg]; simp
    · simp at ho
  obtain ⟨h1g, h1o⟩ := ledger_step B.hLedger
  have hGS1 : GI S1 x.f.group s.check.frame.shape.code s.check.frame.shape.maskCode
      (x.st.oracles.size + 1 + x.T.kept.size) := by
    unfold GI; rw [h1g]; exact hGi
  have hg0 := id0_link front (preOf r) cols
  obtain ⟨hGS2, h2o⟩ := GI_join B.hJoinG
    (by show K2Join.id0 ((preOf r).args cols) < _; rw [hg0]; omega) hGS1
  have hJ := B.hJoinKept
  rw [← Array.foldlM_toList] at hJ
  obtain ⟨hGS3, h3o⟩ := GI_joins _ _ _ _ _ _ _ _ _ _ hJ hGS2 (fun a ha => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨j, hj1, hj2⟩ := ext_val M.ids (Array.of_mem_zip (Array.mem_toList_iff.1 ha)).1
    show a1 < _
    omega)
  obtain ⟨h4o, h4g⟩ := rows_keep B.hAdded
  have hGw := GI_of_gv (h4g x.f.group) hGS3
  have hsame : ∀ o : ℕ, (w.st.oracles[o]?).map (fun y => (y.shape, y.sampled)) =
      (((preOf r).args cols).st.oracles[o]?).map (fun y => (y.shape, y.sampled)) := fun o => by
    rw [h4o, h3o, h2o, h1o]
  -- the own messages' joins
  have hjoin : ∃ S', (OnBytes.zipT x.own (w.out.others.extract 0 x.own.length).toList).foldlM
      (fun S y => Tw.K2.joinG S x.f.group y.2 (decide (0 < y.1.life))) w.st = .ok S' := by
    obtain ⟨G, hG, hc, hm, hr, hmem⟩ := hGw
    refine joins_ok x.f.group _ _ _ (x.st.oracles.size + 1 + x.T.kept.size) w.st G hG hc hm hr
      hmem ?_
    intro k q hq
    rw [OnBytes.zipT_eq, List.getElem?_zip_eq_some, Array.getElem?_toList] at hq
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hk, hv⟩ := hmine k q.2 hq2
    have hm1 : q.1 ∈ s.check.frame.atMoment 0 := by rw [← F.own]; exact List.mem_of_getElem? hq1
    have ho := hown q.1 hm1
    have hns : (switchNotices x.T x.others)[1 + x.T.kept.size + k]? =
        some ⟨q.1.shape, q.1.leafClass⟩ := by rw [hothers]; exact ns_own hq1
    have hsp := samp_of_pre (preOf r) cols (1 + x.T.kept.size + k) _ hns ho.answers
    have hsh : (((preOf r).args cols).st.oracles[x.st.oracles.size +
        (1 + x.T.kept.size + k)]?).map (·.shape) = some q.1.shape := by
      have := M.shape (1 + x.T.kept.size + k)
      rw [hns] at this
      exact this
    refine ⟨by omega, q.1.shape, ?_, ho.code, ho.mask, ho.life⟩
    rw [hv, hsame]
    exact msg_at hsh hsp
  -- F7, F8, F9 and the joins in `firstBehind`
  cases hfb : Tw.K2.firstBehind w.st x w.out [] with
  | ok R => exact ⟨R, rfl⟩
  | error e =>
    exfalso
    unfold Tw.K2.firstBehind at hfb
    try dsimp only at hfb
    split at hfb
    · rename_i h
      simp [hF7] at h
    · split at hfb
      · rename_i h
        rw [Array.getElem?_eq_getElem hlt] at h
        cases h
      · split at hfb
        · rename_i h
          simp [Array.size_extract, hmin] at h
        · split at hfb
          · rename_i e' he
            obtain ⟨S', hS'⟩ := hjoin
            exact absurd (hS'.symm.trans he) (by intro h; cases h)
          · cases hfb

/-- `firstBehind`'s record behind `w` (`side_link`'s `beh`). -/
def behOf (x : Front) (w : SwOut) : Statement × ReqFrame × Array ℕ :=
  match Tw.K2.firstBehind w.st x w.out [] with
  | .ok R => R
  | .error _ => (w.st, x.f, #[])

/-- **`side_link`'s `behindF`** (Q3), with `beh := behOf x`. Premises: (c) `OwnOk` on the frame's
own messages and `s.st.groups.size = g` (π's group-count cell against the plan's `p.grp`);
(b) `hopen` is CT3's `left = []` (`w.opened = []`). -/
theorem behindF_link {Q : Par9} {s : S} {x : Front} {rS rL : Fmt.RoundView}
    {cols : List Tw.K2.Col} {roots K g : ℕ}
    (front : firstFront s.st s.check.frame = .ok x)
    (hown : ∀ m ∈ s.check.frame.atMoment 0, OwnOk s.check.frame m)
    (hg : s.st.groups.size = g)
    (hopen : ∀ w, K2Common.Rest Q (K2ChainFirst.s9 s) x rS rL cols w roots K → w.opened = []) :
    ∀ w, K2Common.Rest Q (K2ChainFirst.s9 s) x rS rL cols w roots K →
      Tw.K2.firstBehind w.st x w.out [] = .ok (behOf x w) ∧ w.opened = [] ∧
        (behOf x w).2.1.group = g := by
  intro w r
  obtain ⟨R, hR⟩ := firstBehind_ok front hown r
  have hbe : behOf x w = R := by unfold behOf; rw [hR]
  rw [hbe]
  obtain ⟨S', f, mine⟩ := R
  exact ⟨hR, hopen w r, group_link front hR hg⟩

end FlashVerify.Lane.Enc.K2CloseSemB

#print axioms FlashVerify.Lane.Enc.K2CloseSemB.hsamp_link
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.behindF_link
