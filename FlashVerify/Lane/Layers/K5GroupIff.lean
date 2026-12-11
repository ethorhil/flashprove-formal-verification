import FlashVerify.Lane.Layers.K5GroupHear
import FlashVerify.Lane.Layers.K5HearOk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the group run and upstream's `hear` both ways; the run's end state is K5's laid state

`K5GroupHear.hear_of_hrun` / `group_hear` go one way: a run of `Q5G` (its hearing part `hrun`)
gives upstream's `hear K5.ownC` on the run's views, with the result read off the run's log. Here:

* **Converse** (completeness of the chunk against upstream):
  - `hrun_of_fits`: rounds of the declared shape (upstream's `MaskedSum.Fits` against
    `entriesOf 0 (script K5.ownC)`) make `hrun (planG n0)` return, from any state
    (`entries_shape`: the declared entries' message bytes and draw counts are the plan codes' ops,
    `decide +kernel`).
  - **`hrun_of_hear`**: where upstream's `hear K5.ownC` returns with no round left, `hrun` returns,
    and `hear`'s record, ledger and lead are the ones read off `hrun`'s log. Upstream's direction
    used is `hear_walk`/`walk_fits` (where `hear` returns, the rounds have the declared shape; no
    premise). **`hear_iff_hrun`**: the two return together.
  - `chainD`/`crun`: the chain part of the group run alone (upstream's `queryW` and `drawRound`),
    giving the round views; **`crun_of_runFrom`** (a run of `Q5G` has a chain run whose views carry
    its hearing) and **`runFrom_of_crun`** (back). **`group_of_hear`**: on the chain run's views,
    upstream's `hear` returning makes the `Q5G` run succeed with the same record and ledger;
    **`group_iff`**: the `Q5G` run succeeds exactly when upstream's `hear` returns on the chain
    run's views.
* **The tie to K5's decision** (`K5Seat.decide_iff`, an iff, used right to left; no completeness
  lemma):
  - **`decide_of_hrun`**: at the live seat (`SeatOk`), with K5's own rounds (`p.own = K5.ownC`) and a
    ledger with room at `n0`, an `hrun` from an empty log makes `decide seatSO p s rs` say yes and lay
    exactly `laid s a (heardOf5 n0 …) (applyW {a.F with next := n0 + 1072} …)`.
  - `decide_iff_hrun`, `group_decide` and `blockStep_of_hrun` (the live route's tops) are in
    `K5GroupStored.lean`, stated at the stored plan `K5.parAt W l before A` and citing
    `K5.own_stored` for `p.own = K5.ownC` (D7) instead of binding it (15 Nov). `decide_of_hrun`
    stays generic here; every user of it cites `own_stored`.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev writesOf)
open FlashVerify.Pilot.K3Tie (W applyW)
open FlashVerify.Transcript.Call (wordsBA)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn)
open FlashVerify.Lane.Layers.HA (chalsOf)
open FlashVerify.Lane.Layers.K5 (SeatOk laid)

attribute [local irreducible] planG

/-! ## 1. One round: the op returns at its counts -/

theorem hstep_some (o : Op) (slot cst : ℕ) (σ : HS) (sent drawn : List E)
    (hs : sent.length = o.sent) (hd : drawn.length = o.drawn) :
    ∃ σ', hstep o slot cst σ sent drawn = some σ' := by
  unfold hstep
  rw [if_pos hs]
  cases o with
  | rnd d =>
    rcases drawn with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [Op.drawn] at hd
    exact ⟨_, rfl⟩
  | yr dY =>
    rcases drawn with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [Op.drawn] at hd
    exact ⟨_, rfl⟩
  | val n keep =>
    rcases drawn with _ | ⟨x, l⟩ <;> simp [Op.drawn] at hd
    exact ⟨_, rfl⟩
  | beg L ts tset =>
    rcases drawn with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [Op.drawn] at hd
    exact ⟨_, rfl⟩
  | bat L tk =>
    rcases drawn with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [Op.drawn] at hd
    exact ⟨_, rfl⟩
  | pt n =>
    simp only [Op.drawn] at hd
    exact ⟨_, if_pos hd⟩

/-- The op's counts as an entry's (message bytes, draws). -/
def shapeOp (o : Op) : ℕ × ℕ := (24 * o.sent, o.drawn)

theorem hstepV_some (e : ChunkVmM.PlanE NC 2) (h : HS) (r : Fmt.RoundView) (en : Fmt.Entry)
    (hf : MaskedSum.Fit en r) (he : (en.msg, en.drawE) = shapeOp (opC e.1)) :
    ∃ h', hstepV e h r = some h' := by
  obtain ⟨⟨s, hs, hm⟩, hd⟩ := hf
  simp only [shapeOp, Prod.mk.injEq] at he
  have hsl : s.length = (opC e.1).sent := by omega
  obtain ⟨h', hh⟩ := hstep_some (opC e.1) e.2[0] e.2[1] h s (r.drawn.elems.map OnBytes.E.ofTriple)
    hsl (by rw [List.length_map, hd, he.2])
  exact ⟨h', by simp only [hstepV, hs, Option.bind_some]; exact hh⟩

/-- **`hrun` returns on rounds of the plan's shape**, from any state. -/
theorem hrun_some : ∀ (pl : List (ChunkVmM.PlanE NC 2)) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (h : HS), es.map (fun en => (en.msg, en.drawE)) = pl.map (fun e => shapeOp (opC e.1)) →
    MaskedSum.Fits es rs → ∃ h', hrun pl h rs = some h'
  | [], [], [], h, _, _ => ⟨h, rfl⟩
  | [], _ :: _, _, _, he, _ => by simp at he
  | _ :: _, [], _, _, he, _ => by simp at he
  | _ :: _, _ :: _, [], _, _, hf => hf.elim
  | [], [], _ :: _, _, _, hf => hf.elim
  | e :: pl, en :: es, r :: rs, h, he, hf => by
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨h1, e1⟩ := hstepV_some e h r en hf.1 he.1
    obtain ⟨h', e2⟩ := hrun_some pl es rs h1 he.2 hf.2
    exact ⟨h', by simp only [hrun, e1, Option.bind_some]; exact e2⟩

/-! ## 2. The declared entries are the plan's ops -/

/-- The counts of code `j` (0 off the codes). -/
def shapeN (j : ℕ) : ℕ × ℕ := if h : j < NC then shapeOp (opC ⟨j, h⟩) else (0, 0)

theorem planFrom_codes : ∀ (l : List ℕ) (nx kv se : ℕ), (∀ j ∈ l, j < NC) →
    (planFrom l nx kv se).map (fun e => e.1.val) = l
  | [], _, _, _, _ => rfl
  | j :: l, nx, kv, se, hl => by
    have hj : j < NC := hl j (by simp)
    have ih := fun nx kv se => planFrom_codes l nx kv se (fun i hi => hl i (by simp [hi]))
    simp only [planFrom, dif_pos hj]
    split <;> simp [ih]

theorem planG_shape (n0 : ℕ) :
    (planG n0).map (fun e => shapeOp (opC e.1)) = codesG.map shapeN := by
  have e1 : (fun e : ChunkVmM.PlanE NC 2 => shapeOp (opC e.1)) = shapeN ∘ (fun e => e.1.val) := by
    funext e
    simp only [Function.comp, shapeN, dif_pos e.1.isLt]
  rw [e1, ← List.map_map]
  unfold planG
  rw [planFrom_codes _ _ _ _ codesG_lt]

/-- **The declared entries of K5's own rounds have the plan codes' counts**, round for round. -/
theorem entries_shape :
    (entriesOf 0 (script K5.ownC)).map (fun en => (en.msg, en.drawE)) = codesG.map shapeN := by
  decide +kernel

/-- **Rounds of the declared shape make the small-step hear return** (from any state). -/
theorem hrun_of_fits (n0 : ℕ) (h : HS) (rs : List Fmt.RoundView)
    (hf : MaskedSum.Fits (entriesOf 0 (script K5.ownC)) rs) : ∃ h', hrun (planG n0) h rs = some h' :=
  hrun_some _ _ rs h (entries_shape.trans (planG_shape n0).symm) hf

/-! ## 3. The converse at the hearing -/

/-- Where upstream's `hear` returns, the rounds it used have the declared shape (upstream's
`hear_walk` and `walk_fits`; no premise). -/
theorem fits_of_hear {F G : Fork} {rs rest : List Fmt.RoundView} {H : Heard} {l : ℕ}
    (hh : hear K5.ownC (F, rs, 0) = some (H, G, rest, l)) :
    ∃ used, rs = used ++ rest ∧ MaskedSum.Fits (entriesOf 0 (script K5.ownC)) used :=
  walk_fits (script K5.ownC) rs 0 (rest, l) (leadOk_zero _) (hear_walk hh)

/-- **The small-step hear is upstream's `hear` (converse).** Where `hear K5.ownC` returns with no
round left, the small-step hear `hrun (planG n0)` returns from an empty log, and `hear`'s record,
ledger and lead are the ones `hear_of_hrun` reads off its log. -/
theorem hrun_of_hear (F0 : Fork) (n0 : ℕ) (hn0 : F0.next = n0)
    (hfree : MaskedSum.FreeIn F0 n0 (n0 + 1072)) (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns)
    (h0 : HS) (hev : h0.ev = []) (rs : List Fmt.RoundView) (H : Heard) (G : Fork) (l : ℕ)
    (hh : hear K5.ownC (F0, rs, 0) = some (H, G, [], l)) :
    ∃ h', hrun (planG n0) h0 rs = some h' ∧ H = heardOf5 n0 (chalsOf h'.ev) ∧
      G = applyW { F0 with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0) ∧ l = 0 := by
  obtain ⟨used, hu, hf⟩ := fits_of_hear hh
  rw [List.append_nil] at hu
  rw [← hu] at hf
  obtain ⟨h', hr⟩ := hrun_of_fits n0 h0 rs hf
  have e := (hh.symm.trans (hear_of_hrun F0 n0 hn0 hfree hv hm h0 h' rs hev hr))
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact ⟨h', hr, e.1, e.2.1, e.2.2.2⟩

/-- **Upstream's `hear` returns exactly when the small-step hear does** (ledger with room at `n0`,
empty start log). -/
theorem hear_iff_hrun (F0 : Fork) (n0 : ℕ) (hn0 : F0.next = n0)
    (hfree : MaskedSum.FreeIn F0 n0 (n0 + 1072)) (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns)
    (h0 : HS) (hev : h0.ev = []) (rs : List Fmt.RoundView) :
    (∃ H G l, hear K5.ownC (F0, rs, 0) = some (H, G, [], l)) ↔ ∃ h', hrun (planG n0) h0 rs = some h' := by
  constructor
  · rintro ⟨H, G, l, hh⟩
    obtain ⟨h', hr, -⟩ := hrun_of_hear F0 n0 hn0 hfree hv hm h0 hev rs H G l hh
    exact ⟨h', hr⟩
  · rintro ⟨h', hr⟩
    exact ⟨_, _, _, hear_of_hrun F0 n0 hn0 hfree hv hm h0 h' rs hev hr⟩

/-! ## 4. The chain part alone, and the converse at the group run -/

/-- **The chain round alone** (as `chainStep`), keeping the drawn record. -/
def chainD (lab r0 wk : ℕ) (s : Fin NC) (p : ℕ) (rho : ByteArray) (w : List UInt64 × ℕ) :
    Option (ByteArray × Fmt.Drawn) :=
  match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, rho, r0 + p⟩ (wordsBA w.1) (kindC s)
      (workC wk s) w.2 (KbC s) with
  | none => none
  | some (c, blocks) => some (c.rho, Fmt.drawRound .two (entC s) (kindC s) (Fmt.rowOf blocks))

theorem chainStep_eq (lab r0 wk : ℕ) (s : Fin NC) (p : ℕ) (rho : ByteArray) (w : List UInt64 × ℕ) :
    chainStep lab r0 wk s p rho w =
      (chainD lab r0 wk s p rho w).map fun x => (x.1, x.2.elems.map OnBytes.E.ofTriple) := by
  unfold chainStep chainD
  split <;> simp_all

/-- **The chain run of the group**: the chain rounds alone (the plan's code at each round, the
word count, `queryW`, `drawRound`), giving the next chain value and the round views. -/
def crun (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) :
    ℕ → ℕ → ByteArray → Option (ByteArray × List Fmt.RoundView)
  | _, 0, rho => some (rho, [])
  | k, m + 1, rho =>
    match (planG n0)[k]? with
    | none => none
    | some (s, _) =>
      if (ws k).1.length = nWC s then
        match chainD lab r0 wk s k rho (ws k) with
        | none => none
        | some (rho', d) => (crun lab r0 wk n0 ws (k + 1) m rho').map fun x => (x.1, viewOf (ws k).1 d :: x.2)
      else none

theorem drop_planG {n0 k : ℕ} {e : ChunkVmM.PlanE NC 2} (h : (planG n0)[k]? = some e) :
    (planG n0).drop k = e :: (planG n0).drop (k + 1) := by
  obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hk, he]

theorem hstepV_view (e : ChunkVmM.PlanE NC 2) (h : HS) (ws : List UInt64) (d : Fmt.Drawn) :
    hstepV e h (viewOf ws d) =
      hstep (opC e.1) e.2[0] e.2[1] h (K3S.elems3 ws) (d.elems.map OnBytes.E.ofTriple) := by
  simp only [hstepV, viewOf, scalars_itemsOf, Option.bind_some]

/-- **A run of `Q5G` has a chain run** whose views carry its hearing (`hrun`). -/
theorem crun_of_runFrom (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) :
    ∀ (m k : ℕ) (σ σ' : GS), k + m = 162 → (Q5G lab r0 wk n0).runFrom ws k m σ = some σ' →
      ∃ rs, crun lab r0 wk n0 ws k m σ.rho = some (σ'.rho, rs) ∧
        hrun ((planG n0).drop k) σ.h rs = some σ'.h
  | 0, k, σ, σ', hk, H => by
    have H2 : some σ = some σ' := H
    cases H2
    refine ⟨[], rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [planG_length]; omega)]
    rfl
  | m + 1, k, σ, σ', hk, H => by
    have H2 : ((Q5G lab r0 wk n0).step k σ (ws k)).bind ((Q5G lab r0 wk n0).runFrom ws (k + 1) m) =
        some σ' := H
    obtain ⟨σ1, h1, H'⟩ := Option.bind_eq_some_iff.mp H2
    obtain ⟨rs, hc, hr⟩ := crun_of_runFrom lab r0 wk n0 ws m (k + 1) σ1 σ' (by omega) H'
    simp only [Q5G] at h1
    unfold stepAt at h1
    cases hga : (planG n0)[k]? with
    | none => rw [hga] at h1; cases h1
    | some e =>
      obtain ⟨s, a⟩ := e
      rw [hga] at h1
      simp only at h1
      split_ifs at h1 with hw
      rw [chainStep_eq] at h1
      cases hd : chainD lab r0 wk s k σ.rho (ws k) with
      | none => rw [hd] at h1; cases h1
      | some x =>
        obtain ⟨rho1, d⟩ := x
        rw [hd] at h1
        simp only [Option.map_some, Option.map_eq_some_iff] at h1
        obtain ⟨h1', hh, rfl⟩ := h1
        refine ⟨viewOf (ws k).1 d :: rs, ?_, ?_⟩
        · simp only [crun, hga, if_pos hw.1, hd, hc, Option.map_some]
        · rw [drop_planG hga]
          simp only [hrun, hstepV_view, hh, Option.bind_some]
          exact hr

/-- **A chain run and an `hrun` on its views make a run of `Q5G`** (with the chain run's chain value
and `hrun`'s hearing state), when every sent word is below the prime (`hws`; `stepAt` asks it,
`crun` does not). -/
theorem runFrom_of_crun (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j)
    (hws : ∀ j, ∀ x ∈ (ws j).1, x.toNat < FlashVerify.Draw.P) :
    ∀ (m k : ℕ) (rho rho' : ByteArray) (rs : List Fmt.RoundView) (h h' : HS),
      crun lab r0 wk n0 ws k m rho = some (rho', rs) → hrun ((planG n0).drop k) h rs = some h' →
      (Q5G lab r0 wk n0).runFrom ws k m ⟨rho, h⟩ = some ⟨rho', h'⟩
  | 0, k, rho, rho', rs, h, h', hc, hr => by
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have e : h' = h := by
      cases hp : (planG n0).drop k with
      | nil => rw [hp] at hr; exact (Option.some.inj hr).symm
      | cons e pl => rw [hp] at hr; simp [hrun] at hr
    subst e
    rfl
  | m + 1, k, rho, rho', rs, h, h', hc, hr => by
    cases hga : (planG n0)[k]? with
    | none => simp [crun, hga] at hc
    | some e =>
      obtain ⟨s, a⟩ := e
      simp only [crun, hga] at hc
      split_ifs at hc with hw
      cases hd : chainD lab r0 wk s k rho (ws k) with
      | none => rw [hd] at hc; cases hc
      | some x =>
        obtain ⟨rho1, d⟩ := x
        rw [hd] at hc
        simp only [Option.map_eq_some_iff] at hc
        obtain ⟨⟨rho2, rs1⟩, hc1, he⟩ := hc
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [drop_planG hga] at hr
        simp only [hrun, hstepV_view, Option.bind_eq_some_iff] at hr
        obtain ⟨h1, hh, hr1⟩ := hr
        have hs : (Q5G lab r0 wk n0).step k ⟨rho, h⟩ (ws k) = some ⟨rho1, h1⟩ := by
          simp only [Q5G]
          unfold stepAt
          rw [hga]
          simp only
          rw [if_pos ⟨hw, hws k⟩, chainStep_eq, hd]
          simp [hh]
        show ((Q5G lab r0 wk n0).step k ⟨rho, h⟩ (ws k)).bind
          ((Q5G lab r0 wk n0).runFrom ws (k + 1) m) = _
        rw [hs, Option.bind_some]
        exact runFrom_of_crun lab r0 wk n0 ws hws m (k + 1) rho1 rho2 rs1 h1 h' hc1 hr1

/-- **Upstream's `hear` returning makes the group run succeed (converse of `group_hear`).** On the
views of the group's chain run (`crun`), when `hear K5.ownC` returns from a ledger with room at `n0`
with no round left, the run of `Q5G` from an empty log succeeds, ends at the chain run's value, and
`hear`'s record, ledger and lead are the ones read off the run's log. Needs every sent word below
the prime (`hws`). -/
theorem group_of_hear (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j)
    (hws : ∀ j, ∀ x ∈ (ws j).1, x.toNat < FlashVerify.Draw.P) (rho rho' : ByteArray)
    (rs : List Fmt.RoundView) (hc : crun lab r0 wk n0 ws 0 162 rho = some (rho', rs))
    (F0 : Fork) (hn0 : F0.next = n0) (hfree : MaskedSum.FreeIn F0 n0 (n0 + 1072))
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) (h0 : HS) (hev : h0.ev = [])
    (H : Heard) (G : Fork) (l : ℕ) (hh : hear K5.ownC (F0, rs, 0) = some (H, G, [], l)) :
    ∃ h', (Q5G lab r0 wk n0).runFrom ws 0 162 ⟨rho, h0⟩ = some ⟨rho', h'⟩ ∧
      H = heardOf5 n0 (chalsOf h'.ev) ∧
      G = applyW { F0 with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0) ∧ l = 0 := by
  obtain ⟨h', hr, e⟩ := hrun_of_hear F0 n0 hn0 hfree hv hm h0 hev rs H G l hh
  exact ⟨h', runFrom_of_crun lab r0 wk n0 ws hws 162 0 rho rho' rs h0 h' hc
    (by rw [List.drop_zero]; exact hr), e⟩

/-- **The group run succeeds exactly when upstream's `hear` returns** on the chain run's views
(ledger with room at `n0`, empty start log), when every sent word is below the prime (`hws`). -/
theorem group_iff (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j)
    (hws : ∀ j, ∀ x ∈ (ws j).1, x.toNat < FlashVerify.Draw.P) (rho rho' : ByteArray)
    (rs : List Fmt.RoundView) (hc : crun lab r0 wk n0 ws 0 162 rho = some (rho', rs))
    (F0 : Fork) (hn0 : F0.next = n0) (hfree : MaskedSum.FreeIn F0 n0 (n0 + 1072))
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) (h0 : HS) (hev : h0.ev = []) :
    (∃ σ', (Q5G lab r0 wk n0).runFrom ws 0 162 ⟨rho, h0⟩ = some σ') ↔
      ∃ H G, hear K5.ownC (F0, rs, 0) = some (H, G, [], 0) := by
  constructor
  · rintro ⟨σ', H⟩
    obtain ⟨rs', hc', hr⟩ := crun_of_runFrom lab r0 wk n0 ws 162 0 ⟨rho, h0⟩ σ' rfl H
    have e := hc.symm.trans hc'
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    rw [List.drop_zero] at hr
    exact ⟨_, _, hear_of_hrun F0 n0 hn0 hfree hv hm h0 σ'.h rs hev hr⟩
  · rintro ⟨H, G, hh⟩
    obtain ⟨h', hr, -⟩ := group_of_hear lab r0 wk n0 ws hws rho rho' rs hc F0 hn0 hfree hv hm h0 hev H G 0 hh
    exact ⟨_, hr⟩

/-! ## 5. The tie to K5's decision at the live seat -/

/-- **The chunk's hearing makes K5's decision say yes and lay this state.** At the live seat
(`SeatOk`), with K5's own rounds and a ledger with room at `n0`, an `hrun` of the plan from an empty
log makes `decide seatSO` say yes on the same views, laying the record and ledger read off the log
(`K5Seat.decide_iff`, right to left; `hear_of_hrun`). -/
theorem decide_of_hrun (p : Par) (hp : p.own = K5.ownC) {s : S} {a : AttOwn} (hs : SeatOk s a)
    (n0 : ℕ) (hn0 : a.F.next = n0) (hfree : MaskedSum.FreeIn a.F n0 (n0 + 1072))
    (hv : a.F.vp.size = a.F.ns) (hm : a.F.mf.size = a.F.ns) (h0 h' : HS) (hev : h0.ev = [])
    (rs : List Fmt.RoundView) (H : hrun (planG n0) h0 rs = some h') :
    decide seatSO p s rs = .ok (laid s a (heardOf5 n0 (chalsOf h'.ev))
      (applyW { a.F with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0))) :=
  (K5.decide_iff p s _ rs).2 ⟨hs.owed, a, _, _, hs.here, hs.laidLookup, hs.notHeard, hs.noMark,
    by rw [hp]; exact hear_of_hrun a.F n0 hn0 hfree hv hm h0 h' rs hev H, rfl⟩

/-- The sealed digest is not read by the small-step hear. -/
theorem hrun_noDigest : ∀ (pl : List (ChunkVmM.PlanE NC 2)) (h : HS) (rs : List Fmt.RoundView),
    hrun pl h (rs.map VerifiableInference.Desc.noDigest) = hrun pl h rs
  | [], _, [] => rfl
  | [], _, _ :: _ => rfl
  | _ :: _, _, [] => rfl
  | e :: pl, h, r :: rs => by
    have ih : ∀ h', hrun pl h' (rs.map VerifiableInference.Desc.noDigest) = hrun pl h' rs :=
      fun h' => hrun_noDigest pl h' rs
    simp only [List.map_cons, hrun, ih]
    rfl

end FlashVerify.Lane.Layers.K5G

