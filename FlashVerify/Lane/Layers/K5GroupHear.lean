import FlashVerify.Lane.Layers.K5GroupSeq
import FlashVerify.Lane.Layers.HA.Counter
import FlashVerify.Lane.Layers.HA.FormValue
import FlashVerify.Lane.Layers.HA.Heard

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the small-step hear is upstream's `hear` (K5 group step)

`K5GroupSeq.Q5G` runs a K5 group step round by round; its hearing part is `hstep`. Here:

* `hrun`: the hearing part folded over the plan and the round views (`viewOf`: the message's
  triples as `.e` items and the round's draws); **`runFrom_hrun`**: a run of `Q5G` over the 162
  rounds gives 162 views on which `hrun` returns the run's hearing state.
* **`hear_of_hrun`** (forward equivalence): on a ledger with room (`n0 … n0 + 1072` free, the
  ledger's lists of the plan's length), when `hrun (planG n0)` returns `h'` from an empty log,
  upstream's `hear K5.ownC` returns `(H, G, [], 0)` with
  - `G = applyW {F0 with next := n0 + 1072} (writesOf h'.ev ++ skelG n0)`: the logged writes, then
    the eight sums' skeleton writes `(0, -1)` (plan data, not logged);
  - `H = heardOf5 n0 (chalsOf h'.ev)`: the heard record read off the logged values by the plan.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW writesOf)
open FlashVerify.Pilot.K3Tie (W setW runW applyW)
open VerifiableInference.Desc.Part.MaskedSum (Var complete valueAt powersFrom FreeIn Call Read)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.First.Att.P

attribute [local irreducible] planG

/-! ## 1. Views and the hearing's fold -/

/-- A message's words as a view's items: triples as `.e`. -/
def itemsOf : List UInt64 → List Fmt.ItemValue
  | a :: b :: c :: l => .e (a, b, c) :: itemsOf l
  | _ => []

theorem scalars_itemsOf : ∀ l : List UInt64, MaskedSum.scalars (itemsOf l) = some (K3S.elems3 l)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: l => by
    simp [itemsOf, MaskedSum.scalars, scalars_itemsOf l, K3S.elems3]

/-- A round view from the message words and the draws. -/
def viewOf (ws : List UInt64) (d : Fmt.Drawn) : Fmt.RoundView := ⟨itemsOf ws, d⟩

/-- The hearing part of one round on a view. -/
def hstepV (e : ChunkVmM.PlanE NC 2) (h : HS) (r : Fmt.RoundView) : Option HS :=
  (MaskedSum.scalars r.vals).bind fun sent =>
    hstep (opC e.1) e.2[0] e.2[1] h sent (r.drawn.elems.map OnBytes.E.ofTriple)

/-- **The hearing part folded** over plan entries and views, one for one. -/
def hrun : List (ChunkVmM.PlanE NC 2) → HS → List Fmt.RoundView → Option HS
  | [], h, [] => some h
  | e :: pl, h, r :: rs => (hstepV e h r).bind fun h' => hrun pl h' rs
  | _, _, _ => none

theorem hrun_cons (e : ChunkVmM.PlanE NC 2) (pl : List (ChunkVmM.PlanE NC 2)) (h h'' : HS)
    (rs : List Fmt.RoundView) (H : hrun (e :: pl) h rs = some h'') :
    ∃ r rs' h1, rs = r :: rs' ∧ hstepV e h r = some h1 ∧ hrun pl h1 rs' = some h'' := by
  cases rs with
  | nil => simp [hrun] at H
  | cons r rs' =>
    simp only [hrun, Option.bind_eq_some_iff] at H
    obtain ⟨h1, a, b⟩ := H
    exact ⟨r, rs', h1, rfl, a, b⟩

theorem hrun_append : ∀ (a b : List (ChunkVmM.PlanE NC 2)) (h h'' : HS) (rs : List Fmt.RoundView),
    hrun (a ++ b) h rs = some h'' →
      ∃ rs1 rs2 h1, rs = rs1 ++ rs2 ∧ rs1.length = a.length ∧ hrun a h rs1 = some h1 ∧
        hrun b h1 rs2 = some h''
  | [], b, h, h'', rs, H => ⟨[], rs, h, rfl, rfl, rfl, H⟩
  | e :: a, b, h, h'', rs, H => by
    obtain ⟨r, rs', h1, rfl, h1e, H'⟩ := hrun_cons e (a ++ b) h h'' rs H
    obtain ⟨rs1, rs2, h2, rfl, hl, ha, hb⟩ := hrun_append a b h1 h'' rs' H'
    refine ⟨r :: rs1, rs2, h2, rfl, by simp [hl], ?_, hb⟩
    simp [hrun, h1e, ha]

/-! ## 2. The chain split: a run of `Q5G` gives views -/

theorem planFrom_length : ∀ (l : List ℕ) (nx kv se : ℕ), (∀ j ∈ l, j < NC) →
    (planFrom l nx kv se).length = l.length
  | [], _, _, _, _ => rfl
  | j :: l, nx, kv, se, hl => by
    have hj : j < NC := hl j (by simp)
    have ih := fun nx kv se => planFrom_length l nx kv se (fun i hi => hl i (by simp [hi]))
    simp only [planFrom, dif_pos hj]
    split <;> simp [ih]

theorem planG_length (n0 : ℕ) : (planG n0).length = 162 := by
  unfold planG
  rw [planFrom_length _ _ _ _ codesG_lt]
  exact codesG_length

theorem chainStep_some {lab r0 wk : ℕ} {s : Fin NC} {p : ℕ} {rho : ByteArray} {w : List UInt64 × ℕ}
    {rho' : ByteArray} {ds : List E} (h : chainStep lab r0 wk s p rho w = some (rho', ds)) :
    ∃ d : Fmt.Drawn, d.elems.map OnBytes.E.ofTriple = ds := by
  unfold chainStep at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.2⟩

/-- **A run of the group gives the views**: from round `k`, `m` steps of `Q5G` give `m` views
(their items the messages' triples) on which `hrun` over the plan from `k` returns the run's
hearing state. -/
theorem runFrom_hrun (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) :
    ∀ (m k : ℕ) (σ σ' : GS), k + m = 162 → (Q5G lab r0 wk n0).runFrom ws k m σ = some σ' →
      ∃ rs : List Fmt.RoundView, rs.length = m ∧
        (∀ j (hj : j < rs.length), (rs[j]).vals = itemsOf (ws (k + j)).1) ∧
        hrun ((planG n0).drop k) σ.h rs = some σ'.h
  | 0, k, σ, σ', hk, H => by
    have H2 : some σ = some σ' := H
    cases H2
    refine ⟨[], rfl, fun j hj => absurd hj (by simp), ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [planG_length]; omega)]
    rfl
  | m + 1, k, σ, σ', hk, H => by
    have H2 : ((Q5G lab r0 wk n0).step k σ (ws k)).bind ((Q5G lab r0 wk n0).runFrom ws (k + 1) m) =
        some σ' := H
    obtain ⟨σ1, h1, H'⟩ := Option.bind_eq_some_iff.mp H2
    obtain ⟨rs, hl, hv, hr⟩ := runFrom_hrun lab r0 wk n0 ws m (k + 1) σ1 σ' (by omega) H'
    have hk' : k < (planG n0).length := by rw [planG_length]; omega
    obtain ⟨⟨s, a⟩, hga⟩ : ∃ e, (planG n0)[k]? = some e := ⟨_, List.getElem?_eq_getElem hk'⟩
    have hdrop : (planG n0).drop k = (s, a) :: (planG n0).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk']
      congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem hk').symm.trans hga)
    simp only [Q5G] at h1
    unfold stepAt at h1
    rw [hga] at h1
    simp only at h1
    split_ifs at h1 with hw
    split at h1
    · cases h1
    · rename_i rho' ds hcs
      obtain ⟨d, hd⟩ := chainStep_some hcs
      simp only [Option.map_eq_some_iff] at h1
      obtain ⟨h', hh, rfl⟩ := h1
      refine ⟨viewOf (ws k).1 d :: rs, by simp [hl], fun j hj => ?_, ?_⟩
      · cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem_cons_succ]
          rw [hv j (by simpa using hj), show k + 1 + j = k + (j + 1) by omega]
      · rw [hdrop]
        generalize (planG n0).drop (k + 1) = P at hr ⊢
        show (hstepV (s, a) σ.h _).bind (fun h' => hrun P h' rs) = _
        simp only [hstepV, viewOf, scalars_itemsOf, Option.bind_some, hd]
        rw [hh]
        exact hr

/-! ## 3. One round's op, inverted -/

/-- A begin's target. -/
def begT (ts : TSrc) (sent : List E) (tp : E) : E :=
  match ts with
  | .sent j => slotT (sent.getD j zeroE)
  | .carried => tp

/-- The carried target after a begin. -/
def begTp (tset : Option ℕ) (sent : List E) (tp : E) : E :=
  match tset with
  | some j => slotT (sent.getD j zeroE)
  | none => tp

/-- A begin round's state. -/
def begH (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot : ℕ) (h : HS) (sent : List E) (eps : E) : HS :=
  let T := begT ts sent h.tp
  let ev' := h.ev ++ (runW slot (sent.take L) oneE).map evOfW ++ [.chal eps, .chal T] ++ padEv (8 * L + 10)
  { h with claim := addE (sent.getD L zeroE) (mulE eps T), tp := begTp tset sent h.tp, ev := ev' }

/-- A values round's state. -/
def valH (n : ℕ) (keep : Bool) (slot cst : ℕ) (h : HS) (vals : List E) : HS :=
  let vw' := if keep then oddOf vals else h.vw
  let ev' := h.ev ++ (runW (slot + cst) vals h.beta).map evOfW ++ padEv (8 * n)
  { h with vw := vw', ev := ev' }

/-- A batch round's target. -/
def batT (L : ℕ) (tk : TK) (slot cst : ℕ) (h : HS) (sent : List E) (x : E) : E :=
  match tk with
  | .zero => zeroE
  | .vw => pubT (batched 20 (pw x 20) cst 2 1) (lookVW cst h.vw)
  | .takes => pubT (batched L (pw x L) slot 1 0) (lookT slot sent)

/-- A batch round's state. -/
def batH (L : ℕ) (tk : TK) (slot cst : ℕ) (h : HS) (sent : List E) (x : E) : HS :=
  let t := batT L tk slot cst h sent x
  let ev' := h.ev ++ (runW slot sent oneE).map evOfW ++ [.chal x, .chal t] ++ padEv (8 * L + 10)
  { h with tp := t, ev := ev' }

/-- The op of a variable's round. -/
def opV : Var → Op
  | .plain d => .rnd d
  | .point _ d => .yr (d - 1)

/-- A variable K5 sums: plain, or the further variable read at 0. -/
def OKVar (v : Var) : Prop := (∃ d, v = .plain d) ∨ ∃ d, v = .point zeroE (d + 1)

/-- Whether a variable is the further one (read at a point). -/
def isPt : Var → Bool
  | .plain _ => false
  | .point _ _ => true

/-- A variable's round on the state (no `match` on the variable: the kernel chokes on a match whose
branch computes with the variable, lean-pitfalls). -/
def stepR (v : Var) (s : List E) (r : E) (h : HS) : HS :=
  let c := valueAt (complete v s h.claim) r
  { h with claim := c, beta := bif isPt v then r else h.beta, ev := h.ev ++ [.chal r, .chal c] }

/-- The variables' rounds on the state. -/
def runR : List Var → List (List E × E) → HS → HS
  | v :: vs, (s, r) :: l, h => runR vs l (stepR v s r h)
  | _, _, h => h

theorem drawn_len {r : Fmt.RoundView} {l : List E} (h : r.drawn.elems.map OnBytes.E.ofTriple = l) :
    r.drawn.elems.length = l.length := by
  rw [← h, List.length_map]

theorem inv_beg {e : ChunkVmM.PlanE NC 2} {L : ℕ} {ts : TSrc} {tset : Option ℕ}
    (ho : opC e.1 = .beg L ts tset) {h h' : HS} {r : Fmt.RoundView} (H : hstepV e h r = some h') :
    ∃ sent eps, MaskedSum.scalars r.vals = some sent ∧ sent.length = L + 1 ∧
      r.drawn.elems.map OnBytes.E.ofTriple = [eps] ∧ h' = begH L ts tset e.2[0] h sent eps := by
  unfold hstepV at H
  obtain ⟨sent, hs, H⟩ := Option.bind_eq_some_iff.mp H
  unfold hstep at H
  rw [ho] at H
  split_ifs at H with hl
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨eps, _ | ⟨y, t⟩⟩
  · cases H
  · refine ⟨sent, eps, hs, hl, rfl, ?_⟩
    simp only [Option.some.injEq] at H
    rw [← H]
    cases ts <;> cases tset <;> rfl
  · cases H

theorem inv_val {e : ChunkVmM.PlanE NC 2} {n : ℕ} {keep : Bool}
    (ho : opC e.1 = .val n keep) {h h' : HS} {r : Fmt.RoundView} (H : hstepV e h r = some h') :
    ∃ vals, MaskedSum.scalars r.vals = some vals ∧ vals.length = n ∧
      r.drawn.elems.map OnBytes.E.ofTriple = [] ∧ h' = valH n keep e.2[0] e.2[1] h vals := by
  unfold hstepV at H
  obtain ⟨sent, hs, H⟩ := Option.bind_eq_some_iff.mp H
  unfold hstep at H
  rw [ho] at H
  split_ifs at H with hl
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨eps, t⟩
  · refine ⟨sent, hs, hl, rfl, ?_⟩
    simp only [Option.some.injEq] at H
    rw [← H]
    rfl
  · cases H

theorem inv_bat {e : ChunkVmM.PlanE NC 2} {L : ℕ} {tk : TK}
    (ho : opC e.1 = .bat L tk) {h h' : HS} {r : Fmt.RoundView} (H : hstepV e h r = some h') :
    ∃ sent x, MaskedSum.scalars r.vals = some sent ∧ sent.length = L ∧
      r.drawn.elems.map OnBytes.E.ofTriple = [x] ∧ h' = batH L tk e.2[0] e.2[1] h sent x := by
  unfold hstepV at H
  obtain ⟨sent, hs, H⟩ := Option.bind_eq_some_iff.mp H
  unfold hstep at H
  rw [ho] at H
  split_ifs at H with hl
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨x, _ | ⟨y, t⟩⟩
  · cases H
  · refine ⟨sent, x, hs, hl, rfl, ?_⟩
    simp only [Option.some.injEq] at H
    rw [← H]
    cases tk <;> rfl
  · cases H

theorem inv_pt {e : ChunkVmM.PlanE NC 2} {n : ℕ}
    (ho : opC e.1 = .pt n) {h h' : HS} {r : Fmt.RoundView} (H : hstepV e h r = some h') :
    MaskedSum.scalars r.vals = some [] ∧ (r.drawn.elems.map OnBytes.E.ofTriple).length = n ∧
      h' = { h with ev := h.ev ++ (r.drawn.elems.map OnBytes.E.ofTriple).map Ev.chal ++ padEv (5 * n) } := by
  unfold hstepV at H
  obtain ⟨sent, hs, H⟩ := Option.bind_eq_some_iff.mp H
  unfold hstep at H
  rw [ho] at H
  split_ifs at H with hl
  simp only at H
  split_ifs at H with hn
  have h0 : sent = [] := List.eq_nil_of_length_eq_zero hl
  subst h0
  refine ⟨hs, hn, ?_⟩
  simp only [Option.some.injEq] at H
  exact H.symm

theorem roundOf_of {r : Fmt.RoundView} {sent : List E} {x : E} {n : ℕ}
    (hs : MaskedSum.scalars r.vals = some sent) (hl : sent.length = n)
    (hd : r.drawn.elems.map OnBytes.E.ofTriple = [x]) :
    MaskedSum.roundOf n 1 r = some (sent, [x]) := by
  have hc : (sent.length == n && r.drawn.elems.length == 1) = true := by simp [hl, drawn_len hd]
  simp only [MaskedSum.roundOf, hs, Option.bind_some, hc, if_true, hd]

theorem inv_var {e : ChunkVmM.PlanE NC 2} {v : Var} (ho : opC e.1 = opV v) (hv : OKVar v)
    {h h' : HS} {r : Fmt.RoundView} (H : hstepV e h r = some h') :
    ∃ s x, MaskedSum.roundOf (v.d - 1) 1 r = some (s, [x]) ∧ h' = stepR v s x h := by
  unfold hstepV at H
  obtain ⟨sent, hs, H⟩ := Option.bind_eq_some_iff.mp H
  unfold hstep at H
  rw [ho] at H
  rcases hv with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · simp only [opV, Op.sent] at H
    split_ifs at H with hl
    generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
    rcases ds with _ | ⟨x, _ | ⟨y, t⟩⟩
    · cases H
    · refine ⟨sent, x, roundOf_of hs hl hd, ?_⟩
      simp only [Option.some.injEq] at H
      rw [← H]
      rfl
    · cases H
  · simp only [opV, Op.sent, Nat.add_sub_cancel] at H
    split_ifs at H with hl
    generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
    rcases ds with _ | ⟨x, _ | ⟨y, t⟩⟩
    · cases H
    · refine ⟨sent, x, roundOf_of hs (by simpa [Var.d] using hl) hd, ?_⟩
      simp only [Option.some.injEq] at H
      rw [← H]
      rfl
    · cases H

/-! ## 4. A sum's rounds read -/

/-- The values a sum's variable rounds log: per round the challenge, then the claim. -/
def chalsR : List Var → List (List E × E) → E → List E
  | v :: vs, (s, r) :: l, c =>
    let c' := valueAt (complete v s c) r
    r :: c' :: chalsR vs l c'
  | _, _, _ => []

theorem runR_fields : ∀ (vs : List Var) (l : List (List E × E)) (h : HS),
    (runR vs l h).claim = MaskedSum.after vs l h.claim ∧
    (runR vs l h).tp = h.tp ∧ (runR vs l h).vw = h.vw ∧
    (runR vs l h).ev = h.ev ++ (chalsR vs l h.claim).map Ev.chal
  | [], _, h => by simp [runR, MaskedSum.after, chalsR]
  | _ :: _, [], h => by simp [runR, MaskedSum.after, chalsR]
  | v :: vs, (s, r) :: l, h => by
    obtain ⟨a, b, c, d⟩ := runR_fields vs l (stepR v s r h)
    have e1 : (stepR v s r h).claim = valueAt (complete v s h.claim) r := rfl
    have e2 : (stepR v s r h).tp = h.tp := rfl
    have e3 : (stepR v s r h).vw = h.vw := rfl
    have e4 : (stepR v s r h).ev = h.ev ++ [.chal r, .chal (valueAt (complete v s h.claim) r)] := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [runR, a, e1, MaskedSum.after]
    · simp only [runR, b, e2]
    · simp only [runR, c, e3]
    · simp only [runR, d, e4, e1, chalsR, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append]

/-- β after the rounds: the last challenge, when the last variable is the further one. -/
theorem runR_beta : ∀ (vs : List Var) (l : List (List E × E)) (h : HS) (z : E) (d : ℕ) (s : List E) (b : E),
    l.length = vs.length →
    (runR (vs ++ [.point z d]) (l ++ [(s, b)]) h).beta = b
  | [], [], h, z, d, s, b, _ => rfl
  | v :: vs, (s', r) :: l, h, z, d, s, b, hl => by
    simp only [List.cons_append, runR]
    exact runR_beta vs l _ z d s b (by simpa using hl)

theorem hrun_vars : ∀ (vs : List Var) (pv : List (ChunkVmM.PlanE NC 2)) (h h' : HS)
    (rs : List Fmt.RoundView),
    pv.map (fun e => opC e.1) = vs.map opV → (∀ v ∈ vs, OKVar v) → hrun pv h rs = some h' →
    ∃ l : List (List E × E), l.length = vs.length ∧ rs.length = vs.length ∧
      (∀ rest, MaskedSum.varRounds vs (rs ++ rest) = some (l, rest)) ∧ h' = runR vs l h
  | [], [], h, h', rs, _, _, H => by
    cases rs with
    | nil =>
      simp only [hrun, Option.some.injEq] at H
      exact ⟨[], rfl, rfl, fun rest => rfl, H.symm⟩
    | cons r rs => simp [hrun] at H
  | [], _ :: _, _, _, _, hm, _, _ => by simp at hm
  | _ :: _, [], _, _, _, hm, _, _ => by simp at hm
  | v :: vs, e :: pv, h, h', rs, hm, hok, H => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨r, rs', h1, rfl, h1e, H'⟩ := hrun_cons e pv h h' rs H
    obtain ⟨s, x, hro, rfl⟩ := inv_var hm.1 (hok v (by simp)) h1e
    obtain ⟨l, hl, hrl, hvr, rfl⟩ := hrun_vars vs pv _ h' rs' hm.2 (fun u hu => hok u (by simp [hu])) H'
    refine ⟨(s, x) :: l, by simp [hl], by simp [hrl], fun rest => ?_, rfl⟩
    simp only [List.cons_append, MaskedSum.varRounds, hro, hvr rest]

/-- **A sum's rounds are read** (`readAll`): the begin round, the variables' rounds (Y last), the
values round. -/
theorem readAll_of (L : ℕ) (vs : List Var) (e : MaskedSum.Ends) (r0 : Fmt.RoundView)
    (rsV : List Fmt.RoundView) (vv : Fmt.RoundView) (sent : List E) (eps : E)
    (l : List (List E × E)) (vals : List E)
    (h0 : MaskedSum.scalars r0.vals = some sent) (hl0 : sent.length = L + 1)
    (hd0 : r0.drawn.elems.map OnBytes.E.ofTriple = [eps])
    (hv : MaskedSum.varRounds (vs ++ [Var.point zeroE (e.dY + 1)]) (rsV ++ [vv]) = some (l, [vv]))
    (hs : MaskedSum.scalars vv.vals = some vals) (hn : vals.length = e.n)
    (hdv : vv.drawn.elems.map OnBytes.E.ofTriple = []) :
    MaskedSum.readAll ⟨L, vs, some e⟩ (r0 :: (rsV ++ [vv])) = some ⟨sent.getD L zeroE, eps, l, vals⟩ := by
  have hdrop : sent.drop L = [sent.getD L zeroE] := by
    apply List.ext_getElem (by simp [hl0])
    intro i h1 h2
    simp only [List.length_drop, hl0] at h1
    have : i = 0 := by omega
    subst this
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show L < sent.length by omega)]
  have hf : MaskedSum.firstRound ⟨L, vs, some e⟩ r0 = some (sent.take L, [sent.getD L zeroE], [eps]) := by
    simp [MaskedSum.firstRound, MaskedSum.roundOf, h0, hl0, drawn_len hd0, hd0, hdrop]
  have hr : MaskedSum.roundOf e.n 0 vv = some (vals, []) := by
    simp [MaskedSum.roundOf, hs, hn, drawn_len hdv, hdv]
  simp only [MaskedSum.readAll, hf, MaskedSum.Call.all, hv, hr, Option.map_some]

/-! ## 5. The decode of the logged values -/

/-- Read `k` (challenge, claim) pairs: the challenges, the last claim, the rest. -/
def readPairs : ℕ → E → List E → List E × E × List E
  | 0, c, cs => ([], c, cs)
  | k + 1, _, r :: c :: cs =>
    let x := readPairs k c cs
    (r :: x.1, x.2.1, x.2.2)
  | _ + 1, c, _ => ([], c, [])

theorem readPairs_chalsR : ∀ (vs : List Var) (l : List (List E × E)) (c c0 : E) (rest : List E),
    l.length = vs.length →
    readPairs vs.length c0 (chalsR vs l c ++ rest) =
      (l.map (·.2), (if vs = [] then c0 else MaskedSum.after vs l c), rest)
  | [], [], c, c0, rest, _ => by simp [readPairs, chalsR]
  | v :: vs, (s, r) :: l, c, c0, rest, hl => by
    have ih := readPairs_chalsR vs l (valueAt (complete v s c) r) (valueAt (complete v s c) r) rest
      (by simpa using hl)
    simp only [List.length_cons, chalsR, List.cons_append, readPairs, ih, List.map_cons]
    by_cases hv : vs = []
    · subst hv
      have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst this
      simp [MaskedSum.after]
    · simp [hv, MaskedSum.after]

/-- A dummy record (not reached on a well-formed log). -/
def heard0 : MaskedSum.Heard :=
  { start := {}, target := zeroE, eps := zeroE, claim := zeroE, first := 0, vars := [], r := [],
    sEnd := 0 }

/-- **A sum's record off the log**: eps, the target, then a (challenge, claim) pair per variable. -/
def decodeSum (C : Aff) (first : ℕ) (vars : List Var) (cs : List E) : MaskedSum.Heard × List E :=
  let x := readPairs vars.length zeroE (cs.drop 2)
  ({ start := C, target := cs.getD 1 zeroE, eps := cs.getD 0 zeroE, claim := x.2.1, first := first,
     vars := vars, r := x.1, sEnd := first + MaskedSum.ownSlots vars }, x.2.2)

/-- The decoder's state: the ledger counter, the values not yet read. -/
abbrev DM := StateM (ℕ × List E)

def takeD (n : ℕ) : DM ℕ := fun s => (s.1, s.1 + n, s.2)

def sumD (C : Aff) (st : Stage) : DM MaskedSum.Heard := fun s =>
  match st with
  | .sum vs e =>
    let all := vs ++ [Var.point zeroE (e.dY + 1)]
    let x := decodeSum C s.1 all s.2
    (x.1, s.1 + MaskedSum.ownSlots all + e.n, x.2)
  | _ => (heard0, s)

def batchD (rows : ℕ) : DM (Array E) := fun s => (pw (s.2.getD 0 zeroE) rows, s.1, s.2.drop 2)

def closeD (n : ℕ) : DM (List E) := fun s => (s.2.take n, s.1, s.2.drop n)

/-- The key sum's variables at the stored plan. -/
def keyVars : List Var := (List.replicate 10 3 ++ List.replicate 3 13 ++ List.replicate 10 12).map .plain

/-- **The decoder**: upstream's `hear K5.ownC`, stage for stage, reading the logged values. -/
def driver : DM Heard := do
  let r1 ← takeD 3
  let r2 ← takeD 3
  let s1 ← takeD 7
  let h1 ← sumD (.slot (s1 + 6)) (products 17 20)
  let s2 ← takeD 7
  let h2 ← sumD (.slot (s2 + 6)) (products 14 20)
  let five ← takeD 5
  let bits ← takeD 10
  let two ← takeD 2
  let division ← sumD (.slot (five + 1)) (products 13 20)
  let gam ← batchD 2
  let values ← takeD 2
  let below ← sumD (.slot values) (products 16 20)
  let on ← sumD (.slot (values + 1)) (products 13 20)
  let point ← closeD 30
  let maxima ← takeD 20
  let om ← batchD 20
  let atIndex ← sumD (batched 20 om maxima 1 0) (products 20 20)
  let om' ← batchD 20
  let key ← sumD (batched 20 om' atIndex.sEnd 2 1) (.sum keyVars ⟨11, 204⟩)
  let om'' ← batchD 20
  let cells ← sumD (.ofConst zeroE) (products 17 20)
  pure { remainders := #[r1, r2], scores := #[(s1, h1), (s2, h2)], five := five, bits := bits,
         two := two, division := division, gam := gam, values := values, below := below, on := on,
         point := point.toArray, maxima := maxima, om := om, atIndex := atIndex, om' := om',
         key := key, om'' := om'', cells := cells }

/-- **The heard record read off the log** of a group whose first ledger slot is `n0`. -/
def heardOf5 (n0 : ℕ) (cs : List E) : Heard := (driver (n0, cs)).1


/-! ## 6. The ledger: room, what is shown, write order -/

theorem getD_setBang_ne {α : Type} (a : Array α) (i j : ℕ) (x z : α) (h : i ≠ j) :
    (a.set! i x).getD j z = a.getD j z := by
  simp [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]

theorem setBang_comm {α : Type} (a : Array α) (i j : ℕ) (x y : α) (h : i ≠ j) :
    (a.set! i x).set! j y = (a.set! j y).set! i x := by
  apply Array.ext_getElem?
  intro k
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem setW_comm (F : Fork) (a b : W) (h : a.1 ≠ b.1) : setW (setW F a) b = setW (setW F b) a := by
  simp only [setW]
  rw [setBang_comm F.gotF a.1 b.1 _ _ h, setBang_comm F.vp a.1 b.1 _ _ h,
    setBang_comm F.mf a.1 b.1 _ _ h]

theorem applyW_setW_out : ∀ (ws : List W) (F : Fork) (x : W), (∀ w ∈ ws, w.1 ≠ x.1) →
    applyW (setW F x) ws = setW (applyW F ws) x
  | [], _, _, _ => rfl
  | w :: ws, F, x, h => by
    show applyW (setW (setW F x) w) ws = setW (applyW (setW F w) ws) x
    rw [setW_comm F x w (fun e => h w (by simp) e.symm)]
    exact applyW_setW_out ws (setW F w) x (fun u hu => h u (by simp [hu]))

/-- **Writes to distinct slots commute.** -/
theorem applyW_swap : ∀ (xs ys : List W) (F : Fork), (∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1) →
    applyW F (xs ++ ys) = applyW F (ys ++ xs)
  | [], ys, F, _ => by simp
  | x :: xs, ys, F, h => by
    show applyW (setW F x) (xs ++ ys) = applyW F (ys ++ x :: xs)
    rw [applyW_swap xs ys (setW F x) (fun a ha b hb => h a (by simp [ha]) b hb),
      K3Tie.applyW_append, applyW_setW_out ys F x (fun y hy e => h x (by simp) y hy e.symm),
      K3Tie.applyW_append]
    rfl

theorem mem_runW : ∀ (v : List E) (s : ℕ) (f : E) (w : W), w ∈ runW s v f → s ≤ w.1 ∧ w.1 < s + v.length
  | [], _, _, _, h => by simp [runW] at h
  | y :: v, s, f, w, h => by
    simp only [runW, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_runW v (s + 1) f w h
      simp only [List.length_cons]
      omega

theorem runW_append (f : E) : ∀ (a b : List E) (s : ℕ), runW s (a ++ b) f = runW s a f ++ runW (s + a.length) b f
  | [], b, s => by simp [runW]
  | y :: a, b, s => by
    simp only [List.cons_append, runW, runW_append f a b (s + 1), List.length_cons]
    congr 3
    omega

theorem freeIn_low : ∀ (ws : List W) (F : Fork) (a b : ℕ), FreeIn F a b → (∀ w ∈ ws, w.1 < a) →
    FreeIn (applyW F ws) a b
  | [], _, _, _, h, _ => h
  | w :: ws, F, a, b, h, hw => by
    apply freeIn_low ws (setW F w) a b _ (fun u hu => hw u (by simp [hu]))
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, by simp [setW, h2], fun j ja jb => ?_⟩
    show (F.gotF.set! w.1 true).getD j true = false
    rw [getD_setBang_ne _ _ _ _ _ (by have := hw w (by simp); omega)]
    exact h3 j ja jb

theorem shown_run_in (X : Fork) (s : ℕ) (v : List E) (f : E) (j : ℕ) (h1 : s ≤ j) (h2 : j < s + v.length)
    (hg : s + v.length ≤ X.gotF.size) (hp : s + v.length ≤ X.vp.size) (hq : s + v.length ≤ X.mf.size)
    (hn : j < X.ns) : (applyW X (runW s v f)).shown j = some (v.getD (j - s) zeroE) := by
  obtain ⟨a1, a2, -⟩ := K3Tie.runW_frame f v s X hg hp hq j
  unfold Fork.shown
  rw [K3Tie.applyW_ns, a1, a2, if_pos (And.intro h1 h2), if_pos (And.intro h1 h2)]
  simp [hn]

theorem shown_run_out (X : Fork) (s : ℕ) (v : List E) (f : E) (j : ℕ) (hj : ¬ (s ≤ j ∧ j < s + v.length))
    (hg : s + v.length ≤ X.gotF.size) (hp : s + v.length ≤ X.vp.size) (hq : s + v.length ≤ X.mf.size) :
    (applyW X (runW s v f)).shown j = X.shown j := by
  obtain ⟨a1, a2, -⟩ := K3Tie.runW_frame f v s X hg hp hq j
  unfold Fork.shown
  rw [K3Tie.applyW_ns, a1, a2, if_neg hj, if_neg hj]

theorem pub_of_look (F : Fork) (a : Aff) (look : ℕ → E)
    (h : ∀ x ∈ a.slots.toList, F.shown x.1 = some (look x.1)) : F.publicPart a = some (pubT a look) := by
  unfold Fork.publicPart pubT
  rw [← Array.foldlM_toList, ← Array.foldl_toList]
  generalize a.const = c
  revert h
  generalize a.slots.toList = l
  intro h
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    simp only [List.foldlM_cons, List.foldl_cons, hx, Option.map_some, Option.bind_eq_bind,
      Option.bind_some]
    exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## 7. Upstream's primitives on a ledger `{applyW F0 W with next := N}` -/

theorem scalars_length : ∀ (l : List Fmt.ItemValue) (s : List E), MaskedSum.scalars l = some s →
    l.length = s.length
  | [], s, h => by simp [MaskedSum.scalars] at h; subst h; rfl
  | .e x :: l, s, h => by
    simp only [MaskedSum.scalars, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp [scalars_length l t ht]
  | .f _ :: _, _, h => by simp [MaskedSum.scalars] at h
  | .word _ :: _, _, h => by simp [MaskedSum.scalars] at h
  | .root _ :: _, _, h => by simp [MaskedSum.scalars] at h
  | .answer _ :: _, _, h => by simp [MaskedSum.scalars] at h

theorem scalars_drop : ∀ (l : List Fmt.ItemValue) (s : List E) (a : ℕ), MaskedSum.scalars l = some s →
    MaskedSum.scalars (l.drop a) = some (s.drop a)
  | l, s, 0, h => by simpa using h
  | [], s, a + 1, h => by simp [MaskedSum.scalars] at h; subst h; rfl
  | .e x :: l, s, a + 1, h => by
    simp only [MaskedSum.scalars, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    simpa using scalars_drop l t a ht
  | .f _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h
  | .word _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h
  | .root _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h
  | .answer _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h

theorem scalars_take : ∀ (l : List Fmt.ItemValue) (s : List E) (a : ℕ), MaskedSum.scalars l = some s →
    MaskedSum.scalars (l.take a) = some (s.take a)
  | l, s, 0, h => by simp [MaskedSum.scalars]
  | [], s, a + 1, h => by simp [MaskedSum.scalars] at h; subst h; rfl
  | .e x :: l, s, a + 1, h => by
    simp only [MaskedSum.scalars, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp [MaskedSum.scalars, scalars_take l t a ht]
  | .f _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h
  | .word _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h
  | .root _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h
  | .answer _ :: _, _, _ + 1, h => by simp [MaskedSum.scalars] at h

theorem lf_app (F0 : Fork) (M : ℕ) (Wl ws : List W) :
    applyW { applyW F0 Wl with next := M } ws = { applyW F0 (Wl ++ ws) with next := M } := by
  rw [K3Tie.applyW_append, ← K3Log.applyW_setNext]

theorem take_LF (F0 : Fork) (N : ℕ) (Wl : List W) (n : ℕ) (r : Fmt.RoundView) (rs : List Fmt.RoundView)
    (lead : ℕ) (sent : List E) (hs : MaskedSum.scalars r.vals = some sent) (hl : lead + n ≤ sent.length)
    (hfree : FreeIn (applyW F0 Wl) N (N + n)) :
    take n ({ applyW F0 Wl with next := N }, r :: rs, lead) =
      some (N, { applyW F0 (Wl ++ runW N ((sent.drop lead).take n) oneE) with next := N + n }, r :: rs,
        lead + n) := by
  have hv := scalars_take _ _ n (scalars_drop _ _ lead hs)
  have e := FlashVerify.Lane.Layers.HA.take_eq n { applyW F0 Wl with next := N } r rs lead _ hv
    (by simp; omega) hfree
  rw [e]
  exact congrArg some (Prod.ext rfl (Prod.ext (lf_app F0 (N + n) Wl _) rfl))

theorem batch_LF (X : Fork) (rows : ℕ) (r : Fmt.RoundView) (rs : List Fmt.RoundView) (lead : ℕ)
    (sent : List E) (x : E) (hs : MaskedSum.scalars r.vals = some sent) (hl : sent.length = lead)
    (hx : r.drawn.elems.map OnBytes.E.ofTriple = [x]) :
    batch rows (X, r :: rs, lead) = some (pw x rows, X, rs, 0) :=
  K5.batch_of rows X r rs lead x (by rw [scalars_length _ _ hs, hl]) hx

theorem close_LF (X : Fork) (n : ℕ) (r : Fmt.RoundView) (rs : List Fmt.RoundView)
    (hs : MaskedSum.scalars r.vals = some []) (hn : (r.drawn.elems.map OnBytes.E.ofTriple).length = n) :
    close n (X, r :: rs, 0) = some (r.drawn.elems.map OnBytes.E.ofTriple, X, rs, 0) := by
  have h0 := scalars_length _ _ hs
  simp only [List.length_map] at hn
  simp [close, h0, hn]

/-- The hiding polynomial has the sum's own slots as coefficients. -/
theorem hid_len : ∀ (vs : List Var) (r : List E), vs ≠ [] → vs.length = r.length → (∀ v ∈ vs, 1 ≤ v.d) →
    (MaskedSum.hidingAt (vs.zip r)).1.length = MaskedSum.ownSlots vs
  | [], _, h, _, _ => absurd rfl h
  | [v], [x], _, _, hd => by
    have h1 : 1 ≤ v.d := hd v (by simp)
    simp [MaskedSum.hidingAt, MaskedSum.ownSlots, K5.powersFrom_length]
    omega
  | v :: w :: vs, x :: y :: r, _, hl, hd => by
    have ih := hid_len (w :: vs) (y :: r) (by simp) (by simp only [List.length_cons] at hl ⊢; omega)
      (fun u hu => hd u (List.mem_cons_of_mem _ hu))
    have h1 : 1 ≤ v.d := hd v (by simp)
    have ih' : (MaskedSum.hidingAt (List.zipWith Prod.mk (w :: vs) (y :: r))).1.length =
        MaskedSum.ownSlots (w :: vs) := ih
    show (MaskedSum.powersFrom x (v.d - 1) _ ++ _).length = _
    rw [List.length_append, K5.powersFrom_length, ih']
    unfold MaskedSum.ownSlots
    simp only [List.foldl_cons]
    have key : ∀ (l : List Var) (a : ℕ), l.foldl (fun n v => n + (v.d - 1)) a =
        a + (l.map fun v => v.d - 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons u l ih' => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih']; omega
    simp only [key, List.map_cons, List.sum_cons]
    omega
  | [_], [], _, hl, _ => by simp at hl
  | [_], _ :: _ :: _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _ => by simp at hl

/-- **A sum on `{applyW F0 W with next := N}`**: upstream's `sum` (through `K3Tie.whole_eq`). -/
theorem sum_LF (F0 : Fork) (N : ℕ) (Wl : List W) (C : Aff) (vs : List Var) (e : MaskedSum.Ends)
    (rs rest : List Fmt.RoundView) (lead : ℕ) (T : E) (R : Read) (hrs : rs.length = vs.length + 3)
    (hs : MaskedSum.shapeOk ⟨lead, vs, some e⟩ = true)
    (hT : ({ applyW F0 Wl with next := N } : Fork).publicPart C = some T)
    (hR : MaskedSum.readAll ⟨lead, vs, some e⟩ rs = some R) (hn : R.values.length = e.n)
    (hrl : R.rounds.length = vs.length + 1) (hd : ∀ v ∈ vs, 1 ≤ v.d)
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns)
    (hfree : FreeIn (applyW F0 Wl) N (N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (e.dY + 1)]) + e.n)) :
    sum C (.sum vs e) ({ applyW F0 Wl with next := N }, rs ++ rest, lead) =
      some (K3Tie.heardOf C ⟨lead, vs, some e⟩ { applyW F0 Wl with next := N } T R,
        { applyW F0 (Wl ++ (runW (N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (e.dY + 1)])) R.values
            ((R.rounds.map (·.2)).getLastD zeroE) ++
          runW N (List.replicate (MaskedSum.ownSlots (vs ++ [Var.point zeroE (e.dY + 1)])) zeroE)
            (subE zeroE oneE))) with next := N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (e.dY + 1)]) + e.n },
        rest, 0) := by
  have htake : (rs ++ rest).take (vs.length + 3) = rs := by rw [← hrs, List.take_left]
  have hdrop : (rs ++ rest).drop (vs.length + 3) = rest := by rw [← hrs, List.drop_left]
  have hU : (MaskedSum.hidingAt ((Call.all ⟨lead, vs, some e⟩).zip (R.rounds.map (·.2)))).1.length =
      MaskedSum.ownSlots (Call.all ⟨lead, vs, some e⟩) := by
    apply hid_len _ _ (by simp [Call.all]) (by simp [Call.all, hrl])
    intro v hv'
    simp only [Call.all, List.mem_append, List.mem_singleton] at hv'
    rcases hv' with hv' | rfl
    · exact hd v hv'
    · simp [Var.d]
  have e1 := K5.sum_eq C vs e { applyW F0 Wl with next := N } (rs ++ rest) lead T R hs hT
    (by rw [htake]; exact hR) hn hU (by rw [K3Tie.applyW_sizes Wl F0 |>.2.1, K3Tie.applyW_ns]; exact hv)
    (by rw [K3Tie.applyW_sizes Wl F0 |>.2.2, K3Tie.applyW_ns]; exact hm) (by rw [hn]; exact hfree)
  rw [e1, hdrop]
  refine congrArg some (Prod.ext rfl (Prod.ext ?_ rfl))
  show applyW { applyW F0 Wl with next := N + _ + R.values.length } _ = _
  rw [hn, lf_app]
  rfl

/-! ## 8. A sum's rounds on the machine -/

theorem hrun_nil {h h' : HS} {rs : List Fmt.RoundView} (H : hrun [] h rs = some h') : rs = [] ∧ h' = h := by
  cases rs with
  | nil => simp [hrun] at H; exact ⟨rfl, H.symm⟩
  | cons _ _ => simp [hrun] at H

/-- **A sum block of the plan on the machine**: the begin round, the variables' rounds (Y last), the
values round. -/
theorem hrun_sum (cb cv : Fin NC) (L : ℕ) (ts : TSrc) (tset : Option ℕ) (n : ℕ) (keep : Bool)
    (vs : List Var) (dY : ℕ) (pv : List (ChunkVmM.PlanE NC 2)) (x own : ℕ) (h h' : HS)
    (rs : List Fmt.RoundView) (hb : opC cb = .beg L ts tset) (hval : opC cv = .val n keep)
    (hm : pv.map (fun e => opC e.1) = (vs ++ [Var.point zeroE (dY + 1)]).map opV)
    (hok : ∀ v ∈ vs, ∃ d, v = .plain d)
    (H : hrun ((cb, #v[x, 0]) :: (pv ++ [(cv, #v[x + L, own])])) h rs = some h') :
    ∃ r0 rsV vv sent eps l vals, rs = r0 :: (rsV ++ [vv]) ∧
      MaskedSum.scalars r0.vals = some sent ∧ sent.length = L + 1 ∧
      r0.drawn.elems.map OnBytes.E.ofTriple = [eps] ∧
      MaskedSum.varRounds (vs ++ [Var.point zeroE (dY + 1)]) (rsV ++ [vv]) = some (l, [vv]) ∧
      l.length = vs.length + 1 ∧ rsV.length = vs.length + 1 ∧
      MaskedSum.scalars vv.vals = some vals ∧ vals.length = n ∧
      vv.drawn.elems.map OnBytes.E.ofTriple = [] ∧
      h' = valH n keep (x + L) own (runR (vs ++ [Var.point zeroE (dY + 1)]) l (begH L ts tset x h sent eps)) vals := by
  obtain ⟨r0, rs1, h1, rfl, h1e, H1⟩ := hrun_cons _ _ h h' rs H
  obtain ⟨sent, eps, hs0, hl0, hd0, rfl⟩ := inv_beg hb h1e
  obtain ⟨rsV, rs2, h2, rfl, hlV, HV, H2⟩ := hrun_append pv _ _ h' rs1 H1
  obtain ⟨vv, rs3, h3, rfl, h3e, H3⟩ := hrun_cons _ _ h2 h' rs2 H2
  obtain ⟨rfl, rfl⟩ := hrun_nil H3
  obtain ⟨vals, hsv, hlv, hdv, rfl⟩ := inv_val hval h3e
  have hok' : ∀ v ∈ vs ++ [Var.point zeroE (dY + 1)], OKVar v := by
    intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact Or.inl (hok v hv)
    · exact Or.inr ⟨dY, rfl⟩
  obtain ⟨l, hl, hrl, hvr, rfl⟩ := hrun_vars _ pv _ h2 rsV hm hok' HV
  refine ⟨r0, rsV, vv, sent, eps, l, vals, rfl, hs0, hl0, hd0, hvr [vv], by simpa using hl,
    by simpa using hrl, hsv, hlv, hdv, rfl⟩

theorem hrun_bat (c : Fin NC) (L : ℕ) (tk : TK) (x cst : ℕ) (h h' : HS) (rs : List Fmt.RoundView)
    (hc : opC c = .bat L tk) (H : hrun [(c, #v[x, cst])] h rs = some h') :
    ∃ r sent y, rs = [r] ∧ MaskedSum.scalars r.vals = some sent ∧ sent.length = L ∧
      r.drawn.elems.map OnBytes.E.ofTriple = [y] ∧ h' = batH L tk x cst h sent y := by
  obtain ⟨r, rs1, h1, rfl, h1e, H1⟩ := hrun_cons _ _ h h' rs H
  obtain ⟨rfl, rfl⟩ := hrun_nil H1
  obtain ⟨sent, y, hs, hl, hd, rfl⟩ := inv_bat hc h1e
  exact ⟨r, sent, y, rfl, hs, hl, hd, rfl⟩

theorem hrun_pt (c : Fin NC) (n x cst : ℕ) (h h' : HS) (rs : List Fmt.RoundView)
    (hc : opC c = .pt n) (H : hrun [(c, #v[x, cst])] h rs = some h') :
    ∃ r, rs = [r] ∧ MaskedSum.scalars r.vals = some [] ∧
      (r.drawn.elems.map OnBytes.E.ofTriple).length = n ∧
      h' = { h with ev := h.ev ++ (r.drawn.elems.map OnBytes.E.ofTriple).map Ev.chal ++ padEv (5 * n) } := by
  obtain ⟨r, rs1, h1, rfl, h1e, H1⟩ := hrun_cons _ _ h h' rs H
  obtain ⟨rfl, rfl⟩ := hrun_nil H1
  obtain ⟨hs, hn, rfl⟩ := inv_pt hc h1e
  exact ⟨r, rfl, hs, hn, rfl⟩


/-! ## 9. Helpers for the walk -/

theorem bstep {α β : Type} {m : M α} {f : α → M β} {s s' : Fork × List Fmt.RoundView × ℕ} {a : α}
    {r : β × Fork × List Fmt.RoundView × ℕ} (h1 : m s = some (a, s')) (h2 : f a s' = some r) :
    (m >>= f) s = some r := K5.bind_eq_some.mpr ⟨a, s', h1, h2⟩

theorem mapM_two {α β : Type} (f : α → M β) (a b : α) (s s1 s2 : Fork × List Fmt.RoundView × ℕ)
    (x y : β) (h1 : f a s = some (x, s1)) (h2 : f b s1 = some (y, s2)) :
    (([a, b] : List α).toArray.mapM f) s = some (#[x, y], s2) := by
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.toList_toArray, List.mapM_cons, List.mapM_nil, map_eq_pure_bind, bind_assoc, pure_bind]
  exact bstep h1 (bstep h2 rfl)

theorem len_td (l : List E) (a n : ℕ) (h : a + n ≤ l.length) : ((l.drop a).take n).length = n := by
  simp only [List.length_take, List.length_drop]
  omega

theorem getD_td (l : List E) (a n i : ℕ) (h : i < n) :
    ((l.drop a).take n).getD i zeroE = l.getD (a + i) zeroE := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h, List.getElem?_drop]

theorem free_take (F0 : Fork) (Wl : List W) (N B n : ℕ) (v : List E) (f : E) (hv : v.length = n)
    (h : FreeIn (applyW F0 Wl) N B) : FreeIn (applyW F0 (Wl ++ runW N v f)) (N + n) B := by
  rw [K3Tie.applyW_append, ← hv]
  exact FlashVerify.Lane.Layers.HA.freeIn_runW f v N B _ h

theorem free_sum (F0 : Fork) (Wl : List W) (N own B n : ℕ) (vals : List E) (f g : E)
    (hv : vals.length = n) (hB : N + own ≤ B) (h : FreeIn (applyW F0 Wl) N B) :
    FreeIn (applyW F0 (Wl ++ (runW (N + own) vals f ++ runW N (List.replicate own zeroE) g)))
      (N + own + n) B := by
  rw [K3Tie.applyW_append, K3Tie.applyW_append, ← hv]
  apply freeIn_low _ _ _ _ (FlashVerify.Lane.Layers.HA.freeIn_runW f vals (N + own) B _
    (h.sub (by omega) le_rfl))
  intro w hw
  have := mem_runW _ _ _ w hw
  simp only [List.length_replicate] at this
  omega

theorem pubT_slot (j : ℕ) (look : ℕ → E) : pubT (Aff.slot j) look = slotT (look j) := by
  unfold pubT
  rw [← Array.foldl_toList]
  rfl

theorem pub_slot (X : Fork) (j : ℕ) (y : E) (h : X.shown j = some y) :
    X.publicPart (Aff.slot j) = some (slotT y) := by
  rw [pub_of_look X _ (fun _ => y) (fun x hx => by
    simp only [Aff.slot, List.mem_singleton] at hx
    rw [hx]
    exact h), pubT_slot]

theorem pub_zero (X : Fork) : X.publicPart (Aff.ofConst zeroE) = some zeroE := by
  unfold Fork.publicPart
  rw [← Array.foldlM_toList]
  rfl

theorem pub_batched (X : Fork) (n : ℕ) (w : Array E) (first step off : ℕ) (look : ℕ → E)
    (h : ∀ b, b < n → X.shown (first + (step * b + off)) = some (look (first + (step * b + off)))) :
    X.publicPart (batched n w first step off) = some (pubT (batched n w first step off) look) := by
  apply pub_of_look
  intro x hx
  rw [FlashVerify.Lane.Layers.HA.batched_slots] at hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  exact h b hb

/-! ## 10. The decoder, step by step -/

theorem dstep {α β : Type} {m : DM α} {f : α → DM β} {s s' : ℕ × List E} {a : α}
    (h : m s = (a, s')) : (m >>= f) s = f a s' := by
  show (StateT.bind m f) s = _
  simp only [StateT.bind, h]
  rfl

theorem sumD_eq (C : Aff) (vs : List Var) (dY n N : ℕ) (eps T c0 : E) (l : List (List E × E))
    (rest : List E) (hl : l.length = vs.length + 1) :
    sumD C (.sum vs ⟨dY, n⟩) (N, eps :: T :: (chalsR (vs ++ [Var.point zeroE (dY + 1)]) l c0 ++ rest)) =
      ({ start := C, target := T, eps := eps,
         claim := MaskedSum.after (vs ++ [Var.point zeroE (dY + 1)]) l c0, first := N,
         vars := vs ++ [Var.point zeroE (dY + 1)], r := l.map (·.2),
         sEnd := N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)]) },
       N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)]) + n, rest) := by
  have e := readPairs_chalsR (vs ++ [Var.point zeroE (dY + 1)]) l c0 zeroE rest (by simp [hl])
  simp only [show (vs ++ [Var.point zeroE (dY + 1)]) ≠ [] by simp, if_false] at e
  simp only [sumD, decodeSum, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero,
    List.getD_cons_succ, e]

theorem sumD_eq_nil (C : Aff) (vs : List Var) (dY n N : ℕ) (eps T c0 : E) (l : List (List E × E))
    (hl : l.length = vs.length + 1) :
    sumD C (.sum vs ⟨dY, n⟩) (N, eps :: T :: chalsR (vs ++ [Var.point zeroE (dY + 1)]) l c0) =
      ({ start := C, target := T, eps := eps,
         claim := MaskedSum.after (vs ++ [Var.point zeroE (dY + 1)]) l c0, first := N,
         vars := vs ++ [Var.point zeroE (dY + 1)], r := l.map (·.2),
         sEnd := N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)]) },
       N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)]) + n, []) := by
  have e := sumD_eq C vs dY n N eps T c0 l [] hl
  rw [List.append_nil] at e
  exact e

theorem batchD_eq (rows N : ℕ) (x t : E) (rest : List E) :
    batchD rows (N, x :: t :: rest) = (pw x rows, N, rest) := rfl

theorem closeD_eq (n N : ℕ) (ds rest : List E) (h : ds.length = n) :
    closeD n (N, ds ++ rest) = (ds, N, rest) := by
  subst h
  simp [closeD]

/-! ## 11. The log's values and writes, per round -/

theorem chalsOf_padEv (c : ℕ) : FlashVerify.Lane.Layers.HA.chalsOf (padEv c) = [] := by
  unfold padEv
  generalize padsOf c = ks
  induction ks with
  | nil => rfl
  | cons k ks ih => simpa [rowPad, FlashVerify.Lane.Layers.HA.chalsOf] using ih

theorem writesOf_padEv (c : ℕ) : writesOf (padEv c) = [] := by
  unfold padEv
  generalize padsOf c = ks
  induction ks with
  | nil => rfl
  | cons k ks ih => simpa [rowPad, writesOf] using ih

theorem writesOf_chals (es : List E) : writesOf (es.map Ev.chal) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [writesOf] using ih

section Log
open FlashVerify.Lane.Layers.HA (chalsOf chalsOf_append chalsOf_writes chalsOf_chals)
open FlashVerify.Pilot.K3Log (writesOf_append writesOf_map)

theorem log_begH (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot : ℕ) (h : HS) (sent : List E) (eps : E) :
    chalsOf (begH L ts tset slot h sent eps).ev = chalsOf h.ev ++ [eps, begT ts sent h.tp] ∧
    writesOf (begH L ts tset slot h sent eps).ev = writesOf h.ev ++ runW slot (sent.take L) oneE := by
  constructor
  · simp [begH, chalsOf_append, chalsOf_writes, chalsOf_padEv, chalsOf]
  · simp [begH, writesOf_append, writesOf_map, writesOf_padEv, writesOf]

theorem log_valH (n : ℕ) (keep : Bool) (slot cst : ℕ) (h : HS) (vals : List E) :
    chalsOf (valH n keep slot cst h vals).ev = chalsOf h.ev ∧
    writesOf (valH n keep slot cst h vals).ev = writesOf h.ev ++ runW (slot + cst) vals h.beta := by
  constructor
  · simp [valH, chalsOf_append, chalsOf_writes, chalsOf_padEv]
  · simp [valH, writesOf_append, writesOf_map, writesOf_padEv]

theorem log_batH (L : ℕ) (tk : TK) (slot cst : ℕ) (h : HS) (sent : List E) (x : E) :
    chalsOf (batH L tk slot cst h sent x).ev = chalsOf h.ev ++ [x, batT L tk slot cst h sent x] ∧
    writesOf (batH L tk slot cst h sent x).ev = writesOf h.ev ++ runW slot sent oneE := by
  constructor
  · simp [batH, chalsOf_append, chalsOf_writes, chalsOf_padEv, chalsOf]
  · simp [batH, writesOf_append, writesOf_map, writesOf_padEv, writesOf]

theorem log_runR (vs : List Var) (l : List (List E × E)) (h : HS) :
    chalsOf (runR vs l h).ev = chalsOf h.ev ++ chalsR vs l h.claim ∧
    writesOf (runR vs l h).ev = writesOf h.ev := by
  rw [(runR_fields vs l h).2.2.2]
  exact ⟨by rw [chalsOf_append, chalsOf_chals], by rw [writesOf_append, writesOf_chals, List.append_nil]⟩

theorem log_pt (h : HS) (ds : List E) (c : ℕ) :
    chalsOf (h.ev ++ ds.map Ev.chal ++ padEv c) = chalsOf h.ev ++ ds ∧
    writesOf (h.ev ++ ds.map Ev.chal ++ padEv c) = writesOf h.ev := by
  constructor
  · rw [chalsOf_append, chalsOf_append, chalsOf_chals, chalsOf_padEv, List.append_nil]
  · rw [writesOf_append, writesOf_append, writesOf_chals, writesOf_padEv, List.append_nil,
      List.append_nil]

end Log

/-- **β after a sum's rounds** is the last challenge. -/
theorem beta_last : ∀ (vs : List Var) (l : List (List E × E)) (h : HS) (z : E) (d : ℕ),
    l.length = vs.length + 1 → (∀ v ∈ vs, isPt v = false) →
    (runR (vs ++ [Var.point z d]) l h).beta = (l.map (·.2)).getLastD zeroE
  | [], [(s, b)], h, z, d, _, _ => rfl
  | v :: vs, (s, r) :: l, h, z, d, hl, hp => by
    simp only [List.cons_append, runR]
    rw [beta_last vs l _ z d (by simpa using hl) (fun u hu => hp u (by simp [hu]))]
    cases l with
    | nil => simp at hl
    | cons p l => rfl
  | [], [], _, _, _, hl, _ => by simp at hl
  | [], _ :: _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- The eight sums' skeleton writes `(0, -1)` under their own slots (plan data, not logged). -/
def skelG (n0 : ℕ) : List W :=
  runW (n0 + 13) (List.replicate 54 zeroE) (subE zeroE oneE) ++
  runW (n0 + 114) (List.replicate 45 zeroE) (subE zeroE oneE) ++
  runW (n0 + 216) (List.replicate 42 zeroE) (subE zeroE oneE) ++
  runW (n0 + 300) (List.replicate 51 zeroE) (subE zeroE oneE) ++
  runW (n0 + 391) (List.replicate 42 zeroE) (subE zeroE oneE) ++
  runW (n0 + 493) (List.replicate 63 zeroE) (subE zeroE oneE) ++
  runW (n0 + 596) (List.replicate 178 zeroE) (subE zeroE oneE) ++
  runW (n0 + 978) (List.replicate 54 zeroE) (subE zeroE oneE)

/-! ## 12. The plan in blocks -/

/-- A sum's block of the plan: the begin round at counter `x`, the variables' and Y's rounds, the
values round. -/
def sumB (cb cy cv : Fin NC) (vc : List (Fin NC)) (x L own : ℕ) : List (ChunkVmM.PlanE NC 2) :=
  (cb, #v[x, 0]) :: ((vc.map fun c => (c, #v[x + L, 0])) ++ [(cy, #v[x + L, 0])] ++ [(cv, #v[x + L, own])])

/-- **The group's plan, block by block.** -/
def planB (n0 : ℕ) : List (ChunkVmM.PlanE NC 2) :=
  sumB 0 2 3 (List.replicate 17 1) n0 13 54 ++
  (sumB 4 2 3 (List.replicate 14 1) (n0 + 107) 7 45 ++
  (sumB 5 2 3 (List.replicate 13 1) (n0 + 199) 17 42 ++
  ([((6 : Fin NC), #v[n0 + 298, 0])] ++
  (sumB 7 2 3 (List.replicate 16 1) (n0 + 298) 2 51 ++
  (sumB 8 2 3 (List.replicate 13 1) (n0 + 391) 0 42 ++
  ([((9 : Fin NC), #v[n0 + 473, 0])] ++
  ([((10 : Fin NC), #v[n0 + 473, 0])] ++
  (sumB 8 2 3 (List.replicate 20 1) (n0 + 493) 0 63 ++
  ([((16 : Fin NC), #v[n0 + 596, n0 + 556])] ++
  (sumB 8 14 15 (List.replicate 10 11 ++ List.replicate 3 12 ++ List.replicate 10 13) (n0 + 596) 0 178 ++
  ([((6 : Fin NC), #v[n0 + 978, 0])] ++
  sumB 8 2 3 (List.replicate 17 1) (n0 + 978) 0 54)))))))))))

theorem codesG_eq : codesG = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6, 7, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 9, 10, 8, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 16, 8, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 15, 6, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 3] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **The plan is the blocks** (`rfl` once the code list is spelled out). -/
theorem planG_eq (n0 : ℕ) : planG n0 = planB n0 := by
  unfold planG
  rw [codesG_eq]
  rfl

/-! ## 13. Sizes and what is shown, on `F0` with writes -/

theorem shown_in (F0 : Fork) (Wl : List W) (s : ℕ) (v : List E) (f : E) (j : ℕ) (h1 : s ≤ j)
    (h2 : j < s + v.length) (hB : s + v.length ≤ F0.ns) (hg : F0.gotF.size = F0.ns)
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) :
    (applyW F0 (Wl ++ runW s v f)).shown j = some (v.getD (j - s) zeroE) := by
  obtain ⟨s1, s2, s3⟩ := K3Tie.applyW_sizes Wl F0
  rw [K3Tie.applyW_append]
  exact shown_run_in _ s v f j h1 h2 (by omega) (by omega) (by omega)
    (by rw [K3Tie.applyW_ns]; omega)

theorem shown_out (F0 : Fork) (Wl : List W) (s : ℕ) (v : List E) (f : E) (j : ℕ)
    (hj : ¬ (s ≤ j ∧ j < s + v.length)) (hB : s + v.length ≤ F0.ns) (hg : F0.gotF.size = F0.ns)
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) :
    (applyW F0 (Wl ++ runW s v f)).shown j = (applyW F0 Wl).shown j := by
  obtain ⟨s1, s2, s3⟩ := K3Tie.applyW_sizes Wl F0
  rw [K3Tie.applyW_append]
  exact shown_run_out _ s v f j hj (by omega) (by omega) (by omega)

/-- What is shown after a sum's writes (end values, then skeleton), off both runs. -/
theorem shown_out2 (F0 : Fork) (Wl : List W) (s t : ℕ) (v u : List E) (f g : E) (j : ℕ)
    (hj1 : ¬ (s ≤ j ∧ j < s + v.length)) (hj2 : ¬ (t ≤ j ∧ j < t + u.length))
    (hB1 : s + v.length ≤ F0.ns) (hB2 : t + u.length ≤ F0.ns) (hg : F0.gotF.size = F0.ns)
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) :
    (applyW F0 (Wl ++ (runW s v f ++ runW t u g))).shown j = (applyW F0 Wl).shown j := by
  rw [← List.append_assoc, shown_out F0 _ t u g j hj2 hB2 hg hv hm,
    shown_out F0 _ s v f j hj1 hB1 hg hv hm]

/-- What is shown after a sum's writes, inside its end values. -/
theorem shown_in2 (F0 : Fork) (Wl : List W) (s t : ℕ) (v u : List E) (f g : E) (j : ℕ)
    (h1 : s ≤ j) (h2 : j < s + v.length) (hj2 : ¬ (t ≤ j ∧ j < t + u.length))
    (hB1 : s + v.length ≤ F0.ns) (hB2 : t + u.length ≤ F0.ns) (hg : F0.gotF.size = F0.ns)
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) :
    (applyW F0 (Wl ++ (runW s v f ++ runW t u g))).shown j = some (v.getD (j - s) zeroE) := by
  rw [← List.append_assoc, shown_out F0 _ t u g j hj2 hB2 hg hv hm,
    shown_in F0 Wl s v f j h1 h2 hB1 hg hv hm]

/-- **A sum on the walk** (`sum_LF` with the rounds read by `readAll_of`). -/
theorem sum_block (F0 : Fork) (N : ℕ) (Wl : List W) (C : Aff) (vs : List Var) (dY n L : ℕ)
    (r0 vv : Fmt.RoundView) (rsV rest : List Fmt.RoundView) (sent : List E) (eps : E)
    (l : List (List E × E)) (vals : List E) (T : E)
    (hs0 : MaskedSum.scalars r0.vals = some sent) (hl0 : sent.length = L + 1)
    (hd0 : r0.drawn.elems.map OnBytes.E.ofTriple = [eps])
    (hvr : MaskedSum.varRounds (vs ++ [Var.point zeroE (dY + 1)]) (rsV ++ [vv]) = some (l, [vv]))
    (hll : l.length = vs.length + 1) (hlV : rsV.length = vs.length + 1)
    (hsv : MaskedSum.scalars vv.vals = some vals) (hlv : vals.length = n)
    (hdv : vv.drawn.elems.map OnBytes.E.ofTriple = [])
    (hshape : MaskedSum.shapeOk ⟨L, vs, some ⟨dY, n⟩⟩ = true) (hd : ∀ v ∈ vs, 1 ≤ v.d)
    (hT : (applyW F0 Wl).publicPart C = some T)
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns)
    (hfree : FreeIn (applyW F0 Wl) N (N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)]) + n)) :
    sum C (.sum vs ⟨dY, n⟩) ({ applyW F0 Wl with next := N }, r0 :: (rsV ++ [vv]) ++ rest, L) =
      some (K3Tie.heardOf C ⟨L, vs, some ⟨dY, n⟩⟩ { applyW F0 Wl with next := N } T
          ⟨sent.getD L zeroE, eps, l, vals⟩,
        { applyW F0 (Wl ++ (runW (N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)])) vals
            ((l.map (·.2)).getLastD zeroE) ++
          runW N (List.replicate (MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)])) zeroE)
            (subE zeroE oneE))) with
          next := N + MaskedSum.ownSlots (vs ++ [Var.point zeroE (dY + 1)]) + n }, rest, 0) :=
  sum_LF F0 N Wl C vs ⟨dY, n⟩ (r0 :: (rsV ++ [vv])) rest L T _ (by simp [hlV]) hshape hT
    (readAll_of L vs ⟨dY, n⟩ r0 rsV vv sent eps l vals hs0 hl0 hd0 hvr hsv hlv hdv) hlv hll hd hv hm hfree

/-! ## 14. The walk: `hear K5.ownC` on the views of `hrun` -/

theorem ownC_fields : K5.ownC.lgk = 3 ∧ K5.ownC.lt = 10 ∧ K5.ownC.pairs = 20 ∧ K5.ownC.Lam = 4 ∧
    K5.ownC.planeMessages = 2 ∧ K5.ownC.score = [(17, 20), (14, 20)] ∧ K5.ownC.e = 13 ∧ K5.ownC.valueM = 16 ∧
    K5.ownC.valueD = 13 ∧ K5.ownC.attained = 20 ∧ K5.ownC.bits = 17 := by decide +kernel

theorem range2 : Array.range 2 = ([0, 1] : List ℕ).toArray := by decide

theorem own_prod (n : ℕ) : MaskedSum.ownSlots (List.replicate n (Var.plain 4) ++ [Var.point zeroE (2 + 1)]) =
    3 * n + 3 := by
  unfold MaskedSum.ownSlots
  rw [List.foldl_append]
  have : ∀ a, (List.replicate n (Var.plain 4)).foldl (fun n v => n + (v.d - 1)) a = a + 3 * n := by
    induction n with
    | zero => intro a; rfl
    | succ k ih => intro a; rw [List.replicate_succ, List.foldl_cons, ih]; simp [Var.d]; omega
  rw [this]
  simp [Var.d]
  omega

theorem own_key : MaskedSum.ownSlots (keyVars ++ [Var.point zeroE (11 + 1)]) = 178 := by decide


theorem own_prod3 (n : ℕ) : MaskedSum.ownSlots (List.replicate n (Var.plain 4) ++ [Var.point zeroE 3]) =
    3 * n + 3 := own_prod n

theorem own_key3 : MaskedSum.ownSlots (keyVars ++ [Var.point zeroE 12]) = 178 := own_key

theorem oddOf_getD (l : List E) (b : ℕ) (hb : b < 20) : (oddOf l).getD b zeroE = l.getD (2 * b + 1) zeroE := by
  simp [oddOf, List.getD_eq_getElem?_getD, hb]


/-! ## 16. The write order: skeletons commute past later writes -/

/-- Blocks `(writes, skeleton, ub, lb)`: the interleaved order. -/
def interB : List (List W × List W × ℕ × ℕ) → List W
  | [] => []
  | p :: ps => p.1 ++ p.2.1 ++ interB ps

def firstsB (ps : List (List W × List W × ℕ × ℕ)) : List W := (ps.map (·.1)).flatten

def secondsB (ps : List (List W × List W × ℕ × ℕ)) : List W := (ps.map (·.2.1)).flatten

/-- Each skeleton below its `ub`, each block's writes at or above its `lb`, every `ub` at or below
every later `lb`. -/
def Bnd (ps : List (List W × List W × ℕ × ℕ)) : Prop :=
  (∀ p ∈ ps, (∀ x ∈ p.2.1, x.1 < p.2.2.1) ∧ (∀ y ∈ p.1, p.2.2.2 ≤ y.1)) ∧
    ps.Pairwise (fun p q => p.2.2.1 ≤ q.2.2.2)

theorem applyW_interB (F : Fork) : ∀ (ps : List (List W × List W × ℕ × ℕ)), Bnd ps →
    applyW F (interB ps) = applyW F (firstsB ps ++ secondsB ps)
  | [], _ => rfl
  | p :: ps, ⟨h1, h2⟩ => by
    have ih := applyW_interB (applyW F (p.1 ++ p.2.1)) ps
      ⟨fun q hq => h1 q (by simp [hq]), (List.pairwise_cons.mp h2).2⟩
    have hsep : ∀ x ∈ p.2.1, ∀ y ∈ firstsB ps, x.1 ≠ y.1 := by
      intro x hx y hy
      obtain ⟨q, hq, hyq⟩ : ∃ q ∈ ps, y ∈ q.1 := by
        simp only [firstsB, List.mem_flatten, List.mem_map] at hy
        obtain ⟨l, ⟨q, hq, rfl⟩, hyl⟩ := hy
        exact ⟨q, hq, hyl⟩
      have a := (h1 p (by simp)).1 x hx
      have b := (h1 q (by simp [hq])).2 y hyq
      have c := (List.pairwise_cons.mp h2).1 q hq
      omega
    have e1 : interB (p :: ps) = p.1 ++ p.2.1 ++ interB ps := rfl
    have e2 : firstsB (p :: ps) ++ secondsB (p :: ps) = p.1 ++ firstsB ps ++ (p.2.1 ++ secondsB ps) := by
      simp [firstsB, secondsB]
    rw [e1, e2, K3Tie.applyW_append, ih]
    calc applyW (applyW F (p.1 ++ p.2.1)) (firstsB ps ++ secondsB ps)
        = applyW (applyW (applyW F p.1) (p.2.1 ++ firstsB ps)) (secondsB ps) := by
          simp only [← K3Tie.applyW_append, List.append_assoc]
      _ = applyW (applyW (applyW F p.1) (firstsB ps ++ p.2.1)) (secondsB ps) := by
          rw [applyW_swap _ _ _ hsep]
      _ = applyW F (p.1 ++ firstsB ps ++ (p.2.1 ++ secondsB ps)) := by
          simp only [← K3Tie.applyW_append, List.append_assoc]

theorem lt_runW {s b : ℕ} {v : List E} {f : E} (h : s + v.length ≤ b) : ∀ x ∈ runW s v f, x.1 < b :=
  fun x hx => by have := mem_runW v s f x hx; omega

theorem ge_runW {s b : ℕ} {v : List E} {f : E} (h : b ≤ s) : ∀ y ∈ runW s v f, b ≤ y.1 :=
  fun y hy => by have := mem_runW v s f y hy; omega

theorem ge_app {a c : List W} {b : ℕ} (ha : ∀ y ∈ a, b ≤ y.1) (hc : ∀ y ∈ c, b ≤ y.1) :
    ∀ y ∈ a ++ c, b ≤ y.1 := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact ha y h
  · exact hc y h

theorem runW_nil (s : ℕ) (f : E) : runW s [] f = [] := rfl

theorem runW_tri (s : ℕ) (l : List E) (a b c : ℕ) (f : E) (h : a + b + c ≤ l.length) :
    runW s (l.take (a + b + c)) f =
      runW s (l.take a) f ++ runW (s + a) ((l.drop a).take b) f ++ runW (s + a + b) ((l.drop (a + b)).take c) f := by
  have e : l.take (a + b + c) = l.take a ++ (l.drop a).take b ++ (l.drop (a + b)).take c := by
    rw [List.take_add, List.take_add]
  rw [e, runW_append, runW_append, List.length_append, List.length_take_of_le (by omega),
    len_td l a b (by omega), Nat.add_assoc]

section Wr
open FlashVerify.Pilot.K3Log (writesOf_append writesOf_map)

theorem wr_begH (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot : ℕ) (h : HS) (sent : List E) (eps : E) :
    writesOf (begH L ts tset slot h sent eps).ev = writesOf h.ev ++ runW slot (sent.take L) oneE :=
  (log_begH L ts tset slot h sent eps).2

theorem wr_valH (n : ℕ) (keep : Bool) (slot cst : ℕ) (h : HS) (vals : List E) :
    writesOf (valH n keep slot cst h vals).ev = writesOf h.ev ++ runW (slot + cst) vals h.beta :=
  (log_valH n keep slot cst h vals).2

theorem wr_batH (L : ℕ) (tk : TK) (slot cst : ℕ) (h : HS) (sent : List E) (x : E) :
    writesOf (batH L tk slot cst h sent x).ev = writesOf h.ev ++ runW slot sent oneE :=
  (log_batH L tk slot cst h sent x).2

theorem wr_runR (vs : List Var) (l : List (List E × E)) (h : HS) :
    writesOf (runR vs l h).ev = writesOf h.ev := (log_runR vs l h).2

theorem wr_pt (ev : List Ev) (ds : List E) (c : ℕ) :
    writesOf (ev ++ ds.map Ev.chal ++ padEv c) = writesOf ev := by
  rw [writesOf_append, writesOf_append, writesOf_chals, writesOf_padEv, List.append_nil, List.append_nil]

end Wr

/-! ## 17. The log's values and the states' fields -/

section Ch
open FlashVerify.Lane.Layers.HA (chalsOf)

theorem ch_begH (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot : ℕ) (h : HS) (sent : List E) (eps : E) :
    chalsOf (begH L ts tset slot h sent eps).ev = chalsOf h.ev ++ [eps, begT ts sent h.tp] :=
  (log_begH L ts tset slot h sent eps).1

theorem ch_valH (n : ℕ) (keep : Bool) (slot cst : ℕ) (h : HS) (vals : List E) :
    chalsOf (valH n keep slot cst h vals).ev = chalsOf h.ev := (log_valH n keep slot cst h vals).1

theorem ch_batH (L : ℕ) (tk : TK) (slot cst : ℕ) (h : HS) (sent : List E) (x : E) :
    chalsOf (batH L tk slot cst h sent x).ev = chalsOf h.ev ++ [x, batT L tk slot cst h sent x] :=
  (log_batH L tk slot cst h sent x).1

theorem ch_runR (vs : List Var) (l : List (List E × E)) (h : HS) :
    chalsOf (runR vs l h).ev = chalsOf h.ev ++ chalsR vs l h.claim := (log_runR vs l h).1

theorem ch_pt (ev : List Ev) (ds : List E) (c : ℕ) : chalsOf (ev ++ (ds.map Ev.chal ++ padEv c)) = chalsOf ev ++ ds := by
  rw [← List.append_assoc, FlashVerify.Lane.Layers.HA.chalsOf_append, FlashVerify.Lane.Layers.HA.chalsOf_append,
    FlashVerify.Lane.Layers.HA.chalsOf_chals, chalsOf_padEv, List.append_nil]

end Ch

theorem fb_claim (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot : ℕ) (h : HS) (sent : List E) (eps : E) :
    (begH L ts tset slot h sent eps).claim = addE (sent.getD L zeroE) (mulE eps (begT ts sent h.tp)) := rfl
theorem fb_tp (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot : ℕ) (h : HS) (sent : List E) (eps : E) :
    (begH L ts tset slot h sent eps).tp = begTp tset sent h.tp := rfl
theorem fb_vw (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot : ℕ) (h : HS) (sent : List E) (eps : E) :
    (begH L ts tset slot h sent eps).vw = h.vw := by
  have e : begH L ts tset slot h sent eps = ⟨_, h.beta, _, h.vw, _⟩ := rfl
  rw [e]
theorem fv_tp (n : ℕ) (keep : Bool) (slot cst : ℕ) (h : HS) (vals : List E) :
    (valH n keep slot cst h vals).tp = h.tp := by simp only [valH]
theorem fv_vw (n : ℕ) (keep : Bool) (slot cst : ℕ) (h : HS) (vals : List E) :
    (valH n keep slot cst h vals).vw = if keep then oddOf vals else h.vw := rfl
theorem ft_tp (L : ℕ) (tk : TK) (slot cst : ℕ) (h : HS) (sent : List E) (x : E) :
    (batH L tk slot cst h sent x).tp = batT L tk slot cst h sent x := rfl
theorem ft_vw (L : ℕ) (tk : TK) (slot cst : ℕ) (h : HS) (sent : List E) (x : E) :
    (batH L tk slot cst h sent x).vw = h.vw := by simp only [batH]
theorem fr_tp (vs : List Var) (l : List (List E × E)) (h : HS) : (runR vs l h).tp = h.tp :=
  (runR_fields vs l h).2.1
theorem fr_vw (vs : List Var) (l : List (List E × E)) (h : HS) : (runR vs l h).vw = h.vw :=
  (runR_fields vs l h).2.2.1

theorem some_getD {l : List E} {i j : ℕ} (h : i = j) : some (l.getD i zeroE) = some (l.getD j zeroE) := by
  rw [h]

/-! ## 15. The main theorem -/

set_option maxHeartbeats 10000000 in
open FlashVerify.Lane.Layers.HA (chalsOf) in
/-- **The small-step hear is upstream's `hear` (forward).** On a ledger with room (`n0 … n0 + 1072`
free, `vp`/`mf` of the ledger's length), when the hearing part of the 162 rounds (`hrun`, the plan
`planG n0`) returns `h'` from an empty log, upstream's `hear K5.ownC` returns no round left, lead 0,
the ledger `F0` with the logged writes and the plan's skeleton writes, the counter at
`n0 + 1072`, and the heard record read off the logged values. -/
theorem hear_of_hrun (F0 : Fork) (n0 : ℕ) (hn0 : F0.next = n0) (hfree : FreeIn F0 n0 (n0 + 1072))
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) (h0 h' : HS) (rs : List Fmt.RoundView)
    (hev : h0.ev = []) (H : hrun (planG n0) h0 rs = some h') :
    hear K5.ownC (F0, rs, 0) = some (heardOf5 n0 (chalsOf h'.ev),
      applyW { F0 with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0), [], 0) := by
  have hg : F0.gotF.size = F0.ns := hfree.2.1
  have hB : n0 + 1072 ≤ F0.ns := hfree.1
  have f0 : FreeIn (applyW F0 []) n0 (n0 + 1072) := hfree
  obtain ⟨xl, xt, xp, xL, xm, xs, xe, xvm, xvd, xa, xb⟩ := ownC_fields
  suffices key : ∃ Hu Gu W, hear K5.ownC ({ applyW F0 [] with next := n0 }, rs, 0) = some (Hu, Gu, [], 0) ∧
      Hu = heardOf5 n0 (chalsOf h'.ev) ∧ Gu = { applyW F0 W with next := n0 + 1072 } ∧
      applyW F0 W = applyW F0 (writesOf h'.ev ++ skelG n0) by
    obtain ⟨Hu, Gu, W, e, rfl, rfl, hW⟩ := key
    have e0 : ({ applyW F0 [] with next := n0 } : Fork) = F0 := by rw [← hn0]; rfl
    rw [e0] at e
    rw [e, ← K3Log.applyW_setNext (n0 + 1072) (writesOf h'.ev ++ skelG n0) F0, ← hW]
  rw [planG_eq] at H
  unfold planB at H
  -- the blocks on the machine
  obtain ⟨rsA, rA, hA, rfl, -, HA, H⟩ := hrun_append _ _ h0 h' rs H
  obtain ⟨a0, aV, av, as, aeps, al, avals, rfl, as0, al0, ad0, avr, all, alV, asv, alv, adv, rfl⟩ :=
    hrun_sum 0 3 13 (.sent 12) none 40 true (List.replicate 17 (.plain 4)) 2 _ n0 54 h0 hA rsA rfl rfl
      (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp) HA
  obtain ⟨rsB, rB, hB', rfl, -, HB, H⟩ := hrun_append _ _ _ h' rA H
  obtain ⟨b0, bV, bv, bs, beps, bl, bvals, rfl, bs0, bl0, bd0, bvr, bll, blV, bsv, blv, bdv, rfl⟩ :=
    hrun_sum 4 3 7 (.sent 6) none 40 true (List.replicate 14 (.plain 4)) 2 _ (n0 + 107) 45 _ hB' rsB rfl rfl
      (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp) HB
  obtain ⟨rsC, rC, hC, rfl, -, HC, H⟩ := hrun_append _ _ _ h' rB H
  obtain ⟨c0, cV, cv, cs, ceps, cl, cvals, rfl, cs0, cl0, cd0, cvr, cll, clV, csv, clv, cdv, rfl⟩ :=
    hrun_sum 5 3 17 (.sent 1) none 40 true (List.replicate 13 (.plain 4)) 2 _ (n0 + 199) 42 _ hC rsC rfl rfl
      (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp) HC
  obtain ⟨rsG, rG, hG, rfl, -, HG, H⟩ := hrun_append _ _ _ h' rC H
  obtain ⟨gr, gs, gx, rfl, gs0, gl0, gd0, rfl⟩ := hrun_bat 6 0 .zero (n0 + 298) 0 _ hG rsG rfl HG
  obtain ⟨rsD, rD, hD, rfl, -, HD, H⟩ := hrun_append _ _ _ h' rG H
  obtain ⟨d0, dV, dv, ds, deps, dl, dvals, rfl, ds0, dl0, dd0, dvr, dll, dlV, dsv, dlv, ddv, rfl⟩ :=
    hrun_sum 7 3 2 (.sent 0) (some 1) 40 true (List.replicate 16 (.plain 4)) 2 _ (n0 + 298) 51 _ hD rsD rfl
      rfl (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp) HD
  obtain ⟨rsO, rO, hO, rfl, -, HO, H⟩ := hrun_append _ _ _ h' rD H
  obtain ⟨o0, oV, ov, os, oeps, ol, ovals, rfl, os0, ol0, od0, ovr, oll, olV, osv, olv, odv, rfl⟩ :=
    hrun_sum 8 3 0 .carried none 40 true (List.replicate 13 (.plain 4)) 2 _ (n0 + 391) 42 _ hO rsO rfl rfl
      (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp) HO
  obtain ⟨rsP, rP, hP, rfl, -, HP, H⟩ := hrun_append _ _ _ h' rO H
  obtain ⟨pr, rfl, ps0, pn, rfl⟩ := hrun_pt 9 30 (n0 + 473) 0 _ hP rsP rfl HP
  obtain ⟨rsK, rK, hK, rfl, -, HK, H⟩ := hrun_append _ _ _ h' rP H
  obtain ⟨kr, ks, kx, rfl, ks0, kl0, kd0, rfl⟩ := hrun_bat 10 20 .takes (n0 + 473) 0 _ hK rsK rfl HK
  obtain ⟨rsU, rU, hU, rfl, -, HU, H⟩ := hrun_append _ _ _ h' rK H
  obtain ⟨u0, uV, uv, us, ueps, ul, uvals, rfl, us0, ul0, ud0, uvr, ull, ulV, usv, ulv, udv, rfl⟩ :=
    hrun_sum 8 3 0 .carried none 40 true (List.replicate 20 (.plain 4)) 2 _ (n0 + 493) 63 _ hU rsU rfl rfl
      (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp) HU
  obtain ⟨rsQ, rQ, hQ, rfl, -, HQ, H⟩ := hrun_append _ _ _ h' rU H
  obtain ⟨qr, qs, qx, rfl, qs0, ql0, qd0, rfl⟩ := hrun_bat 16 0 .vw (n0 + 596) (n0 + 556) _ hQ rsQ rfl HQ
  obtain ⟨rsY, rY, hY, rfl, -, HY, H⟩ := hrun_append _ _ _ h' rQ H
  obtain ⟨y0, yV, yv, ys, yeps, yl, yvals, rfl, ys0, yl0, yd0, yvr, yll, ylV, ysv, ylv, ydv, rfl⟩ :=
    hrun_sum 8 15 0 .carried none 204 false keyVars 11 _ (n0 + 596) 178 _ hY rsY rfl rfl
      (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp [keyVars]) HY
  obtain ⟨rsZ, rZ, hZ, rfl, -, HZ, H⟩ := hrun_append _ _ _ h' rY H
  obtain ⟨zr, zs, zx, rfl, zs0, zl0, zd0, rfl⟩ := hrun_bat 6 0 .zero (n0 + 978) 0 _ hZ rsZ rfl HZ
  obtain ⟨w0, wV, wv, ws, weps, wl, wvals, rfl, ws0, wl0, wd0, wvr, wll, wlV, wsv, wlv, wdv, rfl⟩ :=
    hrun_sum 8 3 0 .carried none 40 true (List.replicate 17 (.plain 4)) 2 _ (n0 + 978) 54 _ h' rZ rfl rfl
      (by simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]; decide)
      (by simp) H
  have o17 := own_prod 17
  have o14 := own_prod 14
  have o13 := own_prod 13
  have o16 := own_prod 16
  have o20 := own_prod 20
  have oK := own_key
  rw [← List.append_nil (w0 :: (wV ++ [wv]))]
  refine ⟨?Hu, ?Gu, ?W, ?eq, ?hH, ?hGu, ?hG⟩
  case eq =>
    unfold hear
    simp only [xl, xt, xp, xL, xm, xs, xe, xvm, xvd, xa, xb]
    rw [range2]
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- the remainders' scalars
    have f1 := free_take F0 [] n0 (n0 + 1072) 3 ((as.drop 0).take 3) oneE (len_td as 0 3 (by omega)) f0
    have f2 := free_take F0 _ (n0 + 3) (n0 + 1072) 3 ((as.drop 3).take 3) oneE (len_td as 3 3 (by omega)) f1
    apply bstep
    · exact mapM_two _ 0 1 _ _ _ _ _
        (take_LF F0 n0 [] 3 a0 _ 0 as as0 (by omega) (f0.sub le_rfl (by omega)))
        (take_LF F0 (n0 + 3) _ 3 a0 _ 3 as as0 (by omega) (f1.sub le_rfl (by omega)))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- the two score units
    have f3 := free_take F0 _ (n0 + 3 + 3) (n0 + 1072) 7 ((as.drop 6).take 7) oneE (len_td as 6 7 (by omega)) f2
    have f4 := free_sum F0 _ (n0 + 3 + 3 + 7)
      (MaskedSum.ownSlots (List.replicate 17 (Var.plain 4) ++ [Var.point zeroE (2 + 1)])) (n0 + 1072) 40
      avals ((al.map (·.2)).getLastD zeroE) (subE zeroE oneE) alv (by omega) f3
    have f5 := free_take F0 _ _ (n0 + 1072) 7 ((bs.drop 0).take 7) oneE (len_td bs 0 7 (by omega)) f4
    have f6 := free_sum F0 _ _
      (MaskedSum.ownSlots (List.replicate 14 (Var.plain 4) ++ [Var.point zeroE (2 + 1)])) (n0 + 1072) 40
      bvals ((bl.map (·.2)).getLastD zeroE) (subE zeroE oneE) blv (by omega) f5
    apply bstep
    · apply mapM_two
      · beta_reduce
        apply bstep
        · exact take_LF F0 (n0 + 3 + 3) _ 7 a0 _ 6 as as0 (by omega) (f2.sub le_rfl (by omega))
        beta_reduce
        apply bstep
        · exact sum_block F0 (n0 + 3 + 3 + 7) _ _ (List.replicate 17 (Var.plain 4)) 2 40 13 a0 av aV _ as
            aeps al avals (slotT (as.getD 12 zeroE)) as0 al0 ad0 avr all alV asv alv adv (by decide)
            (by simp [Var.d])
            (pub_slot _ _ _ (by
              rw [shown_in F0 _ (n0 + 3 + 3) _ oneE _ (by omega)
                (by simp only [List.length_take, List.length_drop, al0]; omega)
                (by simp only [List.length_take, List.length_drop, al0]; omega) hg hv hm,
                getD_td _ _ _ _ (by omega)]
              exact some_getD (by omega)))
            hv hm (f3.sub le_rfl (by omega))
        rfl
      · beta_reduce
        apply bstep
        · exact take_LF F0 _ _ 7 b0 _ 0 bs bs0 (by omega) (f4.sub le_rfl (by omega))
        beta_reduce
        apply bstep
        · exact sum_block F0 _ _ _ (List.replicate 14 (Var.plain 4)) 2 40 7 b0 bv bV _ bs
            beps bl bvals (slotT (bs.getD 6 zeroE)) bs0 bl0 bd0 bvr bll blV bsv blv bdv (by decide)
            (by simp [Var.d])
            (pub_slot _ _ _ (by
              rw [shown_in F0 _ _ _ oneE _ (by omega)
                (by simp only [List.length_take, List.length_drop, bl0]; omega)
                (by simp only [List.length_take, List.length_drop, bl0]; omega) hg hv hm,
                getD_td _ _ _ _ (by omega)]
              exact some_getD (by omega)))
            hv hm (f5.sub le_rfl (by omega))
        rfl
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- five, bits, two, the division
    have f7 := free_take F0 _ _ (n0 + 1072) 5 ((cs.drop 0).take 5) oneE (len_td cs 0 5 (by omega)) f6
    have f8 := free_take F0 _ _ (n0 + 1072) 10 ((cs.drop 5).take 10) oneE (len_td cs 5 10 (by omega)) f7
    have f9 := free_take F0 _ _ (n0 + 1072) 2 ((cs.drop 15).take 2) oneE (len_td cs 15 2 (by omega)) f8
    have f10 := free_sum F0 _ _
      (MaskedSum.ownSlots (List.replicate 13 (Var.plain 4) ++ [Var.point zeroE (2 + 1)])) (n0 + 1072) 40
      cvals ((cl.map (·.2)).getLastD zeroE) (subE zeroE oneE) clv (by omega) f9
    apply bstep
    · exact take_LF F0 _ _ 5 c0 _ 0 cs cs0 (by omega) (f6.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact take_LF F0 _ _ 10 c0 _ 5 cs cs0 (by omega) (f7.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact take_LF F0 _ _ 2 c0 _ 15 cs cs0 (by omega) (f8.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact sum_block F0 _ _ _ (List.replicate 13 (Var.plain 4)) 2 40 17 c0 cv cV _ cs
        ceps cl cvals (slotT (cs.getD 1 zeroE)) cs0 cl0 cd0 cvr cll clV csv clv cdv (by decide)
        (by simp [Var.d])
        (pub_slot _ _ _ (by
          rw [shown_out F0 _ _ _ oneE _ (by simp only [List.length_take, List.length_drop, cl0]; omega)
            (by simp only [List.length_take, List.length_drop, cl0]; omega) hg hv hm,
            shown_out F0 _ _ _ oneE _ (by simp only [List.length_take, List.length_drop, cl0]; omega)
            (by simp only [List.length_take, List.length_drop, cl0]; omega) hg hv hm,
            shown_in F0 _ _ _ oneE _ (by omega)
            (by simp only [List.length_take, List.length_drop, cl0]; omega)
            (by simp only [List.length_take, List.length_drop, cl0]; omega) hg hv hm,
            getD_td _ _ _ _ (by omega)]
          exact some_getD (by omega)))
        hv hm (f9.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- gam
    apply bstep
    · exact batch_LF _ 2 gr _ 0 gs gx gs0 gl0 gd0
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- values, below, on
    have f11 := free_take F0 _ _ (n0 + 1072) 2 ((ds.drop 0).take 2) oneE (len_td ds 0 2 (by omega)) f10
    have f12 := free_sum F0 _ _
      (MaskedSum.ownSlots (List.replicate 16 (Var.plain 4) ++ [Var.point zeroE (2 + 1)])) (n0 + 1072) 40
      dvals ((dl.map (·.2)).getLastD zeroE) (subE zeroE oneE) dlv (by omega) f11
    have f13 := free_sum F0 _ _
      (MaskedSum.ownSlots (List.replicate 13 (Var.plain 4) ++ [Var.point zeroE (2 + 1)])) (n0 + 1072) 40
      ovals ((ol.map (·.2)).getLastD zeroE) (subE zeroE oneE) olv (by omega) f12
    apply bstep
    · exact take_LF F0 _ _ 2 d0 _ 0 ds ds0 (by omega) (f10.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact sum_block F0 _ _ _ (List.replicate 16 (Var.plain 4)) 2 40 2 d0 dv dV _ ds
        deps dl dvals (slotT (ds.getD 0 zeroE)) ds0 dl0 dd0 dvr dll dlV dsv dlv ddv (by decide)
        (by simp [Var.d])
        (pub_slot _ _ _ (by
          rw [shown_in F0 _ _ _ oneE _ (by omega)
            (by simp only [List.length_take, List.length_drop, dl0]; omega)
            (by simp only [List.length_take, List.length_drop, dl0]; omega) hg hv hm,
            getD_td _ _ _ _ (by omega)]
          exact some_getD (by omega)))
        hv hm (f11.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact sum_block F0 _ _ _ (List.replicate 13 (Var.plain 4)) 2 40 0 o0 ov oV _ os
        oeps ol ovals (slotT (ds.getD 1 zeroE)) os0 ol0 od0 ovr oll olV osv olv odv (by decide)
        (by simp [Var.d])
        (pub_slot _ _ _ (by
          rw [shown_out2 F0 _ _ _ _ _ _ _ _ (by omega) (by simp only [List.length_replicate]; omega)
            (by omega) (by simp only [List.length_replicate]; omega) hg hv hm,
            shown_in F0 _ _ _ oneE _ (by omega)
            (by simp only [List.length_take, List.length_drop, dl0]; omega)
            (by simp only [List.length_take, List.length_drop, dl0]; omega) hg hv hm,
            getD_td _ _ _ _ (by omega)]
          exact some_getD (by omega)))
        hv hm (f12.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- the point
    apply bstep
    · exact close_LF _ 30 pr _ ps0 pn
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- maxima, om, atIndex
    have f14 := free_take F0 _ _ (n0 + 1072) 20 ((ks.drop 0).take 20) oneE (len_td ks 0 20 (by omega)) f13
    have f15 := free_sum F0 _ _
      (MaskedSum.ownSlots (List.replicate 20 (Var.plain 4) ++ [Var.point zeroE (2 + 1)])) (n0 + 1072) 40
      uvals ((ul.map (·.2)).getLastD zeroE) (subE zeroE oneE) ulv (by omega) f14
    have f16 := free_sum F0 _ _
      (MaskedSum.ownSlots (keyVars ++ [Var.point zeroE (11 + 1)])) (n0 + 1072) 204
      yvals ((yl.map (·.2)).getLastD zeroE) (subE zeroE oneE) ylv (by omega) f15
    apply bstep
    · exact take_LF F0 _ _ 20 kr _ 0 ks ks0 (by omega) (f13.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact batch_LF _ 20 kr _ 20 ks kx ks0 kl0 kd0
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact sum_block F0 _ _ _ (List.replicate 20 (Var.plain 4)) 2 40 0 u0 uv uV _ us
        ueps ul uvals (pubT (batched 20 (pw kx 20) (n0 + 473) 1 0) (lookT (n0 + 473) ks)) us0 ul0 ud0 uvr
        ull ulV usv ulv udv (by decide) (by simp [Var.d])
        (pub_batched _ 20 _ _ 1 0 _ (fun b hb => by
          rw [shown_in F0 _ _ _ oneE _ (by omega)
            (by simp only [List.length_take, List.length_drop, kl0]; omega)
            (by simp only [List.length_take, List.length_drop, kl0]; omega) hg hv hm,
            getD_td _ _ _ _ (by omega)]
          simp only [lookT]
          exact some_getD (by omega)))
        hv hm (f14.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- om', the key sum
    apply bstep
    · exact batch_LF _ 20 qr _ 0 qs qx qs0 ql0 qd0
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact sum_block F0 _ _ _ keyVars 11 204 0 y0 yv yV _ ys
        yeps yl yvals (pubT (batched 20 (pw qx 20)
          (n0 + 556) 2 1) (lookVW (n0 + 556) (oddOf uvals))) ys0 yl0 yd0 yvr
        yll ylV ysv ylv ydv (by decide) (by simp [keyVars, Var.d])
        (pub_batched _ 20 _ _ 2 1 _ (fun b hb => by
          rw [shown_in2 F0 _ _ _ _ _ _ _ _ (by omega) (by omega) (by simp only [List.length_replicate]; omega)
            (by omega) (by simp only [List.length_replicate]; omega) hg hv hm]
          simp only [lookVW]
          rw [oddOf_getD _ _ (by omega)]
          exact some_getD (by omega)))
        hv hm (f15.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    -- om'', the cells
    apply bstep
    · exact batch_LF _ 20 zr _ 0 zs zx zs0 zl0 zd0
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    apply bstep
    · exact sum_block F0 _ _ _ (List.replicate 17 (Var.plain 4)) 2 40 0 w0 wv wV _ ws
        weps wl wvals zeroE ws0 wl0 wd0 wvr wll wlV wsv wlv wdv (by decide) (by simp [Var.d])
        (pub_zero _) hv hm (f16.sub le_rfl (by omega))
    beta_reduce
    try simp only [K3Tie.heardOf, MaskedSum.Call.all, own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
    rfl
  case hH =>
    simp only [ch_valH, ch_begH, ch_batH, ch_runR, ch_pt, hev, fb_claim, fb_tp, fb_vw, fv_tp, fv_vw, ft_tp,
      ft_vw, fr_tp, fr_vw, begT, begTp, batT, FlashVerify.Lane.Layers.HA.chalsOf, List.nil_append,
      List.cons_append, List.append_assoc, if_true, if_false, Bool.false_eq_true]
    simp only [heardOf5, driver, bind, StateT.bind, pure, StateT.pure, Id.run, takeD, batchD_eq,
      products, sumD_eq _ _ _ _ _ _ _ _ _ _ all, sumD_eq _ _ _ _ _ _ _ _ _ _ bll,
      sumD_eq _ _ _ _ _ _ _ _ _ _ cll, sumD_eq _ _ _ _ _ _ _ _ _ _ dll,
      sumD_eq _ _ _ _ _ _ _ _ _ _ oll, sumD_eq _ _ _ _ _ _ _ _ _ _ ull,
      sumD_eq _ _ _ _ _ _ _ _ _ _ yll, sumD_eq _ _ _ _ _ _ _ _ _ _ wll, sumD_eq_nil _ _ _ _ _ _ _ _ _ wll, closeD_eq _ _ _ _ pn,
      own_prod, own_prod3, own_key, own_key3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]
  case hGu => rfl
  case hG =>
    obtain rfl : gs = [] := List.eq_nil_of_length_eq_zero gl0
    obtain rfl : qs = [] := List.eq_nil_of_length_eq_zero ql0
    obtain rfl : zs = [] := List.eq_nil_of_length_eq_zero zl0
    have p17 : ∀ v ∈ List.replicate 17 (Var.plain 4), isPt v = false := by simp [isPt]
    have p14 : ∀ v ∈ List.replicate 14 (Var.plain 4), isPt v = false := by simp [isPt]
    have p13 : ∀ v ∈ List.replicate 13 (Var.plain 4), isPt v = false := by simp [isPt]
    have p16 : ∀ v ∈ List.replicate 16 (Var.plain 4), isPt v = false := by simp [isPt]
    have p20 : ∀ v ∈ List.replicate 20 (Var.plain 4), isPt v = false := by simp [isPt]
    have pK : ∀ v ∈ keyVars, isPt v = false := by simp [keyVars, isPt]
    have tA := runW_tri n0 as 3 3 7 oneE (by omega)
    have tC := runW_tri (n0 + 199) cs 5 10 2 oneE (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at tA tC
    simp only [wr_valH, wr_begH, wr_batH, wr_runR, wr_pt, hev]
    rw [beta_last _ al _ _ _ all p17, beta_last _ bl _ _ _ bll p14, beta_last _ cl _ _ _ cll p13,
      beta_last _ dl _ _ _ dll p16, beta_last _ ol _ _ _ oll p13, beta_last _ ul _ _ _ ull p20,
      beta_last _ yl _ _ _ yll pK, beta_last _ wl _ _ _ wll p17]
    simp only [writesOf, List.drop_zero, List.take_zero, runW_nil, List.append_nil, List.nil_append,
      Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, skelG]
    rw [List.take_of_length_le (show ks.length ≤ 20 by omega), tA, tC]
    have key := applyW_interB F0
      [(runW n0 (as.take 3) oneE ++ runW (n0 + 3) ((as.drop 3).take 3) oneE ++
          runW (n0 + 6) ((as.drop 6).take 7) oneE ++ runW (n0 + 67) avals ((al.map (·.2)).getLastD zeroE),
        runW (n0 + 13) (List.replicate 54 zeroE) (subE zeroE oneE), n0 + 67, n0),
       (runW (n0 + 107) (bs.take 7) oneE ++ runW (n0 + 159) bvals ((bl.map (·.2)).getLastD zeroE),
        runW (n0 + 114) (List.replicate 45 zeroE) (subE zeroE oneE), n0 + 159, n0 + 107),
       (runW (n0 + 199) (cs.take 5) oneE ++ runW (n0 + 204) ((cs.drop 5).take 10) oneE ++
          runW (n0 + 214) ((cs.drop 15).take 2) oneE ++ runW (n0 + 258) cvals ((cl.map (·.2)).getLastD zeroE),
        runW (n0 + 216) (List.replicate 42 zeroE) (subE zeroE oneE), n0 + 258, n0 + 199),
       (runW (n0 + 298) (ds.take 2) oneE ++ runW (n0 + 351) dvals ((dl.map (·.2)).getLastD zeroE),
        runW (n0 + 300) (List.replicate 51 zeroE) (subE zeroE oneE), n0 + 351, n0 + 298),
       (runW (n0 + 433) ovals ((ol.map (·.2)).getLastD zeroE),
        runW (n0 + 391) (List.replicate 42 zeroE) (subE zeroE oneE), n0 + 433, n0 + 433),
       (runW (n0 + 473) ks oneE ++ runW (n0 + 556) uvals ((ul.map (·.2)).getLastD zeroE),
        runW (n0 + 493) (List.replicate 63 zeroE) (subE zeroE oneE), n0 + 556, n0 + 473),
       (runW (n0 + 774) yvals ((yl.map (·.2)).getLastD zeroE),
        runW (n0 + 596) (List.replicate 178 zeroE) (subE zeroE oneE), n0 + 774, n0 + 774),
       (runW (n0 + 1032) wvals ((wl.map (·.2)).getLastD zeroE),
        runW (n0 + 978) (List.replicate 54 zeroE) (subE zeroE oneE), n0 + 1032, n0 + 1032)]
      ⟨by
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
          refine ⟨lt_runW (by simp only [List.length_replicate]; omega), ?_⟩ <;>
          repeat' first | apply ge_app | (apply ge_runW; omega),
       by simp [List.pairwise_cons]⟩
    simp only [interB, firstsB, secondsB, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_assoc, List.append_nil] at key
    simp only [List.append_assoc]
    exact key


open FlashVerify.Lane.Layers.HA (chalsOf) in
/-- **A run of the group is upstream's `hear` on its rounds.** A run of `Q5G` over the 162 rounds
from a state with an empty log gives the round views (their items the messages' triples) on which
upstream's `hear K5.ownC`, from a ledger with room at `n0`, returns no round left, lead 0, the
ledger with the run's logged writes and the plan's skeleton writes, and the heard record read off
the run's log. -/
theorem group_hear (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) (σ σ' : GS)
    (hev : σ.h.ev = []) (H : (Q5G lab r0 wk n0).runFrom ws 0 162 σ = some σ')
    (F0 : Fork) (hn0 : F0.next = n0) (hfree : FreeIn F0 n0 (n0 + 1072))
    (hv : F0.vp.size = F0.ns) (hm : F0.mf.size = F0.ns) :
    ∃ rs : List Fmt.RoundView, rs.length = 162 ∧
      (∀ j (hj : j < rs.length), (rs[j]).vals = itemsOf (ws (0 + j)).1) ∧
      hear K5.ownC (F0, rs, 0) = some (heardOf5 n0 (chalsOf σ'.h.ev),
        applyW { F0 with next := n0 + 1072 } (writesOf σ'.h.ev ++ skelG n0), [], 0) := by
  obtain ⟨rs, hl, hvals, hr⟩ := runFrom_hrun lab r0 wk n0 ws 162 0 σ σ' rfl H
  rw [List.drop_zero] at hr
  refine ⟨rs, hl, hvals, ?_⟩
  exact hear_of_hrun F0 n0 hn0 hfree hv hm σ.h σ'.h rs hev hr

end FlashVerify.Lane.Layers.K5G
