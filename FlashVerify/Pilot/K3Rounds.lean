import FlashVerify.Round.Psc
import Johnson.Desc.First.Look.Via.Rounds

/-!
# Step 4.5 pilot: every K3 sumcheck round through the shared round gadget

The K3 place `proof:c1:l0:p2` hears its rounds by `K3.messagesV` (Johnson/Desc/First/Look/Via/Rounds.lean):
its tie (`tieV`: 31 sumchecks without a variable), product-tree levels (`ProdV`), the leaves' and
the bits' sumchecks. Every one of them runs `Part.MaskedSum.hear`, whose running claim is the fold
`MaskedSum.after vs rounds c`: per variable, `valueAt (complete v sent c) r`.

* `masked_round`: one round of `MaskedSum` read in the field is `Round.roundM` at the fixed
  coefficient (`fixedOf v`: 1 summed plainly, 0 at a point) and the moments (`momOf v`:
  `2, 1, 1, …` or `1, z, z, …`). So **`Round.PscRound` computes every K3 round** (and every other
  `MaskedSum` user's: K4, K5, K10, K12).
* `maskedSeq vs`: the rounds of one call as a carried sequence (claim and challenges), position `k`
  summed by `vs[k]`; `maskedSeq_runs`: a whole run is exactly `MaskedSum.after` (with the
  challenges in order). `masked_step_of_spec`: a `PscRound` row's spec at cells meaning round
  `k`'s values is the sequence's step. Generic over the variable list: the 1,046 rounds of the place
  are rows of one shape per variable kind, never elaborated one by one.
-/

namespace FlashVerify.Pilot.K3

open FlashVerify.Round
open OnBytes (E)
open VerifiableInference.Desc.Part.MaskedSum (Var complete after valueAt total)

/-! ## 1. One round -/

/-- The fixed coefficient's place: the linear one summed plainly, the constant one at a point. -/
def fixedOf : Var → ℕ
  | .plain _ => 1
  | .point _ _ => 0

/-- The weight's moments in the field, for `n` coefficients. -/
def momOf : Var → ℕ → List Cb.Gl.E
  | .plain _, n => 2 :: List.replicate (n - 1) 1
  | .point z _, n => 1 :: List.replicate (n - 1) (tw z)

theorem tw_total_acc : ∀ (l : List E) (acc : E),
    tw (l.foldl OnBytes.addE acc) = tw acc + (l.map tw).sum
  | [], acc => by simp
  | x :: l, acc => by rw [List.foldl_cons, tw_total_acc l, tw_add, List.map_cons, List.sum_cons, add_assoc]

theorem tw_total (l : List E) : tw (total l) = (l.map tw).sum := by
  unfold total; rw [tw_total_acc, tw_zero, zero_add]

theorem dotM_ones : ∀ (l : List Cb.Gl.E), dotM (List.replicate l.length 1) l = l.sum
  | [] => rfl
  | x :: l => by
    show ((1 * x) :: ((List.replicate l.length 1).zip l).map fun p => p.1 * p.2).sum = _
    rw [List.sum_cons, show (((List.replicate l.length 1).zip l).map fun p => p.1 * p.2).sum =
      dotM (List.replicate l.length 1) l from rfl, dotM_ones l, one_mul, List.sum_cons]

theorem dotM_const (z : Cb.Gl.E) : ∀ (l : List Cb.Gl.E), dotM (List.replicate l.length z) l = z * l.sum
  | [] => by simp [dotM]
  | x :: l => by
    show ((z * x) :: ((List.replicate l.length z).zip l).map fun p => p.1 * p.2).sum = _
    rw [List.sum_cons, show (((List.replicate l.length z).zip l).map fun p => p.1 * p.2).sum =
      dotM (List.replicate l.length z) l from rfl, dotM_const z l, List.sum_cons]
    ring

theorem dotM_cons (a b : Cb.Gl.E) (as bs : List Cb.Gl.E) :
    dotM (a :: as) (b :: bs) = a * b + dotM as bs := by
  simp [dotM]

/-- **One `MaskedSum` round is the round gadget's `roundM`.** `sent` has `d − 1` members and, summed
plainly, at least one (the plan's `shapeOk`: `d ≥ 2`). -/
theorem masked_round (v : Var) (sent : List E) (c r : E) (hne : sent ≠ []) :
    tw (valueAt (complete v sent c) r) =
      roundM (fixedOf v) (momOf v (sent.length + 1)) (sent.map tw) (tw c) (tw r) := by
  have hv : ∀ g, tw (valueAt g r) = polyM (g.map tw) (tw r) := fun g => tw_polyAt r g
  cases v with
  | plain d =>
    obtain ⟨g0, high, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [hv]
    simp only [complete, List.map_cons, tw_sub, tw_add, tw_total, roundM, fixedOf, momOf, ins,
      List.length_cons, Nat.add_sub_cancel, List.take, List.drop, List.cons_append, List.nil_append]
    have h1 := dotM_ones (high.map tw)
    rw [List.length_map] at h1
    rw [dotM_cons, List.replicate_succ, dotM_cons, h1]
    congr 2
    ring
  | point z d =>
    rw [hv]
    simp only [complete, List.map_cons, tw_sub, tw_mul, tw_total, roundM, fixedOf, momOf, ins,
      List.take_zero, List.drop_zero, List.nil_append, Nat.add_sub_cancel]
    have h1 := dotM_const (tw z) (sent.map tw)
    rw [List.length_map] at h1
    rw [dotM_cons, h1]
    congr 2
    ring

/-! ## 2. All rounds of a call as a carried sequence -/

/-- The rounds of one `MaskedSum` call: the running claim and the challenges so far. -/
def maskedSeq (vs : List Var) : Contract.SeqSpec where
  σ := E × List E
  ω := fun _ => List E × E
  step := fun k x w =>
    match vs[k]? with
    | none => none
    | some v => some (valueAt (complete v w.1 x.1) w.2, x.2 ++ [w.2])
  len := vs.length
  inh := fun _ => ⟨([], OnBytes.zeroE)⟩

theorem runFrom_maskedSeq (vs : List Var) (rounds : List (List E × E))
    (hl : rounds.length = vs.length) :
    ∀ (n k : ℕ) (c : E) (acc : List E), k + n = vs.length →
      (maskedSeq vs).runFrom (fun j => rounds.getD j ([], OnBytes.zeroE)) k n (c, acc) =
        some (after (vs.drop k) (rounds.drop k) c, acc ++ (rounds.drop k).map (·.2))
  | 0, k, c, acc, h => by
    rw [Nat.add_zero] at h
    subst h
    show some (c, acc) = _
    rw [List.drop_length, show rounds.drop vs.length = [] by rw [← hl]; exact List.drop_length]
    simp [after]
  | n + 1, k, c, acc, h => by
    have hk : k < vs.length := by omega
    have hk' : k < rounds.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hk']
    show (match vs[k]? with
      | none => none
      | some v => some (valueAt (complete v (rounds.getD k ([], OnBytes.zeroE)).1 c)
          (rounds.getD k ([], OnBytes.zeroE)).2, acc ++ [(rounds.getD k ([], OnBytes.zeroE)).2])).bind
        ((maskedSeq vs).runFrom _ (k + 1) n) = _
    rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk']
    show (maskedSeq vs).runFrom _ (k + 1) n _ = _
    rw [runFrom_maskedSeq vs rounds hl n (k + 1) _ _ (by omega)]
    obtain ⟨sent, r⟩ := rounds[k]
    simp only [after, List.map_cons, List.append_assoc, List.singleton_append]

/-- **A whole run of the sequence is upstream's fold** `MaskedSum.after`, with the challenges in
order. -/
theorem maskedSeq_runs (vs : List Var) (rounds : List (List E × E))
    (hl : rounds.length = vs.length) (c : E) :
    (maskedSeq vs).Runs (c, []) (after vs rounds c, rounds.map (·.2)) := by
  refine ⟨fun j => rounds.getD j ([], OnBytes.zeroE), ?_⟩
  show (maskedSeq vs).runFrom _ 0 vs.length (c, []) = _
  rw [runFrom_maskedSeq vs rounds hl vs.length 0 c [] (by simp)]
  simp only [List.drop_zero, List.nil_append]
  rfl

/-- **A `PscRound` row is the sequence's step**: its spec at cells that mean round `k`'s claim,
sent coefficients, moments (`momOf`) and challenge gives the step, with the output meaning the next
claim. -/
theorem masked_step_of_spec {n : ℕ} (hn : 0 < n) (vs : List Var) (k : ℕ) (v : Var)
    (hv : vs[k]? = some v) (i : RoundIn n (n + 1) (F E3.P)) (o : E3.Ext (F E3.P)) (x : E × List E)
    (sentW : List E) (rW : E) (hlen : sentW.length = n) (hspec : roundSpec n (fixedOf v) i o)
    (hc : E3.toE i.claim = tw x.1) (hr : E3.toE i.r = tw rW)
    (hs : i.sent.toList.map E3.toE = sentW.map tw)
    (hm : i.mom.toList.map E3.toE = momOf v (n + 1)) :
    ∃ y, (maskedSeq vs).step k x (sentW, rW) = some y ∧ tw y.1 = E3.toE o ∧ y.2 = x.2 ++ [rW] := by
  refine ⟨(valueAt (complete v sentW x.1) rW, x.2 ++ [rW]), ?_, ?_, rfl⟩
  · show (match vs[k]? with | none => none | some v => _) = _
    rw [hv]
    rfl
  · have hne : sentW ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    show tw (valueAt (complete v sentW x.1) rW) = _
    rw [masked_round v sentW x.1 rW hne, hspec, hc, hr, hs, hm, hlen]

end FlashVerify.Pilot.K3
