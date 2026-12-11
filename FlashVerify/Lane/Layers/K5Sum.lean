import FlashVerify.Lane.Layers.K5Rounds

/-! K5-2b: K5's `sum`, `batch` and `batched` in plain terms.

* `sum_of_whole`: when `MaskedSum.whole` (S0 = 0) succeeds, K5's `sum` returns the same heard
  record and ledger, eats `vs.length + 3` rounds and resets the lead. So `K3Tie.whole_eq` gives K5's
  `sum` directly (`sum_eq`).
* `batch_eq`: `batch` is the powers 1, x, .., x^(rows-1) of the one drawn element; `batch_of` is
  the converse (the round has `lead` values and one drawn element → `batch` succeeds), `batch_iff`
  both together, `batch_nil` (no round → fails).
* `batched_eq`: `batched` is the sum over b < n of w_b · slot(first + step·b + off).
-/

namespace FlashVerify.Lane.Layers.K5

open OnBytes (E zeroE oneE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.Part.MaskedSum (Var Ends Call)

/-- Bridge: K5's `sum` (hear, then row with S0 = 0) agrees with `whole` (endTerm = 0). -/
theorem sum_of_whole (C : Aff) (vs : List Var) (e : Ends) (F : Fork) (rs : List Fmt.RoundView)
    (lead : Nat) {h : MaskedSum.Heard} {f : Aff} {G : Fork}
    (hw : MaskedSum.whole C ⟨lead, vs, some e⟩ (fun _ _ => zeroE) F (rs.take (vs.length + 3)) =
      some (h, f, G)) :
    sum C (.sum vs e) (F, rs, lead) = some (h, G, rs.drop (vs.length + 3), 0) := by
  cases hH : MaskedSum.hear C ⟨lead, vs, some e⟩ F (rs.take (vs.length + 3)) with
  | none => simp [MaskedSum.whole, hH, bind, Option.bind] at hw
  | some p =>
    obtain ⟨h0, G0⟩ := p
    cases hS : MaskedSum.shownEnds h0 e.n G0 with
    | none => simp [MaskedSum.whole, hH, hS, bind, Option.bind] at hw
    | some sh =>
      cases hr : MaskedSum.row h0 zeroE {} G0 with
      | none => simp [MaskedSum.whole, hH, hS, hr, bind, Option.bind] at hw
      | some q =>
        obtain ⟨f0, G1⟩ := q
        simp [MaskedSum.whole, hH, hS, hr, bind, Option.bind, pure] at hw
        obtain ⟨rfl, rfl, rfl⟩ := hw
        simp [sum, hH, hr, bind, Option.bind, pure]

/-- `K3Tie.whole_eq` read through the bridge: K5's `sum` in closed form. -/
theorem sum_eq (C : Aff) (vs : List Var) (e : Ends) (F : Fork) (rs : List Fmt.RoundView)
    (lead : Nat) (T : E) (R : MaskedSum.Read)
    (hs : MaskedSum.shapeOk ⟨lead, vs, some e⟩ = true) (hT : F.publicPart C = some T)
    (hR : MaskedSum.readAll ⟨lead, vs, some e⟩ (rs.take (vs.length + 3)) = some R)
    (hn : R.values.length = e.n)
    (hU : (MaskedSum.hidingAt ((Call.all ⟨lead, vs, some e⟩).zip (R.rounds.map (·.2)))).1.length =
      MaskedSum.ownSlots (Call.all ⟨lead, vs, some e⟩))
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : MaskedSum.FreeIn F F.next
      (F.next + MaskedSum.ownSlots (Call.all ⟨lead, vs, some e⟩) + R.values.length)) :
    sum C (.sum vs e) (F, rs, lead) =
      some (FlashVerify.Pilot.K3Tie.heardOf C ⟨lead, vs, some e⟩ F T R,
        FlashVerify.Pilot.K3Tie.applyW (FlashVerify.Pilot.K3Tie.fork1 ⟨lead, vs, some e⟩ F R)
          (FlashVerify.Pilot.K3Tie.wholeW ⟨lead, vs, some e⟩ F R),
        rs.drop (vs.length + 3), 0) :=
  sum_of_whole C vs e F rs lead
    (FlashVerify.Pilot.K3Tie.whole_eq C ⟨lead, vs, some e⟩ e (fun _ _ => zeroE) F _ T R rfl hs hT hR
      hn hU hv hm hfree)

/-- `batch`: when it succeeds, its result is the powers of the one drawn element of the round. -/
theorem batch_eq (rows : Nat) (F : Fork) (r : Fmt.RoundView) (rest : List Fmt.RoundView) (lead : Nat)
    {a : Array E} {s} (h : batch rows (F, r :: rest, lead) = some (a, s)) :
    ∃ x, r.drawn.elems.map E.ofTriple = [x] ∧ a = (MaskedSum.powersFrom x rows oneE).toArray ∧
      s = (F, rest, 0) := by
  unfold batch close at h
  by_cases hc : (r.vals.length == lead && r.drawn.elems.length == 1) = true
  · cases hd : r.drawn.elems.map E.ofTriple with
    | nil => simp [hc, hd, bind, StateT.bind, Option.bind, failure, StateT.failure] at h
    | cons x t =>
      cases t with
      | nil =>
        simp [hc, hd, bind, StateT.bind, Option.bind, pure, StateT.pure] at h
        exact ⟨x, rfl, h.1.symm, h.2.symm⟩
      | cons y t => simp [hc, hd, bind, StateT.bind, Option.bind, failure, StateT.failure] at h
  · simp [hc, bind, StateT.bind, Option.bind] at h

/-- A successful `batch` read a round with exactly `lead` values. -/
theorem batch_vals (rows : Nat) (F : Fork) (r : Fmt.RoundView) (rest : List Fmt.RoundView)
    (lead : Nat) {a : Array E} {s} (h : batch rows (F, r :: rest, lead) = some (a, s)) :
    r.vals.length = lead := by
  by_contra hne
  unfold batch close at h
  simp [hne, bind, StateT.bind, Option.bind] at h

/-- **Converse of `batch_eq`**: a round with `lead` values and one drawn element x makes `batch`
succeed, with the powers of x, the ledger unchanged and lead 0. -/
theorem batch_of (rows : Nat) (F : Fork) (r : Fmt.RoundView) (rest : List Fmt.RoundView)
    (lead : Nat) (x : E) (hv : r.vals.length = lead) (hx : r.drawn.elems.map E.ofTriple = [x]) :
    batch rows (F, r :: rest, lead) =
      some ((MaskedSum.powersFrom x rows oneE).toArray, F, rest, 0) := by
  have hl : r.drawn.elems.length = 1 := by simpa using congrArg List.length hx
  unfold batch close
  simp [hv, hl, hx, bind, StateT.bind, Option.bind, pure, StateT.pure]

/-- **`batch` exactly**: it succeeds with (a, s) iff the round has `lead` values and one drawn
element x, a is the powers of x and s = (F, rest, 0). -/
theorem batch_iff (rows : Nat) (F : Fork) (r : Fmt.RoundView) (rest : List Fmt.RoundView)
    (lead : Nat) (a : Array E) (s : Fork × List Fmt.RoundView × Nat) :
    batch rows (F, r :: rest, lead) = some (a, s) ↔
      r.vals.length = lead ∧ ∃ x, r.drawn.elems.map E.ofTriple = [x] ∧
        a = (MaskedSum.powersFrom x rows oneE).toArray ∧ s = (F, rest, 0) := by
  constructor
  · intro h
    exact ⟨batch_vals rows F r rest lead h, batch_eq rows F r rest lead h⟩
  · rintro ⟨hv, x, hx, rfl, rfl⟩
    exact batch_of rows F r rest lead x hv hx

/-- With no round left, `batch` fails. -/
theorem batch_nil (rows : Nat) (F : Fork) (lead : Nat) : batch rows (F, [], lead) = none := by
  unfold batch close
  simp [bind, StateT.bind, Option.bind]

/-- The powers in plain terms: member b is a multiplied b times by x. -/
theorem powersFrom_getD (x : E) : ∀ (n b : Nat) (a : E), b < n →
    (MaskedSum.powersFrom x n a).getD b zeroE = (fun y => OnBytes.mulE y x)^[b] a
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, a, _ => rfl
  | n + 1, b + 1, a, h => by
    rw [Function.iterate_succ_apply]
    exact powersFrom_getD x n b _ (by omega)

theorem powersFrom_length (x : E) : ∀ (n : Nat) (a : E), (MaskedSum.powersFrom x n a).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [MaskedSum.powersFrom, powersFrom_length x n]

/-- `batched` as a plain sum over the members. -/
theorem batched_eq (n : Nat) (w : Array E) (first step off : Nat) :
    batched n w first step off =
      ((List.range n).map fun b => (b, w.getD b zeroE)).foldl
        (fun a p => a.addMul (.slot (first + (step * p.1 + off))) p.2) (.ofConst zeroE) := by
  unfold batched
  rw [List.foldl_map]

theorem batched_zero (w : Array E) (first step off : Nat) :
    batched 0 w first step off = .ofConst zeroE := rfl

/-- One more member adds w_n · slot(first + step·n + off). -/
theorem batched_succ (n : Nat) (w : Array E) (first step off : Nat) :
    batched (n + 1) w first step off =
      (batched n w first step off).addMul (.slot (first + (step * n + off))) (w.getD n zeroE) := by
  unfold batched
  rw [List.range_succ, List.foldl_append]
  rfl

end FlashVerify.Lane.Layers.K5
