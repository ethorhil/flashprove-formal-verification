import Johnson.Desc.First.K4.Returns.Pub.ClaimsB
import Johnson.Desc.First.Pile.ReqMakers

/-!
# `tokensFit` as a fact of the carried request (4.4 front; Layers K4-C's `hTk`)

K4's hearing needs `tokensFit {P with tokv := S.tokv} g` (upstream
`OnBytes.Desc.First.K4.RtPub.tokensFit`: in the first group the request has `T` tokens, each below
the vocabulary `V`). Upstream proves it only along the honest thread (`P5J.AtMgA`); here it is a
fact of the carried first-chain state, laid by the front chunk and kept by every block:

* `ReqFit T V s`: `s.tokv` has `T` entries, each below `V`. It reads `s.req` alone.
* `reqFit_of_req`, `reqFit_of_stays`: it carries over wherever the request's words do (upstream's
  `ReqStays`: every writer of the first chain keeps `req`, `Pile/ReqSeated.lean`).
* `reqFit_of_reqOk`: the start's instance test on the request (`S.reqOk T V`, upstream's
  `startReqP`, checked by the front chunk on the public tokens) gives it.
* **`tokensFit_of_reqFit`**: at the plan's `T = P.y.T` and `V = P.V`, it is K4's `hTk`.

**`ReqFit` IS NOT THE RIGHT CUT CONJUNCT; `s.reqOk T V = true` IS** (14 Nov, 4.4). `reqOk`
(upstream `First/State.lean:901`) is three tests, and `ReqFit` keeps only the first two: it DROPS
`r < e ≤ T` (`rowR < rowE`, `rowE ≤ T`). A state can satisfy `ReqFit` and still fail `startOk` —
Head's counterexample `reqFit_shape_not_startOk` (`lane/head`, `K6Start.lean`). `reqOk` reads
`s.req` alone, exactly as `ReqFit` does, so carrying the WHOLE test across a cut costs nothing:

* `reqOk_of_req`, `reqOk_of_stays`: `reqOk` carries over wherever the request's words do.
* `rows_of_reqOk`: the conjunct `ReqFit` drops, stated on its own so a consumer can ask for it.

So: a cut should carry `s.reqOk T V = true`; `ReqFit` stays only as what K4's `hTk` consumes, via
`reqFit_of_reqOk`.

**These are CARRYING lemmas, not a repair of a hole — Lookup has already closed the entry side.**
`K3LayLift.owes_of_edge_startOk` (landed on `integ/next`, `:115`) hands K6
`FromK3Lay6 … ∧ startOk X t'.rcd = true`, and upstream's `startOk` is **definitionally `reqOk` at
K6's numbers** (`Johnson/Stored/HeadSeatAt.lean:171`: `startOk W s := s.reqOk (2 ^ W.hS.lt) W.hS.V`),
so what arrives at K6 is already the whole test and not `ReqFit`. The lemmas below are what carries
it ONWARD from there — `reqOk_of_stays` through every block that keeps `req`, `rows_of_reqOk` to
hand a consumer the `r < e ≤ T` conjunct `ReqFit` cannot give it.
-/

set_option autoImplicit false

namespace FlashVerify.Front

open VerifiableInference.Desc.First (S)

/-- **The request's tokens fit**: `T` of them, each below `V`. Reads `s.req` alone. -/
def ReqFit (T V : ℕ) (s : S) : Prop :=
  s.tokv.size = T ∧ s.tokv.all (fun t => decide (t < V)) = true

theorem tokv_of_req {s s' : S} (h : s'.req = s.req) : s'.tokv = s.tokv := by
  unfold VerifiableInference.Desc.First.S.tokv VerifiableInference.Desc.First.S.reqT
  rw [h]

/-- The fact carries over wherever the request's words do. -/
theorem reqFit_of_req {T V : ℕ} {s s' : S} (h : s'.req = s.req) (hf : ReqFit T V s) :
    ReqFit T V s' := by
  unfold ReqFit
  rw [tokv_of_req h]
  exact hf

/-- Along upstream's `ReqStays` (every writer of the first chain). -/
theorem reqFit_of_stays {T V : ℕ} {s s' : S} (h : Meaning.K2.ReqStays s s') (hf : ReqFit T V s) :
    ReqFit T V s' :=
  reqFit_of_req h.1 hf

/-- **The start's instance test on the request gives it.** -/
theorem reqFit_of_reqOk {T V : ℕ} {s : S} (h : s.reqOk T V = true) : ReqFit T V s := by
  unfold VerifiableInference.Desc.First.S.reqOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hs, hall⟩, -⟩ := h
  refine ⟨?_, hall⟩
  unfold VerifiableInference.Desc.First.S.tokv VerifiableInference.Desc.First.S.reqT
  simp only [Array.size_map, Array.size_extract, hs]
  omega

/-! ## The whole start test, which is what a cut should carry -/

theorem reqT_of_req {s s' : S} (h : s'.req = s.req) : s'.reqT = s.reqT := by
  unfold VerifiableInference.Desc.First.S.reqT
  rw [h]

theorem rowR_of_req {s s' : S} (h : s'.req = s.req) : s'.rowR = s.rowR := by
  unfold VerifiableInference.Desc.First.S.rowR
  rw [h, reqT_of_req h]

theorem rowE_of_req {s s' : S} (h : s'.req = s.req) : s'.rowE = s.rowE := by
  unfold VerifiableInference.Desc.First.S.rowE
  rw [h, reqT_of_req h]

/-- **`reqOk` reads `s.req` alone**, so the whole start test carries over wherever the request's
words do — not just the two conjuncts `ReqFit` keeps. -/
theorem reqOk_of_req {T V : ℕ} {s s' : S} (h : s'.req = s.req) : s'.reqOk T V = s.reqOk T V := by
  unfold VerifiableInference.Desc.First.S.reqOk
  rw [h, tokv_of_req h, rowR_of_req h, rowE_of_req h]

/-- Along upstream's `ReqStays` (every writer of the first chain). -/
theorem reqOk_of_stays {T V : ℕ} {s s' : S} (h : Meaning.K2.ReqStays s s')
    (hf : s.reqOk T V = true) : s'.reqOk T V = true :=
  (reqOk_of_req h.1).trans hf

/-- **The conjunct `ReqFit` DROPS**: `r < e ≤ T`. Stated on its own because a consumer that needs
`startOk` needs this and cannot get it from `ReqFit`. -/
theorem rows_of_reqOk {T V : ℕ} {s : S} (h : s.reqOk T V = true) : s.rowR < s.rowE ∧ s.rowE ≤ T := by
  unfold VerifiableInference.Desc.First.S.reqOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at h
  exact ⟨h.2.1, h.2.2⟩

/-- **K4's `hTk`**: at the plan's `T` and `V`, a state whose request fits passes `tokensFit`. -/
theorem tokensFit_of_reqFit (P : OnBytes.Model.Layer.Pub) (g : ℕ) {s : S}
    (h : ReqFit P.y.T P.V s) :
    OnBytes.Desc.First.K4.RtPub.tokensFit { P with tokv := s.tokv } g = true := by
  unfold OnBytes.Desc.First.K4.RtPub.tokensFit
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Or.inr ⟨h.1, h.2⟩

end FlashVerify.Front
