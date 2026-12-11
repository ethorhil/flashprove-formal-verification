import Johnson.Stored.HeadSeatAt

/-!
# K6's start test at the stored block (`startOk`): a named premise of the incoming cut, (b)

At the stored files K6's block is `tested (laidOk W) (startOk W) ms (kindWithJoin …)` (upstream
`Head.seatedClaims`, Johnson/Stored/HeadAddsAtS.lean:50; `tested`, Johnson/Stored/HeadSeatAt.lean:177).
`tested` refuses in front of K6's decision where `startOk W s` fails, so `K6Stored.chunkSoundR_wired6S`
takes `st s = true` at entry; at `st = startOk W` that is `StartIn6 W s` (rfl).

* `startOk W s = s.reqOk (2 ^ W.hS.lt) W.hS.V` (HeadSeatAt.lean:171; `S.reqOk`, State.lean:901):
  `s.req` has `T + 2` words, the first `T` (the tokens) below `V`, and `r < e ≤ T` for the last two
  (the covered rows). It READS `s.req` ALONE (`startOk_of_req`); the bounds `T = 2 ^ lt`, `V` are public.
* Why not (a): K6's circuit holds the record only as its digest and the lookup point's cells
  (`RecOpen6`, `Lay6`); `given` (HeadFrame.lean:125) and `FromK3Lay6` read no `req`. Checking it in K6
  needs a record-blob opening of `s.req` (`T + 2 = 2 ^ lt + 2` words) and `T` range checks: a new
  record premise in place of this one, and the same test the front chunk already makes at `lb`.
* **Source (b)**: produced by the front chunk (4.4, `lb`: the start's test `reqOk` on the public
  request, upstream `startReqP`, `start_exact_req`), at `T = 2 ^ W.hS.lt`, `V = W.hS.V`; kept by
  every first-chain block before K6 (each keeps `S.req`: upstream `ReqStays`,
  Johnson/Desc/First/Pile/ReqSeated.lean), carried as a chain-wide cut conjunct and handed to K6 by its
  predecessor's exit (K3/lay, Lookup). The planned conjunct `ReqFit T V` is TOO WEAK
  (`reqFit_shape_not_startOk`): it drops `r < e ≤ T`; the conjunct must be `reqOk T V` itself.
-/

set_option autoImplicit false

namespace FlashVerify.Lane.Head.K6Start

open VerifiableInference.Desc.First (S)

/-- **Premise of the incoming cut at K6 ((b), handover; provided by 4.4 front `lb`, kept by
`ReqStays`)**: the record's own test on the request, at the kind's numbers. -/
def StartIn6 (W : OnBytes.Model.Verify.Public) (s : S) : Prop :=
  VerifiableInference.Desc.Kinds.Head.startOk W s = true

theorem startOk_eq (W : OnBytes.Model.Verify.Public) (s : S) :
    VerifiableInference.Desc.Kinds.Head.startOk W s = s.reqOk (2 ^ W.hS.lt) W.hS.V := rfl

/-- `S.reqOk` reads `s.req` alone. -/
theorem reqOk_of_req {s s' : S} (h : s'.req = s.req) (T V : Nat) : s'.reqOk T V = s.reqOk T V := by
  unfold S.reqOk S.tokv S.rowR S.rowE S.reqT
  rw [h]

/-- `startOk W` reads `s.req` alone. -/
theorem startOk_of_req (W : OnBytes.Model.Verify.Public) {s s' : S} (h : s'.req = s.req) :
    VerifiableInference.Desc.Kinds.Head.startOk W s' =
      VerifiableInference.Desc.Kinds.Head.startOk W s :=
  reqOk_of_req h _ _

/-- **Kept**: wherever a block keeps the request's words. -/
theorem startIn6_of_req {W : OnBytes.Model.Verify.Public} {s s' : S} (h : s'.req = s.req)
    (hs : StartIn6 W s) : StartIn6 W s' := by
  unfold StartIn6 at *
  rw [startOk_of_req W h]
  exact hs

/-- **Produced**: by the start's test on the request at the kind's numbers. -/
theorem startIn6_of_reqOk {W : OnBytes.Model.Verify.Public} {s : S}
    (h : s.reqOk (2 ^ W.hS.lt) W.hS.V = true) : StartIn6 W s := h

/-- **Negative test**: the shape of the planned conjunct `ReqFit T V` (`T` tokens, each below `V`)
does not give the start test: at `req = #[0, 0, 0]`, `T = V = 1`, the rows are `r = e = 0`. -/
theorem reqFit_shape_not_startOk (s0 : S) :
    let s := s0.withReq #[0, 0, 0]
    (s.tokv.size = 1 ∧ s.tokv.all (fun t => decide (t < 1)) = true) ∧ s.reqOk 1 1 = false := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    simp [S.withReq, S.reqOk, S.tokv, S.rowR, S.rowE, S.reqT] <;> decide

end FlashVerify.Lane.Head.K6Start
