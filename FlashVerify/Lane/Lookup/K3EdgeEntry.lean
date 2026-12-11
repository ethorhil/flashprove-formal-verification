import FlashVerify.Lane.Lookup.K3LayFinish
import FlashVerify.Lane.Lookup.K3LayOwes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3 edge entry: the K2→K3 boundary statement (edge side)

Route (lead, with Enc-K12): Enc lifts place 339's whole step (including upstream `headOpenQ`) onto
the chain block edge; Lookup lifts from that edge to `layQ'`'s start (`K3LayRefine`). The block-edge
equivalence keeps `rowsOwed` and `.here`, so facts on `.here` survive.

`K3EdgeFacts p3 T V s` is the edge statement: seven separate facts on the record `s : S` at the edge after
place 339, each with its owner. From it:

* `lookHeard?_of_raw`: the raw head field `a.lookHeard = none` (with `s.here = .head a`) gives
  `s.lookHeard?.isNone` (upstream `S.lookHeard?`, `Johnson/Desc/First/State.lean:493-498`);
* `k3LayEntry_of_edge`: `K3EdgeFacts p3 T V s → K3LayFinish.K3LayEntry p3 s`;
* `entry3_of_edge`: `K3EdgeFacts p3 T V s → K3LayOwes.Entry3 p3 s`.
* `req_of_decide`, `reqOk_of_decide`: K3's decide keeps `req`, hence field (7) `reqOk T V`.

Not here: the lift edge → `layQ'` start (see `docs/lane-notes/K3-edge-entry.md`).
-/

namespace FlashVerify.Lane.Lookup.K3EdgeEntry

open VerifiableInference.Desc.First (S)

/-- **The seven edge facts** on the record `s : S` at the chain block edge after place 339.
Each field names its owner and class. -/
structure K3EdgeFacts (p3 : VerifiableInference.Desc.First.Look.P) (T V : Nat) (s : S) : Prop where
  /-- (1) class (b), owner Enc (place 339's chunk at its exit, dated to `headOpenQ`'s coverage):
  the head's link is opened, so the record has a fork. -/
  opened : ∃ F, s.fork? = some F
  /-- (2) class (b), owner Enc (place 339's chunk at its exit, dated to `headOpenQ`'s coverage):
  the fork's next free slot is the plan's first. -/
  first : ∀ F, s.fork? = some F → F.next = p3.first
  /-- (3) class (b), owner Head (K7, origin at place 338: `enterHead` lays `lookHeard := none`),
  preserved by Enc across place 339: the record stands in the head's link and the RAW field
  `HeadOwn.lookHeard` is `none`. Stated on the raw field, not on the derived `S.lookHeard?` (which
  reads `none` merely while the head is unopened). -/
  heardNone : ∃ a : VerifiableInference.Desc.First.HeadOwn, s.here = .head a ∧ a.lookHeard = none
  /-- (4) class (b), owner Enc (place 339's chunk at its exit, now): no batched rows wait. -/
  noneWaits : VerifiableInference.Desc.First.Tape.RowsOwed.noneWaits s.rowsOwed = true
  /-- (5) class (b), owner Enc (place 339's chunk at its exit, dated to `headOpenQ`'s coverage):
  the fork is the link's opened ledger `LeftQ p3.ns` (same as `K3LayOwes.Entry3.left`). -/
  left : ∀ F, s.fork? = some F → VerifiableInference.OnPublicFiles.LeftQ p3.ns F
  /-- (6) class (b), owner Enc (place 339's chunk at its exit, dated to `headOpenQ`'s coverage):
  established by the step itself. Upstream `headOpenQ` passes `out` through `Walk.front`
  (Johnson/Desc/First/Walk/Quiet.lean:128, unchanged) and its Y0 guard requires
  `s.out.reply = some _`, so every successful run leaves `reply` set (Enc-K12, lane/enc-k12
  ed93b96e). No Head premise. Same as `K3LayOwes.Entry3.reply`. -/
  reply : s.out.reply.isSome = true
  /-- (7) class (b), owner the front (4.4, at `lb`: `startReqP` / `start_exact_req`), kept by every
  block (`ReqStays`), including Enc's K2 at 339 (all of place 339 leaves `req` unchanged: Enc-K12, ed93b96e); Lookup's K3-lay exit hands it on to K6 (Head's
  `K6Start.StartIn6 W s`, i.e. `startOk W s = s.reqOk (2 ^ W.hS.lt) W.hS.V`, at `T := 2 ^ W.hS.lt`,
  `V := W.hS.V`). Upstream's own test `S.reqOk T V` itself, reading only `s.req` (State.lean:901: `T + 2` words, tokens
  `< V`, `r < e ≤ T`), not the weaker `ReqFit` (Head's counterexample `reqFit_shape_not_startOk`). -/
  req : s.reqOk T V = true

/-- The seven edge facts as one conjunction. -/
def K3EdgeBundle (p3 : VerifiableInference.Desc.First.Look.P) (T V : Nat) (s : S) : Prop :=
  (∃ F, s.fork? = some F) ∧
  (∀ F, s.fork? = some F → F.next = p3.first) ∧
  (∃ a : VerifiableInference.Desc.First.HeadOwn, s.here = .head a ∧ a.lookHeard = none) ∧
  VerifiableInference.Desc.First.Tape.RowsOwed.noneWaits s.rowsOwed = true ∧
  (∀ F, s.fork? = some F → VerifiableInference.OnPublicFiles.LeftQ p3.ns F) ∧
  s.out.reply.isSome = true ∧
  s.reqOk T V = true

theorem k3EdgeFacts_iff_bundle (p3 : VerifiableInference.Desc.First.Look.P) (T V : Nat) (s : S) :
    K3EdgeFacts p3 T V s ↔ K3EdgeBundle p3 T V s :=
  ⟨fun e => ⟨e.opened, e.first, e.heardNone, e.noneWaits, e.left, e.reply, e.req⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The raw head field gives the derived one: in the head's link with `a.lookHeard = none`,
`S.lookHeard?` reads `none` (whether or not the head is opened; `opened` is not needed). -/
theorem lookHeard?_of_raw {s : S}
    (h : ∃ a : VerifiableInference.Desc.First.HeadOwn, s.here = .head a ∧ a.lookHeard = none) :
    s.lookHeard?.isNone = true := by
  obtain ⟨a, ha, hn⟩ := h
  unfold S.lookHeard?
  rw [ha]
  cases a.opened <;> simp [hn]

/-- The edge facts give K3-lay's entry facts (`K3LayFinish.K3LayEntry`). -/
theorem k3LayEntry_of_edge {p3 : VerifiableInference.Desc.First.Look.P} {T V : Nat} {s : S}
    (e : K3EdgeFacts p3 T V s) : K3LayFinish.K3LayEntry p3 s :=
  ⟨e.opened, e.first, lookHeard?_of_raw e.heardNone, e.noneWaits⟩

/-- The edge facts give K3's decide premise (`K3LayOwes.Entry3`). -/
theorem entry3_of_edge {p3 : VerifiableInference.Desc.First.Look.P} {T V : Nat} {s : S}
    (e : K3EdgeFacts p3 T V s) : K3LayOwes.Entry3 p3 s :=
  ⟨e.reply, e.left⟩

/-- The edge facts in the head's link: the head is opened (from `opened` and `heardNone`). -/
theorem head_opened_of_edge {p3 : VerifiableInference.Desc.First.Look.P} {T V : Nat} {s : S}
    (e : K3EdgeFacts p3 T V s) :
    ∃ a : VerifiableInference.Desc.First.HeadOwn,
      s.here = .head a ∧ a.opened = true ∧ a.lookHeard = none ∧ s.fork? = some a.F := by
  obtain ⟨a, ha, hn⟩ := e.heardNone
  obtain ⟨F, hF⟩ := e.opened
  have hF' := hF
  unfold S.fork? at hF'
  rw [ha] at hF'
  cases ho : a.opened
  · simp [ho] at hF'
  · refine ⟨a, ha, ho, hn, ?_⟩
    unfold S.fork?
    rw [ha]
    simp [ho]

/-! ## The request is kept by K3's decide -/

/-- `putFork` keeps the request's words. -/
theorem req_putFork (s : S) (G : OnBytes.Model.Fork) : (s.putFork G).req = s.req := by
  unfold S.putFork
  split <;> (try split) <;> rfl

/-- `mark` keeps the request's words. -/
theorem req_mark (s : S) (n : String) : (s.mark n).req = s.req := by
  unfold S.mark
  split <;> rfl

/-- `hearLook` keeps the request's words. -/
theorem req_hearLook (s : S) (g : OnBytes.Model.Forest.Heard) : (s.hearLook g).req = s.req := by
  unfold S.hearLook
  split <;> (repeat' split) <;> first | rfl | exact req_mark _ _

/-- **K3's decide keeps the request's words**: `decideVia (seatCalls claim) p3 rcd rs = .ok s'`
gives `s'.req = rcd.req`. -/
theorem req_of_decide {Cl : Type} (claim : OnBytes.Model.Aff → Cl)
    (p3 : VerifiableInference.Desc.First.Look.P) {rcd s' : S} {rs : List Fmt.RoundView}
    (h : VerifiableInference.Desc.K3.Law.decideVia (VerifiableInference.Desc.K3.seatCalls claim)
      p3 rcd rs = .ok s') : s'.req = rcd.req := by
  obtain ⟨_, G, fo, -, -, -, -, -, rfl⟩ := K3LaySeat.decideVia_calls claim p3 rcd s' rs h
  rw [req_hearLook, req_putFork]

/-- **K3's decide keeps `reqOk`** (so a K3-lay segment hands field (7) on to K6). -/
theorem reqOk_of_decide {Cl : Type} (claim : OnBytes.Model.Aff → Cl)
    (p3 : VerifiableInference.Desc.First.Look.P) {rcd s' : S} {rs : List Fmt.RoundView}
    (h : VerifiableInference.Desc.K3.Law.decideVia (VerifiableInference.Desc.K3.seatCalls claim)
      p3 rcd rs = .ok s') {T V : Nat} (hr : rcd.reqOk T V = true) : s'.reqOk T V = true := by
  have hq : s'.req = rcd.req := req_of_decide claim p3 h
  have : s'.reqOk T V = rcd.reqOk T V := by
    unfold S.reqOk S.tokv S.rowR S.rowE S.reqT
    rw [hq]
  rw [this]
  exact hr

end FlashVerify.Lane.Lookup.K3EdgeEntry
