import FlashVerify.Lane.Batch.Claims
import FlashVerify.Contract.State
import Johnson.Desc.First.Batch.Kind

/-!
# K9-2: K9's claim intake through the claim ledger, and the one equation

Upstream (read-only): `Johnson/Desc/First/Batch/Kind.lean` `adds` (`:159-175`: `claims t`, then
`addList s.F x.1`), `batch` (`:180`), `oneEquation` (`:187-200`); `Batch/Add.lean` `addOne`,
`addList`; `Batch/Text.lean` `equation`, `asRow`, `door`.

Lane-level proof (D-L): no cuts, no circuit. The claims of all runs but K8's come from CL-1's claim
ledger (`Lane/Batch/Claims.lean`, per-run interface `InvR`/`FactB`/`claimsInBy_of_appendsR`) through
the in-chunk channel (`claimRead_channel`) or the hashed log (`holds_invR`); K8's run `K8.equations`
bypasses the ledger (K8-7) and its claims are spliced back in at its message's `base` (lead decision
K9-2, 8 Nov, `docs/step4-status.md`).

**1. Claim intake.**
* **`intakeR b k8 w F₀`**: the reader. Decode the whole stream `w` (`decAllClaims`, no count), splice
  K8's claims in at `b` (`splice b k8 chan = chan.take b ++ k8 ++ chan.drop b`), hand the list to
  upstream's `addList`. `handedR`: the claim handed at read `i`. `intake_readsR`: on a decoded
  stream, the reader adds the spliced list and read `i` hands its `i`-th claim.
* `addList_splice`: the adding in three parts (`List.foldlM_append`): the logged claims before `b`,
  K8's, the rest. No exponent arithmetic: `addOne` numbers each claim by its position.
* `chan_of_channel` (channel balance ⇒ `decAllClaims w = some` the logged claims) and `chan_of_cut`
  (the same behind `ClaimLog` cells, `holds_invR`; count = all claims; or `HashCollision`).
* **`claimsUpTo_splice`**: if every run below `n` but `j` is logged, `claimsUpTo ys n =
  splice (claimsUpTo ys j).length (ys j) (loggedUpTo logged ys n)`. Helpers `claimsUpTo_add`,
  `claimsUpTo_congr`, `invR_upTo` (the invariant at every run), `k8Logged_on` (an order with no
  repeats has only K8's run unlogged).
* **`intake_link`**: at a link whose order has no repeats (upstream's `orderOk`) and names K8's run
  at `j` (`order[j]? = some (i, "K8.equations")`), with `logged = k8Logged order i`
  (`order[k]? ≠ some (i, "K8.equations")`), the runs accepted with their `FactB` (K8's is `FactB false` at run `j`, `ys j = k8`,
  `(ms j).base = b`) and the channel balanced: `decAllClaims w = some chan`, `claimsInBy` returns
  `(splice b k8 chan, rec order.length)`, and `intakeR b k8 w F₀ = addList F₀ (splice b k8 chan)`.
  No hash. Attention links (K8's claims last) are the case `chan.drop b = []`, no special case.
  `intake_link_cut`: the same through the hashed log, with the reader's count; or `HashCollision`.
* **`adds_of_intake`**: upstream's block `adds`, handed `splice b k8 chan` by `claims t`, with the
  stream decoding to `chan`: its decision is the reader's `Fork` laid into the part.
* Kept (still true; a claim-by-claim decoder for a reader that reads one claim per row): `readOne`,
  `intake`, `handed`, `intake_of_dec`, `handed_of_dec`, and `intake_of_all` (tied to
  `decAllClaims`). Removed (superseded, unsatisfiable at a link with a K8 run under the bypass): the
  count-based `intake_reads` and the all-logged `intake_link` and `adds_of_intake`.

**2. The one equation** (no round; the total of the link's claims, `K9.equation`, becomes the row):
* `total`: upstream's `K9.equation` (the claims' sum as one equation, and the shut `Fork`).
* `OneOk`: `door`'s tests and effects written out: `laid` there, `total` passes, rows owed =
  `nClaim + laid`, link and moments, `asRow` of the total's equation, `addRowP` lays that row on
  the link's group.
* **`door_ok_iff`**: `K9.door` returns `o` iff `OneOk` and `o` is the written-out output.
* `oneDecide`: the block's decision written out; `oneEquation_decide`: the block's decision is it,
  whatever rounds and groups it is handed. `oneEquation_rounds` (`[]`), `oneEquation_step`,
  `oneEquation_blockStep`: the block is roundless; its step at no round is its decision, no column.
* **`oneEquation_ok_iff`**: `oneEquation`'s decision (any rounds/groups) returns `t'` iff the part
  passes `OneOk` and `t'` is the record with `owed := none`, `F :=` the total's `Fork`, `d :=` the
  record with the total's row added.
-/

set_option autoImplicit false

namespace FlashVerify.Lane.Batch.K9One

open FlashVerify.Contract (P blockStep HashCollision)
open FlashVerify.Lane.Batch (Cl ClaimCut ClaimLog ClaimLedger ClaimAppend decClaim decClaims
  rdList decClaims_enc decAllClaims decAllClaims_dec decAllClaims_enc claimRead_channel
  claimsInBy_of_appendsR append_stepR claimsUpTo claimsUpTo_succ loggedYs loggedUpTo)
open VerifiableInference.Desc (Block claimsInBy OpenedColumn)

abbrev Fk : Type := OnBytes.Model.Fork
abbrev Part : Type := VerifiableInference.Desc.K9.Part

/-! ## Small `Except` facts -/

theorem bind_ok_iff {α β : Type} (a : Except String α) (f : α → Except String β) (y : β) :
    (a >>= f) = .ok y ↔ ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a <;> simp [bind, Except.bind]

theorem need_ok_iff (n : String) (b : Bool) (u : Unit) :
    VerifiableInference.Desc.K9.need n b = .ok u ↔ b = true := by
  cases b <;> simp [VerifiableInference.Desc.K9.need]

theorem there_ok_iff {α : Type} (n : String) (o : Option α) (x : α) :
    VerifiableInference.Desc.K9.there n o = .ok x ↔ o = some x := by
  cases o <;> simp [VerifiableInference.Desc.K9.there]

theorem pure_ok_iff {α : Type} (a b : α) : (pure a : Except String α) = .ok b ↔ b = a := by
  simp [pure, Except.pure, eq_comm]

/-! ## 1. The claim intake -/

/-- **One claim read and added**: the next claim decoded from the stream (`decClaim`) is handed to
upstream's `addOne`. -/
def readOne (x : List (F P) × Fk) : Except String (List (F P) × Fk) :=
  match decClaim x.1 with
  | some q => (VerifiableInference.Desc.K9.addOne x.2 q.1).map fun G => (q.2, G)
  | none => .error "K9.claim-read"

/-- **The reader**: `n` claims read and added, one after the other. -/
def intake : ℕ → List (F P) × Fk → Except String (List (F P) × Fk)
  | 0, x => .ok x
  | n + 1, x => (readOne x).bind (intake n)

/-- The claim the reader hands to `addOne` at read `i`. -/
def handed (w : List (F P)) (i : ℕ) : Option Cl :=
  (decClaims i w).bind fun q => (decClaim q.2).map Prod.fst

theorem decClaims_succ (n : ℕ) (w : List (F P)) :
    decClaims (n + 1) w =
      (decClaim w).bind fun p => (decClaims n p.2).map fun q => (p.1 :: q.1, q.2) := rfl

/-- **The reader adds what the decoder reads**, in order. -/
theorem intake_of_dec : ∀ (n : ℕ) (w : List (F P)) (F₀ : Fk) (cs : List Cl) (r : List (F P)),
    decClaims n w = some (cs, r) →
      intake n (w, F₀) = (VerifiableInference.Desc.K9.addList F₀ cs).map fun G => (r, G)
  | 0, w, F₀, cs, r, h => by
    have h' : (([] : List Cl), w) = (cs, r) := Option.some.inj h
    cases h'
    rfl
  | n + 1, w, F₀, cs, r, h => by
    rw [decClaims_succ] at h
    cases hd : decClaim w with
    | none => rw [hd] at h; cases h
    | some p =>
      rw [hd, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, hqe⟩ := h
      cases hqe
      have ih := intake_of_dec n p.2
      show (readOne (w, F₀)).bind (intake n) = _
      unfold readOne
      simp only [hd]
      show _ = (List.foldlM VerifiableInference.Desc.K9.addOne F₀ (p.1 :: q.1)).map _
      rw [List.foldlM_cons]
      cases ha : VerifiableInference.Desc.K9.addOne F₀ p.1 with
      | error e => rfl
      | ok G =>
        show intake n (p.2, G) = _
        rw [ih G q.1 q.2 hq]
        rfl

theorem handed_zero (w : List (F P)) : handed w 0 = (decClaim w).map Prod.fst := rfl

theorem handed_succ {w : List (F P)} {p : Cl × List (F P)} (h : decClaim w = some p) (j : ℕ) :
    handed w (j + 1) = handed p.2 j := by
  unfold handed
  rw [decClaims_succ, h, Option.bind_some]
  cases decClaims j p.2 <;> rfl

/-- **Read `i` hands the decoder's `i`-th claim.** -/
theorem handed_of_dec : ∀ (n : ℕ) (w : List (F P)) (cs : List Cl) (r : List (F P)),
    decClaims n w = some (cs, r) → ∀ i (hi : i < cs.length), handed w i = some cs[i]
  | 0, w, cs, r, h, i, hi => by
    have h' : (([] : List Cl), w) = (cs, r) := Option.some.inj h
    cases h'
    exact absurd hi (Nat.not_lt_zero _)
  | n + 1, w, cs, r, h, i, hi => by
    rw [decClaims_succ] at h
    cases hd : decClaim w with
    | none => rw [hd] at h; cases h
    | some p =>
      rw [hd, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, hqe⟩ := h
      cases hqe
      cases i with
      | zero => rw [handed_zero, hd]; rfl
      | succ j =>
        rw [handed_succ hd]
        exact handed_of_dec n p.2 q.1 q.2 hq j (by simpa using hi)

variable {S : Type} {each : ℕ × String → List Cl → S → Except String Unit} {bs : List (Block S Cl)}
  {order : List (ℕ × String)}

/-- The decoder-level reader on a whole stream: where the stream decodes to the end
(`decAllClaims`), `intake` of that many claims adds exactly them, nothing left. -/
theorem intake_of_all {w : List (F P)} {chan : List Cl} (hw : decAllClaims w = some chan) (F₀ : Fk) :
    intake chan.length (w, F₀) = (VerifiableInference.Desc.K9.addList F₀ chan).map fun G => ([], G) := by
  obtain ⟨hc, rfl⟩ := decAllClaims_dec hw
  have := decClaims_enc hc []
  rw [List.append_nil] at this
  exact intake_of_dec _ _ F₀ chan [] this

/-! ## 1b. The intake with K8's claims spliced in (K9-2b, lead decision of 8 Nov)

K8's run `K8.equations` bypasses the log (K8-7); every other run of the order logs its claims. The
log (channel) therefore carries the claims of all runs but K8's, and upstream's `claimsInBy` list
is that log with K8's claims `k8` put back at `b`, the claim count K8's message was handed. -/

/-- `logged` at a link: every run of the order but block `i`'s `K8.equations` writes its claims. -/
def k8Logged (order : List (ℕ × String)) (i k : ℕ) : Bool :=
  decide (order[k]? ≠ some (i, "K8.equations"))

/-- K8's claims `k8` put into the logged claims `chan` at position `b`. -/
def splice (b : ℕ) (k8 chan : List Cl) : List Cl := chan.take b ++ k8 ++ chan.drop b

/-- **The reader**: the channel's whole stream decoded (`decAllClaims`, no count), K8's claims
spliced in at `b`, and the list handed to upstream's `addList`. -/
def intakeR (b : ℕ) (k8 : List Cl) (w : List (F P)) (F₀ : Fk) : Except String Fk :=
  match decAllClaims w with
  | some chan => VerifiableInference.Desc.K9.addList F₀ (splice b k8 chan)
  | none => .error "K9.claim-read"

/-- The claim the reader hands to `addOne` at read `i`. -/
def handedR (b : ℕ) (k8 : List Cl) (w : List (F P)) (i : ℕ) : Option Cl :=
  (decAllClaims w).bind fun chan => (splice b k8 chan)[i]?

/-- **The adding in three parts** (`List.foldlM_append`; `addOne` numbers each claim by its
position, so no exponent is computed): the logged claims before `b`, K8's claims, the rest. -/
theorem addList_splice (F₀ : Fk) (b : ℕ) (k8 chan : List Cl) :
    VerifiableInference.Desc.K9.addList F₀ (splice b k8 chan) =
      (VerifiableInference.Desc.K9.addList F₀ (chan.take b) >>= fun G =>
        VerifiableInference.Desc.K9.addList G k8 >>= fun G' =>
          VerifiableInference.Desc.K9.addList G' (chan.drop b)) := by
  unfold splice VerifiableInference.Desc.K9.addList
  rw [List.foldlM_append, List.foldlM_append, bind_assoc]

/-- **The reader on a decoded stream**: it adds the spliced list, and read `i` hands its `i`-th
claim. -/
theorem intake_readsR {w : List (F P)} {chan : List Cl} (hw : decAllClaims w = some chan) (b : ℕ)
    (k8 : List Cl) (F₀ : Fk) :
    intakeR b k8 w F₀ = VerifiableInference.Desc.K9.addList F₀ (splice b k8 chan) ∧
      ∀ i, handedR b k8 w i = (splice b k8 chan)[i]? := by
  refine ⟨?_, fun i => ?_⟩
  · unfold intakeR; rw [hw]
  · unfold handedR; rw [hw]; rfl

/-- **The channel's stream** (pulls balancing the pushes, `claimRead_channel`) decodes to the
logged claims, with the per-run invariant. -/
theorem chan_of_channel {logged : ℕ → Bool} {ys : ℕ → List Cl} {L : ClaimLedger} {y : List Cl × S}
    (hI : L.InvR logged ys y) {w : List (F P)} (hw : w.zipIdx.Perm L.log.zipIdx) :
    decAllClaims w = some (loggedUpTo logged ys L.run) := by
  rw [hI.2.2.1] at hw
  exact claimRead_channel hI.2.1 hw

/-- **The log's stream** (behind the in-chunk `ClaimLog` cells, `holds_invR`) decodes to the logged
claims, its count the count of all claims; or a collision. -/
theorem chan_of_cut {logged : ℕ → Bool} {ys : ℕ → List Cl} {x : ClaimLog (F P)} {L : ClaimLedger}
    {y : List Cl × S} (hx : x.Holds L) (hI : L.InvR logged ys y) {w : List (F P)} {n : ℕ}
    (hR : x.cut.Holds w n) :
    (decAllClaims w = some (loggedUpTo logged ys L.run) ∧ n = y.1.length) ∨ HashCollision := by
  rcases ClaimCut.holds_unique hR (ClaimLog.holds_invR hx hI) with ⟨rfl, rfl⟩ | hc
  · exact Or.inl ⟨decAllClaims_enc hI.2.1, rfl⟩
  · exact Or.inr hc

theorem claimsUpTo_zero (ys : ℕ → List Cl) : claimsUpTo ys 0 = [] := rfl

theorem claimsUpTo_add (ys : ℕ → List Cl) (a : ℕ) :
    ∀ c, claimsUpTo ys (a + c) = claimsUpTo ys a ++ claimsUpTo (fun t => ys (a + t)) c
  | 0 => by simp [claimsUpTo_zero]
  | c + 1 => by
    rw [← Nat.add_assoc, claimsUpTo_succ, claimsUpTo_add ys a c, claimsUpTo_succ, List.append_assoc]

theorem claimsUpTo_congr {f g : ℕ → List Cl} :
    ∀ n, (∀ t, t < n → f t = g t) → claimsUpTo f n = claimsUpTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [claimsUpTo_succ, claimsUpTo_succ, claimsUpTo_congr n (fun t ht => h t (by omega)),
      h n (by omega)]

/-- **K8's claims put back** (the lead's `claimsUpTo_splice`): where every run below `n` but `j` is
logged, all runs' claims are the logged ones with run `j`'s spliced in at the count before `j`. -/
theorem claimsUpTo_splice (logged : ℕ → Bool) (ys : ℕ → List Cl) {n j : ℕ} (hj : j < n)
    (hoff : logged j = false) (hon : ∀ k, k < n → k ≠ j → logged k = true) :
    claimsUpTo ys n = splice (claimsUpTo ys j).length (ys j) (loggedUpTo logged ys n) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = j + 1 + c := ⟨n - (j + 1), by omega⟩
  have hA : claimsUpTo (loggedYs logged ys) j = claimsUpTo ys j :=
    claimsUpTo_congr j fun t ht => by
      unfold loggedYs; rw [hon t (by omega) (by omega), if_pos rfl]
  have hR : claimsUpTo (fun t => loggedYs logged ys (j + 1 + t)) c =
      claimsUpTo (fun t => ys (j + 1 + t)) c :=
    claimsUpTo_congr c fun t ht => by
      show loggedYs logged ys (j + 1 + t) = ys (j + 1 + t)
      unfold loggedYs; rw [hon _ (by omega) (by omega), if_pos rfl]
  have h0 : loggedYs logged ys j = [] := by unfold loggedYs; rw [hoff]; rfl
  unfold loggedUpTo splice
  rw [claimsUpTo_add ys (j + 1) c, claimsUpTo_add (loggedYs logged ys) (j + 1) c,
    claimsUpTo_succ ys j, claimsUpTo_succ (loggedYs logged ys) j, hA, hR, h0,
    List.append_nil, List.take_left' rfl, List.drop_left' rfl]

/-- The per-run invariant along the claim phase, at every count of messages (the induction inside
`claimsInBy_of_appendsR`, kept here for the intermediate run `j`). -/
theorem invR_upTo (logged : ℕ → Bool) (ms : ℕ → ClaimAppend) (rec : ℕ → S) (ys : ℕ → List Cl)
    (ha : ∀ k, k < order.length → (ClaimLedger.afterB logged ms k).accepts (ms k))
    (hf : ∀ k, k < order.length →
      (ms k).FactB (logged k) each bs order (rec k) (ys k) (rec (k + 1))) :
    ∀ k, k ≤ order.length →
      (ClaimLedger.afterB logged ms k).InvR logged ys (claimsUpTo ys k, rec k) ∧
        (ClaimLedger.afterB logged ms k).run = k
  | 0, _ => ⟨ClaimLedger.init_invR logged ys (rec 0), rfl⟩
  | k + 1, hk => by
    obtain ⟨hI, hr⟩ := invR_upTo logged ms rec ys ha hf k (by omega)
    have hs := append_stepR hI (ha k (by omega)) (by rw [hr]; exact hf k (by omega))
    rw [hr] at hs
    rw [claimsUpTo_succ]
    exact ⟨hs.2.2.1, hs.2.2.2⟩

/-- At a link, only K8's run is unlogged (the order names each run once). -/
theorem k8Logged_on {i j : ℕ} (hnd : order.Nodup) (hj : order[j]? = some (i, "K8.equations")) :
    k8Logged order i j = false ∧ ∀ k, k < order.length → k ≠ j → k8Logged order i k = true := by
  refine ⟨by simp [k8Logged, hj], fun k hk hkj => ?_⟩
  unfold k8Logged
  refine decide_eq_true fun he => hkj ?_
  obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.1 hj
  obtain ⟨hk', ek⟩ := List.getElem?_eq_some_iff.1 he
  exact (List.Nodup.getElem_inj_iff hnd).1 (ek.trans ej.symm)

/-- **At the end of the claim phase, K8's claims spliced in** (K9-2b, the lead's restatement of
`intake_link`). The order's runs, each accepted by the ledger with its lane's fact `FactB` for its
flag `k8Logged` (so K8's `FactB false` at run `j`: `ys j = k8`, its message handed the count `b`);
the reader's stream `w` balancing the channel's pushes. Then the channel decodes to `chan`,
upstream's `claimsInBy` returns `chan.take b ++ k8 ++ chan.drop b`, and the reader adds exactly that
list. No hash: the channel is in-chunk (for the hashed log see `intake_link_cut`). Attention links
(K8's claims last) are the case `chan.drop b = []`, with no special case. -/
theorem intake_link {i j : ℕ} (ms : ℕ → ClaimAppend) (rec : ℕ → S) (ys : ℕ → List Cl)
    (hnd : order.Nodup) (hj : order[j]? = some (i, "K8.equations"))
    (ha : ∀ k, k < order.length → (ClaimLedger.afterB (k8Logged order i) ms k).accepts (ms k))
    (hf : ∀ k, k < order.length →
      (ms k).FactB (k8Logged order i k) each bs order (rec k) (ys k) (rec (k + 1)))
    {k8 : List Cl} {b : ℕ} (hk8 : ys j = k8) (hb : (ms j).base = b)
    {w : List (F P)}
    (hw : w.zipIdx.Perm (ClaimLedger.afterB (k8Logged order i) ms order.length).log.zipIdx)
    (F₀ : Fk) :
    ∃ chan, decAllClaims w = some chan ∧
      claimsInBy each bs order (rec 0) = .ok (splice b k8 chan, rec order.length) ∧
      intakeR b k8 w F₀ = VerifiableInference.Desc.K9.addList F₀ (splice b k8 chan) := by
  have hjn : j < order.length := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨hoff, hon⟩ := k8Logged_on hnd hj
  obtain ⟨hC, hI, hr⟩ := claimsInBy_of_appendsR (k8Logged order i) ms rec ys ha hf
  have hd := chan_of_channel hI hw
  rw [hr] at hd
  -- `b` is the count before run `j`
  obtain ⟨hIj, hrj⟩ := invR_upTo (k8Logged order i) ms rec ys ha hf j (le_of_lt hjn)
  have hbj : b = (claimsUpTo ys j).length := by
    rw [← hb, (ha j hjn).2, hIj.2.2.2]
  have hs := claimsUpTo_splice (k8Logged order i) ys hjn hoff hon
  rw [← hbj, hk8] at hs
  refine ⟨_, hd, ?_, (intake_readsR hd b k8 F₀).1⟩
  rw [hC, hs]

/-- **The same through the hashed log** (`ClaimLog` cells after the last message, the reader's
stream `w` and count `n` behind them; `holds_invR`): `n` is the count of all claims; or a
collision. -/
theorem intake_link_cut {i j : ℕ} (ms : ℕ → ClaimAppend) (rec : ℕ → S) (ys : ℕ → List Cl)
    (hnd : order.Nodup) (hj : order[j]? = some (i, "K8.equations"))
    (ha : ∀ k, k < order.length → (ClaimLedger.afterB (k8Logged order i) ms k).accepts (ms k))
    (hf : ∀ k, k < order.length →
      (ms k).FactB (k8Logged order i k) each bs order (rec k) (ys k) (rec (k + 1)))
    {k8 : List Cl} {b : ℕ} (hk8 : ys j = k8) (hb : (ms j).base = b)
    {x : ClaimLog (F P)} (hx : x.Holds (ClaimLedger.afterB (k8Logged order i) ms order.length))
    {w : List (F P)} {n : ℕ} (hR : x.cut.Holds w n) (F₀ : Fk) :
    (∃ chan, decAllClaims w = some chan ∧
      claimsInBy each bs order (rec 0) = .ok (splice b k8 chan, rec order.length) ∧
      n = (splice b k8 chan).length ∧
      intakeR b k8 w F₀ = VerifiableInference.Desc.K9.addList F₀ (splice b k8 chan)) ∨
      HashCollision := by
  have hjn : j < order.length := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨hoff, hon⟩ := k8Logged_on hnd hj
  obtain ⟨hC, hI, hr⟩ := claimsInBy_of_appendsR (k8Logged order i) ms rec ys ha hf
  rcases chan_of_cut hx hI hR with ⟨hd, hn⟩ | hc
  · rw [hr] at hd
    obtain ⟨hIj, -⟩ := invR_upTo (k8Logged order i) ms rec ys ha hf j (le_of_lt hjn)
    have hbj : b = (claimsUpTo ys j).length := by
      rw [← hb, (ha j hjn).2, hIj.2.2.2]
    have hs := claimsUpTo_splice (k8Logged order i) ys hjn hoff hon
    rw [← hbj, hk8] at hs
    refine Or.inl ⟨_, hd, ?_, ?_, (intake_readsR hd b k8 F₀).1⟩
    · rw [hC, hs]
    · rw [hn, ← hs]
  · exact Or.inr hc

/-- **Upstream's `adds` block from the intake**: at a record whose part has had the draw, handed
claims `splice b k8 chan` (by `claims t`, e.g. `claimsInBy` through `intake_link`), with the
reader's stream decoding to `chan`, the block's decision is the reader's `Fork` laid into the part.
No hash. -/
theorem adds_of_intake {T : Type} (X : VerifiableInference.Desc.K9.Lens T)
    (p : VerifiableInference.Desc.K9.Where) (piece : ℕ) (what : String)
    (claims : T → Except String (List Cl × T)) {t t₂ : T} {s₀ s : Part} {b : ℕ}
    {k8 chan : List Cl} (h0 : X.part t = .ok s₀) (hh : s₀.L.handed = true)
    (hc : claims t = .ok (splice b k8 chan, t₂)) (h2 : X.part t₂ = .ok s) {w : List (F P)}
    (hw : decAllClaims w = some chan) (rs : List Fmt.RoundView)
    (gs : List (List (ℕ × List UInt64))) :
    (VerifiableInference.Desc.K9.adds (Cl := Cl) X p piece what claims).decide t rs gs =
        (intakeR b k8 w s.F).map (fun G => X.set t₂ { s with F := G }) := by
  rw [(intake_readsR hw b k8 s.F).1]
  show (X.part t >>= fun s₀ => VerifiableInference.Desc.K9.need "K9.draw-has-run" s₀.L.handed >>=
    fun _ => claims t >>= fun x => X.part x.2 >>= fun s =>
      VerifiableInference.Desc.K9.addList s.F x.1 >>= fun F => pure (X.set x.2 { s with F := F })) = _
  rw [h0]
  simp only [bind, Except.bind, VerifiableInference.Desc.K9.need, hh, if_true, hc, h2]
  cases VerifiableInference.Desc.K9.addList s.F (splice b k8 chan) <;> rfl

/-! ## 2. The one equation -/

/-- **The total**: the link's claims summed into the one equation, with the record behind it
(upstream's `K9.equation`, which shuts the door to further claims). -/
abbrev total (L : OnBytes.Model.LinkCtx) (F₀ : Fk) :
    Except String (VerifiableInference.Desc.K9.Equation × Fk) :=
  VerifiableInference.Desc.K9.equation L F₀

/-- **`door`'s tests and effects, written out**: the smallness equations are laid; the total
passes; the owed rows are the claims plus the laid equations; the link is the walk's and its
moments have passed; the total's equation becomes the row `y` (`asRow`, which takes the link's
mask entries), and `addRowP` lays it on the link's group, giving `d'`. -/
def OneOk (s : Part) (x : VerifiableInference.Desc.K9.Equation × Fk)
    (d' : VerifiableInference.Desc.K9.St Unit) : Prop :=
  ∃ laid, s.laid = some laid ∧ total s.L s.F = .ok x ∧ s.owed = some (x.2.nClaim + laid) ∧
    s.L.link = s.L.check.link ∧ s.L.check.inLink = true ∧
    s.L.check.moments = s.L.check.momentsDue ∧
    ∃ y, VerifiableInference.Desc.K9.asRow s.L.check.rows s.L.check.frame x.1 s.d = .ok y ∧
      VerifiableInference.Desc.Ground.addRowP y.2 s.L.check.group y.1 = some d'

/-- **The door passes iff `OneOk`**, and then hands on `owed := none`, the link record unchanged,
the total's `Fork` and the record with the row. -/
theorem door_ok_iff (s : Part) (o : VerifiableInference.Desc.K9.Out Unit) :
    VerifiableInference.Desc.K9.door s.owed s.laid s.L s.F s.d = .ok o ↔
      ∃ x d', OneOk s x d' ∧ o = ⟨none, s.L, x.2, d'⟩ := by
  unfold VerifiableInference.Desc.K9.door OneOk total
  cases hl : s.laid with
  | none =>
    constructor
    · intro h; simp [VerifiableInference.Desc.K9.there, bind, Except.bind] at h
    · rintro ⟨x, d', ⟨laid, hl', -⟩, -⟩; cases hl'
  | some laid =>
    simp only [there_ok_iff, need_ok_iff, bind_ok_iff, pure_ok_iff, beq_iff_eq, Bool.and_eq_true,
      Option.some.injEq, exists_eq_left', exists_const]
    constructor
    · rintro ⟨x, hx, hown, hlink, ⟨hin, hmom⟩, y, hy, d', hd, rfl⟩
      exact ⟨x, d', ⟨hx, hown, hlink, hin, hmom, y, hy, hd⟩, rfl⟩
    · rintro ⟨x, d', ⟨hx, hown, hlink, hin, hmom, y, hy, hd⟩, rfl⟩
      exact ⟨x, hx, hown, hlink, ⟨hin, hmom⟩, y, hy, d', hd, rfl⟩

/-- The block has no round. -/
theorem oneEquation_rounds {T : Type} (X : VerifiableInference.Desc.K9.Lens T)
    (p : VerifiableInference.Desc.K9.Where) :
    (VerifiableInference.Desc.K9.oneEquation (Cl := Cl) X p).rounds = [] := rfl

/-- `oneEquation`'s decision, written out (upstream's text, `Kind.lean:187-200`). -/
def oneDecide {T : Type} (X : VerifiableInference.Desc.K9.Lens T) (t : T) : Except String T := do
  let s ← X.part t
  let o ← VerifiableInference.Desc.K9.door s.owed s.laid s.L s.F s.d
  pure (X.set t { s with owed := o.owed, L := o.L, F := o.F, d := o.d })

/-- The block's decision is `oneDecide`: it does not look at the rounds or groups it is handed. -/
theorem oneEquation_decide {T : Type} (X : VerifiableInference.Desc.K9.Lens T)
    (p : VerifiableInference.Desc.K9.Where) (t : T) (rs : List Fmt.RoundView)
    (gs : List (List (ℕ × List UInt64))) :
    (VerifiableInference.Desc.K9.oneEquation (Cl := Cl) X p).decide t rs gs = oneDecide X t := rfl

/-- **Roundless**: the step at no round is the decision, with no column taken. -/
theorem oneEquation_step {T : Type} (X : VerifiableInference.Desc.K9.Lens T)
    (p : VerifiableInference.Desc.K9.Where) (firstTree : ℕ) (t : T) (cols : List OpenedColumn) :
    (VerifiableInference.Desc.K9.oneEquation (Cl := Cl) X p).step firstTree t [] cols =
      (oneDecide X t).map fun t' => (t', 0) := by
  unfold Block.step VerifiableInference.Desc.need
  simp only [oneEquation_decide]
  try dsimp only
  cases oneDecide X t <;> rfl

/-- The same as a `Contract.blockStep` (no round view, no column). -/
theorem oneEquation_blockStep {T : Type} (X : VerifiableInference.Desc.K9.Lens T)
    (p : VerifiableInference.Desc.K9.Where) (firstTree : ℕ) (t : T) :
    blockStep firstTree (VerifiableInference.Desc.K9.oneEquation (Cl := Cl) X p) t ([], []) = (oneDecide X t).toOption := by
  unfold blockStep
  rw [oneEquation_step]
  cases oneDecide X t <;> rfl

/-- **The one equation, written out**: at any rounds and groups, the decision returns `t'` iff the
part passes `OneOk` and `t'` is the record with the part's `owed := none`, `F :=` the total's
`Fork` and `d :=` the record with the total's row laid on the link's group. -/
theorem oneEquation_ok_iff {T : Type} (X : VerifiableInference.Desc.K9.Lens T)
    (p : VerifiableInference.Desc.K9.Where) (t t' : T) (rs : List Fmt.RoundView)
    (gs : List (List (ℕ × List UInt64))) :
    (VerifiableInference.Desc.K9.oneEquation (Cl := Cl) X p).decide t rs gs = .ok t' ↔
      ∃ s x d', X.part t = .ok s ∧ OneOk s x d' ∧
        t' = X.set t { s with owed := none, F := x.2, d := d' } := by
  rw [oneEquation_decide]
  unfold oneDecide
  simp only [bind_ok_iff, pure_ok_iff, door_ok_iff]
  constructor
  · rintro ⟨s, hs, o, ⟨x, d', hok, rfl⟩, rfl⟩
    exact ⟨s, x, d', hs, hok, rfl⟩
  · rintro ⟨s, x, d', hs, hok, rfl⟩
    exact ⟨s, hs, _, ⟨x, d', hok, rfl⟩, rfl⟩

end FlashVerify.Lane.Batch.K9One
