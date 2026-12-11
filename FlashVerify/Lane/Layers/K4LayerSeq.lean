import FlashVerify.Lane.Layers.K4Hear
import FlashVerify.Contract.Channels
import OnBytes.Params.Names

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-C (whole layer step): the layer step's rounds as a sequence, and why its run makes `decide` say yes

K4's block (`blockAtC p`) decides by `hearAt`: nothing waits, the rounds fit K4's table
(`fitsAll`), the strict reading (`plainStretchWith rowsTabled`), the lookup's return is there, and
HEAR (`hearFl`) returns with the tape used up (`K4Decide.decideC_iff`). **No round's equation is a
test inside HEAR** (upstream's own words, `OnBytes/Desc/First/K4/Hear.lean`: "a masked sumcheck
leaves one linear claim, and all claims are made in the second half"). HEAR refuses only:
* plan tests (`covers`, `shapeFits`, `PlanNums`, the table lay-out, room), the lookup's hand-over
  and the merged point (all about the carried state, not about this block's rounds);
* a tape that is not of the shape of K4's table (`Rt.TapeOf (rounds P hp g)`);
* "coin-zero": the terms sumcheck's drawn `eps` is 0 (the one test on a value of this block).

Upstream's `Rt.hear_returns` (our `K4Hear.hearFl_some_runs`) says exactly that: under the plan and
carried-state conditions, a tape of the table's shape on which "coin-zero" passes makes HEAR return.

So the layer step as a sequence (`lq`, one position per round, generic in the table `ds`) is the
chain round of each position (upstream's `Fmt.Chain.queryW` at `formatHash`, the round's kind from
its name, work 0, `kOf` verifier blocks, `Fmt.drawRound`), with the shape tests of the round, and
the "coin-zero" test at position `kc`; the state keeps the chain value and the round views heard.

* `lq lab r0 kc ds`: the sequence (state: the chain value); `lview` one position with its round's
  view; `vrun` a run with its views, `run_vrun`: `lq`'s run is `vrun` without the views.
* `vrun_views`: one view per position, each `Good` (message of `3 · sent` words in threes, drawn
  elements as the table says, no positions or trits, coin at `kc`).
* `fitsAll_views`, `plain_views`, `tapeOf_views`: such views pass `fitsAll` and the strict reading,
  and `paired` makes them a tape of the table's shape.
* `decide_of_run` (the run makes K4's `decide` say yes) moved to `K4HearIff.lean`, where its
  premises are Bools of class (a)/(b)/(c) (no `HearPub`).
-/

namespace FlashVerify.Lane.Layers.K4L

open OnBytes (E)
open OnBytes.K.Kc (FlatRound Tape paired flatOf leading)
open OnBytes.Model (Fork)
open OnBytes.Desc.First.K4 (Rd rounds entries entryOf fitsAll rowsTabled hearFl covers Par blockAtC)
open FlashVerify.Contract
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Lane.Layers.K4 (laidS HearRuns decideC_iff)

/-! ## 1. The sequence -/

/-- A round's kind, from its name (FORMAT: "the kind of a round follows from the round's name"). -/
def kdOf (nm : String) : Fmt.Kind := (OnBytes.Params.kindOf nm).getD .elems

/-- The verifier blocks a round's query returns (`Contract.RoundOK`: `(wordsAtMost e k + 3) / 4`). -/
def kOf (e : Fmt.Entry) (k : Fmt.Kind) : ℕ := (Fmt.wordsAtMost e k + 3) / 4

/-- A message's words in threes, as the view's items. -/
def itemsOf : List UInt64 → List Fmt.ItemValue
  | a :: b :: c :: l => .e (a, b, c) :: itemsOf l
  | _ => []

/-- "coin-zero" at position `kc`: no drawn element is 0. -/
def coinOk (kc k : ℕ) (dr : Fmt.Drawn) : Bool :=
  k != kc || dr.elems.all fun x => !OnBytes.isZeroE (OnBytes.E.ofTriple x)

/-- The round drew what the table says: so many elements, no positions, no trits. -/
def drawnOk (d : Rd) (dr : Fmt.Drawn) : Bool :=
  dr.elems.length == d.drawn && dr.poss.isEmpty && dr.trits.isEmpty

/-- **One position and its round's view**: the round of the table at `k`, chain round `r0 + k`,
from chain value `rho` with message words and nonce `w`: the next chain value and the view
(the message's elements, the draws). -/
def lview (lab r0 kc : ℕ) (ds : List Rd) (k : ℕ) (rho : ByteArray) (w : List UInt64 × ℕ) :
    Option (ByteArray × Fmt.RoundView) :=
  match ds[k]? with
  | none => none
  | some d =>
    if w.1.length = 3 * d.sent then
      match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, rho, r0 + k⟩ (wordsBA w.1)
          (kdOf d.name.name) 0 w.2 (kOf (entryOf d) (kdOf d.name.name)) with
      | none => none
      | some (c, blocks) =>
        if drawnOk d (Fmt.drawRound .two (entryOf d) (kdOf d.name.name) (Fmt.rowOf blocks)) &&
            coinOk kc k (Fmt.drawRound .two (entryOf d) (kdOf d.name.name) (Fmt.rowOf blocks)) then
          some (c.rho, ⟨itemsOf w.1, Fmt.drawRound .two (entryOf d) (kdOf d.name.name) (Fmt.rowOf blocks)⟩)
        else none
    else none

/-- **K4's layer step as a sequence** over the table `ds` (`rounds P hp g`): the state is the chain
value; position `k` is the round `lview` at `k`. -/
def lq (lab r0 kc : ℕ) (ds : List Rd) : SeqSpec where
  σ := ByteArray
  ω := fun _ => List UInt64 × ℕ
  step k rho w := (lview lab r0 kc ds k rho w).map (·.1)
  len := ds.length
  inh := fun _ => ⟨([], 0)⟩

/-- A run with the views of its rounds. -/
def vrun (lab r0 kc : ℕ) (ds : List Rd) (W : ∀ _ : ℕ, List UInt64 × ℕ) :
    ℕ → ℕ → ByteArray → Option (ByteArray × List Fmt.RoundView)
  | _, 0, rho => some (rho, [])
  | k, n + 1, rho => (lview lab r0 kc ds k rho (W k)).bind fun x =>
      (vrun lab r0 kc ds W (k + 1) n x.1).map fun y => (y.1, x.2 :: y.2)

/-- **A run of `lq` is the run with views, forgetting the views.** -/
theorem run_vrun (lab r0 kc : ℕ) (ds : List Rd) (W : ∀ j, (lq lab r0 kc ds).ω j) :
    ∀ (n j : ℕ) (rho : ByteArray),
      (lq lab r0 kc ds).runFrom W j n rho = (vrun lab r0 kc ds W j n rho).map (·.1)
  | 0, _, _ => rfl
  | n + 1, j, rho => by
    show ((lview lab r0 kc ds j rho (W j)).map (·.1)).bind ((lq lab r0 kc ds).runFrom W (j + 1) n) = _
    simp only [vrun]
    cases lview lab r0 kc ds j rho (W j) with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some]
      rw [run_vrun lab r0 kc ds W n (j + 1) x.1]
      cases vrun lab r0 kc ds W (j + 1) n x.1 <;> rfl

/-! ## 2. What a run leaves -/

/-- What a step leaves about its round's view (position-free part). -/
def GoodV (d : Rd) (v : Fmt.RoundView) : Prop :=
  (∃ ws : List UInt64, ws.length = 3 * d.sent ∧ v.vals = itemsOf ws) ∧ drawnOk d v.drawn = true

/-- What a step leaves about its round's view, at position `k`. -/
def Good (kc : ℕ) (d : Rd) (k : ℕ) (v : Fmt.RoundView) : Prop :=
  GoodV d v ∧ coinOk kc k v.drawn = true

theorem lview_some {lab r0 kc : ℕ} {ds : List Rd} {k : ℕ} {rho rho' : ByteArray}
    {w : List UInt64 × ℕ} {v : Fmt.RoundView} (h : lview lab r0 kc ds k rho w = some (rho', v)) :
    ∃ d, ds[k]? = some d ∧ Good kc d k v := by
  unfold lview at h
  split at h
  · exact absurd h (by simp)
  · rename_i d hd
    split_ifs at h with hl
    split at h
    · exact absurd h (by simp)
    · split_ifs at h with hb
      obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨d, hd, ⟨⟨w.1, hl, rfl⟩, hb1⟩, hb2⟩

/-- **A run's views: one good view per position.** -/
theorem vrun_views (lab r0 kc : ℕ) (ds : List Rd) (W : ∀ _ : ℕ, List UInt64 × ℕ) :
    ∀ (n j : ℕ) (rho rho' : ByteArray) (vs : List Fmt.RoundView),
      vrun lab r0 kc ds W j n rho = some (rho', vs) → vs.length = n ∧
        ∀ i, i < n → ∃ d v, ds[j + i]? = some d ∧ vs[i]? = some v ∧ Good kc d (j + i) v
  | 0, _, rho, rho', vs, h => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, j, rho, rho', vs, h => by
    simp only [vrun] at h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h2, h3⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h3.symm
    obtain ⟨d, hd, hg⟩ := lview_some (show lview lab r0 kc ds j rho (W j) = some (x.1, x.2) from h1)
    obtain ⟨e2, e3⟩ := vrun_views lab r0 kc ds W n (j + 1) x.1 y.1 y.2 h2
    refine ⟨by simp [e2], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨d, x.2, by simpa using hd, rfl, by simpa using hg⟩
    | succ i =>
      obtain ⟨d', v', h1', h2', h3'⟩ := e3 i (by omega)
      exact ⟨d', v', by rw [show j + (i + 1) = j + 1 + i by omega]; exact h1', by simpa using h2',
        by rw [show j + (i + 1) = j + 1 + i by omega]; exact h3'⟩

/-! ## 3. Such views pass K4's shape tests and make a tape of the table's shape -/

theorem itemsOf_length : ∀ (n : ℕ) (ws : List UInt64), ws.length = 3 * n → (itemsOf ws).length = n
  | 0, [], _ => rfl
  | n + 1, a :: b :: c :: l, h => by
    simp only [itemsOf, List.length_cons]
    rw [itemsOf_length n l (by simp at h; omega)]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, [_], h => by simp at h; omega
  | n + 1, [_, _], h => by simp at h; omega

theorem itemsOf_all : ∀ ws : List UInt64,
    (itemsOf ws).all (fun x => match x with | .e _ => true | _ => false) = true
  | a :: b :: c :: l => by simp only [itemsOf, List.all_cons, Bool.true_and]; exact itemsOf_all l
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl

theorem leading_itemsOf : ∀ ws : List UInt64,
    (leading (itemsOf ws)).length = (itemsOf ws).length
  | a :: b :: c :: l => by simp only [itemsOf, leading, List.length_cons]; rw [leading_itemsOf l]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl

theorem fits_one {d : Rd} {v : Fmt.RoundView} (h : GoodV d v) : d.fits (entryOf d) v = true := by
  obtain ⟨⟨ws, hl, hv⟩, hd⟩ := h
  simp only [drawnOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hd
  simp [Rd.fits, entryOf, hv, itemsOf_length d.sent ws hl, hd.1.1]

theorem plain_one (last : Bool) {d : Rd} {v : Fmt.RoundView} (h : GoodV d v) :
    OnBytes.Desc.First.Kit.plainRoundWith rowsTabled last (entryOf d) v = true := by
  obtain ⟨⟨ws, hl, hv⟩, hd⟩ := h
  simp only [drawnOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hd
  have hr : OnBytes.Desc.First.Kit.rowsOk rowsTabled last (entryOf d) = true := by
    unfold OnBytes.Desc.First.Kit.rowsOk rowsTabled
    by_cases h0 : (entryOf d).rows = 0
    · simp [h0]
    · simp [h0]
  have ha := itemsOf_all ws
  simp only [OnBytes.Desc.First.Kit.plainRoundWith, hv, hd.1.1, hd.1.2, hd.2, entryOf]
  simp only [List.length_nil, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  exact ⟨hr, ha⟩

theorem at_one {d : Rd} {v : Fmt.RoundView} (h : GoodV d v) :
    OnBytes.Desc.First.K4.Rt.At d (flatOf v (some (entryOf d))) := by
  obtain ⟨⟨ws, hl, hv⟩, hd⟩ := h
  simp only [drawnOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hd
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · show (leading v.vals).length = d.sent
    rw [hv, leading_itemsOf, itemsOf_length d.sent ws hl]
  · show (v.drawn.elems.map OnBytes.E.ofTriple).length = d.drawn
    rw [List.length_map, hd.1.1]

/-- Good views, one per row of the table. -/
def AllGood (ds : List Rd) (vs : List Fmt.RoundView) : Prop :=
  vs.length = ds.length ∧ ∀ i, i < ds.length → ∃ d v, ds[i]? = some d ∧ vs[i]? = some v ∧ GoodV d v

theorem allGood_cons {d : Rd} {ds : List Rd} {v : Fmt.RoundView} {vs : List Fmt.RoundView}
    (h : AllGood (d :: ds) (v :: vs)) : GoodV d v ∧ AllGood ds vs := by
  obtain ⟨hl, hg⟩ := h
  refine ⟨?_, by simpa using hl, fun i hi => ?_⟩
  · obtain ⟨d', v', h1, h2, h3⟩ := hg 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact h3
  · obtain ⟨d', v', h1, h2, h3⟩ := hg (i + 1) (by simp; omega)
    exact ⟨d', v', by simpa using h1, by simpa using h2, h3⟩

theorem fitsAll_views : ∀ (ds : List Rd) (vs : List Fmt.RoundView), AllGood ds vs →
    fitsAll ds (ds.map entryOf) vs = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [AllGood] at h
  | _ :: _, [], h => by simp [AllGood] at h
  | d :: ds, v :: vs, h => by
    obtain ⟨h1, h2⟩ := allGood_cons h
    simp only [List.map_cons, fitsAll, fits_one h1, fitsAll_views ds vs h2, Bool.and_self]

theorem plain_views : ∀ (ds : List Rd) (vs : List Fmt.RoundView), AllGood ds vs →
    OnBytes.Desc.First.Kit.plainStretchWith rowsTabled (ds.map entryOf) vs = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [AllGood] at h
  | _ :: _, [], h => by simp [AllGood] at h
  | d :: ds, v :: vs, h => by
    obtain ⟨h1, h2⟩ := allGood_cons h
    simp only [List.map_cons, OnBytes.Desc.First.Kit.plainStretchWith, plain_views ds vs h2]
    rw [plain_one _ h1]
    rfl

theorem tapeOf_views : ∀ (ds : List Rd) (vs : List Fmt.RoundView), AllGood ds vs →
    OnBytes.Desc.First.K4.Rt.TapeOf ds (paired vs (ds.map entryOf))
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [AllGood] at h
  | _ :: _, [], h => by simp [AllGood] at h
  | d :: ds, v :: vs, h => by
    obtain ⟨h1, h2⟩ := allGood_cons h
    exact ⟨at_one h1, tapeOf_views ds vs h2⟩

/-! ## 4. "coin-zero" on the tape -/

theorem tapeOf_length : ∀ (ds : List Rd) (t : Tape), OnBytes.Desc.First.K4.Rt.TapeOf ds t →
    t.length = ds.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: ds, _ :: t, h => by simp [tapeOf_length ds t h.2]

theorem paired_length : ∀ (vs : List Fmt.RoundView) (es : List Fmt.Entry),
    (paired vs es).length = vs.length
  | [], _ => rfl
  | _ :: vs, [] => by simp [paired, paired_length vs []]
  | _ :: vs, _ :: es => by simp [paired, paired_length vs es]

theorem paired_get : ∀ (vs : List Fmt.RoundView) (es : List Fmt.Entry) (i : ℕ) (v : Fmt.RoundView),
    vs[i]? = some v → (paired vs es)[i]? = some (flatOf v es[i]?)
  | [], _, _, _, h => by simp at h
  | v :: vs, [], 0, v', h => by simp at h; subst h; rfl
  | v :: vs, e :: es, 0, v', h => by simp at h; subst h; rfl
  | v :: vs, [], i + 1, v', h => by
    simp only [paired, List.getElem?_cons_succ]
    simpa using paired_get vs [] i v' (by simpa using h)
  | v :: vs, e :: es, i + 1, v', h => by
    simp only [paired, List.getElem?_cons_succ]
    exact paired_get vs es i v' (by simpa using h)

/-- **"coin-zero" passes on the tape of a run**: the round behind HEAR's norms part draws an
element that is not 0. -/
theorem coin_views (kc : ℕ) (ds : List Rd) (vs : List Fmt.RoundView) (v : Fmt.RoundView)
    (hv : vs[kc]? = some v) (hc : coinOk kc kc v.drawn = true) (ds₁ : List Rd) (t₁ t₂ : Tape)
    (hk : kc = ds₁.length) (s0 : List E) (eps : E)
    (h₁ : OnBytes.Desc.First.K4.Rt.TapeOf ds₁ t₁)
    (ht : paired vs (ds.map entryOf) =
      t₁ ++ ⟨some OnBytes.Model.RoundName.pscEpsilon.name, 0, 0, s0, [eps]⟩ :: t₂) :
    OnBytes.isZeroE eps = false := by
  have hl := tapeOf_length ds₁ t₁ h₁
  have hg := paired_get vs (ds.map entryOf) kc v hv
  rw [ht, List.getElem?_append_right (by omega), show kc - t₁.length = 0 by omega,
    List.getElem?_cons_zero, Option.some.injEq] at hg
  have hd : [eps] = v.drawn.elems.map OnBytes.E.ofTriple := congrArg FlatRound.drawn hg
  simp only [coinOk, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ v.drawn.elems, OnBytes.E.ofTriple x = eps := by
    have : eps ∈ v.drawn.elems.map OnBytes.E.ofTriple := by rw [← hd]; simp
    simpa using this
  rw [← hxe]
  exact hc x hx

/-! ## 5. The run makes K4's `decide` say yes -/

/-- The table does not read the request's tokens. -/
theorem rounds_tokv (P : OnBytes.Model.Layer.Pub) (hp : OnBytes.Model.Layer.HPlan2) (g : ℕ) (tv : Array ℕ) :
    rounds { P with tokv := tv } hp g = rounds P hp g := rfl

theorem rowsNorms_tokv (P : OnBytes.Model.Layer.Pub) (g : ℕ) (tv : Array ℕ) :
    OnBytes.Desc.First.K4.Rt.rowsNorms { P with tokv := tv } g =
      OnBytes.Desc.First.K4.Rt.rowsNorms P g := rfl

/-- The position of the "coin-zero" round: behind HEAR's norms part. -/
abbrev kcOf (P : OnBytes.Model.Layer.Pub) (g : ℕ) : ℕ :=
  (OnBytes.Desc.First.K4.Rt.rowsNorms P g).length

-- `decide_of_run` (the run makes K4's `decide` say yes) is in `K4HearIff.lean`, with (a)/(b)/(c)
-- premises only; the earlier version here took upstream's `HearPub` and the merged-point test as
-- premises (dead ends, layers-hypotheses.md) and was removed.

end FlashVerify.Lane.Layers.K4L
