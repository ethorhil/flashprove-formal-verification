import FlashVerify.Lane.Batch.ClaimSplit
import Johnson.Desc.First.Batch.Shape.BatchDraw

/-!
# CL-1e items 2 and 3: the shape at the claim point, and the frame of the crossing runs

Design: `docs/lane-notes/CL-1e.md` ("What option (b) still needs", items 2 and 3). Item 1 (the
skeleton law per run, `ClaimSplit.SkelLaw`) gives the claims' skeletons from `plan s₁` at the claim
point `s₁`; this file says what `plan s₁` is (item 2) and why chunk C may use chunk B's claims and
replay the runs' state effect without values (item 3).

**Where the claim point is.** `K9.batch atS p claims` decides `drawAlone` (the θ draw) and then
runs `claims` (= `claimsInBy L.each L.hear L.order`) at the state the draw left
(Johnson/Desc/First/Batch/Kind.lean:180-186). `batch_split`: a return of the batching has a
return of the draw at `s₁` and a return of the claim fold from `s₁`.

## 1. Item 2: the shape at the claim point is a stored constant

* `ShLaw plan f g` (one step on the shape, upstream's `_carries` form): a return `f s = .ok t` has
  `g (plan s) = .ok (plan t)`. `segRun`/`segG` fold steps and their shape steps;
  **`shape_of_segment`**, **`plan_of_segment`** (from `plan s = plCut` and the stored fact
  `segG gs plCut = .ok pl₀`, `plan t = pl₀`).
* K9's part, proved: **`draw_shLaw`**: the θ draw has the shape law `drawG p.rows` (upstream's
  `draw_carries`, Johnson/Desc/First/Batch/Shape/BatchDraw.lean:239, any round list).
* **`claimPoint_shape`**: from the B/C cut state `sCut` through the crossing segment's blocks (each
  with its `ShLaw`) and the batching, the state `s₁` at which the claim fold starts has
  `chainSh s₁ = pl₀`, where `pl₀` is the stored constant with
  `(segG gs plCut).bind (drawG p.rows) = .ok pl₀`.
* **`skeleton_of_stored`**: with item 1's laws (`SkelLaw chainSh Inv run (G o)`), the claims'
  skeletons are `skelIn G order ([], pl₀)`, a function of the stored constant alone.

## 2. Item 3: the frame of the crossing runs

* **`RunFrame Keep vw run cl eff`** (the one def other lanes instantiate, per run kind):
  `Keep sB s` says the fields the run reads agree between chunk B's state `sB` and the state `s`
  at K9; from `Keep sB s`, a return `run n s = .ok (cs, s')` has `Keep sB s'` (the frame holds for
  the runs after it), `cs = cl n sB` (the claims chunk B computed) and `eff n (vw s) = some (vw s')`
  (the state effect on chunk C's view `vw`, computed without the claims' values).
* **`KeepStep Keep f`**: a step between chunk B's evaluation and the claim run (K1, K8, K1, K3b,
  the θ draw) keeps the frame. `keep_of_segment`.
* `replayStep`, `replayIn` (the replay fold over the order, with the claim counts);
  **`replay_of_frame`** (any segment of the claim fold), **`replay_in`** (`claimsInBy`): the claim
  list is chunk B's, and the view behind is the replay's.
* Built instance (cross-lane rule): **`runFrame_idle`** (a run that makes no claim and leaves the
  state: `RunFrame Keep vw (fun _ s => .ok ([], s)) (fun _ _ => []) (fun _ v => some v)`).
* **`k9_replay`**: at the batching, from `Keep sB sCut`, the segment's `KeepStep`s, the draw's
  `KeepStep` and the runs' `RunFrame`s: the claims are `replayIn`'s (chunk B's) and the view behind
  the claim fold is the replay's.
* **`k9_claimPoint`**: items 1–3 together at one batching.

## Premises and owners

* `chainSh sCut = plCut`: (b), chunk B's exit guarantee (the same `plan_of_segment` over B's own
  blocks, back to the chain's start).
* `ShLaw chainSh f g` per crossing block (K1 steps, K8, K3b): laws on upstream functions, owed as
  theorems by the block's lane (upstream has `_carries` lemmas of this form for several blocks).
  The θ draw's is proved here (`draw_shLaw`).
* `(segG gs plCut).bind (drawG p.rows) = .ok pl₀`: (c), a fact on stored constants, closed by
  evaluation at the stored plan (cost of that evaluation not measured).
* `SkelLaw chainSh Inv run (G o)`: item 1, owners Lookup (K3a, `Lane/Lookup/K3Skel.lean`), Layers
  (K4-front).
* `RunFrame Keep vw run (cl o) (eff o)` per crossing run, `KeepStep Keep f` per crossing block and
  for the θ draw: owners Lookup (K3a), Layers (K4-front), who choose `Keep`.
* `Keep sB sB` (reflexivity at chunk B's own state): part of the owner's `Keep`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.ClaimPlanShape

open VerifiableInference.Desc (Block claimsInStep claimsInBy Claim)
open VerifiableInference.Desc.First.Shape (ChainSh chainSh)
open VerifiableInference.Desc.K9 (Where atS drawAlone batch adds)
open VerifiableInference.Desc.K9.Shape (drawG draw_carries)
open FlashVerify.Lane.Batch (Cl)
open FlashVerify.Lane.Batch.ClaimSplit (Skel skel SkRun SkelLaw skelIn skeleton_of_plan_in
  claimsInStep_ok)

-- The first arm's state. Upstream opens it the same way (Johnson/Desc/First/Batch/AtS.lean:34);
-- `S` is the structure at Johnson/Desc/First/State.lean:332.
open VerifiableInference.Desc.First (S)

/-! ## 0. Folds of `Except` steps -/

theorem foldl_bind_error {α β : Type} (f : α → β → Except String α) (e : String) :
    ∀ l : List β, l.foldl (fun acc b => acc.bind fun x => f x b) (.error e : Except String α)
      = .error e
  | [] => rfl
  | _ :: l => foldl_bind_error f e l

/-! ## 1. Item 2: the shape at the claim point -/

section Segment

variable {T Pl : Type}

/-- **The shape law of one step** (upstream's `_carries` form): a return of the step has the shape
behind it as the shape step computes it from the shape in front. -/
def ShLaw (plan : T → Pl) (f : T → Except String T) (g : Pl → Except String Pl) : Prop :=
  ∀ s t, f s = .ok t → g (plan s) = .ok (plan t)

/-- A segment of steps, run in order. -/
def segRun (fs : List (T → Except String T)) (s : T) : Except String T :=
  fs.foldl (fun acc f => acc.bind f) (.ok s)

/-- The segment's shape steps, run in order. -/
def segG (gs : List (Pl → Except String Pl)) (a : Pl) : Except String Pl :=
  gs.foldl (fun acc g => acc.bind g) (.ok a)

theorem segRun_cons (f : T → Except String T) (fs : List (T → Except String T)) (s : T) :
    segRun (f :: fs) s = (f s).bind (segRun fs) := by
  unfold segRun
  cases h : f s with
  | error e =>
    show fs.foldl (fun acc f => acc.bind f) (f s) = _
    rw [h]
    exact foldl_bind_error (fun x f => f x) e fs
  | ok t =>
    show fs.foldl (fun acc f => acc.bind f) (f s) = _
    rw [h]
    rfl

theorem segG_cons (g : Pl → Except String Pl) (gs : List (Pl → Except String Pl)) (a : Pl) :
    segG (g :: gs) a = (g a).bind (segG gs) := segRun_cons g gs a

/-- **The shape through a segment**: if every step has its shape law, a return of the segment has
the shape behind it as the shape steps compute it from the shape in front. -/
theorem shape_of_segment (plan : T → Pl) :
    ∀ (fg : List ((T → Except String T) × (Pl → Except String Pl))),
    (∀ x ∈ fg, ShLaw plan x.1 x.2) →
    ∀ s t, segRun (fg.map Prod.fst) s = .ok t → segG (fg.map Prod.snd) (plan s) = .ok (plan t)
  | [], _, s, t, h => by
    simp only [List.map_nil, segRun, List.foldl_nil, Except.ok.injEq] at h
    subst h
    rfl
  | x :: fg, hl, s, t, h => by
    rw [List.map_cons, segRun_cons] at h
    cases hf : x.1 s with
    | error e => rw [hf] at h; cases h
    | ok u =>
      rw [hf] at h
      have hg := hl x List.mem_cons_self s u hf
      rw [List.map_cons, segG_cons, hg]
      exact shape_of_segment plan fg (fun y hy => hl y (List.mem_cons_of_mem x hy)) u t h

/-- **The shape behind a segment is the stored constant**: from the shape in front (`plCut`) and
the stored fact that the shape steps take `plCut` to `pl₀`. -/
theorem plan_of_segment (plan : T → Pl) (fg : List ((T → Except String T) × (Pl → Except String Pl)))
    (hl : ∀ x ∈ fg, ShLaw plan x.1 x.2) {s t : T} {plCut pl₀ : Pl} (hcut : plan s = plCut)
    (hpl : segG (fg.map Prod.snd) plCut = .ok pl₀) (h : segRun (fg.map Prod.fst) s = .ok t) :
    plan t = pl₀ := by
  have e := shape_of_segment plan fg hl s t h
  rw [hcut, hpl] at e
  exact (Except.ok.inj e).symm

end Segment

/-! ### K9's part: the θ draw on the shape, and the batching's split -/

/-- **The θ draw's shape law** (upstream's `draw_carries`), for any round list: a list other than
one round is refused. -/
theorem draw_shLaw (p : Where) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    ShLaw chainSh (fun s => (drawAlone (Cl := Claim) atS p).decide s rs gs) (drawG p.rows) := by
  intro s t h
  rcases rs with _ | ⟨r, _ | ⟨r', rs⟩⟩
  · exact absurd h (by simp [drawAlone])
  · exact draw_carries p s t r gs h
  · exact absurd h (by simp [drawAlone])

/-- A return of the claims' addition has a return of the claims. -/
theorem adds_claims {p : Where} {n : ℕ} {w : String}
    {claims : S → Except String (List Claim × S)} {t₁ t : S}
    (h : (adds (Cl := Claim) atS p n w claims).decide t₁ [] [] = .ok t) :
    ∃ x, claims t₁ = .ok x := by
  cases hc : claims t₁ with
  | ok x => exact ⟨x, rfl⟩
  | error e =>
    exfalso
    cases hp : atS.part t₁ with
    | error e' => simp [adds, hp, bind, Except.bind] at h
    | ok P =>
      cases hn : VerifiableInference.Desc.K9.need "K9.draw-has-run" P.L.handed with
      | error e' => simp [adds, hp, hn, bind, Except.bind] at h
      | ok u => simp [adds, hp, hn, hc, bind, Except.bind] at h

/-- **The batching splits** into the draw at `s₁` and the claims from `s₁`. -/
theorem batch_split {p : Where} {claims : S → Except String (List Claim × S)}
    {s t : S} {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : (batch atS p claims).decide s rs gs = .ok t) :
    ∃ s₁ x, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ ∧ claims s₁ = .ok x := by
  have h' : ((drawAlone (Cl := Claim) atS p).decide s rs gs).bind
      (fun t₁ => (adds (Cl := Claim) atS p p.piece "the segment's" claims).decide t₁ [] []) =
      .ok t := h
  cases hd : (drawAlone (Cl := Claim) atS p).decide s rs gs with
  | error e => rw [hd] at h'; cases h'
  | ok s₁ =>
    rw [hd] at h'
    obtain ⟨x, hx⟩ := adds_claims h'
    exact ⟨s₁, x, rfl, hx⟩

/-- **Item 2 at K9: the shape at the claim point is the stored constant.** From the B/C cut state
`sCut` (shape `plCut`, chunk B's guarantee) through the crossing segment's blocks (each with its
shape law) to the batching: the state `s₁` at which the claim fold starts has `chainSh s₁ = pl₀`,
where `pl₀` is the stored constant computed by the shape steps and the draw's `drawG`. -/
theorem claimPoint_shape {p : Where} {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)}
    (fg : List ((S → Except String S) × (ChainSh → Except String ChainSh)))
    (hl : ∀ x ∈ fg, ShLaw chainSh x.1 x.2)
    {sCut s t : S} {plCut pl₀ : ChainSh} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (hcut : chainSh sCut = plCut)
    (hpl : (segG (fg.map Prod.snd) plCut).bind (drawG p.rows) = .ok pl₀)
    (hseg : segRun (fg.map Prod.fst) sCut = .ok s)
    (hb : (batch atS p (claimsInBy each bs order)).decide s rs gs = .ok t) :
    ∃ s₁ xs s₂, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ ∧
      claimsInBy each bs order s₁ = .ok (xs, s₂) ∧ chainSh s₁ = pl₀ := by
  obtain ⟨s₁, ⟨xs, s₂⟩, hd, hc⟩ := batch_split hb
  refine ⟨s₁, xs, s₂, hd, hc, ?_⟩
  have hs := shape_of_segment chainSh fg hl sCut s hseg
  rw [hcut] at hs
  rw [hs] at hpl
  -- `(Except.ok a).bind f` is definitionally `f a`, and `e` carries the reduced form, so restate
  -- `hpl` that way before rewriting with it.
  have hpl' : drawG p.rows (chainSh s) = .ok pl₀ := hpl
  have e := draw_shLaw p rs gs s s₁ hd
  rw [hpl'] at e
  exact (Except.ok.inj e).symm

/-- **Items 1 and 2: the claims' skeletons from the stored constant.** With the skeleton law of
every run the order names (item 1, `plan := chainSh`), the claims of the batching's fold have
skeletons `skelIn G order ([], pl₀)`. -/
theorem skeleton_of_stored {p : Where}
    {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)}
    (fg : List ((S → Except String S) × (ChainSh → Except String ChainSh)))
    (hl : ∀ x ∈ fg, ShLaw chainSh x.1 x.2)
    (Inv : S → Prop) (G : ℕ × String → SkRun ChainSh)
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLaw chainSh Inv run (G o))
    {sCut s t : S} {plCut pl₀ : ChainSh} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (hcut : chainSh sCut = plCut)
    (hpl : (segG (fg.map Prod.snd) plCut).bind (drawG p.rows) = .ok pl₀)
    (hseg : segRun (fg.map Prod.fst) sCut = .ok s)
    (hInv : ∀ s₁, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ → Inv s₁)
    (hb : (batch atS p (claimsInBy each bs order)).decide s rs gs = .ok t) :
    ∃ s₁ xs s₂, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ ∧
      claimsInBy each bs order s₁ = .ok (xs, s₂) ∧ chainSh s₁ = pl₀ ∧
      skelIn G order ([], pl₀) = some (xs.map skel, chainSh s₂) := by
  obtain ⟨s₁, xs, s₂, hd, hc, hs⟩ := claimPoint_shape fg hl hcut hpl hseg hb
  refine ⟨s₁, xs, s₂, hd, hc, hs, ?_⟩
  rw [← hs]
  exact skeleton_of_plan_in each bs chainSh Inv G order hlaw (hInv s₁ hd) hc

/-! ## 2. Item 3: the frame of the crossing runs -/

section Frame

variable {T V : Type}

/-- **The frame law of one crossing run** (CL-1e item 3; the def other lanes instantiate per run
kind). `Keep sB s`: the fields the run reads agree between chunk B's state `sB` and the state `s`
at K9. From `Keep sB s`, a return of the run keeps the frame behind it, its claims are `cl n sB`
(what chunk B computed), and its state effect on chunk C's view `vw` is `eff`, computed from the
count and the view alone (no claim value). -/
def RunFrame (Keep : T → T → Prop) (vw : T → V) (run : ℕ → T → Except String (List Cl × T))
    (cl : ℕ → T → List Cl) (eff : ℕ → V → Option V) : Prop :=
  ∀ n sB s cs s', Keep sB s → run n s = .ok (cs, s') →
    Keep sB s' ∧ cs = cl n sB ∧ eff n (vw s) = some (vw s')

/-- **A step between chunk B's evaluation and the claim run keeps the frame.** -/
def KeepStep (Keep : T → T → Prop) (f : T → Except String T) : Prop :=
  ∀ sB s t, Keep sB s → f s = .ok t → Keep sB t

theorem keep_of_segment (Keep : T → T → Prop) :
    ∀ (fs : List (T → Except String T)), (∀ f ∈ fs, KeepStep Keep f) →
    ∀ sB s t, Keep sB s → segRun fs s = .ok t → Keep sB t
  | [], _, sB, s, t, hk, h => by
    simp only [segRun, List.foldl_nil, Except.ok.injEq] at h
    subst h
    exact hk
  | f :: fs, hl, sB, s, t, hk, h => by
    rw [segRun_cons] at h
    cases hf : f s with
    | error e => rw [hf] at h; cases h
    | ok u =>
      rw [hf] at h
      exact keep_of_segment Keep fs (fun g hg => hl g (List.mem_cons_of_mem f hg)) sB u t
        (hl f List.mem_cons_self sB s u hk hf) h

/-- One step of the replay: chunk B's claims of the run at the count, and its effect on the view. -/
def replayStep (cl : ℕ × String → ℕ → T → List Cl) (eff : ℕ × String → ℕ → V → Option V) (sB : T)
    (x : List Cl × V) (o : ℕ × String) : Option (List Cl × V) :=
  (eff o x.1.length x.2).map fun v => (x.1 ++ cl o x.1.length sB, v)

/-- **The replay over the order** (what chunk C runs: no claim value is read). -/
def replayIn (cl : ℕ × String → ℕ → T → List Cl) (eff : ℕ × String → ℕ → V → Option V) (sB : T)
    (order : List (ℕ × String)) (x : List Cl × V) : Option (List Cl × V) :=
  order.foldl (fun acc o => acc.bind fun x => replayStep cl eff sB x o) (some x)

theorem replayIn_cons (cl : ℕ × String → ℕ → T → List Cl) (eff : ℕ × String → ℕ → V → Option V)
    (sB : T) (o : ℕ × String) (order : List (ℕ × String)) (x z : List Cl × V)
    (h : replayStep cl eff sB x o = some z) :
    replayIn cl eff sB (o :: order) x = replayIn cl eff sB order z := by
  show order.foldl (fun acc o => acc.bind fun x => replayStep cl eff sB x o)
    (replayStep cl eff sB x o) = _
  rw [h]
  all_goals rfl

/-- **The replay of the claim fold**, on any segment: if every run the order names has its frame
law, a return of the fold from a state in the frame has the claims and the view behind it as the
replay computes them from chunk B's state and the view in front. -/
theorem replay_of_frame (each : ℕ × String → List Cl → T → Except String Unit)
    (bs : List (Block T Cl)) (Keep : T → T → Prop) (vw : T → V)
    (cl : ℕ × String → ℕ → T → List Cl) (eff : ℕ × String → ℕ → V → Option V) (sB : T) :
    ∀ (order : List (ℕ × String)),
    (∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      RunFrame Keep vw run (cl o) (eff o)) →
    ∀ (x y : List Cl × T), Keep sB x.2 →
      order.foldl (fun (acc : Except String (List Cl × T)) o =>
        acc.bind fun x => claimsInStep each bs x o) (Except.ok x) = Except.ok y →
      Keep sB y.2 ∧ replayIn cl eff sB order (x.1, vw x.2) = some (y.1, vw y.2)
  | [], _, x, y, hk, h => by
    simp only [List.foldl_nil, Except.ok.injEq] at h
    subst h
    exact ⟨hk, rfl⟩
  | o :: order, hlaw, x, y, hk, h => by
    change order.foldl (fun (acc : Except String (List Cl × T)) o =>
      acc.bind fun x => claimsInStep each bs x o) (claimsInStep each bs x o) = Except.ok y at h
    cases hc : claimsInStep each bs x o with
    | error e =>
      rw [hc, foldl_bind_error (fun x o => claimsInStep each bs x o) e order] at h
      cases h
    | ok x' =>
      rw [hc] at h
      obtain ⟨run, ys, s', hlk, hr, rfl⟩ := claimsInStep_ok hc
      obtain ⟨hk', hcs, he⟩ := hlaw o List.mem_cons_self run hlk x.1.length sB x.2 ys s' hk hr
      obtain ⟨hk'', hrep⟩ := replay_of_frame each bs Keep vw cl eff sB order
        (fun o' ho' => hlaw o' (List.mem_cons_of_mem o ho')) (x.1 ++ ys, s') y hk' h
      refine ⟨hk'', ?_⟩
      have hst : replayStep cl eff sB (x.1, vw x.2) o = some (x.1 ++ ys, vw s') := by
        simp only [replayStep, he, Option.map_some, hcs]
      rw [replayIn_cons cl eff sB o order _ _ hst]
      exact hrep

/-- **The replay of a link's claims** (`claimsInBy`). -/
theorem replay_in (each : ℕ × String → List Cl → T → Except String Unit)
    (bs : List (Block T Cl)) (Keep : T → T → Prop) (vw : T → V)
    (cl : ℕ × String → ℕ → T → List Cl) (eff : ℕ × String → ℕ → V → Option V)
    (order : List (ℕ × String))
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      RunFrame Keep vw run (cl o) (eff o))
    {sB s : T} {xs : List Cl} {s' : T} (hk : Keep sB s)
    (h : claimsInBy each bs order s = .ok (xs, s')) :
    Keep sB s' ∧ replayIn cl eff sB order ([], vw s) = some (xs, vw s') :=
  replay_of_frame each bs Keep vw cl eff sB order hlaw ([], s) (xs, s') hk h

/-- **Built instance** (the cross-lane rule): a run that makes no claim and leaves the state has the
frame law for any frame and view, with no claims and the idle effect. -/
theorem runFrame_idle (Keep : T → T → Prop) (vw : T → V) :
    RunFrame Keep vw (fun _ s => .ok ([], s)) (fun _ _ => []) (fun _ v => some v) := by
  intro n sB s cs s' hk hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hk, rfl, rfl⟩

end Frame

/-! ### K9's part: the replay at the batching -/

/-- **Item 3 at K9: the replay.** From chunk B's state `sB` in the frame at the cut
(`Keep sB sCut`), through the crossing segment's blocks and the θ draw (each keeps the frame), the
batching's claim fold returns chunk B's claims, and the view behind it is the replay's. -/
theorem k9_replay {V : Type} {p : Where}
    {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)}
    (fs : List (S → Except String S))
    (Keep : S → S → Prop) (vw : S → V)
    (cl : ℕ × String → ℕ → S → List Cl) (eff : ℕ × String → ℕ → V → Option V)
    (hks : ∀ f ∈ fs, KeepStep Keep f)
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      RunFrame Keep vw run (cl o) (eff o))
    {sB sCut s t : S} {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (hkd : KeepStep Keep fun s => (drawAlone (Cl := Claim) atS p).decide s rs gs)
    (hk : Keep sB sCut) (hseg : segRun fs sCut = .ok s)
    (hb : (batch atS p (claimsInBy each bs order)).decide s rs gs = .ok t) :
    ∃ s₁ xs s₂, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ ∧
      claimsInBy each bs order s₁ = .ok (xs, s₂) ∧ Keep sB s₂ ∧
      replayIn cl eff sB order ([], vw s₁) = some (xs, vw s₂) := by
  obtain ⟨s₁, ⟨xs, s₂⟩, hd, hc⟩ := batch_split hb
  have hk1 := hkd sB s s₁ (keep_of_segment Keep fs hks sB sCut s hk hseg) hd
  obtain ⟨hk2, hrep⟩ := replay_in each bs Keep vw cl eff order hlaw hk1 hc
  exact ⟨s₁, xs, s₂, hd, hc, hk2, hrep⟩

/-- **Items 1–3 at one batching.** The claim point's shape is the stored constant, the claims'
skeletons are `skelIn G order ([], pl₀)`, the claims are chunk B's (`replayIn`), and the view behind
the claim fold is the replay's. -/
theorem k9_claimPoint {V : Type} {p : Where}
    {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)}
    (fg : List ((S → Except String S) × (ChainSh → Except String ChainSh)))
    (hl : ∀ x ∈ fg, ShLaw chainSh x.1 x.2)
    (Inv : S → Prop) (G : ℕ × String → SkRun ChainSh)
    (hskel : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLaw chainSh Inv run (G o))
    (Keep : S → S → Prop) (vw : S → V)
    (cl : ℕ × String → ℕ → S → List Cl) (eff : ℕ × String → ℕ → V → Option V)
    (hks : ∀ x ∈ fg, KeepStep Keep x.1)
    (hfr : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      RunFrame Keep vw run (cl o) (eff o))
    {sB sCut s t : S} {plCut pl₀ : ChainSh} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (hkd : KeepStep Keep fun s => (drawAlone (Cl := Claim) atS p).decide s rs gs)
    (hInv : ∀ s₁, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ → Inv s₁)
    (hcut : chainSh sCut = plCut) (hk : Keep sB sCut)
    (hpl : (segG (fg.map Prod.snd) plCut).bind (drawG p.rows) = .ok pl₀)
    (hseg : segRun (fg.map Prod.fst) sCut = .ok s)
    (hb : (batch atS p (claimsInBy each bs order)).decide s rs gs = .ok t) :
    ∃ s₁ xs s₂, claimsInBy each bs order s₁ = .ok (xs, s₂) ∧ chainSh s₁ = pl₀ ∧
      skelIn G order ([], pl₀) = some (xs.map skel, chainSh s₂) ∧
      replayIn cl eff sB order ([], vw s₁) = some (xs, vw s₂) := by
  obtain ⟨s₁, xs, s₂, hd, hc, hs, hsk⟩ :=
    skeleton_of_stored fg hl Inv G hskel hcut hpl hseg hInv hb
  obtain ⟨s₁', xs', s₂', hd', hc', -, hrep⟩ := k9_replay (fg.map Prod.fst) Keep vw cl eff
    (fun f hf => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
      exact hks x hx) hfr hkd hk hseg hb
  rw [hd] at hd'
  cases hd'
  rw [hc] at hc'
  cases hc'
  exact ⟨s₁, xs, s₂, hc, hs, hsk, hrep⟩

end FlashVerify.Lane.Batch.ClaimPlanShape
