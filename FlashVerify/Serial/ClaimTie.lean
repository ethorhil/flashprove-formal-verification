import FlashVerify.Serial.ValueLawRel

/-!
# Value law r3: declared coins, the carried claim and `ClaimTie` (4.4, draft)

Δ format decided 13 Nov (lead; design `docs/reviews/fable52-delta-format.md` with the five
required changes). Note: `docs/lane-notes/value-law-r3-delta.md`.

* The chain-1 cut carries a witness `CutW` behind one handle (`withWitH`): the declared coins
  `declC` (blob 0, `declH`; type Batch's `DeclC`), BASE's running claim `T` (blob 1, `claimH`), the pinned data of the
  pending door rows (blob 2: θ, zk, zb, phi lengths) and the open link's positions and seeds (cell).
* **`ClaimTie`**: `T + pendingDoor s = claimRun declC h + ahead s h`, and every coin already drawn in the hist
  (closings' χ/ε/γ, K12 stages) or in the state (batch/switch θ) equals the declared one.
* The hist (Δ included) is a spec value: `ClaimRelW` asks for some hist with `FormTie` and
  `ClaimTie`; no blob pins it (the r2 `histWit` door blob is retired).
* Ψ, `claimRun`, `pendingDoor` and their laws are fields of the abstract `ClaimIface` (Batch's
  `Lane/Batch/ClaimPsi.lean` instantiates it). "Ψ depends only on the declared coins" (required
  change 4) is the premise structure `CoinsOnly`.

Step lemmas a chunk uses: `claimTie_lay` (add a row's Ψ to `T`), `claimTie_addAhead` /
`claimTie_layAhead` (Ψ added before its row is laid; the row laid later), `claimTie_layPend` (lay a door
row whose Ψ comes later), `claimTie_movePend`/`_movePendAll` (move a pending door term into `T`),
`claimTie_close`/`claimTie_stage` (coin drawn = `declC`; replaces `CoinBind`), `claimTie_sameCoins`,
`claimTie_base`/`_base_none` (BASE reads `T`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.ValueLaw

open FlashVerify.Pilot
open FlashVerify.Contract
open FlashVerify.Serial
open VerifiableInference.Desc.First (S)

/-! ## 0. Hist helpers -/

/-- A K12 stage is appended to the hist. -/
def Hist.pushStage {NL : Nat} {StageH : Type} (h : Hist NL StageH) (st : StageH) :
    Hist NL StageH :=
  { h with stages := h.stages ++ [st] }

/-- Hists with the same closed blobs read the same `closedAt`. -/
theorem Hist.closedAt_of_closed {NL : Nat} {StageH : Type} {h h' : Hist NL StageH}
    (e : h'.closed = h.closed) (n : Nat) : h'.closedAt n = h.closedAt n := by
  unfold Hist.closedAt
  rw [e]

/-! ## 1. The interface (Batch instantiates it) -/

/-- **The claim interface**: the declared coins (`DeclC` and its accessors: a complete list of
the coins acting on `c`), the pending door rows' pinned data (`Pend`), new rows (`Row`, `Lays`),
`claimRun d h` (BASE's claim if every coin still to come equals `d` and no more rows are laid),
`psi` (a row's share of it), `pendingDoor` (Ψ of door rows already in the state but not yet in
`T`), `ahead` (Ψ already in `T` of rows not yet laid in the state: K2's sample rows re-laid at
the next switch, K1-sent kept members; recipe rows, so a spec value), and the laws the step
lemmas use. -/
structure ClaimIface (Pl : Type) (NL : Nat) (StageH : Type) (ops : ValOps) where
  DeclC : Type
  chiAt : DeclC → Nat → OnBytes.E
  epsAt : DeclC → Nat → OnBytes.E
  gammaAt : DeclC → Nat → List OnBytes.E
  StageC : Type
  stageAt : DeclC → Nat → StageC
  stageCoins : StageH → StageC
  ThetaC : Type
  thetaAt : DeclC → Nat → ThetaC
  OtherOk : DeclC → S → Prop
  Pend : Type
  noPend : Pend
  Row : Type
  Lays : Hist NL StageH → Row → Hist NL StageH → Prop
  claimRun : Pl → DeclC → Hist NL StageH → ops.V
  psi : Pl → DeclC → Row → ops.V
  pendingDoor : Pl → DeclC → Pend → S → ops.V
  ahead : Pl → DeclC → S → Hist NL StageH → ops.V
  lay_adds : ∀ (pl : Pl) (d : DeclC) (h : Hist NL StageH) (r : Row) (h' : Hist NL StageH),
    Lays h r h' → claimRun pl d h' = ops.add (claimRun pl d h) (psi pl d r)
  lays_keep : ∀ (h : Hist NL StageH) (r : Row) (h' : Hist NL StageH), Lays h r h' →
    h'.closed = h.closed ∧ h'.stages = h.stages ∧ h'.cur.pos = h.cur.pos ∧
      h'.cur.seeds = h.cur.seeds
  pendingDoor_none : ∀ (pl : Pl) (d : DeclC) (s : S), pendingDoor pl d noPend s = ops.zero
  vadd_zero : ∀ a : ops.V, ops.add a ops.zero = a
  vadd_comm : ∀ a b : ops.V, ops.add a b = ops.add b a
  vadd_assoc : ∀ a b c : ops.V, ops.add (ops.add a b) c = ops.add a (ops.add b c)

section Iface

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}

/-- Two declarations with the same coins: χ/ε/γ of every closing, every stage's coins, every
link's batch/switch θ. -/
def SameCoins (I : ClaimIface Pl NL StageH ops) (d d' : I.DeclC) : Prop :=
  (∀ n, I.chiAt d n = I.chiAt d' n ∧ I.epsAt d n = I.epsAt d' n ∧ I.gammaAt d n = I.gammaAt d' n) ∧
    (∀ j, I.stageAt d j = I.stageAt d' j) ∧ (∀ n, I.thetaAt d n = I.thetaAt d' n)

/-- **Required change 4, as a premise structure**: Ψ, `claimRun`, `pendingDoor`, `ahead` and the
θ check depend on the declaration only through its coins (`SameCoins`). Batch proves it for its
instance. -/
structure CoinsOnly (I : ClaimIface Pl NL StageH ops) : Prop where
  psi_congr : ∀ (pl : Pl) (d d' : I.DeclC) (r : I.Row), SameCoins I d d' →
    I.psi pl d r = I.psi pl d' r
  run_congr : ∀ (pl : Pl) (d d' : I.DeclC) (h : Hist NL StageH), SameCoins I d d' →
    I.claimRun pl d h = I.claimRun pl d' h
  pend_congr : ∀ (pl : Pl) (d d' : I.DeclC) (p : I.Pend) (s : S), SameCoins I d d' →
    I.pendingDoor pl d p s = I.pendingDoor pl d' p s
  ahead_congr : ∀ (pl : Pl) (d d' : I.DeclC) (s : S) (h : Hist NL StageH), SameCoins I d d' →
    I.ahead pl d s h = I.ahead pl d' s h
  other_congr : ∀ (d d' : I.DeclC) (s : S), SameCoins I d d' → I.OtherOk d s → I.OtherOk d' s

/-- **The cut witness**: declared coins `declC`, BASE's running claim `T`, the pending door rows'
pinned data, the open link's positions and seeds. -/
structure CutW (I : ClaimIface Pl NL StageH ops) where
  declC : I.DeclC
  claim : ops.V
  pend : I.Pend
  cur : HistCell

/-- Every closed link's coins are the declared ones. -/
def LinkAgree (I : ClaimIface Pl NL StageH ops) (d : I.DeclC) (h : Hist NL StageH) : Prop :=
  ∀ n l, h.closedAt n = some l →
    l.chi = I.chiAt d n ∧ l.eps = I.epsAt d n ∧ l.gamma = I.gammaAt d n

/-- Every recorded stage's coins are the declared ones. -/
def StageAgree (I : ClaimIface Pl NL StageH ops) (d : I.DeclC) (h : Hist NL StageH) : Prop :=
  h.stages.map I.stageCoins = (List.range h.stages.length).map (I.stageAt d)

/-- **`ClaimTie`**: `T` plus the pending door term is the claim the hist gives with the declared
coins plus the ahead term, the coins drawn so far are the declared ones, and the open link's
positions and seeds are the pinned ones. -/
def ClaimTie (I : ClaimIface Pl NL StageH ops) (pl : Pl) (w : CutW I) (h : Hist NL StageH)
    (s : S) : Prop :=
  ops.add w.claim (I.pendingDoor pl w.declC w.pend s) =
      ops.add (I.claimRun pl w.declC h) (I.ahead pl w.declC s h) ∧
    LinkAgree I w.declC h ∧ StageAgree I w.declC h ∧ I.OtherOk w.declC s ∧
    (h.cur.pos, h.cur.seeds) = w.cur

/-- Closing link `n` with declared coins keeps `LinkAgree`. -/
theorem linkAgree_close (I : ClaimIface Pl NL StageH ops) {d : I.DeclC} {h : Hist NL StageH}
    (ha : LinkAgree I d h) (n : Fin NL) (l : LinkH) (hchi : l.chi = I.chiAt d n)
    (heps : l.eps = I.epsAt d n) (hgam : l.gamma = I.gammaAt d n) :
    LinkAgree I d (h.close n l) := by
  intro m l' hm
  by_cases e : m = n.val
  · subst e
    rw [Hist.closedAt_close_self] at hm
    cases hm
    exact ⟨hchi, heps, hgam⟩
  · rw [Hist.closedAt_close_ne h n l e] at hm
    exact ha m l' hm

/-- Appending a stage with declared coins keeps `StageAgree`. -/
theorem stageAgree_push (I : ClaimIface Pl NL StageH ops) {d : I.DeclC} {h : Hist NL StageH}
    (ha : StageAgree I d h) (st : StageH) (hco : I.stageCoins st = I.stageAt d h.stages.length) :
    StageAgree I d (h.pushStage st) := by
  have hr : List.range (h.stages.length + 1) = List.range h.stages.length ++ [h.stages.length] :=
    List.range_succ
  have ha' : h.stages.map I.stageCoins = (List.range h.stages.length).map (I.stageAt d) := ha
  show (h.stages ++ [st]).map I.stageCoins =
    (List.range (h.stages ++ [st]).length).map (I.stageAt d)
  rw [List.length_append, List.length_singleton, hr, List.map_append, List.map_append, ha',
    List.map_singleton, List.map_singleton, hco]

/-- The agreement and cell parts move to a hist with the same closed blobs and stages. -/
theorem linkAgree_of_closed (I : ClaimIface Pl NL StageH ops) {d : I.DeclC}
    {h h' : Hist NL StageH} (ha : LinkAgree I d h) (hcl : h'.closed = h.closed) :
    LinkAgree I d h' := by
  intro n l hn
  rw [Hist.closedAt_of_closed hcl n] at hn
  exact ha n l hn

theorem stageAgree_of_stages (I : ClaimIface Pl NL StageH ops) {d : I.DeclC}
    {h h' : Hist NL StageH} (ha : StageAgree I d h) (hst : h'.stages = h.stages) :
    StageAgree I d h' := by
  show h'.stages.map I.stageCoins = (List.range h'.stages.length).map (I.stageAt d)
  rw [hst]
  exact ha

/-- `(a + b) + c = (a + c) + b`. -/
theorem ClaimIface.vadd_right_comm (I : ClaimIface Pl NL StageH ops) (a b c : ops.V) :
    ops.add (ops.add a b) c = ops.add (ops.add a c) b := by
  rw [I.vadd_assoc a b c, I.vadd_comm b c, ← I.vadd_assoc a c b]

/-! ## 2. Step lemmas on `ClaimTie` -/

variable (I : ClaimIface Pl NL StageH ops) {pl : Pl}

/-- **Add a row's Ψ to `T`**: laying row `r` and adding `psi r` to the claim keeps the tie (the
ahead and pending terms unchanged). -/
theorem claimTie_lay {w : CutW I} {h h' : Hist NL StageH} {s s' : S} {r : I.Row}
    (ht : ClaimTie I pl w h s) (hl : I.Lays h r h')
    (hp : I.pendingDoor pl w.declC w.pend s' = I.pendingDoor pl w.declC w.pend s)
    (hA : I.ahead pl w.declC s' h' = I.ahead pl w.declC s h)
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl { w with claim := ops.add w.claim (I.psi pl w.declC r) } h' s' := by
  obtain ⟨he, hla, hsa, -, hc⟩ := ht
  obtain ⟨hcl, hst, hpos, hse⟩ := I.lays_keep h r h' hl
  refine ⟨?_, linkAgree_of_closed I hla hcl, stageAgree_of_stages I hsa hst, ho, ?_⟩
  · show ops.add (ops.add w.claim (I.psi pl w.declC r)) (I.pendingDoor pl w.declC w.pend s') =
      ops.add (I.claimRun pl w.declC h') (I.ahead pl w.declC s' h')
    rw [I.lay_adds pl w.declC h r h' hl, hp, hA, I.vadd_right_comm w.claim, he,
      I.vadd_right_comm (I.claimRun pl w.declC h)]
  · show (h'.cur.pos, h'.cur.seeds) = w.cur
    rw [hpos, hse]
    exact hc

/-- **Lay a door row whose Ψ is added later**: the row's Ψ joins the pending door term (new
pinned data `p'`); `T` is unchanged. -/
theorem claimTie_layPend {w : CutW I} {h h' : Hist NL StageH} {s s' : S} {r : I.Row}
    (ht : ClaimTie I pl w h s) (hl : I.Lays h r h') (p' : I.Pend)
    (hp : I.pendingDoor pl w.declC p' s' =
      ops.add (I.pendingDoor pl w.declC w.pend s) (I.psi pl w.declC r))
    (hA : I.ahead pl w.declC s' h' = I.ahead pl w.declC s h)
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl { w with pend := p' } h' s' := by
  obtain ⟨he, hla, hsa, -, hc⟩ := ht
  obtain ⟨hcl, hst, hpos, hse⟩ := I.lays_keep h r h' hl
  refine ⟨?_, linkAgree_of_closed I hla hcl, stageAgree_of_stages I hsa hst, ho, ?_⟩
  · show ops.add w.claim (I.pendingDoor pl w.declC p' s') =
      ops.add (I.claimRun pl w.declC h') (I.ahead pl w.declC s' h')
    rw [hp, I.lay_adds pl w.declC h r h' hl, hA, ← I.vadd_assoc, he,
      I.vadd_right_comm (I.claimRun pl w.declC h)]
  · show (h'.cur.pos, h'.cur.seeds) = w.cur
    rw [hpos, hse]
    exact hc

/-- **Move a pending door term `M` into `T`**: the pending term splits as `M` plus the new one
(pinned data `p'`, possibly a new state `s'`). -/
theorem claimTie_movePend {w : CutW I} {h : Hist NL StageH} {s s' : S}
    (ht : ClaimTie I pl w h s) (p' : I.Pend) (M : ops.V)
    (hsplit : I.pendingDoor pl w.declC w.pend s = ops.add M (I.pendingDoor pl w.declC p' s'))
    (hA : I.ahead pl w.declC s' h = I.ahead pl w.declC s h)
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl { w with claim := ops.add w.claim M, pend := p' } h s' := by
  obtain ⟨he, hla, hsa, -, hc⟩ := ht
  refine ⟨?_, hla, hsa, ho, hc⟩
  show ops.add (ops.add w.claim M) (I.pendingDoor pl w.declC p' s') =
    ops.add (I.claimRun pl w.declC h) (I.ahead pl w.declC s' h)
  rw [hA, I.vadd_assoc, ← hsplit]
  exact he

/-- **Move the whole pending door term into `T`**: nothing stays pending. -/
theorem claimTie_movePendAll {w : CutW I} {h : Hist NL StageH} {s s' : S}
    (ht : ClaimTie I pl w h s) (hA : I.ahead pl w.declC s' h = I.ahead pl w.declC s h)
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl { w with claim := ops.add w.claim (I.pendingDoor pl w.declC w.pend s), pend := I.noPend } h s' :=
  claimTie_movePend I ht I.noPend (I.pendingDoor pl w.declC w.pend s)
    (by rw [I.pendingDoor_none, I.vadd_zero]) hA ho

/-- **Add Ψ ahead** (Enc-SW's K2): `T` grows by `ψ`, the share of rows laid in the state only
later; the ahead term grows by the same `ψ`. The hist may change with the same closed blobs and
stages (e.g. K2's positions and seeds, new cell part `cur'`). -/
theorem claimTie_addAhead {w : CutW I} {h h' : Hist NL StageH} {s s' : S}
    (ht : ClaimTie I pl w h s) (ψ : ops.V) (cur' : HistCell)
    (hcl : h'.closed = h.closed) (hst : h'.stages = h.stages)
    (hcur : (h'.cur.pos, h'.cur.seeds) = cur')
    (hrun : I.claimRun pl w.declC h' = I.claimRun pl w.declC h)
    (hp : I.pendingDoor pl w.declC w.pend s' = I.pendingDoor pl w.declC w.pend s)
    (hA : I.ahead pl w.declC s' h' = ops.add (I.ahead pl w.declC s h) ψ)
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl { w with claim := ops.add w.claim ψ, cur := cur' } h' s' := by
  obtain ⟨he, hla, hsa, -, -⟩ := ht
  refine ⟨?_, linkAgree_of_closed I hla hcl, stageAgree_of_stages I hsa hst, ho, hcur⟩
  show ops.add (ops.add w.claim ψ) (I.pendingDoor pl w.declC w.pend s') =
    ops.add (I.claimRun pl w.declC h') (I.ahead pl w.declC s' h')
  rw [hp, hrun, hA, ← I.vadd_assoc, I.vadd_right_comm w.claim, he]

/-- **Lay a row that was ahead**: the row is laid (`Lays`, a spec step: recipe rows, no cells),
the ahead term shrinks by its Ψ, `T` is unchanged. -/
theorem claimTie_layAhead {w : CutW I} {h h' : Hist NL StageH} {s s' : S} {r : I.Row}
    (ht : ClaimTie I pl w h s) (hl : I.Lays h r h')
    (hp : I.pendingDoor pl w.declC w.pend s' = I.pendingDoor pl w.declC w.pend s)
    (hA : I.ahead pl w.declC s h = ops.add (I.ahead pl w.declC s' h') (I.psi pl w.declC r))
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl w h' s' := by
  obtain ⟨he, hla, hsa, -, hc⟩ := ht
  obtain ⟨hcl, hst, hpos, hse⟩ := I.lays_keep h r h' hl
  refine ⟨?_, linkAgree_of_closed I hla hcl, stageAgree_of_stages I hsa hst, ho, ?_⟩
  · rw [hp, he, hA, I.lay_adds pl w.declC h r h' hl, ← I.vadd_assoc,
      I.vadd_right_comm (I.claimRun pl w.declC h)]
  · show (h'.cur.pos, h'.cur.seeds) = w.cur
    rw [hpos, hse]
    exact hc

/-- **K10's closing: coins drawn = `declC`** (replaces `CoinBind`). The circuit checks the drawn
χ/ε/γ against `declC`; `hrun` is the instance's law that closing with the declared coins keeps
`claimRun`. The open link's cell part resets. -/
theorem claimTie_close {w : CutW I} {h : Hist NL StageH} {s s' : S}
    (ht : ClaimTie I pl w h s) (n : Fin NL) (l : LinkH)
    (hchi : l.chi = I.chiAt w.declC n) (heps : l.eps = I.epsAt w.declC n)
    (hgam : l.gamma = I.gammaAt w.declC n)
    (hrun : I.claimRun pl w.declC (h.close n l) = I.claimRun pl w.declC h)
    (hp : I.pendingDoor pl w.declC w.pend s' = I.pendingDoor pl w.declC w.pend s)
    (hA : I.ahead pl w.declC s' (h.close n l) = I.ahead pl w.declC s h)
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl { w with cur := (none, []) } (h.close n l) s' := by
  obtain ⟨he, hla, hsa, -, -⟩ := ht
  refine ⟨?_, linkAgree_close I hla n l hchi heps hgam, hsa, ho, rfl⟩
  show ops.add w.claim (I.pendingDoor pl w.declC w.pend s') =
    ops.add (I.claimRun pl w.declC (h.close n l)) (I.ahead pl w.declC s' (h.close n l))
  rw [hrun, hp, hA]
  exact he

/-- **A K12 stage: stage coins drawn = `declC`.** `hrun` is the instance's law that a stage with
the declared coins keeps `claimRun`. -/
theorem claimTie_stage {w : CutW I} {h : Hist NL StageH} {s s' : S}
    (ht : ClaimTie I pl w h s) (st : StageH)
    (hco : I.stageCoins st = I.stageAt w.declC h.stages.length)
    (hrun : I.claimRun pl w.declC (h.pushStage st) = I.claimRun pl w.declC h)
    (hp : I.pendingDoor pl w.declC w.pend s' = I.pendingDoor pl w.declC w.pend s)
    (hA : I.ahead pl w.declC s' (h.pushStage st) = I.ahead pl w.declC s h)
    (ho : I.OtherOk w.declC s') :
    ClaimTie I pl w (h.pushStage st) s' := by
  obtain ⟨he, hla, hsa, -, hc⟩ := ht
  refine ⟨?_, linkAgree_of_closed I hla (h' := h.pushStage st) rfl,
    stageAgree_push I hsa st hco, ho, hc⟩
  rw [hrun, hp, hA]
  exact he

/-- **Only the coins matter** (`CoinsOnly`): the tie moves to any declaration with the same
coins. -/
theorem claimTie_sameCoins (hC : CoinsOnly I) {w : CutW I} {h : Hist NL StageH} {s : S}
    (ht : ClaimTie I pl w h s) (d' : I.DeclC) (hsc : SameCoins I w.declC d') :
    ClaimTie I pl { w with declC := d' } h s := by
  obtain ⟨he, hla, hsa, ho, hc⟩ := ht
  refine ⟨?_, ?_, ?_, hC.other_congr w.declC d' s hsc ho, hc⟩
  · show ops.add w.claim (I.pendingDoor pl d' w.pend s) =
      ops.add (I.claimRun pl d' h) (I.ahead pl d' s h)
    rw [← hC.pend_congr pl w.declC d' w.pend s hsc, ← hC.run_congr pl w.declC d' h hsc,
      ← hC.ahead_congr pl w.declC d' s h hsc]
    exact he
  · intro n l hn
    obtain ⟨a, b, c⟩ := hla n l hn
    obtain ⟨a', b', c'⟩ := hsc.1 n
    exact ⟨a.trans a', b.trans b', c.trans c'⟩
  · have e : I.stageAt w.declC = I.stageAt d' := funext hsc.2.1
    show h.stages.map I.stageCoins = (List.range h.stages.length).map (I.stageAt d')
    rw [← e]
    exact hsa

/-- **BASE reads `T`**: with nothing pending and nothing ahead, `T` is the claim the hist gives. -/
theorem claimTie_base {w : CutW I} {h : Hist NL StageH} {s : S} (ht : ClaimTie I pl w h s)
    (hp : I.pendingDoor pl w.declC w.pend s = ops.zero)
    (hA : I.ahead pl w.declC s h = ops.zero) :
    w.claim = I.claimRun pl w.declC h := by
  have he := ht.1
  rw [hp, hA, I.vadd_zero, I.vadd_zero] at he
  exact he

/-- `claimTie_base` with the empty pending data. -/
theorem claimTie_base_none {w : CutW I} {h : Hist NL StageH} {s : S} (ht : ClaimTie I pl w h s)
    (hn : w.pend = I.noPend) (hA : I.ahead pl w.declC s h = ops.zero) :
    w.claim = I.claimRun pl w.declC h :=
  claimTie_base I ht (by rw [hn, I.pendingDoor_none]) hA

/-- A closed link's coins are the declared ones. -/
theorem claimTie_link_coins {w : CutW I} {h : Hist NL StageH} {s : S} (ht : ClaimTie I pl w h s)
    {n : Nat} {l : LinkH} (hn : h.closedAt n = some l) :
    l.chi = I.chiAt w.declC n ∧ l.eps = I.epsAt w.declC n ∧ l.gamma = I.gammaAt w.declC n :=
  ht.2.1 n l hn

end Iface

/-! ## 3. The cut witness's split -/

section Wit

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}

/-- **The cut witness's encoders** (parameters), each one to one. -/
structure CutEnc (I : ClaimIface Pl NL StageH ops) where
  declC : I.DeclC → ByteArray
  declC_inj : Function.Injective declC
  claim : ops.V → ByteArray
  claim_inj : Function.Injective claim
  pend : I.Pend → ByteArray
  pend_inj : Function.Injective pend

/-- Blob 0: `declC` (`declH`); blob 1: `T` (`claimH`); blob 2: the pending door data. -/
def cutBlob {I : ClaimIface Pl NL StageH ops} (en : CutEnc I) (w : CutW I) (i : Fin 3) :
    ByteArray :=
  if i.val = 0 then en.declC w.declC else if i.val = 1 then en.claim w.claim else en.pend w.pend

/-- **`cutWit`**: the cut witness's three blobs and its cell part (positions, seeds). -/
def cutWit {I : ClaimIface Pl NL StageH ops} (en : CutEnc I) : WitSplit (CutW I) 3 HistCell where
  blob := cutBlob en
  cell w := w.cur
  inj w w' hb hc := by
    have h0 : w.declC = w'.declC := en.declC_inj (by
      have e := congrFun hb ⟨0, by omega⟩
      simpa [cutBlob] using e)
    have h1 : w.claim = w'.claim := en.claim_inj (by
      have e := congrFun hb ⟨1, by omega⟩
      simpa [cutBlob] using e)
    have h2 : w.pend = w'.pend := en.pend_inj (by
      have e := congrFun hb ⟨2, by omega⟩
      simpa [cutBlob] using e)
    have h3 : w.cur = w'.cur := hc
    obtain ⟨d, c, p, u⟩ := w
    obtain ⟨d', c', p', u'⟩ := w'
    simp only at h0 h1 h2 h3
    subst h0 h1 h2 h3
    rfl

end Wit

/-! ## 4. The relation `ClaimRelW` (sibling of `FirstRelW`) -/

section Rel

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)
  (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop)
  (H : CutHashI) (hH : H.InStatement)
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)
  (I : ClaimIface Pl NL StageH ops)
  {k : Nat} {Wc : Type} (ws : WitSplit (CutW I) k Wc) (cb : Wc → ByteArray)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)

/-- **The r3 `Rel`**: the core cells and the rest's log cells represent the erased view, the
state satisfies `InvF`, and one handle pins a cut witness (`declC`, `T`, pending data, cell part)
for which some hist ties every stored form (`FormTie`) and the claim (`ClaimTie`). -/
def ClaimRelW : StateRelR S ErasedEq :=
  (wholeRelE CC absCore firstPartingE (InvF ShapeOk RowsValid)).withWitH H hH ws
    cb HC absH (fun s w => ∃ h, FormTie formVals Pt pl h s ∧ ClaimTie I pl w h s)

/-- `ClaimRelW` unfolded. -/
theorem claimRelW_rel_iff
    {x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S} :
    (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s ↔
      (wholeRelE CC absCore firstPartingE (InvF ShapeOk RowsValid)).Rel x.1 s ∧
        ∃ w, (∃ h, FormTie formVals Pt pl h s ∧ ClaimTie I pl w h s) ∧
          absH x.2 = ws.handleC H cb w :=
  Iff.rfl

/-- Two states behind the same cells are equal after erasing, or a `HashCollision`. -/
theorem claimRelW_unique
    (x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P))
    {s s' : S}
    (h : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s)
    (h' : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s') :
    ErasedEq s s' ∨ HashCollision :=
  (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).unique x s s' h h'

/-- The core cells read the erased core. -/
theorem claimRelW_core
    {x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S}
    (h : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s) :
    absCore x.1.1 = firstCore (eraseForms s) :=
  wholeRelE_core CC absCore firstPartingE (InvF ShapeOk RowsValid) h.1

/-- The represented state satisfies `InvF`. -/
theorem claimRelW_inv
    {x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S}
    (h : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s) :
    InvF ShapeOk RowsValid s :=
  h.1.2

/-- **`claimRelW_read`**: a consumer holding the blob handles `hd` (`declH`, `claimH`, pending)
and the cell part `wc` behind the one handle gets a cut witness they pin, with a hist that ties
the state, or a `HashCollision`. -/
theorem claimRelW_read (hcb : Function.Injective cb)
    {x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S}
    (h : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s)
    {hd : Fin k → ByteArray} (hsz : ∀ i, (hd i).size = 32)
    {wc : Wc} (hx : absH x.2 = H.hash (Fmt.cat (List.ofFn hd) ++ cb wc)) :
    (∃ w, (∃ hi, FormTie formVals Pt pl hi s ∧ ClaimTie I pl w hi s) ∧ ws.Pins H hd wc w) ∨
      HashCollision :=
  StateRelR.withWitH_read _ H hH ws cb hcb HC absH
    (fun s w => ∃ hi, FormTie formVals Pt pl hi s ∧ ClaimTie I pl w hi s) h hsz hx

/-- **`claimRelW_step`**: a step that keeps the rest, writes core cells `c'` for the new erased
core, re-establishes `InvF`, and gives a cut witness `w` with a hist `hi` that ties the new state,
behind new cells `y`. -/
theorem claimRelW_step
    {x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S}
    (h : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s)
    (s' : S) (hrest : firstRest s' = firstRest s)
    (c' : CC (F P)) (hc : absCore c' = firstCore (eraseForms s'))
    (hI : InvF ShapeOk RowsValid s') (w : CutW I) (hi : Hist NL StageH)
    (ht : FormTie formVals Pt pl hi s') (hct : ClaimTie I pl w hi s')
    (y : HC (F P)) (hy : absH y = ws.handleC H cb w) :
    (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel
      ((c', x.1.2), y) s' :=
  ⟨wholeRelE_frame CC absCore firstPartingE (InvF ShapeOk RowsValid) s' h.1 hrest c' hc hI,
    w, ⟨hi, ht, hct⟩, hy⟩

/-- **The step with the cut witness unchanged**: the witness cells carry over. -/
theorem claimRelW_step_id
    {x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S}
    (h : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s)
    (s' : S) (hrest : firstRest s' = firstRest s)
    (c' : CC (F P)) (hc : absCore c' = firstCore (eraseForms s'))
    (hI : InvF ShapeOk RowsValid s')
    (hT : ∀ w hi, FormTie formVals Pt pl hi s → ClaimTie I pl w hi s →
      ∃ hi', FormTie formVals Pt pl hi' s' ∧ ClaimTie I pl w hi' s') :
    (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel
      ((c', x.1.2), x.2) s' := by
  have h0 := h
  obtain ⟨-, w, ⟨hi, ht, hct⟩, hx⟩ := h0
  obtain ⟨hi', ht', hct'⟩ := hT w hi ht hct
  exact claimRelW_step CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH h s'
    hrest c' hc hI w hi' ht' hct' x.2 hx

/-- **The step with the cut witness moved by `f`, opened**: a consumer holding the blob handles
`hd` and the cell part `wc`, and a move `f` that changes only the blobs in `T` (to `nb`) and
sends `wc` to `wc'`, writes the new cells `y` from `hd` with the changed handles replaced. The
ties move along `f` (`hT`; the hist may change). -/
theorem claimRelW_step_open (hcb : Function.Injective cb)
    {x : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S}
    (h : (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s)
    {hd : Fin k → ByteArray} (hsz : ∀ i, (hd i).size = 32) {wc : Wc}
    (hx : absH x.2 = H.hash (Fmt.cat (List.ofFn hd) ++ cb wc))
    (s' : S) (hrest : firstRest s' = firstRest s)
    (c' : CC (F P)) (hc : absCore c' = firstCore (eraseForms s'))
    (hI : InvF ShapeOk RowsValid s') (f : CutW I → CutW I)
    (hT : ∀ w hi, FormTie formVals Pt pl hi s → ClaimTie I pl w hi s →
      ∃ hi', FormTie formVals Pt pl hi' s' ∧ ClaimTie I pl (f w) hi' s')
    (T : Fin k → Prop) [DecidablePred T] (nb : Fin k → ByteArray) (wc' : Wc)
    (hmove : ∀ w, (∀ i, ¬ T i → ws.blob (f w) i = ws.blob w i) ∧
      (∀ i, T i → ws.blob (f w) i = nb i))
    (hcell : ∀ w, ws.cell w = wc → ws.cell (f w) = wc')
    (y : HC (F P))
    (hy : absH y = H.hash (Fmt.cat (List.ofFn fun i => if T i then H.hash (nb i) else hd i) ++
      cb wc')) :
    (ClaimRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel
      ((c', x.1.2), y) s' ∨ HashCollision := by
  rcases claimRelW_read CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH hcb h
      hsz hx with ⟨w, ⟨hi, ht, hct⟩, hp⟩ | c
  · obtain ⟨hi', ht', hct'⟩ := hT w hi ht hct
    refine Or.inl (claimRelW_step CC absCore ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH
      h s' hrest c' hc hI (f w) hi' ht' hct' y ?_)
    rw [hy, WitSplit.handleC_move H ws cb hp T (hmove w).1]
    have e1 : (fun i => if T i then H.hash (ws.blob (f w) i) else hd i) =
        fun i => if T i then H.hash (nb i) else hd i := by
      funext i
      by_cases hTi : T i
      · rw [if_pos hTi, if_pos hTi, (hmove w).2 i hTi]
      · rw [if_neg hTi, if_neg hTi]
    rw [e1, hcell w hp.1]
  · exact Or.inr c

end Rel

end FlashVerify.Serial.ValueLaw
