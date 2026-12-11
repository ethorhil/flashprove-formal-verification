import FlashVerify.Serial.WholeCut
import Johnson.Desc.First.Batch.Place

/-!
# A ready-made cut relation for the first chain (4.4, on `WholeCut`)

Every first-chain chunk-kind row (-C) needs a `StateRelR` on the chain state whose `unique` pins
the state. This file gives it on `wholeSplit`: a **compact part** carried as the row's core cells,
**the rest in one side log** (20 cells, `RestCut`). `unique` is log injectivity
(`logRel_unique`, through `Ledger.LogStateFor.rel`). A row names only the core cells and
how they read (`absCore`); the log cells it passes through.

**Generic (any `Parting`).**
* `wholeRel_core`: the cells' core reads the state's touched part (`absCore x.1 = pt.get s`).
* **`wholeRel_frame`** (the transport duty): if `s'` has `s`'s rest, then `(c', x.2)` represents `s'`
  for any core cells `c'` that read `pt.get s'`. The log cells are copied, never opened.
* `Parting.withCarry`: the chain carry (`ChainCarry`, or any `K`) joins the compact part, for the arm
  state `S × K` (`ArmSeq`).
* `Lens`, `Parting.ofLens`: a lawful lens (three `rfl`s for a field lens `{s with f := a}`) gives a
  parting whose rest is the state with the lens's fields reset; `ofLens_other_set`: setting through
  the lens keeps the rest. A row whose chunk touches only some fields picks such a lens.

**The first chain (`First.S`, `First.S × ChainCarry`).**
* `firstCore s = (st, rowsOwed, failed, check, here)`: the statement, the record's fields (what
  `K9.recOf` reads: `owedOf` reads `rowsOwed`, `live` reads `here` and `check`) and the mark;
  `firstRest s = (book, roots, out, req)`: the tree book, the roots count, the links' result, the
  request words.
* `firstParting`, `firstArmParting` (with the carry); `recOf_of_core`: the record depends on the
  core alone.
* `firstRest_putLive`, `firstRest_putRec`, `firstRest_mark`: writing the live calls' state, the
  record (`K9.putRec`, so K9/K10's closing, `K9.closing = kind.lift recOf putRec`) or a mark keeps
  the rest.
* **`FirstBlockRel CoreCells absCore`** (state `First.S`, for `seqD`-style sequences) and
  **`FirstChainRel CoreCells absCore`** (state `First.S × ChainCarry`, for `ArmSeq`):
  `Ledger.LogStateFor`s; `.rel` is the `StateRelR`. Their cells: the core cells plus 20.
* `firstBlock_putRec`, `firstChain_putRec`: the transport at `putRec` (K10-C's `hT` shape).
* `FirstBlockViewRel` (section 4): `FirstBlockRel` with an optional authenticated view of the state
  in the core (generalizes lane/batch's `K10CoreView`); `blockView_iff`, `entry_of_view`.
-/

set_option autoImplicit false

namespace FlashVerify.Serial

open FlashVerify.Pilot
open FlashVerify.Contract
open VerifiableInference.Desc.First (S)

/-! ## 1. Generic: read and transport on `wholeLogState` -/

section Generic

variable {S' A R : Type} [Ser R] (CoreCells : TypeMap) [ProvableType CoreCells]
  (absCore : CoreCells (F P) → A) (pt : Parting S' A R)

/-- **The core cells read the touched part.** -/
theorem wholeRel_core {x : ProvablePair CoreCells RestCut (F P)} {s : S'}
    (h : (wholeLogState CoreCells absCore pt).rel.Rel x s) : absCore x.1 = pt.get s := by
  have h1 : (Sum.inl (pt.get s) : A ⊕ S') = Sum.inl (absCore x.1) := h.1
  exact (Sum.inl.inj h1).symm

/-- **The transport duty, done once**: a state with the same rest is represented by the same log
cells beside any core cells that read its touched part. -/
theorem wholeRel_frame {x : ProvablePair CoreCells RestCut (F P)} {s s' : S'}
    (h : (wholeLogState CoreCells absCore pt).rel.Rel x s) (hrest : pt.other s' = pt.other s)
    (c' : CoreCells (F P)) (hc : absCore c' = pt.get s') :
    (wholeLogState CoreCells absCore pt).rel.Rel (c', x.2) s' := by
  obtain ⟨hcl, htl⟩ := wholeSplit_frame pt hrest
  refine ⟨show (Sum.inl (pt.get s') : A ⊕ S') = Sum.inl (absCore c') by rw [hc], fun j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 j
  change (restView x.2).dig j = logDigest ((wholeSplit pt).closed s j) at h1
  change ((wholeSplit pt).closed s j).length = (restView x.2).cnt j at h2
  change (wholeSplit pt).tail s j = (restView x.2).tail j at h3
  change (restView x.2).dig j = logDigest ((wholeSplit pt).closed s' j) ∧
    ((wholeSplit pt).closed s' j).length = (restView x.2).cnt j ∧
    (wholeSplit pt).tail s' j = (restView x.2).tail j
  rw [hcl, htl]
  exact ⟨h1, h2, h3⟩

end Generic

/-- **The carry joins the compact part** (arm state `S × K`). -/
def Parting.withCarry {S' A R : Type} (K : Type) (pt : Parting S' A R) : Parting (S' × K) (A × K) R where
  get p := (pt.get p.1, p.2)
  other p := pt.other p.1
  inj p p' h h' := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (pt.inj _ _ h1 h') h2

/-- A lawful lens. For a field lens `get s := s.f`, `set s a := {s with f := a}` all three laws are
`rfl`. -/
structure Lens (S' A : Type) where
  get : S' → A
  set : S' → A → S'
  get_set : ∀ s a, get (set s a) = a
  set_get : ∀ s, set s (get s) = s
  set_set : ∀ s a b, set (set s a) b = set s b

/-- **A lens's parting**: the touched part is the lens's view; the rest is the state with the
view reset to `default`. -/
def Parting.ofLens {S' A : Type} [Inhabited A] (l : Lens S' A) : Parting S' A S' where
  get := l.get
  other s := l.set s default
  inj s s' h h' := by
    rw [← l.set_get s, ← l.set_get s', h, ← l.set_set s default, h', l.set_set]

/-- **Setting through the lens keeps the rest.** -/
theorem ofLens_other_set {S' A : Type} [Inhabited A] (l : Lens S' A) (s : S') (a : A) :
    (Parting.ofLens l).other (l.set s a) = (Parting.ofLens l).other s :=
  l.set_set s a default

/-! ## 2. The first chain's parting -/

/-- The compact part: the statement, the record's fields and the mark. -/
abbrev FirstCore :=
  OnBytes.Statement × Option ℕ × Option String × OnBytes.Model.ChainCheck ×
    VerifiableInference.Desc.First.Here

/-- The rest: the tree book, the roots count, the links' result, the request words. -/
abbrev FirstRest := OnBytes.TreeBook × ℕ × OnBytes.Proof.LinksResult × Array UInt32

def firstCore (s : S) : FirstCore := (s.st, s.rowsOwed, s.failed, s.check, s.here)

def firstRest (s : S) : FirstRest := (s.book, s.roots, s.out, s.req)

/-- **The first chain's parting.** -/
def firstParting : Parting S FirstCore FirstRest where
  get := firstCore
  other := firstRest
  inj s s' h h' := by
    rcases s with ⟨st, book, roots, ro, fl, ck, out, here, req⟩
    rcases s' with ⟨st', book', roots', ro', fl', ck', out', here', req'⟩
    simp only [firstCore, firstRest, Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    rfl

/-- **The arm's parting**: the carry joins the core. -/
def firstArmParting : Parting (S × ChainCarry) (FirstCore × ChainCarry) FirstRest :=
  firstParting.withCarry ChainCarry

/-- **The record depends on the core alone.** -/
theorem recOf_of_core {s s' : S} (h : firstCore s = firstCore s') :
    VerifiableInference.Desc.K9.recOf s = VerifiableInference.Desc.K9.recOf s' := by
  rcases s with ⟨st, book, roots, ro, fl, ck, out, here, req⟩
  rcases s' with ⟨st', book', roots', ro', fl', ck', out', here', req'⟩
  simp only [firstCore, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Writing the live calls' state keeps the rest. -/
theorem firstRest_putLive (s : S) (c : OnBytes.Model.ChainCheck) :
    firstRest (s.putLive c) = firstRest s := by
  unfold VerifiableInference.Desc.First.S.putLive
  split
  · unfold VerifiableInference.Desc.First.S.putLink
    split <;> (try split) <;> rfl
  · rfl

/-- **Writing the record keeps the rest** (so K9/K10's closing, `kind.lift recOf putRec`). -/
theorem firstRest_putRec (s : S) (r : VerifiableInference.Desc.First.Close.Rec) :
    firstRest (VerifiableInference.Desc.K9.putRec s r) = firstRest s :=
  firstRest_putLive s { s.live with frame := r.frame }

/-- A mark keeps the rest. -/
theorem firstRest_mark (s : S) (name : String) : firstRest (s.mark name) = firstRest s := by
  unfold VerifiableInference.Desc.First.S.mark
  split <;> rfl

/-! ## 3. The relations -/

/-- **The first chain's block-state cut** (state `First.S`): core cells for `firstCore`, the rest in
one log. -/
def FirstBlockRel (CoreCells : TypeMap) [ProvableType CoreCells]
    (absCore : CoreCells (F P) → FirstCore) : Ledger.LogStateFor S (FirstCore ⊕ S) 1 :=
  wholeLogState CoreCells absCore firstParting

/-- **The first chain's arm cut** (state `First.S × ChainCarry`): core cells for the core and the
carry, the rest in one log. -/
def FirstChainRel (CoreCells : TypeMap) [ProvableType CoreCells]
    (absCore : CoreCells (F P) → FirstCore × ChainCarry) :
    Ledger.LogStateFor (S × ChainCarry) ((FirstCore × ChainCarry) ⊕ (S × ChainCarry)) 1 :=
  wholeLogState CoreCells absCore firstArmParting

theorem firstBlockRel_size (CoreCells : TypeMap) [ProvableType CoreCells]
    (absCore : CoreCells (F P) → FirstCore) :
    ProvableType.size (FirstBlockRel CoreCells absCore).Cells = ProvableType.size CoreCells + 20 :=
  rfl

/-- **`unique`**, by log injectivity. -/
theorem firstChainRel_unique (CoreCells : TypeMap) [ProvableType CoreCells]
    (absCore : CoreCells (F P) → FirstCore × ChainCarry) (x) (p p' : S × ChainCarry)
    (h : (FirstChainRel CoreCells absCore).rel.Rel x p)
    (h' : (FirstChainRel CoreCells absCore).rel.Rel x p') : p = p' ∨ HashCollision :=
  (FirstChainRel CoreCells absCore).rel.unique x p p' h h'

/-- **Transport at `putRec`** (block state): the record written, the log cells copied. -/
theorem firstBlock_putRec (CoreCells : TypeMap) [ProvableType CoreCells]
    (absCore : CoreCells (F P) → FirstCore) {x} {s : S}
    (h : (FirstBlockRel CoreCells absCore).rel.Rel x s)
    (r : VerifiableInference.Desc.First.Close.Rec) (c' : CoreCells (F P))
    (hc : absCore c' = firstCore (VerifiableInference.Desc.K9.putRec s r)) :
    (FirstBlockRel CoreCells absCore).rel.Rel (c', x.2) (VerifiableInference.Desc.K9.putRec s r) :=
  wholeRel_frame CoreCells absCore firstParting h (firstRest_putRec s r) c' hc

/-- **Transport at `putRec`** (arm state; the carry moves with the core). -/
theorem firstChain_putRec (CoreCells : TypeMap) [ProvableType CoreCells]
    (absCore : CoreCells (F P) → FirstCore × ChainCarry) {x} {p : S × ChainCarry}
    (h : (FirstChainRel CoreCells absCore).rel.Rel x p)
    (r : VerifiableInference.Desc.First.Close.Rec) (k : ChainCarry) (c' : CoreCells (F P))
    (hc : absCore c' = (firstCore (VerifiableInference.Desc.K9.putRec p.1 r), k)) :
    (FirstChainRel CoreCells absCore).rel.Rel (c', x.2) (VerifiableInference.Desc.K9.putRec p.1 r, k) :=
  wholeRel_frame CoreCells absCore firstArmParting (s' := (VerifiableInference.Desc.K9.putRec p.1 r, k)) h
    (firstRest_putRec p.1 r) c' hc

/-! ## 4. An optional view in the block core

A chunk may want a derived view of the state (K10's shape view, or another) authenticated in the
cut beside the core, so its rows can read the view cells instead of computing the view. Appending
cells to `CoreCells` and ignoring them in `absCore` does **not** tie them to the state (the abstract
core of `FirstBlockRel` is fixed to `FirstCore`). `FirstBlockViewRel` enlarges the abstract core to
`FirstCore × Option V`: the core cells carry `(core cells, view cells)`, the abstract core reads
`(firstCore s, some (view s))` while `on` holds (`none` otherwise, so the view cells are scratch),
and the rest is `firstRest`, the same log as `FirstBlockRel`'s.

* `blockView_iff`: the view relation is exactly `FirstBlockRel` on (core cells, log cells) plus
  `on → absView v = view s`. So no extra log, and the old relation is recovered by `blockView_forget`.
* `blockView_core`, `blockView_tie`: the reads; `entry_of_view`: the producer's obligation (represent
  the state in `FirstBlockRel`, write the view); `blockView_off`: with `on` false any view cells do.
* `blockView_putRec`: transport at `K9.putRec`, to a relation with its own `on'`.
* `blockViewRel_size`: core + view + 20 cells.
-/

section View

variable (CC VC : TypeMap) [ProvableType CC] [ProvableType VC] {V : Type}
  (absCore : CC (F P) → FirstCore) (absView : VC (F P) → V) (view : S → V)

/-- The core cells followed by the view cells. -/
abbrev ViewCore : TypeMap := ProvablePair CC VC

/-- The parting with the view in the compact part (while `on`); the rest is `firstRest`. -/
def viewParting (on : Prop) [Decidable on] : Parting S (FirstCore × Option V) FirstRest where
  get s := (firstCore s, if on then some (view s) else none)
  other := firstRest
  inj s s' h hr := firstParting.inj s s' (congrArg Prod.fst h) hr

/-- The enlarged abstract core: the original reading and, while `on`, the view cells' reading. -/
def viewAbsCore (on : Prop) [Decidable on] (x : ViewCore CC VC (F P)) : FirstCore × Option V :=
  (absCore x.1, if on then some (absView x.2) else none)

/-- **The block cut with a view** in the core. -/
def FirstBlockViewRel (on : Prop) [Decidable on] :
    Ledger.LogStateFor S ((FirstCore × Option V) ⊕ S) 1 :=
  wholeLogState (ViewCore CC VC) (viewAbsCore CC VC absCore absView on) (viewParting view on)

/-- **Exactly `FirstBlockRel` plus the view's meaning.** -/
theorem blockView_iff (on : Prop) [Decidable on]
    {x : (FirstBlockViewRel CC VC absCore absView view on).Cells (F P)} {s : S} :
    (FirstBlockViewRel CC VC absCore absView view on).rel.Rel x s ↔
      (FirstBlockRel CC absCore).rel.Rel (x.1.1, x.2) s ∧ (on → absView x.1.2 = view s) := by
  constructor
  · intro h
    have hc := wholeRel_core (ViewCore CC VC) (viewAbsCore CC VC absCore absView on)
      (viewParting view on) h
    have hb : absCore x.1.1 = firstCore s := congrArg Prod.fst hc
    refine ⟨⟨?_, h.2⟩, ?_⟩
    · change Sum.inl (firstCore s) = Sum.inl (absCore x.1.1)
      rw [hb]
    · intro h0
      have hv := congrArg Prod.snd hc
      change (if on then some (absView x.1.2) else none) =
        (if on then some (view s) else none) at hv
      rw [if_pos h0, if_pos h0] at hv
      exact Option.some.inj hv
  · rintro ⟨hb, hv⟩
    have hc := wholeRel_core CC absCore firstParting hb
    refine ⟨?_, hb.2⟩
    change Sum.inl (firstCore s, if on then some (view s) else none) =
      Sum.inl (absCore x.1.1, if on then some (absView x.1.2) else none)
    rw [hc]
    by_cases h0 : on
    · rw [if_pos h0, if_pos h0, hv h0]
      all_goals rfl
    · rw [if_neg h0, if_neg h0]
      all_goals rfl

/-- The view relation refines `FirstBlockRel`. -/
theorem blockView_forget (on : Prop) [Decidable on]
    {x : (FirstBlockViewRel CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockViewRel CC VC absCore absView view on).rel.Rel x s) :
    (FirstBlockRel CC absCore).rel.Rel (x.1.1, x.2) s :=
  ((blockView_iff CC VC absCore absView view on).1 h).1

/-- The original core cells read `firstCore s`. -/
theorem blockView_core (on : Prop) [Decidable on]
    {x : (FirstBlockViewRel CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockViewRel CC VC absCore absView view on).rel.Rel x s) :
    absCore x.1.1 = firstCore s :=
  wholeRel_core CC absCore firstParting (blockView_forget CC VC absCore absView view on h)

/-- **The tie**: while `on`, the authenticated view cells read the state's view. -/
theorem blockView_tie (on : Prop) [Decidable on]
    {x : (FirstBlockViewRel CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockViewRel CC VC absCore absView view on).rel.Rel x s) (h0 : on) :
    absView x.1.2 = view s :=
  ((blockView_iff CC VC absCore absView view on).1 h).2 h0

/-- **The producer's entry obligation**: represent the state in `FirstBlockRel`, then write its view
(the view cells are in the cut digest). -/
theorem entry_of_view (on : Prop) [Decidable on]
    {x : (FirstBlockViewRel CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockRel CC absCore).rel.Rel (x.1.1, x.2) s) (hv : on → absView x.1.2 = view s) :
    (FirstBlockViewRel CC VC absCore absView view on).rel.Rel x s :=
  (blockView_iff CC VC absCore absView view on).2 ⟨h, hv⟩

/-- With `on` false the view cells are scratch: every `FirstBlockRel` representation extends. -/
theorem blockView_off (on : Prop) [Decidable on] (hoff : ¬on)
    {x : (FirstBlockViewRel CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockRel CC absCore).rel.Rel (x.1.1, x.2) s) :
    (FirstBlockViewRel CC VC absCore absView view on).rel.Rel x s :=
  entry_of_view CC VC absCore absView view on h (fun h0 => absurd h0 hoff)

/-- **Transport at `putRec`**: the record written, new core and view cells, the log cells copied.
The target has its own `on'`; its view duty is `hv`. -/
theorem blockView_putRec (on on' : Prop) [Decidable on] [Decidable on']
    {x : (FirstBlockViewRel CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockViewRel CC VC absCore absView view on).rel.Rel x s)
    (r : VerifiableInference.Desc.First.Close.Rec) (c' : CC (F P)) (v' : VC (F P))
    (hc : absCore c' = firstCore (VerifiableInference.Desc.K9.putRec s r))
    (hv : on' → absView v' = view (VerifiableInference.Desc.K9.putRec s r)) :
    (FirstBlockViewRel CC VC absCore absView view on').rel.Rel ((c', v'), x.2)
      (VerifiableInference.Desc.K9.putRec s r) :=
  entry_of_view CC VC absCore absView view on'
    (firstBlock_putRec CC absCore (blockView_forget CC VC absCore absView view on h) r c' hc) hv

theorem blockViewRel_size (on : Prop) [Decidable on] :
    ProvableType.size (FirstBlockViewRel CC VC absCore absView view on).Cells =
      ProvableType.size CC + ProvableType.size VC + 20 :=
  rfl

end View

end FlashVerify.Serial
