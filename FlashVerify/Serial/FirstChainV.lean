import FlashVerify.Serial.FirstChainRel
import Johnson.Desc.First.Shape.Single
import OnBytes.Slice.BlkProxOrder
import OnBytes.Model.HideLaws

/-!
# The first chain's cut up to the form view (4.4, contract.md section 18)

A stored form's raw entries (`Form.tensors`/`entries`) are never materialized in cells: a chunk
carries a **view** of each form. So the cells cannot pin the raw state, and the first chain's
relations are taken **up to `SEquiv fv`**: states equal everywhere except that each stored form is
replaced by its view `fv c`. `unique` then gives `SEquiv fv`, not `=` (`StateRelR S (SEquiv fv)`).

**The form view is a parameter** `fv : OnBytes.Form → W`, so the lane that owns the view picks it.
* The stock view `formV c = (formSh c, fun j => gl.val (c.entry j))`; `FormView c c'` is equality of
  the two parts, which is Prox's current `SameDeltaView` (`Lane/Prox/K12CoeffIndep.lean`:
  `K12Shape.shape` is `Shape.formSh`, `SameDeltaValue` is the values' equality); `formV_eq_iff`.
* Contract 18's correction (omitted tensors read as zero) is a coarser view `g ∘ formV`:
  **`SEquiv.coarsen`** turns `SEquiv formV` into `SEquiv (g ∘ formV)` (via `coreMap`,
  `firstCoreV_comp`).

**Where forms are stored** (the scope of the view): the Statement's rows (`Row.forms[*].c`, in each
group's open rows and each oracle's `sampleRows`) and the finish's open `GroupRow` (`row.c`,
`row.kept[*].c`, `Here.fin`). Every other field is compared exactly. A chunk part that stores a
form elsewhere extends `hereErase`/`hereVals`.
* `stErase`/`stVals fv`, `hereErase`/`hereVals fv`: each stored form erased (set to the empty
  form), its view listed.
* **`FirstCoreV W`**, **`firstCoreV fv s`**: `firstCore s` with the Statement and the mark so viewed.
* **`SEquiv fv s s'`**: `firstCoreV fv s = firstCoreV fv s' ∧ firstRest s = firstRest s'` (an
  equivalence: `SEquiv.refl/symm/trans`, `SEquiv.of_eq`). `SEquivC fv` on `S × ChainCarry` (carry
  equal).
* **`StoreOrderAll s`**: every stored form is in order (`OnBytes.Slice.ProxRun.OrderForm`, Prox's
  `StoreOrder`); a conjunct of every `Rel` below (`Form.fits` needs it; chunks re-establish it).

**The relations** (all by `Serial.wholeRelE`, the cut on the view `(get s, other s)` pulled back):
* `firstPartingV fv : Parting S (FirstCoreV W) FirstRest (SEquiv fv)` (`inj` is `SEquiv`'s
  definition).
* **`FirstBlockRelV fv CC absCore : StateRelR S (SEquiv fv)`** (`absCore : CC (F P) → FirstCoreV W`);
  **`FirstChainRelV fv CC absCore : StateRelR (S × ChainCarry) (SEquivC fv)`**;
  **`FirstBlockViewRelV fv CC VC absCore absView view on`** (the optional view, as
  `FirstBlockViewRel`).
* Generic: `wholeRelE_core`, **`wholeRelE_frame`** (rest unchanged, `Inv` re-established → the log
  cells carry over); `Parting.withCarryE`.
* `firstBlockV_core`, `firstBlockV_order`, **`firstBlockV_putRec`**, `firstChainV_putRec`
  (K10-C's `hT` up to the view: the new core cells read `firstCoreV fv (putRec s r)` and the
  order is re-established); `blockViewV_iff`, `entry_of_viewV`, `blockViewV_tie`,
  `blockViewV_putRec`; sizes (core + 20, core + view + 20).
-/

set_option autoImplicit false

namespace FlashVerify.Serial

open FlashVerify.Pilot
open FlashVerify.Contract
open VerifiableInference.Desc.First (S)

/-! ## 1. Generic: the cut up to an equivalence -/

section Generic

variable {S' A R : Type} [Ser R] (CoreCells : TypeMap) [ProvableType CoreCells]
  (absCore : CoreCells (F P) → A) {E : S' → S' → Prop} (pt : Parting S' A R E) (Inv : S' → Prop)

/-- The core cells read the touched part. -/
theorem wholeRelE_core {x : ProvablePair CoreCells RestCut (F P)} {s : S'}
    (h : (wholeRelE CoreCells absCore pt Inv).Rel x s) : absCore x.1 = pt.get s :=
  wholeRel_core CoreCells absCore (Parting.onView A R) h.1

/-- The represented state satisfies the invariant. -/
theorem wholeRelE_inv {x : ProvablePair CoreCells RestCut (F P)} {s : S'}
    (h : (wholeRelE CoreCells absCore pt Inv).Rel x s) : Inv s :=
  h.2

/-- **The transport duty up to `E`**: a state with the same rest and the invariant is represented by
the same log cells beside any core cells that read its touched part. -/
theorem wholeRelE_frame {x : ProvablePair CoreCells RestCut (F P)} {s : S'} (s' : S')
    (h : (wholeRelE CoreCells absCore pt Inv).Rel x s) (hrest : pt.other s' = pt.other s)
    (c' : CoreCells (F P)) (hc : absCore c' = pt.get s') (hI : Inv s') :
    (wholeRelE CoreCells absCore pt Inv).Rel (c', x.2) s' :=
  ⟨wholeRel_frame CoreCells absCore (Parting.onView A R) (s' := pt.view s') h.1 hrest c' hc, hI⟩

end Generic

/-- **The carry joins the compact part**, up to `E` on the state and equality on the carry. -/
def Parting.withCarryE {S' A R : Type} {E : S' → S' → Prop} (K : Type) (pt : Parting S' A R E) :
    Parting (S' × K) (A × K) R (fun p p' => E p.1 p'.1 ∧ p.2 = p'.2) where
  get p := (pt.get p.1, p.2)
  other p := pt.other p.1
  inj p p' h h' :=
    ⟨pt.inj _ _ (congrArg (fun q : A × K => q.1) h) h', congrArg (fun q : A × K => q.2) h⟩

/-! ## 2. The form view -/

/-- The stock form view: a form's shape and its entry values. -/
abbrev FormV := VerifiableInference.Desc.First.Shape.FormSh × (ℕ → Cb.Gl.E)

/-- The values of a form's entries. -/
def formVals (c : OnBytes.Form) : ℕ → Cb.Gl.E := fun j => OnBytes.Model.Reading.gl.val (c.entry j)

def formV (c : OnBytes.Form) : FormV := (VerifiableInference.Desc.First.Shape.formSh c, formVals c)

/-- **Two forms with one stock view**: one shape, one value at every entry. This is Prox's
`SameDeltaView` (`K12Shape.shape c = K12Shape.shape c' ∧ SameDeltaValue c c'`) unfolded. -/
def FormView (c c' : OnBytes.Form) : Prop :=
  VerifiableInference.Desc.First.Shape.formSh c = VerifiableInference.Desc.First.Shape.formSh c' ∧
    ∀ j, OnBytes.Model.Reading.gl.val (c.entry j) = OnBytes.Model.Reading.gl.val (c'.entry j)

theorem formV_eq_iff {c c' : OnBytes.Form} : formV c = formV c' ↔ FormView c c' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun j => congrFun (congrArg Prod.snd h) j⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 (funext h2)

/-! ## 3. The stored forms, erased and listed through a view `fv` -/

section Erase

variable {W : Type} (fv : OnBytes.Form → W)

/-- A row with its forms erased (each `c` set to the empty form). -/
def rowErase (r : OnBytes.Row) : OnBytes.Row :=
  { r with forms := r.forms.map fun m => { m with c := default } }

/-- A row's forms' views. -/
def rowVals (r : OnBytes.Row) : List W := r.forms.toList.map fun m => fv m.c

def oracleErase (o : OnBytes.Oracle) : OnBytes.Oracle :=
  { o with sampleRows := o.sampleRows.map rowErase }

def groupErase (g : OnBytes.Group) : OnBytes.Group := { g with rows := g.rows.map rowErase }

/-- The Statement with every stored form erased. -/
def stErase (st : OnBytes.Statement) : OnBytes.Statement :=
  { st with oracles := st.oracles.map oracleErase, groups := st.groups.map groupErase }

/-- The views of the Statement's stored forms: per oracle its sample rows', per group its open
rows'. -/
abbrev StVals (W : Type) := List (List (List W)) × List (List (List W))

def stVals (st : OnBytes.Statement) : StVals W :=
  (st.oracles.toList.map fun o => o.sampleRows.toList.map (rowVals fv),
    st.groups.toList.map fun g => g.rows.toList.map (rowVals fv))

/-- A group row with its forms erased. -/
def groupRowErase (r : OnBytes.GroupRow) : OnBytes.GroupRow :=
  { r with c := default, kept := r.kept.map fun k => { k with c := default } }

def groupRowVals (r : OnBytes.GroupRow) : W × List W :=
  (fv r.c, r.kept.toList.map fun k => fv k.c)

/-- The mark with the finish's open group row erased. -/
def hereErase : VerifiableInference.Desc.First.Here → VerifiableInference.Desc.First.Here
  | .fin a => .fin { a with row := groupRowErase a.row }
  | h => h

def hereVals : VerifiableInference.Desc.First.Here → Option (W × List W)
  | .fin a => some (groupRowVals fv a.row)
  | _ => none

/-! ## 4. The core up to the view, `SEquiv`, `StoreOrderAll` -/

/-- **The compact part up to the form view**: `firstCore`'s fields, with the Statement and the mark
as (forms erased, forms' views). -/
abbrev FirstCoreV (W : Type) :=
  (OnBytes.Statement × StVals W) × Option ℕ × Option String × OnBytes.Model.ChainCheck ×
    (VerifiableInference.Desc.First.Here × Option (W × List W))

def firstCoreV (s : S) : FirstCoreV W :=
  ((stErase s.st, stVals fv s.st), s.rowsOwed, s.failed, s.check, (hereErase s.here, hereVals fv s.here))

/-- **States equal up to the form view `fv`** (contract.md section 18): equal everywhere except
that each stored form is replaced by its view. -/
def SEquiv (s s' : S) : Prop := firstCoreV fv s = firstCoreV fv s' ∧ firstRest s = firstRest s'

theorem SEquiv.refl (s : S) : SEquiv fv s s := ⟨rfl, rfl⟩

theorem SEquiv.of_eq {s s' : S} (h : s = s') : SEquiv fv s s' := by
  subst h
  exact SEquiv.refl fv _

theorem SEquiv.symm {s s' : S} (h : SEquiv fv s s') : SEquiv fv s' s := ⟨h.1.symm, h.2.symm⟩

theorem SEquiv.trans {s s' s'' : S} (h : SEquiv fv s s') (h' : SEquiv fv s' s'') : SEquiv fv s s'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- A core seen through a coarser view: apply `g` to every listed view. -/
def coreMap {W' : Type} (g : W' → W) : FirstCoreV W' → FirstCoreV W
  | ((st, (a, b)), ro, f, ch, (h, hv)) =>
    ((st, (a.map (List.map (List.map g)), b.map (List.map (List.map g)))), ro, f, ch,
      (h, hv.map fun p => (g p.1, p.2.map g)))

theorem firstCoreV_comp {W' : Type} (fv' : OnBytes.Form → W') (g : W' → W) (s : S) :
    firstCoreV (fun c => g (fv' c)) s = coreMap g (firstCoreV fv' s) := by
  unfold firstCoreV coreMap stVals rowVals
  simp only [List.map_map, Function.comp_def]
  cases s.here <;> simp [hereVals, groupRowVals, List.map_map, Function.comp_def]

/-- **A coarser view gives a coarser equivalence**: if `fv` factors through `fv'`, `SEquiv fv'`
implies `SEquiv fv`. (So `SEquiv formV` implies `SEquiv fv` for every view computed from shape and
values, e.g. one that reads omitted tensors as zero.) -/
theorem SEquiv.coarsen {W' : Type} (fv' : OnBytes.Form → W') (g : W' → W)
    (hg : ∀ c, fv c = g (fv' c)) {s s' : S} (h : SEquiv fv' s s') : SEquiv fv s s' := by
  have hf : fv = fun c => g (fv' c) := funext hg
  subst hf
  refine ⟨?_, h.2⟩
  rw [firstCoreV_comp fv' g s, firstCoreV_comp fv' g s', h.1]

/-- On the arm state: `SEquiv` on the chain state, the carry equal. -/
def SEquivC (p p' : S × ChainCarry) : Prop := SEquiv fv p.1 p'.1 ∧ p.2 = p'.2

end Erase

/-- Every form of a row is in order. -/
def rowOrder (r : OnBytes.Row) : Prop := ∀ m ∈ r.forms.toList, OnBytes.Slice.ProxRun.OrderForm m.c

/-- **Every stored form is in order** (Prox's `StoreOrder` at each stored form). -/
def StoreOrderAll (s : S) : Prop :=
  (∀ o ∈ s.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, rowOrder r) ∧
    (∀ g ∈ s.st.groups.toList, ∀ r ∈ g.rows.toList, rowOrder r) ∧
    (∀ a, s.here = .fin a →
      OnBytes.Slice.ProxRun.OrderForm a.row.c ∧
        ∀ k ∈ a.row.kept.toList, OnBytes.Slice.ProxRun.OrderForm k.c)

/-! ## 5. The partings and the relations -/

section Rel

variable {W : Type} (fv : OnBytes.Form → W)

/-- **The first chain's parting up to the view.** -/
def firstPartingV : Parting S (FirstCoreV W) FirstRest (SEquiv fv) where
  get := firstCoreV fv
  other := firstRest
  inj _ _ h h' := ⟨h, h'⟩

variable (CC : TypeMap) [ProvableType CC]

/-- **The block cut up to the view** (state `First.S`): core cells for `firstCoreV fv`, the rest in
one log, every stored form in order. -/
def FirstBlockRelV (absCore : CC (F P) → FirstCoreV W) : StateRelR S (SEquiv fv) :=
  wholeRelE CC absCore (firstPartingV fv) StoreOrderAll

/-- **The arm cut up to the view** (state `First.S × ChainCarry`). -/
def FirstChainRelV (absCore : CC (F P) → FirstCoreV W × ChainCarry) :
    StateRelR (S × ChainCarry) (SEquivC fv) :=
  wholeRelE CC absCore ((firstPartingV fv).withCarryE ChainCarry) fun p => StoreOrderAll p.1

theorem firstBlockRelV_size (absCore : CC (F P) → FirstCoreV W) :
    ProvableType.size (FirstBlockRelV fv CC absCore).Cells = ProvableType.size CC + 20 :=
  rfl

theorem firstChainRelV_size (absCore : CC (F P) → FirstCoreV W × ChainCarry) :
    ProvableType.size (FirstChainRelV fv CC absCore).Cells = ProvableType.size CC + 20 :=
  rfl

theorem firstBlockV_core (absCore : CC (F P) → FirstCoreV W) {x} {s : S}
    (h : (FirstBlockRelV fv CC absCore).Rel x s) : absCore x.1 = firstCoreV fv s :=
  wholeRelE_core CC absCore (firstPartingV fv) StoreOrderAll h

theorem firstBlockV_order (absCore : CC (F P) → FirstCoreV W) {x} {s : S}
    (h : (FirstBlockRelV fv CC absCore).Rel x s) : StoreOrderAll s :=
  h.2

/-- **`unique`**: two states behind one cell state are `SEquiv fv`, or a collision. -/
theorem firstBlockRelV_unique (absCore : CC (F P) → FirstCoreV W) (x) (s s' : S)
    (h : (FirstBlockRelV fv CC absCore).Rel x s) (h' : (FirstBlockRelV fv CC absCore).Rel x s') :
    SEquiv fv s s' ∨ HashCollision :=
  (FirstBlockRelV fv CC absCore).unique x s s' h h'

/-- **Transport at `putRec`** up to the view (block state): the new core cells read the written
state's view, its stored forms are in order; the log cells are copied. -/
theorem firstBlockV_putRec (absCore : CC (F P) → FirstCoreV W) {x} {s : S}
    (h : (FirstBlockRelV fv CC absCore).Rel x s) (r : VerifiableInference.Desc.First.Close.Rec)
    (c' : CC (F P)) (hc : absCore c' = firstCoreV fv (VerifiableInference.Desc.K9.putRec s r))
    (hI : StoreOrderAll (VerifiableInference.Desc.K9.putRec s r)) :
    (FirstBlockRelV fv CC absCore).Rel (c', x.2) (VerifiableInference.Desc.K9.putRec s r) :=
  wholeRelE_frame CC absCore (firstPartingV fv) StoreOrderAll _ h (firstRest_putRec s r) c' hc hI

/-- **Transport at `putRec`** up to the view (arm state; the carry moves with the core). -/
theorem firstChainV_putRec (absCore : CC (F P) → FirstCoreV W × ChainCarry) {x}
    {p : S × ChainCarry} (h : (FirstChainRelV fv CC absCore).Rel x p)
    (r : VerifiableInference.Desc.First.Close.Rec) (k : ChainCarry) (c' : CC (F P))
    (hc : absCore c' = (firstCoreV fv (VerifiableInference.Desc.K9.putRec p.1 r), k))
    (hI : StoreOrderAll (VerifiableInference.Desc.K9.putRec p.1 r)) :
    (FirstChainRelV fv CC absCore).Rel (c', x.2) (VerifiableInference.Desc.K9.putRec p.1 r, k) :=
  wholeRelE_frame CC absCore ((firstPartingV fv).withCarryE ChainCarry) (fun p => StoreOrderAll p.1)
    (VerifiableInference.Desc.K9.putRec p.1 r, k) h (firstRest_putRec p.1 r) c' hc hI

end Rel

/-! ## 6. The optional view in the block core, up to `SEquiv` -/

section View

variable {W : Type} (fv : OnBytes.Form → W) (CC VC : TypeMap) [ProvableType CC] [ProvableType VC]
  {V : Type} (absCore : CC (F P) → FirstCoreV W) (absView : VC (F P) → V) (view : S → V)

/-- The parting with the view in the compact part (while `on`), up to `SEquiv fv`. -/
def viewPartingV (on : Prop) [Decidable on] :
    Parting S (FirstCoreV W × Option V) FirstRest (SEquiv fv) where
  get s := (firstCoreV fv s, if on then some (view s) else none)
  other := firstRest
  inj _ _ h hr := ⟨congrArg Prod.fst h, hr⟩

def viewAbsCoreV (on : Prop) [Decidable on] (x : ViewCore CC VC (F P)) : FirstCoreV W × Option V :=
  (absCore x.1, if on then some (absView x.2) else none)

/-- **The block cut with a view, up to `SEquiv fv`.** -/
def FirstBlockViewRelV (on : Prop) [Decidable on] : StateRelR S (SEquiv fv) :=
  wholeRelE (ViewCore CC VC) (viewAbsCoreV CC VC absCore absView on) (viewPartingV fv view on)
    StoreOrderAll

/-- **Exactly `FirstBlockRelV` plus the view's meaning.** -/
theorem blockViewV_iff (on : Prop) [Decidable on]
    {x : (FirstBlockViewRelV fv CC VC absCore absView view on).Cells (F P)} {s : S} :
    (FirstBlockViewRelV fv CC VC absCore absView view on).Rel x s ↔
      (FirstBlockRelV fv CC absCore).Rel (x.1.1, x.2) s ∧ (on → absView x.1.2 = view s) := by
  constructor
  · rintro ⟨h, hI⟩
    have hc : viewAbsCoreV CC VC absCore absView on x.1 =
        (firstCoreV fv s, if on then some (view s) else none) :=
      wholeRel_core (ViewCore CC VC) (viewAbsCoreV CC VC absCore absView on)
        (Parting.onView _ _) h
    have hb : absCore x.1.1 = firstCoreV fv s := congrArg Prod.fst hc
    refine ⟨⟨⟨?_, h.2⟩, hI⟩, ?_⟩
    · change Sum.inl (firstCoreV fv s) = Sum.inl (absCore x.1.1)
      rw [hb]
    · intro h0
      have hv := congrArg Prod.snd hc
      change (if on then some (absView x.1.2) else none) =
        (if on then some (view s) else none) at hv
      rw [if_pos h0, if_pos h0] at hv
      exact Option.some.inj hv
  · rintro ⟨⟨hb, hI⟩, hv⟩
    have hc : absCore x.1.1 = firstCoreV fv s :=
      wholeRel_core CC absCore (Parting.onView _ _) hb
    refine ⟨⟨?_, hb.2⟩, hI⟩
    change Sum.inl (firstCoreV fv s, if on then some (view s) else none) =
      Sum.inl (absCore x.1.1, if on then some (absView x.1.2) else none)
    rw [hc]
    by_cases h0 : on
    · rw [if_pos h0, if_pos h0, hv h0]
    · rw [if_neg h0, if_neg h0]

theorem blockViewV_forget (on : Prop) [Decidable on]
    {x : (FirstBlockViewRelV fv CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockViewRelV fv CC VC absCore absView view on).Rel x s) :
    (FirstBlockRelV fv CC absCore).Rel (x.1.1, x.2) s :=
  ((blockViewV_iff fv CC VC absCore absView view on).1 h).1

/-- **The tie**: while `on`, the authenticated view cells read the state's view. -/
theorem blockViewV_tie (on : Prop) [Decidable on]
    {x : (FirstBlockViewRelV fv CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockViewRelV fv CC VC absCore absView view on).Rel x s) (h0 : on) :
    absView x.1.2 = view s :=
  ((blockViewV_iff fv CC VC absCore absView view on).1 h).2 h0

/-- **The producer's entry obligation.** -/
theorem entry_of_viewV (on : Prop) [Decidable on]
    {x : (FirstBlockViewRelV fv CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockRelV fv CC absCore).Rel (x.1.1, x.2) s) (hv : on → absView x.1.2 = view s) :
    (FirstBlockViewRelV fv CC VC absCore absView view on).Rel x s :=
  (blockViewV_iff fv CC VC absCore absView view on).2 ⟨h, hv⟩

/-- **Transport at `putRec`**, to a relation with its own `on'`. -/
theorem blockViewV_putRec (on on' : Prop) [Decidable on] [Decidable on']
    {x : (FirstBlockViewRelV fv CC VC absCore absView view on).Cells (F P)} {s : S}
    (h : (FirstBlockViewRelV fv CC VC absCore absView view on).Rel x s)
    (r : VerifiableInference.Desc.First.Close.Rec) (c' : CC (F P)) (v' : VC (F P))
    (hc : absCore c' = firstCoreV fv (VerifiableInference.Desc.K9.putRec s r))
    (hI : StoreOrderAll (VerifiableInference.Desc.K9.putRec s r))
    (hv : on' → absView v' = view (VerifiableInference.Desc.K9.putRec s r)) :
    (FirstBlockViewRelV fv CC VC absCore absView view on').Rel ((c', v'), x.2)
      (VerifiableInference.Desc.K9.putRec s r) :=
  entry_of_viewV fv CC VC absCore absView view on'
    (firstBlockV_putRec fv CC absCore (blockViewV_forget fv CC VC absCore absView view on h) r c' hc hI)
    hv

theorem blockViewRelV_size (on : Prop) [Decidable on] :
    ProvableType.size (FirstBlockViewRelV fv CC VC absCore absView view on).Cells =
      ProvableType.size CC + ProvableType.size VC + 20 :=
  rfl

end View

end FlashVerify.Serial
