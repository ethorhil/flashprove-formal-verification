import FlashVerify.Serial.ValueLawRel

/-!
# A core behind one handle: `wholeRelH` (Front 4.4, ruling 126, 15 Nov 2026)

Design and the options it was chosen from: `docs/lane-notes/abscore-cell-binding.md` (option B). The
first chain's core (`FirstCore`, which holds the whole per-commitment `Statement`) cannot be decoded
from cells of fixed width; `StateRelR.Rel` is a relation, so it need not be: the cells hold ONE handle
of the core's blobs (`WitSplit.handleC`, the hist's r2b pattern, `Contract/BlobW.lean`), beside the
rest's log (as in `wholeRelE`, `Serial/WholeCut.lean`).

* **`wholeRelH`**: `StateRelR S' E`; cells `HC` (the handle) and `RestCut` (20 cells). `Rel x s`: the
  rest's log represents `pt.other s`, `absH x.1 = cs.handleC H cb (pt.get s)`, and `Inv s`. **`unique`**
  (`E s s' ∨ HashCollision`): the log's own law, then `handleC_unique`, then `pt.inj`. The only failure
  is a collision.
* **`wholeRelH_core`** (the handle reads the core), **`wholeRelH_core_eq`** (a core with the same handle
  IS the core, or a `HashCollision`), **`wholeRelH_read`** (a consumer holding the `k` blob handles and
  the cell part gets `Pins` of the core, or a `HashCollision`), `wholeRelH_inv`, `wholeRelH_unique`,
  **`wholeRelH_frame`** (the transport duty: same rest, a new handle of the new core, `Inv`). A writer
  that changes only some blobs builds the new handle with `ValueLaw.WitSplit.handleC_move`.
* **`firstRelH`**: the first chain's instance on the erased view (`ValueLaw.firstPartingE`, up to
  `ErasedEq`).

**ADDITIVE** (ruling 126): `FirstRelW` (a frozen §19.4 name) is NOT re-based on this; a consumer that
needs the handle form uses `wholeRelH`/`firstRelH` directly. `HC`/`absH` are parameters (as in
`FirstRelW`). **The chosen `HC` (rulings 250/251) is one `Digest32` (32 byte cells, like `RunCtxH` and `HistCut`):
`CoreHCut` at the one split `firstSplit`, with `firstRelHS` = `firstRelH` there, in Composition (3)'s
`Serial/FirstSplit.lean` (branch `composition/firstrelh-rebase`, NOT on main as of 15 Nov ~19:30).** Nothing
in this file depends on the choice. ~~the intended `HC` is the 8-cell digest (4 `Word`s, like `RestCut.dig`), so a
chunk that leaves the core alone copies 8 cells~~ (STRUCK, superseded by ruling 250). The handle placement must
agree with the Front run stack seat's `RunCtxH` in the same cut.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial

open FlashVerify.Pilot
open FlashVerify.Contract

section Generic

variable {S' A R : Type} [Ser R] {E : S' → S' → Prop} (pt : Parting S' A R E) (Inv : S' → Prop)
  (H : CutHashI) (hH : H.InStatement) {k : ℕ} {Wc : Type} (cs : WitSplit A k Wc)
  (cb : Wc → ByteArray) (hcb : Function.Injective cb)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)

/-- **The core behind one handle**: the rest's log represents the rest, the handle cells hold the
core's one handle, and the state satisfies `Inv`. -/
def wholeRelH : StateRelR S' E where
  Cells := ProvablePair HC RestCut
  Rel x s := (wholeLogState HC (fun _ => ()) (Parting.onView Unit R)).rel.Rel x ((), pt.other s) ∧
    absH x.1 = cs.handleC H cb (pt.get s) ∧ Inv s
  unique x s s' h h' := by
    rcases (wholeLogState HC (fun _ => ()) (Parting.onView Unit R)).rel.unique x _ _ h.1 h'.1
      with he | c
    · rcases cs.handleC_unique H hH cb hcb (h.2.1.symm.trans h'.2.1) with hg | c
      · exact Or.inl (pt.inj s s' hg (congrArg Prod.snd he))
      · exact Or.inr c
    · exact Or.inr c

variable {pt Inv H hH cs cb hcb HC absH}

/-- **The handle reads the core.** -/
theorem wholeRelH_core {x : ProvablePair HC RestCut (F P)} {s : S'}
    (h : (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel x s) :
    absH x.1 = cs.handleC H cb (pt.get s) :=
  h.2.1

/-- **A core with the same handle is the core**, or a `HashCollision`. -/
theorem wholeRelH_core_eq {x : ProvablePair HC RestCut (F P)} {s : S'}
    (h : (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel x s) {a : A}
    (ha : absH x.1 = cs.handleC H cb a) : pt.get s = a ∨ HashCollision :=
  cs.handleC_unique H hH cb hcb (h.2.1.symm.trans ha)

/-- The represented state satisfies the invariant. -/
theorem wholeRelH_inv {x : ProvablePair HC RestCut (F P)} {s : S'}
    (h : (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel x s) : Inv s :=
  h.2.2

/-- **Opening the handle**: blob handles `hd` (32 bytes each) and a cell part `wc` hashing to the
handle cells pin the core, or a `HashCollision`. -/
theorem wholeRelH_read {x : ProvablePair HC RestCut (F P)} {s : S'}
    (h : (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel x s) {hd : Fin k → ByteArray} {wc : Wc}
    (hsz : ∀ i, (hd i).size = 32) (hx : absH x.1 = H.hash (Fmt.cat (List.ofFn hd) ++ cb wc)) :
    cs.Pins H hd wc (pt.get s) ∨ HashCollision := by
  rcases cs.handleC_open H cb hcb hsz (hx.symm.trans h.2.1) with p | c
  · exact Or.inl p
  · exact Or.inr (hH c)

/-- **`wholeRelH`'s law**: two states behind the same cells are equal up to `E`, or a
`HashCollision`. -/
theorem wholeRelH_unique (x : ProvablePair HC RestCut (F P)) {s s' : S'}
    (h : (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel x s)
    (h' : (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel x s') : E s s' ∨ HashCollision :=
  (wholeRelH pt Inv H hH cs cb hcb HC absH).unique x s s' h h'

/-- **The transport duty**: a state with the same rest and the invariant is represented by the same
log cells beside handle cells holding its core's handle. -/
theorem wholeRelH_frame {x : ProvablePair HC RestCut (F P)} {s : S'} (s' : S')
    (h : (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel x s) (hrest : pt.other s' = pt.other s)
    (c' : HC (F P)) (hc : absH c' = cs.handleC H cb (pt.get s')) (hI : Inv s') :
    (wholeRelH pt Inv H hH cs cb hcb HC absH).Rel (c', x.2) s' :=
  ⟨wholeRel_frame HC (fun _ => ()) (Parting.onView Unit R) (s := ((), pt.other s))
    (s' := ((), pt.other s')) h.1 hrest c' rfl, hc, hI⟩

end Generic

/-! ## The first chain -/

section First

open VerifiableInference.Desc.First (S)

variable (Inv : S → Prop) (H : CutHashI) (hH : H.InStatement) {k : ℕ} {Wc : Type}
  (cs : WitSplit FirstCore k Wc) (cb : Wc → ByteArray) (hcb : Function.Injective cb)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)

/-- **The first chain's core behind one handle**, on the erased view (`ErasedEq`). -/
def firstRelH : StateRelR S ErasedEq :=
  wholeRelH ValueLaw.firstPartingE Inv H hH cs cb hcb HC absH

/-- The handle reads the erased core. -/
theorem firstRelH_core {x : ProvablePair HC RestCut (F P)} {s : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s) :
    absH x.1 = cs.handleC H cb (firstCore (eraseForms s)) :=
  h.2.1

end First

end FlashVerify.Serial
