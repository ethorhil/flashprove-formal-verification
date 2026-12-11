import FlashVerify.Serial.WholeRelH

/-!
# `relF`'s lemmas on `firstRelH` (Front 4.4 (4), rulings 214 and 218, step (1), 15 Nov 2026)

**UNWIRED.** Nothing cites this file yet. Its intended FIRST CALLER is Lookup's door chunk C
(`Lane/Lookup/K8CutD.lean`, whose `DoorExit.old` carries chunk D's relation, built on
`K10Chunk.relF = (Serial.FirstBlockRel CC absCore).rel`); Batch's chunk D (`Lane/Batch/K10CoreView.lean`,
`K9Carry.lean`, `K9CarrySteps.lean`) comes after it, once Batch resumes. Until one of them cites these lemmas
in place of the `FirstBlockRel` ones, the file is proved, not wired.

What it is: the generic lemmas a consumer of `relF` uses, restated on `firstRelH`
(`Serial/WholeRelH.lean`: the first chain's core behind ONE handle, on the erased view, a
`StateRelR S ErasedEq`). The relF lemma each one replaces:

* `firstRelH_core_eq`, `firstRelH_read`: for `wholeRel_core` (`absCore x.1 = firstCore s`). A handle
  cannot be decoded, so the read is: a core with the same handle IS the erased core, or a
  `HashCollision`; or, holding the `k` blob handles and the cell part, `Pins` of the erased core, or a
  `HashCollision`. The collision disjunct belongs in the step's `StepOK` / `ExitOK`, which already have it.
* `firstRelH_inv`: the state's `Inv` (no relF counterpart; `Inv` is a parameter of `firstRelH`).
* `firstRelH_unique`: for `relF.unique` (`ErasedEq s s' ∨ HashCollision`, not `s = s'`).
* `firstRelH_frame`: for `wholeRel_frame` (rest kept, new handle of the new erased core, and `Inv s'`).
* `firstRelH_frame_move`: `firstRelH_frame` with the new handle built from the old opened handles by
  `ValueLaw.WitSplit.handleC_move` (only the blobs in `T` re-hashed).
* `firstRelH_putRec`: for `firstBlock_putRec` (the record write `K9.putRec` keeps the rest,
  `firstRest_putRec`).
* `PutRecErasedCore g`, `firstRelH_putRec_fn`: the writer's form of `firstRelH_putRec`, under a NAMED
  HYPOTHESIS (below).

**Owed elsewhere, NOT proved here: the erasure-congruence obligation** (UNOWNED; sizing note
`front44-4-relf-bridge.md`, ruling 214). A consumer's step must have its effect on `firstCore ∘ eraseForms`
fixed by the erased core, the rest and the witness, and must keep `Inv`. Here it appears only as
`PutRecErasedCore g` (putRec's erased core is `g` of the old erased core and the record), taken as a
hypothesis by `firstRelH_putRec_fn`; `firstRelH_putRec` and `firstRelH_frame` instead leave the new handle
(`hc`) and `Inv s'` to the caller. An erased analogue of `recOf_of_core` is also owed and not stated.

**Layer and limits.** This is the relation layer. `firstRelH` is up to `ErasedEq`, and `ChunkVm.Kind`
takes `StateRelR Q.σ` (E = `Eq`), so a Kind cannot take these relations until step (2) of ruling 218
widens Kind's binder (a shared file, not this one). No arm-state (`S × ChainCarry`) version: `firstRelH`
is on `S` only, so `firstChain_putRec` has no counterpart here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial

open FlashVerify.Pilot
open FlashVerify.Contract
open VerifiableInference.Desc.First (S)

section Block

variable {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement} {k : ℕ} {Wc : Type}
  {cs : WitSplit FirstCore k Wc} {cb : Wc → ByteArray} {hcb : Function.Injective cb}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}

/-- **A core with the same handle is the erased core**, or a `HashCollision` (for `wholeRel_core`). -/
theorem firstRelH_core_eq {x : ProvablePair HC RestCut (F P)} {s : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s) {a : FirstCore}
    (ha : absH x.1 = cs.handleC H cb a) : firstCore (eraseForms s) = a ∨ HashCollision :=
  wholeRelH_core_eq (pt := ValueLaw.firstPartingE) (Inv := Inv) (H := H) (hH := hH) (cs := cs)
    (cb := cb) (hcb := hcb) (HC := HC) (absH := absH) h ha

/-- **Opening the handle** (for `wholeRel_core`): blob handles `hd` and a cell part `wc` hashing to the
handle cells pin the erased core, or a `HashCollision`. -/
theorem firstRelH_read {x : ProvablePair HC RestCut (F P)} {s : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s) {hd : Fin k → ByteArray} {wc : Wc}
    (hsz : ∀ i : Fin k, (hd i).size = 32)
    (hx : absH x.1 = H.hash (Fmt.cat (List.ofFn hd) ++ cb wc)) :
    cs.Pins H hd wc (firstCore (eraseForms s)) ∨ HashCollision :=
  wholeRelH_read (pt := ValueLaw.firstPartingE) (Inv := Inv) (H := H) (hH := hH) (cs := cs)
    (cb := cb) (hcb := hcb) (HC := HC) (absH := absH) h hsz hx

/-- The represented state satisfies `Inv`. -/
theorem firstRelH_inv {x : ProvablePair HC RestCut (F P)} {s : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s) : Inv s :=
  wholeRelH_inv (pt := ValueLaw.firstPartingE) (Inv := Inv) (H := H) (hH := hH) (cs := cs)
    (cb := cb) (hcb := hcb) (HC := HC) (absH := absH) h

/-- **The law** (for `relF.unique`): two states behind the same cells are erased-equal, or a
`HashCollision`. -/
theorem firstRelH_unique (x : ProvablePair HC RestCut (F P)) {s s' : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s)
    (h' : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s') : ErasedEq s s' ∨ HashCollision :=
  wholeRelH_unique (pt := ValueLaw.firstPartingE) (Inv := Inv) (H := H) (hH := hH) (cs := cs)
    (cb := cb) (hcb := hcb) (HC := HC) (absH := absH) x h h'

/-- **The transport duty** (for `wholeRel_frame`): if `s'` has `s`'s rest and `Inv`, the log cells
copied beside handle cells holding the handle of `s'`'s erased core represent `s'`. -/
theorem firstRelH_frame {x : ProvablePair HC RestCut (F P)} {s s' : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s) (hrest : firstRest s' = firstRest s)
    (c' : HC (F P)) (hc : absH c' = cs.handleC H cb (firstCore (eraseForms s'))) (hI : Inv s') :
    (firstRelH Inv H hH cs cb hcb HC absH).Rel (c', x.2) s' :=
  wholeRelH_frame (pt := ValueLaw.firstPartingE) (Inv := Inv) (H := H) (hH := hH) (cs := cs)
    (cb := cb) (hcb := hcb) (HC := HC) (absH := absH) s' h hrest c' hc hI

/-- **The transport with a moved handle**: from the opened handles `hd` of `s`'s erased core, a new core
that changes only the blobs in `T` gets the handle with those blobs re-hashed. -/
theorem firstRelH_frame_move {x : ProvablePair HC RestCut (F P)} {s s' : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s) (hrest : firstRest s' = firstRest s)
    {hd : Fin k → ByteArray} {wc : Wc} (hp : cs.Pins H hd wc (firstCore (eraseForms s)))
    (T : Fin k → Prop) [DecidablePred T]
    (hT : ∀ i : Fin k, ¬ T i →
      cs.blob (firstCore (eraseForms s')) i = cs.blob (firstCore (eraseForms s)) i)
    (c' : HC (F P))
    (hc : absH c' = H.hash (Fmt.cat (List.ofFn fun i =>
      if T i then H.hash (cs.blob (firstCore (eraseForms s')) i) else hd i) ++
        cb (cs.cell (firstCore (eraseForms s')))))
    (hI : Inv s') :
    (firstRelH Inv H hH cs cb hcb HC absH).Rel (c', x.2) s' :=
  firstRelH_frame h hrest c' (hc.trans (ValueLaw.WitSplit.handleC_move H cs cb hp T hT).symm) hI

/-- **Transport at `putRec`** (for `firstBlock_putRec`): the record written, the log cells copied, the
handle of the new erased core and `Inv` supplied by the writer. -/
theorem firstRelH_putRec {x : ProvablePair HC RestCut (F P)} {s : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s)
    (r : VerifiableInference.Desc.First.Close.Rec) (c' : HC (F P))
    (hc : absH c' =
      cs.handleC H cb (firstCore (eraseForms (VerifiableInference.Desc.K9.putRec s r))))
    (hI : Inv (VerifiableInference.Desc.K9.putRec s r)) :
    (firstRelH Inv H hH cs cb hcb HC absH).Rel (c', x.2) (VerifiableInference.Desc.K9.putRec s r) :=
  firstRelH_frame h (firstRest_putRec s r) c' hc hI

end Block

/-- **NAMED HYPOTHESIS, the putRec instance of the erasure-congruence obligation (owed elsewhere,
UNOWNED; not proved here):** the erased core after writing the record `r` is `g` of the erased core before
and `r`. A writer that computes `g` in-circuit can then write the new handle from the opened old core. -/
def PutRecErasedCore
    (g : FirstCore → VerifiableInference.Desc.First.Close.Rec → FirstCore) : Prop :=
  ∀ (s : S) (r : VerifiableInference.Desc.First.Close.Rec),
    firstCore (eraseForms (VerifiableInference.Desc.K9.putRec s r)) = g (firstCore (eraseForms s)) r

section BlockFn

variable {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement} {k : ℕ} {Wc : Type}
  {cs : WitSplit FirstCore k Wc} {cb : Wc → ByteArray} {hcb : Function.Injective cb}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}

/-- **`firstRelH_putRec` in the writer's form, under `PutRecErasedCore g`** (a hypothesis): the new
handle cells hold the handle of `g` applied to the old erased core. -/
theorem firstRelH_putRec_fn
    {g : FirstCore → VerifiableInference.Desc.First.Close.Rec → FirstCore} (hg : PutRecErasedCore g)
    {x : ProvablePair HC RestCut (F P)} {s : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s)
    (r : VerifiableInference.Desc.First.Close.Rec) (c' : HC (F P))
    (hc : absH c' = cs.handleC H cb (g (firstCore (eraseForms s)) r))
    (hI : Inv (VerifiableInference.Desc.K9.putRec s r)) :
    (firstRelH Inv H hH cs cb hcb HC absH).Rel (c', x.2) (VerifiableInference.Desc.K9.putRec s r) :=
  firstRelH_putRec h r c' (by rw [hg s r]; exact hc) hI

end BlockFn

end FlashVerify.Serial
