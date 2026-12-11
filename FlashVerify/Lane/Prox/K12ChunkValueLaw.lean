import FlashVerify.Lane.Prox.K12ChunkViewSound
import FlashVerify.Lane.Prox.K12CoeffIndep
import FlashVerify.Lane.Prox.K12PlanBounds
import FlashVerify.Serial.ValueLawRel
import FlashVerify.Contract.ArmCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-! K12-C on contract 18 r2b (the value law), on 4.4's main files.

The K12 chunk relation (`relE`, E = `stateEquiv ErasedEq12`):
* **E = erased equality** (`ErasedEq12`): equal after `erase12`, which erases every stored form of
  a K12 record with 4.4's erasers (`Serial.stErase` on statement paths 1–2, `groupRowErase` /
  `eraseSingle` on the carried claim in `pass`); the RC-1 carry is compared exactly.
* **Rel** = `baseRel` (the erased record behind one record handle `RB.handle`, Contract `BlobFor`;
  K12-CI's `Inv`; RC-1's `CarryCut`) `.withWitH` (Contract `BlobW`) one hist handle
  `ws.handleC` over a hist that the **tie** allows (every stored form's `formVals` are its slot's
  value under the hist).

The hist/tie part is generic (`HistLaw`): chain 1's instance `chain1Law` uses 4.4's
`ValueLaw.Hist NL StageH`, `valueOf`, `ValOps` and (intended) `histWit en`; K12 inside chain 3 uses
`unitLaw` (`Hist := Unit`, as 4.4's `NoFormsLaw`). Prox owns `StageH`, `Pos12`, `Slot12` and the
stage recursion `claimV`/`keptV` (first proposal: fold = `lowV`, switch = `choiceV`, kept =
`scaleV foldKeptFactor`).

Gaps against 4.4's main files (written down, not patched; `docs/lane-notes/K12-C.md`):
* `ValOps` has no switch operation: `K12Ops.choiceV` is a Prox-side parameter.
* `FirstRelW`/`FormTie`/`slotOf` are on `First.S`; K12's cuts are `T12` records inside `atFinish`
  and the carried claim (`pass`) has no `FSlot`. Until 4.4's generic `Serial/ValueLawG.lean` lands,
  K12 keeps a local slot/erase view (`SlotView`, generic `FormTie`) with K12 as the instance
  `k12View` (slots `Slot12`: `chain FSlot`, or the carried claim with `toFSlot = none`); the
  statement slots agree with 4.4's `slotOf` (`stSlot_eq_slotOf`).
* Which closing's carried row is K12's input claim (`K12Ops.entry`) is not in 4.4's API.
* No canonical bytes for `HistCell` on main: the hist's cell bytes `cb` are a parameter.

To reach the equality-only MS-1 interface the relation is quotiented by `EV12` (erased equality,
same form positions, same form values): `Rel` is closed under it on the domain, and `unique` holds
up to it (`relV`). That quotient is internal; the exported theorem is `ChunkSpecR` of `relE`. No
retired name (`SEquiv`, `FirstCoreV`, `SameDeltaView` as E) is used. -/
namespace FlashVerify.Lane.Prox.K12ChunkValueLaw

open FlashVerify.Contract FlashVerify.Compose
open VerifiableInference.Desc VerifiableInference.Desc.K12
open K12ChunkViewRel K12ChunkViewParts
open FlashVerify.Serial (FPos stFormAt stErase groupRowErase eraseSingle eraseKept)
open FlashVerify.Serial.ValueLaw (ValOps Parts Hist FSlot valueOf)

/-- K12-CI's invariant domain: K12-6S's shape envelopes, the coefficient order, source-row
validity and the plan-attached bounds. -/
def Inv (t : T12) : Prop :=
  K12CoeffIndep.StateShape t ∧ K12CoeffIndep.StateOrder t ∧ K12CoeffIndep.StateRows t ∧
    K12CoeffIndep.StateBounds t

/-! ## Prox: the K12 form positions and their erasure (on 4.4's erasers) -/

/-- The positions of a stored form in a K12 record: 4.4's statement positions (paths 1–2), and
the carried claim (`pass`) with its kept forms. `switched` carries no form. -/
inductive Pos12 where
  | st (p : FPos)
  | passC
  | passKept (k : Nat)

/-- The carried claim's forms. -/
def passForm12 : K12.Passing → Pos12 → Option OnBytes.Form
  | .claim r _, .passC => some r.c
  | .claim r _, .passKept k => (r.kept[k]?).map (·.c)
  | .single r _, .passC => some r.c
  | .single r _, .passKept k => (r.kept[k]?).map (·.c)
  | _, _ => none

/-- The K12 record's form at a position (statement paths via 4.4's `stFormAt`). -/
def formAt12 (t : T12) : Pos12 → Option OnBytes.Form
  | .st p => stFormAt t.st p
  | .passC => passForm12 t.pass .passC
  | .passKept k => passForm12 t.pass (.passKept k)

/-- The carried claim with its forms erased (4.4's `groupRowErase`, `eraseSingle`). -/
def erasePass12 : K12.Passing → K12.Passing
  | .claim r L => .claim (groupRowErase r) L
  | .single r d => .single (eraseSingle r) d
  | p => p

/-- **Erase every stored form of a K12 record.** -/
def erase12 (t : T12) : T12 := { t with st := stErase t.st, pass := erasePass12 t.pass }

theorem passForm12_erase (q : K12.Passing) (p : Pos12) :
    (passForm12 (erasePass12 q) p).isSome = (passForm12 q p).isSome := by
  cases q <;> cases p <;>
    simp [passForm12, erasePass12, groupRowErase, eraseSingle, eraseKept, Array.getElem?_map]

theorem formAt12_erase (t : T12) (p : Pos12) :
    (formAt12 (erase12 t) p).isSome = (formAt12 t p).isSome := by
  cases p with
  | st p =>
    show (stFormAt (stErase t.st) p).isSome = (stFormAt t.st p).isSome
    rw [FlashVerify.Serial.stFormAt_stErase]
    cases stFormAt t.st p <;> rfl
  | passC => exact passForm12_erase t.pass _
  | passKept k => exact passForm12_erase t.pass _

/-! ## The slot/erase state interface (local copy until 4.4's `Serial/ValueLawG.lean` lands)

4.4 will state `FirstRelW`/`FormTie`/`slotOf` over a slot/erase state interface with `First.S` as
one instance; K12 becomes another (`k12View`). Until then this is K12's local copy. The ops K12
needs are listed in `docs/lane-notes/K12-C.md` ("Interface ops K12 needs from ValueLawG"). -/

/-- **A slot/erase state view**: a state's stored forms by position, the state with its forms
erased, and the slot of a position (read on the erased state, as 4.4's `slotOf (eraseForms s)`). -/
structure SlotView (σ Pos Slot : Type) where
  formAt : σ → Pos → Option OnBytes.Form
  erase : σ → σ
  slotOf : σ → Pos → Slot
  formAt_erase : ∀ s p, (formAt (erase s) p).isSome = (formAt s p).isSome

/-- **The generic tie** (4.4's `FormTie` over a view): every stored form's values are its slot's
value under the hist `w`. -/
def SlotView.FormTie {σ Pos Slot V W : Type} (vw : SlotView σ Pos Slot) (val : Slot → W → V)
    (formVals : OnBytes.Form → V) (w : W) (s : σ) : Prop :=
  ∀ p c, vw.formAt s p = some c → formVals c = val (vw.slotOf (vw.erase s) p) w

/-- Under one hist the tie fixes every stored form's values from the erased state. -/
theorem SlotView.formTie_determines {σ Pos Slot V W : Type} (vw : SlotView σ Pos Slot)
    (val : Slot → W → V) (formVals : OnBytes.Form → V) (w : W) {s t : σ} {p : Pos}
    {c c' : OnBytes.Form} (hs : vw.FormTie val formVals w s) (ht : vw.FormTie val formVals w t)
    (he : vw.erase s = vw.erase t) (hc : vw.formAt s p = some c) (hc' : vw.formAt t p = some c') :
    formVals c = formVals c' := by
  rw [hs p c hc, ht p c' hc', he]

/-- The tie follows erased equality with equal values at equal positions. -/
theorem SlotView.formTie_moves {σ Pos Slot V W : Type} (vw : SlotView σ Pos Slot)
    (val : Slot → W → V) (formVals : OnBytes.Form → V) (w : W) {s t : σ}
    (hs : vw.FormTie val formVals w s) (he : vw.erase s = vw.erase t)
    (h2 : ∀ p, (vw.formAt s p).isSome = (vw.formAt t p).isSome)
    (h3 : ∀ p c c', vw.formAt s p = some c → vw.formAt t p = some c' → formVals c = formVals c') :
    vw.FormTie val formVals w t := by
  intro p c' hc'
  have hx : (vw.formAt s p).isSome = true := by rw [h2 p, hc']; rfl
  obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.1 hx
  rw [← h3 p c c' hcs hc', hs p c hcs, he]

/-! ## The equivalences -/

/-- **Contract 18 r2b's E for K12**: equal after erasure. -/
def ErasedEq12 (t t' : T12) : Prop := erase12 t = erase12 t'

theorem erasedEq12_equivalence : Equivalence ErasedEq12 :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

section Vals
variable {V : Type} (formVals : OnBytes.Form → V)

/-- Internal: erased equality, the same form positions and the same form values. -/
def EV12 (t t' : T12) : Prop :=
  erase12 t = erase12 t' ∧ (∀ p, (formAt12 t p).isSome = (formAt12 t' p).isSome) ∧
    ∀ p c c', formAt12 t p = some c → formAt12 t' p = some c' → formVals c = formVals c'

theorem ev12_equivalence : Equivalence (EV12 formVals) where
  refl t := ⟨rfl, fun _ => rfl, fun _ c c' h h' => by rw [h] at h'; cases h'; rfl⟩
  symm h := ⟨h.1.symm, fun p => (h.2.1 p).symm, fun p c c' hc hc' => (h.2.2 p c' c hc' hc).symm⟩
  trans {a b d} h h' := by
    refine ⟨h.1.trans h'.1, fun p => (h.2.1 p).trans (h'.2.1 p), ?_⟩
    intro p c c'' hc hc''
    have hs : (formAt12 b p).isSome = true := by rw [← h.2.1 p, hc]; rfl
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact (h.2.2 p c c' hc hc').trans (h'.2.2 p c' c'' hc' hc'')

/-! ## The hist/tie part, generic (chain 1: one hist handle; chain 3: `Hist := Unit`) -/

/-- **The hist and its tie**, behind 4.4's one handle (`WitSplit.handleC`, Contract `BlobW`).
`determines`: under one hist the tie fixes every stored form's values from the erased record;
`moves`: the tie follows equal values at equal positions. -/
structure HistLaw where
  W : Type
  k : Nat
  Wc : Type
  ws : WitSplit W k Wc
  cb : Wc → ByteArray
  hcb : Function.Injective cb
  Tie : W → T12 → Prop
  determines : ∀ w t t' p c c', Tie w t → Tie w t' → erase12 t = erase12 t' →
    formAt12 t p = some c → formAt12 t' p = some c' → formVals c = formVals c'
  moves : ∀ w s t, Tie w s → EV12 formVals s t → Tie w t

/-- **Chain 3** (K12 inside chain 3; 4.4's `NoFormsLaw`: `Hist := Unit`): no hist blobs, and the
tie says every stored form has the blank value. -/
def unitLaw : HistLaw formVals where
  W := Unit
  k := 0
  Wc := Unit
  ws := ⟨fun _ i => i.elim0, fun _ => (), fun _ _ _ _ => rfl⟩
  cb _ := ByteArray.empty
  hcb _ _ _ := rfl
  Tie _ t := ∀ p c, formAt12 t p = some c → formVals c = formVals {}
  determines _ _ _ p c c' ht ht' _ hc hc' := (ht p c hc).trans (ht' p c' hc').symm
  moves _ s t hs he := by
    intro p c' hc'
    have hx : (formAt12 s p).isSome = true := by rw [he.2.1 p, hc']; rfl
    obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.1 hx
    rw [← he.2.2 p c c' hcs hc', hs p c hcs]

end Vals

/-! ## Chain 1: 4.4's value law and the Prox K12 slots -/

/-- One K12 stage's coins (Prox's `StageH` in 4.4's `Hist NL StageH`): what its fold and switch
apply to the carried claim. -/
structure StageH where
  eps : OnBytes.E
  gammas : List OnBytes.E
  choice : List OnBytes.E := []

/-- **Gap (owner 4.4 / Batch)**: what K12's stages need beyond 4.4's `ValOps` and `Parts`: the
switch's value operation, and the closing whose carried row is K12's input claim. -/
structure K12Ops (ops : ValOps) where
  choiceV : List OnBytes.E → ops.V → ops.V
  entry : Nat

/-- The slot of a K12 form: a chain-1 slot (4.4's `FSlot`), or K12's carried claim / kept member
(no `FSlot`: `toFSlot` is `none` there). The number of stage updates is read from the hist
(`h.stages.length`), so the slot depends on the position only. -/
inductive Slot12 where
  | chain (s : FSlot)
  | passC
  | passKept (k : Nat)

/-- The 4.4 slot of a K12 slot (`none` on the carried claim). -/
def Slot12.toFSlot : Slot12 → Option FSlot
  | .chain s => some s
  | _ => none

/-- A statement position's slot (4.4's `slotOf` on paths 1–2, which does not read the state). -/
def stSlot : FPos → FSlot
  | .sample o r m => .sampleRow o r m
  | .open g r m => .openRow g r m
  | _ => .blank

theorem stSlot_eq_slotOf (e : First.S) (p : FPos) (hp : (∃ o r m, p = .sample o r m) ∨
    ∃ g r m, p = .open g r m) : stSlot p = FlashVerify.Serial.ValueLaw.slotOf e p := by
  rcases hp with ⟨o, r, m, rfl⟩ | ⟨g, r, m, rfl⟩ <;> rfl

/-- The slot of a K12 position (does not read the record). -/
def slotOf12 (_ : T12) : Pos12 → Slot12
  | .st p => .chain (stSlot p)
  | .passC => .passC
  | .passKept k => .passKept k

/-- **K12 as an instance of the slot/erase view.** -/
def k12View : SlotView T12 Pos12 Slot12 where
  formAt := formAt12
  erase := erase12
  slotOf := slotOf12
  formAt_erase := formAt12_erase

section Chain1
variable {Pl : Type} {NL : Nat} {ops : ValOps} (Pt : Parts Pl NL StageH ops) (pl : Pl)
  (K : K12Ops ops)

/-- K12's carried claim after `j` stage updates (first proposal). -/
def claimV (h : Hist NL StageH) : Nat → ops.V
  | 0 => valueOf Pt pl (.closingC K.entry) h
  | j + 1 => match h.stages[j]? with
    | some st => K.choiceV st.choice (ops.lowV st.gammas st.eps (claimV h j))
    | none => ops.zero

/-- K12's carried kept member `k` after `j` stage updates (first proposal). -/
def keptV (h : Hist NL StageH) : Nat → Nat → ops.V
  | 0, k => valueOf Pt pl (.closingKept K.entry k) h
  | j + 1, k => match h.stages[j]? with
    | some st => ops.scaleV (ops.foldKeptFactor st.eps st.gammas) (keptV h j k)
    | none => ops.zero

/-- A K12 slot's value under 4.4's hist (the carried claim after all of the hist's stages). -/
def valueOf12 (s : Slot12) (h : Hist NL StageH) : ops.V :=
  match s with
  | .chain s => valueOf Pt pl s h
  | .passC => claimV Pt pl K h h.stages.length
  | .passKept k => keptV Pt pl K h h.stages.length k

variable (formVals : OnBytes.Form → ops.V)

/-- **The tie**: `k12View`'s generic tie with `valueOf12`. -/
def Tie12 (h : Hist NL StageH) (t : T12) : Prop :=
  k12View.FormTie (valueOf12 Pt pl K) formVals h t

/-- **Chain 1's hist law** over any hist split `ws` with injective cell bytes (the intended split
is 4.4's `histWit en`, see `chain1LawW`). -/
def chain1Law {k : Nat} {Wc : Type} (ws : WitSplit (Hist NL StageH) k Wc) (cb : Wc → ByteArray)
    (hcb : Function.Injective cb) : HistLaw formVals where
  W := Hist NL StageH
  k := k
  Wc := Wc
  ws := ws
  cb := cb
  hcb := hcb
  Tie := Tie12 Pt pl K formVals
  determines h _ _ _ _ _ ht ht' he hc hc' :=
    k12View.formTie_determines (valueOf12 Pt pl K) formVals h ht ht' he hc hc'
  moves h _ _ hs he := k12View.formTie_moves (valueOf12 Pt pl K) formVals h hs he.1 he.2.1 he.2.2

/-- Chain 1's hist law on 4.4's `histWit en` (`NL + 2` blobs, cell part `HistCell`). -/
def chain1LawW (en : FlashVerify.Serial.ValueLaw.HistEnc StageH)
    (cb : FlashVerify.Serial.ValueLaw.HistCell → ByteArray) (hcb : Function.Injective cb) :
    HistLaw formVals :=
  chain1Law Pt pl K formVals (FlashVerify.Serial.ValueLaw.histWit en) cb hcb

end Chain1

/-! ## The cut relation -/

/-- The record handle's cells, and the run-context handle's cells (`ArmCut.RunCtxH`, the BCtx
split's one handle over the per-proof `Arm.RunCtx`; ruling 252 Q2 / 261). `relE` reads `recH` only;
`ctx` is read only by the context law `ctxLaw`. -/
structure RecCut (F : Type) where
  recH : Digest32 F
  ctx : FlashVerify.Contract.ArmCut.RunCtxH F
deriving ProvableStruct

/-- The one hist handle's cells. -/
structure HistCut (F : Type) where
  histH : Digest32 F
deriving ProvableStruct

/-- The base cells: the record handle and RC-1's carry cells. -/
abbrev BaseCells (R : Nat) := ProvablePair RecCut (Head.RoundChannel.CarryCut R)

/-- The chunk-state cells: base cells and the hist handle. -/
abbrev Cells (R : Nat) := ProvablePair (BaseCells R) HistCut

/-- The run-context handle's cells inside the chunk-state cells. -/
abbrev Cells.ctx {R : Nat} {F : Type} (x : Cells R F) : FlashVerify.Contract.ArmCut.RunCtxH F :=
  x.1.1.ctx

theorem carry_unique {R : Nat} (x : Head.RoundChannel.CarryCut R (F P)) {c c' : ChainCarry}
    (h : x.Holds c) (h' : x.Holds c') : c = c' := by
  obtain ⟨h1, h2, _, h4, h5⟩ := h
  obtain ⟨h1', h2', _, h4', h5'⟩ := h'
  cases c; cases c'
  simp only [ChainCarry.mk.injEq]
  exact ⟨h1.trans h1'.symm, h2.trans h2'.symm, h4.trans h4'.symm, h5.trans h5'.symm⟩

variable (RB : Ledger.BlobFor T12) (R : Nat) (H : CutHashI) (hH : H.InStatement)

/-- **K12's context law** (ruling 261: the static relation, the handle read from the cells):
`ctxLaw E x R := x.ctx.Holds E R`. `E : CtxEnc` is the public context encoding (static). -/
def ctxLaw (E : FlashVerify.Contract.ArmCut.CtxEnc) (x : Cells R (F P)) (Rc : Arm.RunCtx) : Prop :=
  x.ctx.Holds E Rc

/-- **The context law pins the context** up to a collision, in `K12Duty.withCtx`'s `hCtx` form,
from `ArmCut.RunCtxH.holds_inj` (the encoding's cut hash `E.H` in the statement). -/
theorem ctxLaw_inj (E : FlashVerify.Contract.ArmCut.CtxEnc) (hE : E.H.InStatement) :
    ∀ (x : Cells R (F P)) (R₁ R₂ : Arm.RunCtx), ctxLaw R E x R₁ → ctxLaw R E x R₂ →
      R₁ = R₂ ∨ HashCollision := fun _ _ _ h₁ h₂ =>
  (FlashVerify.Contract.ArmCut.RunCtxH.holds_inj h₁ h₂).imp id hE

/-- The base part's law: the erased record behind the record handle, `Inv`, the carry. -/
def BaseHolds (x : BaseCells R (F P)) (s : K12ChunkSeq.State) : Prop :=
  digestOf x.1.recH = RB.handle H (erase12 s.test) ∧ Inv s.test ∧ x.2.Holds s.chain

/-- **The base relation** (record handle, `Inv`, carry), E = erased equality. -/
def baseRel : StateRelR K12ChunkSeq.State (stateEquiv ErasedEq12) where
  Cells := BaseCells R
  Rel := BaseHolds RB R H
  unique x s s' h h' := by
    rcases RB.eq_or_collision H (h.1.symm.trans h'.1) with he | c
    · exact Or.inl ⟨he, carry_unique x.2 h.2.2 h'.2.2⟩
    · exact Or.inr (hH c)

variable {V : Type} {formVals : OnBytes.Form → V} (HL : HistLaw formVals)

/-- **The K12 chunk relation, contract 18 r2b**: `baseRel` beside one hist handle (`withWitH`)
over a hist the tie allows. E = erased equality, carry exact. -/
def relE : StateRelR K12ChunkSeq.State (stateEquiv ErasedEq12) :=
  (baseRel RB R H hH).withWitH H hH HL.ws HL.cb HistCut (fun x => digestOf x.histH)
    (fun s w => HL.Tie w s.test)

/-- `relE` unfolded. -/
theorem relE_rel_iff {x : Cells R (F P)} {s : K12ChunkSeq.State} :
    (relE RB R H hH HL).Rel x s ↔ BaseHolds RB R H x.1 s ∧
      ∃ w, HL.Tie w s.test ∧ digestOf x.2.histH = HL.ws.handleC H HL.cb w :=
  Iff.rfl

/-- The relation pins the state up to the internal `EV12` (carry exact). -/
theorem rel_unique (x : Cells R (F P)) (s s' : K12ChunkSeq.State)
    (h : (relE RB R H hH HL).Rel x s) (h' : (relE RB R H hH HL).Rel x s') :
    stateEquiv (EV12 formVals) s s' ∨ HashCollision := by
  obtain ⟨⟨hr, _, hc⟩, w, ht, hw⟩ := h
  obtain ⟨⟨hr', _, hc'⟩, w', ht', hw'⟩ := h'
  rcases RB.eq_or_collision H (hr.symm.trans hr') with he | col
  · rcases HL.ws.handleC_unique H hH HL.cb HL.hcb (hw.symm.trans hw') with rfl | col
    · refine Or.inl ⟨⟨he, fun p => ?_, fun p c c' h1 h2 => ?_⟩, carry_unique x.1.2 hc hc'⟩
      · rw [← formAt12_erase s.test p, he, formAt12_erase]
      · exact HL.determines w s.test s'.test p c c' ht ht' he h1 h2
    · exact Or.inr col
  · exact Or.inr (hH col)

/-- Internal relation (E = `EV12` with the carry exact), for the MS-1 quotient bridge. Same
cells and law as `relE`. -/
def relV : StateRelR K12ChunkSeq.State (stateEquiv (EV12 formVals)) where
  Cells := Cells R
  Rel := (relE RB R H hH HL).Rel
  unique := rel_unique RB R H hH HL

theorem relV_order {x : Cells R (F P)} {s : K12ChunkSeq.State}
    (h : (relV RB R H hH HL).Rel x s) : stateOrder Inv s := h.1.2.1

/-- `Rel` is closed under the internal equivalence on the domain (`HistLaw.moves`). -/
theorem relV_closed {x : Cells R (F P)} {s t : K12ChunkSeq.State}
    (h : (relV RB R H hH HL).Rel x s) (ht : stateOrder Inv t)
    (he : stateEquiv (EV12 formVals) s t) : (relV RB R H hH HL).Rel x t := by
  obtain ⟨⟨hr, _, hc⟩, w, htie, hw⟩ := h
  exact ⟨⟨by rw [← he.1.1]; exact hr, ht, by rw [← he.2]; exact hc⟩, w,
    HL.moves w s.test t.test htie he.1, hw⟩

end FlashVerify.Lane.Prox.K12ChunkValueLaw

/-! ## The concrete forward chunk theorem on the value law -/
namespace FlashVerify.Lane.Prox.K12Chunk

open FlashVerify.Contract FlashVerify.Pilot
open K12ChunkValueLaw K12ChunkViewParts

/-- The executable K12 sequence's per-part congruence under the internal `EV12`. -/
noncomputable def stepViewV {V : Type} (formVals : OnBytes.Form → V) (i : K12Kind.Instance)
    (lab ft : Nat) (ci : CI (EV12 formVals) K12ChunkValueLaw.Inv ft) :
    K12ChunkViewSeq.StepView (K12ChunkSeq.seq i lab ft) (stateEquiv (EV12 formVals))
      (stateOrder K12ChunkValueLaw.Inv) :=
  K12ChunkViewParts.stepView (EV12 formVals) K12ChunkValueLaw.Inv ft ci i lab

/-- **The K12 chunk's forward soundness on contract 18 r2b's value law** (`ChunkSpecR` of
`relE`: E = erased equality; Rel = record handle, `Inv`, carry, beside one hist handle over a
tied hist), generic in the hist/tie part `HL` (chain 1: `chain1LawW`; chain 3: `unitLaw`).
Named premises: `RB` (K12-C: the erased record's canonical cells, cut layout), `HL`
(chain 1: 4.4's value law + Prox's `K12Ops`), `ci` (K12-CI: the six per-part congruences under
`EV12`), `K` (K12-C: Ends and the nine shape rows with PosDuty), `closure` (K12-C), and
`hgi` (4.7: never the run's first chunk). Forward clause only. -/
theorem chunkSoundR {V : Type} (formVals : OnBytes.Form → V)
    (RB : Ledger.BlobFor VerifiableInference.Desc.K12.T12)
    (HL : HistLaw formVals) (i : K12Kind.Instance) (lab ft : Nat)
    (ci : CI (EV12 formVals) K12ChunkValueLaw.Inv ft)
    (R : Nat) (H : CutHashI) (hH : H.InStatement)
    {nP nO N L : Nat} (cs : Cuts (K12ChunkSeq.seq i lab ft) N)
    (sb : StateBytes (K12ChunkValueLaw.Cells R) L)
    (Start Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (gi : Fin N) (hgi : gi.val ≠ 0)
    {C : TypeMap} [ProvableType C]
    {RC : C (F P) → (K12ChunkViewSeq.seq (K12ChunkSeq.seq i lab ft) (stateEquiv (EV12 formVals))
      (state_equivalence _ (ev12_equivalence formVals)) (stateOrder K12ChunkValueLaw.Inv)
      (stepViewV formVals i lab ft ci)).σ → Prop}
    {ρ : Nat → Nat} {n : Nat} {name : String}
    (K : Pilot.ChunkVmM.MKind nP nO
      (K12ChunkViewRel.quotientRel (state_equivalence _ (ev12_equivalence formVals))
        (stateOrder K12ChunkValueLaw.Inv) (relV RB R H hH HL))
      (K12ChunkViewSeq.cuts (K12ChunkSeq.seq i lab ft) (stateEquiv (EV12 formVals))
        (state_equivalence _ (ev12_equivalence formVals)) (stateOrder K12ChunkValueLaw.Inv)
        (stepViewV formVals i lab ft ci) cs)
      sb Start Finish gi C RC ρ n name 9 10)
    {balance : Balance (F P)}
    (base : Air.Flat.SoundEnsemble (F P) (ChunkPub nP nO) balance)
    (closure : K12ChunkAssembly.Closure K base) :
    (K12ChunkAssembly.ensemble K base closure).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (relE RB R H hH HL) cs sb Start Finish gi) := by
  intro c heights ha hs
  -- implicits by name (see lean-pitfalls: inferring `Q` from `Q.σ` times out in `whnf`)
  have hf := K12ChunkViewSound.chunkSoundR (Q := K12ChunkSeq.seq i lab ft)
    (E := stateEquiv (EV12 formVals)) (C := C) (RC := RC) (ρ := ρ) (n := n) (name := name)
    (balance := balance)
    (state_equivalence _ (ev12_equivalence formVals)) (stateOrder K12ChunkValueLaw.Inv)
    (stepViewV formVals i lab ft ci) (relV RB R H hH HL)
    (fun _ _ h => relV_order RB R H hH HL h)
    (fun _ _ _ h ht he => relV_closed RB R H hH HL h ht he)
    cs sb Start Finish gi K base closure c heights ha hs
  exact K12ChunkViewSound.chunkSpecR_of_forward (Q := K12ChunkSeq.seq i lab ft)
    (E := stateEquiv ErasedEq12) (relE RB R H hH HL) cs sb Finish gi Start hgi c hf

end FlashVerify.Lane.Prox.K12Chunk
