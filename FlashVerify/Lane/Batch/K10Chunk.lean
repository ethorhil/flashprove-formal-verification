import FlashVerify.Lane.Batch.K10Step
import Johnson.Desc.K10.Honest.Keeps
import Johnson.Desc.K10.Honest.AtPair
import Johnson.Desc.ChainEndFold
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Serial.FirstChainRel
import FlashVerify.Lane.Batch.K10RowIn

/-!
# K10-C, part 3: chunk D's part sequence, its `StepOK` and its base cut relation (kind: K10ChunkSound)

The template's chunk kind (docs/lane-template.md sections 2-4): (i) the part sequence, (ii) the cut
relation (4.4's ready-made `Serial.FirstBlockRel`: core cells for `firstCore`, the rest in one side
log, `unique` by log injectivity), (iii) a step circuit whose spec gives `ChunkVm.StepOK`, (iv) the
`ChunkVm.Kind` and its ensemble soundness to `ChunkSpecR`.

* `seqD P ft`: one position, the first chain's member at chunk D (`guardMark (K9.closing P)` under
  the driver's reply guard), stepped on its round views and columns (upstream's `Block.step`).
* `BeforeD P s`: the entry facts. `closeShapeB P (recOf s)` and `closeOrdB s` are (a) **checks of
  chunk D's circuit** (lead's soundness fix, 9 Nov: `closeBaseB` is not carried); no mark and
  `WrittenGroups` are (b) guarantees of the earlier chunk through the cut relation (4.4 / 4.7).
  `ValsAt P s rs`: the step's (a) check on its round views (shape, `closeValsB`). `AfterD s`:
  nothing owed, no mark, `WrittenGroups`.
* `stepD_split` (**soundness side**, `K10Seq.guarded_step_split` from upstream's iff
  `close_yes_split`): at `BeforeD` and `ValsAt`, the step returns `putRec s ⟨none, closeOut …, d2.st⟩`
  at K10's `Guards`, and the state behind meets `AfterD`.
* `segment_of_step`, `segment_D`: one position of `seqD`.
* `stepD_putRec`: every yes of chunk D's step is `putRec s r` for some record `r` (so the rest of the
  state is kept: `Serial.firstRest_putRec`).
* **`stepOK_D`**: for any cut relation `RC` on carried cells, if every state `x` represents meets
  `BeforeD` (`hB`), and for each such state the step's round views pass `ValsAt` and the output cells
  `x'` represent the state the step returns on them (`hT`), then `ChunkVm.StepOK` holds for the one
  step of chunk D.
* Section `Kind`: `relD` (4.4's `FirstBlockRel` plus a phase cell), `cutsD`, `shape_of_row`,
  `group_of_row`. The step duties, the chunk kind and its ensemble soundness moved to
  `K10ChunkSound` (`kindD`, `soundnessD` on K10CoreView's enlarged relation, which carries the
  shape view, so the shape tie is discharged there).

**Limit (named).** `seqD`'s state is the block state `S` without the chain carry: the round views are
the step's witness, so they are not bound to the transcript here. In the arm sequence (`ArmSeq`,
`Ledger.ArmIsFold`, 4.4's `FirstChainRel`) the carry and the `roundChannel` facts bind them (contract
`Chunking.lean` items 1-3; owner: the arm sequence, 4.3/4.7, with RC-1 for the round facts). The
BAT/FOLD/`d[0]` gadgets (`K10.k10_sound`, `k10_mask`, `K10Step.batch_of_sparse`) are what
`K10ChunkSound.OutTransport` asks of the output core cells; they are not laid as table rows here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Chunk

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open ProofFile.Honest.K10.YesFree (closeShapeB closeValsB closeOrdB ShapedAll Shaped recOf_put)
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract

/-- The first chain's member at chunk D: the closing, lifted, marked, under the reply guard. -/
abbrev member (P : Par) : Block S ProofFile.Cl :=
  (ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply

/-- The member's step on its round views and columns, as an option. -/
def stepD (P : Par) (ft : ℕ) (s : S) (w : List Fmt.RoundView × List OpenedColumn) : Option S :=
  match (member P).step ft s w.1 w.2 with
  | .ok (s', _) => some s'
  | .error _ => none

/-- **Chunk D's part sequence**: one position, the closing's member. -/
def seqD (P : Par) (ft : ℕ) : SeqSpec where
  σ := S
  ω _ := List Fmt.RoundView × List OpenedColumn
  step k s w := if k = 0 then stepD P ft s w else none
  len := 1
  inh _ := ⟨([], [])⟩

/-- **Chunk D's entry facts**, each marked by how it is closed (lead's standing rule): `shape`, `ord`
are (a) checks of chunk D's circuit (Bool gadgets: upstream's `closeShapeB`, `closeOrdB`);
`unmarked` and `written` are (b) guarantees of the earlier chunk through the cut relation. -/
structure BeforeD (P : Par) (s : S) : Prop where
  shape : closeShapeB P (K9.recOf s) = true
  ord : closeOrdB s = true
  unmarked : s.failed = none
  written : K10Kind.WrittenGroups (K9.recOf s).frame

/-- **The step's check on its round views** ((a), chunk D's circuit): 2 + k rounds of the kind's
shape, and upstream's `closeValsB` on the digest-free views (the batching returns at what "BAT"
drew, the row fits the fold). The views' binding to the transcript is RC-1's (Head). -/
def ValsAt (P : Par) (s : S) (rs : List Fmt.RoundView) : Prop :=
  rs.length = 2 + P.k ∧ ShapedAll rs ∧ closeValsB (K9.recOf s) (rs.map noDigest) = true

/-- **Chunk D's exit facts.** -/
structure AfterD (s : S) : Prop where
  owed : (K9.recOf s).owed = none
  unmarked : s.failed = none
  written : K10Kind.WrittenGroups (K9.recOf s).frame

/-- A round view showing `n` elements and drawing one. -/
def shapedView (n : ℕ) : Fmt.RoundView :=
  ⟨(List.replicate n (default : Fmt.Ext)).map Fmt.ItemValue.e,
    { elems := [default], poss := [], trits := [], digest := none }⟩

theorem shapedView_shaped (n : ℕ) : Shaped n (shapedView n) :=
  ⟨⟨List.replicate n default, rfl, List.length_replicate⟩, ⟨default, rfl⟩, rfl, rfl⟩

/-- Round views of the kind's shape exist. -/
theorem shaped_exists (k : ℕ) : ∃ rs : List Fmt.RoundView, rs.length = 2 + k ∧ ShapedAll rs := by
  refine ⟨shapedView 0 :: shapedView 1 :: List.replicate k (shapedView 2), ?_, ?_⟩
  · simp only [List.length_cons, List.length_replicate]; omega
  · refine ⟨shapedView_shaped 0, shapedView_shaped 1, fun r hr => ?_⟩
    rw [List.eq_of_mem_replicate hr]
    exact shapedView_shaped 2

/-- **The step at the entry facts and the step's check** (soundness side, from upstream's iff
`close_yes_split`): the step returns the record behind named by `closeOut` at K10's `Guards`, and the
state behind meets `AfterD`. -/
theorem stepD_split {P : Par} {s : S} (hB : BeforeD P s) (ft : ℕ) (rs : List Fmt.RoundView)
    (cols : List OpenedColumn) (hv : ValsAt P s rs) :
    ∃ G lay row m d2 sum eps ms,
      K10.Guards (K9.recOf s).owed (K9.recOf s).frame (K9.recOf s).st (entries P)
        (rs.map noDigest) G lay row m d2 sum eps ms ∧
      stepD P ft s (rs, cols) = some (K9.putRec s
        ⟨none, K10.closeOut (K9.recOf s).frame G lay row m d2.st sum eps ms, d2.st⟩) ∧
      AfterD (K9.putRec s
        ⟨none, K10.closeOut (K9.recOf s).frame G lay row m d2.st sum eps ms, d2.st⟩) := by
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, hstep⟩ :=
    K10Seq.guarded_step_split hB.unmarked ft rs cols hv.1 hv.2.1 hB.shape hv.2.2
  refine ⟨G, lay, row, m, d2, sum, eps, ms, hg, ?_, ?_⟩
  · unfold stepD
    rw [hstep]
  · have hr := recOf_put s (K10.closeOut (K9.recOf s).frame G lay row m d2.st sum eps ms) d2.st
    refine ⟨by rw [hr], (putRec_keeps s _).2.2.1.trans hB.unmarked, ?_⟩
    rw [hr]
    exact K10Seq.written_closeOut hB.written G lay row m d2.st sum eps ms

/-- **One position of chunk D's sequence** from the entry facts and the step's check. -/
theorem segment_D {P : Par} {s : S} (hB : BeforeD P s) (ft : ℕ) (rs : List Fmt.RoundView)
    (cols : List OpenedColumn) (hv : ValsAt P s rs) :
    ∃ s', AfterD s' ∧ (seqD P ft).Segment 0 1 s s' := by
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, -, hstep, hA⟩ := stepD_split hB ft rs cols hv
  refine ⟨_, hA, fun _ => (rs, cols), ?_⟩
  show ((seqD P ft).step 0 s (rs, cols)).bind ((seqD P ft).runFrom _ 1 0) = _
  show (if (0 : ℕ) = 0 then stepD P ft s (rs, cols) else none).bind _ = _
  rw [if_pos rfl, hstep]
  rfl


/-- **A yes of chunk D's step is one position of `seqD`.** -/
theorem segment_of_step {P : Par} {ft : ℕ} {s s' : S} {w : List Fmt.RoundView × List OpenedColumn}
    (h : stepD P ft s w = some s') : (seqD P ft).Segment 0 1 s s' := by
  refine ⟨fun _ => w, ?_⟩
  show ((seqD P ft).step 0 s w).bind ((seqD P ft).runFrom _ 1 0) = _
  show (if (0 : ℕ) = 0 then stepD P ft s w else none).bind _ = _
  rw [if_pos rfl, h]
  rfl

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : x.bind f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => exact absurd h (by simp [Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

theorem map_ok {α β : Type} {f : α → β} {x : Except String α} {y : β} (h : x.map f = .ok y) :
    ∃ a, y = f a := by
  cases x with
  | error e => exact absurd h (by simp [Except.map])
  | ok a => exact ⟨a, (Except.ok.inj h).symm⟩

/-- **A yes of the member's decision writes the record only** (`putRec t r`): the closing is
`kind.lift recOf putRec`; the mark guard and the reply guard pass the state through or refuse. -/
theorem member_decide {P : Par} {t s' : S} {rs : List Fmt.RoundView}
    {gs : List (List (ℕ × List UInt64))} (h : (member P).decide t rs gs = .ok s') :
    ∃ r, s' = K9.putRec t r := by
  have hc : ∀ y, (K9.closing (Cl := ProofFile.Cl) P).decide t rs gs = .ok y →
      ∃ r, y = K9.putRec t r :=
    fun y hy => map_ok ((K10Seq.closing_decide (Cl := ProofFile.Cl) P t rs gs).symm.trans hy)
  have hg : ∀ y, (ProofFile.guardMark (K9.closing (Cl := ProofFile.Cl) P)).decide t rs gs = .ok y →
      ∃ r, y = K9.putRec t r := by
    intro y hy
    change ((K9.closing (Cl := ProofFile.Cl) P).decide t rs gs).bind _ = _ at hy
    obtain ⟨z, hz, hy⟩ := bind_ok hy
    obtain ⟨r, rfl⟩ := hc z hz
    refine ⟨r, ?_⟩
    change (match (K9.putRec t r).failed with
      | none => Except.ok (K9.putRec t r)
      | some m => .error ("marked: " ++ m)) = _ at hy
    split at hy
    · exact (Except.ok.inj hy).symm
    · exact absurd hy (by simp)
  change (if First.hearsReply (ProofFile.guardMark (K9.closing (Cl := ProofFile.Cl) P)).place then
      (ProofFile.guardMark (K9.closing (Cl := ProofFile.Cl) P)).decide t rs gs else
      ((ProofFile.guardMark (K9.closing (Cl := ProofFile.Cl) P)).decide t rs gs).bind
        (seatSame ProofFile.sameReply t)) = _ at h
  split at h
  · exact hg _ h
  · obtain ⟨z, hz, h⟩ := bind_ok h
    unfold seatSame at h
    split at h
    · have hz' : z = s' := Except.ok.inj h
      rw [← hz']
      exact hg z hz
    · exact absurd h (by simp)

/-- **Every yes of chunk D's step is `putRec s r`** for some record `r`. -/
theorem stepD_putRec {P : Par} {ft : ℕ} {s s' : S} {w : List Fmt.RoundView × List OpenedColumn}
    (h : stepD P ft s w = some s') : ∃ r, s' = K9.putRec s r := by
  unfold stepD at h
  cases hst : (member P).step ft s w.1 w.2 with
  | error e =>
    rw [hst] at h
    simp at h
  | ok p =>
    obtain ⟨s'', n⟩ := p
    rw [hst] at h
    have h' : s'' = s' := by simpa using h
    subst h'
    obtain ⟨rs', gs, hd⟩ := ChainEnd.step_decide ft (member P) s _ w.1 w.2 n hst
    exact member_decide hd

/-- **Chunk D's step duty**, for any carried-cell relation `RC`: if every state the input cells
represent meets the entry facts (`hB`), and for each such state the step's round views pass the
step's check and the output cells represent the state the step returns on them (`hT`, the cell
transport), then `StepOK` holds at the one step of a chunk covering position 0 (`hpos`), one position
per step. -/
theorem stepOK_D {Q : Par} {ft : ℕ} {N : ℕ}
    (cuts : Cuts (seqD Q ft) N) (i : Fin N) (hpos : cuts.pos i.val = 0) {C : TypeMap}
    (RC : C (F P) → (seqD Q ft).σ → Prop) (x x' : C (F P))
    (hB : ∀ s, RC x s → BeforeD Q s)
    (hT : ∀ s, RC x s → ∃ rs cols, ValsAt Q s rs ∧
      ∀ s', stepD Q ft s (rs, cols) = some s' → AfterD s' → RC x' s') (k : ℕ) :
    FlashVerify.Pilot.ChunkVm.StepOK cuts i RC 1 1 k x x' := by
  intro hk1 hk s hs
  have hk' : k = 1 := by omega
  subst hk'
  obtain ⟨rs, cols, hv, hT'⟩ := hT s hs
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, -, hstep, hA⟩ := stepD_split (hB s hs) ft rs cols hv
  refine Or.inl ⟨_, hT' _ hstep hA, ?_⟩
  rw [hpos]
  simpa using segment_of_step hstep

/-! ## The chunk kind on 4.4's `FirstBlockRel`

* `relF CC absCore`: 4.4's `Serial.FirstBlockRel` (core cells `CC` read by `absCore` as
  `Serial.firstCore`: statement, owed rows, mark, chain check, here; the rest, `firstRest`, in one
  side log of 20 cells). `unique` is log injectivity. The core cell layout `CC`/`absCore` is a
  parameter (K10Cells' shape view reads from it; not fixed here).
* `relD`: `relF` plus a **phase cell**: phase 0 = in front of the closing (`EntryD`: no mark,
  `WrittenGroups`, the (b) facts of the earlier chunk), phase 1 = behind it (`AfterD`). `unique` is
  `relF`'s.
* `cutsD`: chunk D as chunk 1 of two over `seqD` (chunk 0 is empty), one step of one position.
* The step duties, `kindD` and `soundnessD` are in `K10ChunkSound` (on K10CoreView's `relD`, which
  refines this `relD` by the carried shape view). -/

section Kind
open Air.Flat
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Kind KX StepIn EnIn ExIn Msg StepOK)
open Air.Flat.WitnessGeneration (Cell)

open FlashVerify.Lane.Batch.K10Cells (ShapeCells absShape shapeV)

variable (Q : Par) (ft : ℕ) (CC : TypeMap) [ProvableType CC]
  (absCore : CC (F P) → Serial.FirstCore) (mS : ℕ)

/-- **The closeShapeB row at chunk D** (`K10ShapeRow.shapeC`, e71c27d): where the row's spec holds on
shape cells `y` and `y` reads the state's shape view, upstream's `closeShapeB` says yes at the state's
record (`K10Checks.closeShape_iff`). This is `K10ShapeRow.shape_row_sound` with its cut relation
`relShape` replaced by the bare tie `absShape y = shapeV (recOf s)`, which is all it uses. -/
theorem shape_of_row {y : ShapeCells (mS + 1) (F P)} {u} {d : ProverData (F P)} {s : S}
    (hy : (K10ShapeRow.shapeC Q mS).Spec y u d) (ht : absShape y = shapeV (K9.recOf s)) :
    closeShapeB Q (K9.recOf s) = true := by
  have h : K10Checks.ShapeOk Q (absShape y) := hy
  rw [ht] at h
  exact (K10Checks.closeShape_iff Q _).2 h

/-- **The groupOkB row at chunk D** (`K10RowIn.groupC`, c6f71ab): with the shape row's spec on the
same cells and the tie, upstream's `groupOkB` says yes at the frame's group
(`K10RowIn.group_row_sound` with `relShape` replaced by the bare tie). It is the `groupOkB` premise
of `K10Seq.begin_of_inB` (BX-1's `Fits`); `K10Wire.batch_some` uses the same route. -/
theorem group_of_row {y : ShapeCells (mS + 1) (F P)} {u u'} {d d' : ProverData (F P)} {s : S}
    (hy : (K10ShapeRow.shapeC Q mS).Spec y u d) (hg : (K10RowIn.groupC mS).Spec y u' d')
    (ht : absShape y = shapeV (K9.recOf s)) {G : OnBytes.Group}
    (hG : (K9.recOf s).st.groups[(K9.recOf s).frame.group]? = some G) :
    OnBytes.Means.groupOkB (K9.recOf s).st G = true := by
  have h1 : K10Checks.ShapeOk Q (absShape y) := hy
  have h2 : K10RowIn.GroupRowOk (absShape y) := hg
  rw [ht] at h1 h2
  exact OnBytes.Means.groupOkB_iff.2 (K10RowIn.groupOk_of_view hG h1 h2)

/-- 4.4's block-state cut relation on chunk D's state. -/
abbrev relF : StateRelR (seqD Q ft).σ := (Serial.FirstBlockRel CC absCore).rel

/-- The (b) entry facts the cut relation carries at phase 0 (the earlier chunk's guarantee). -/
structure EntryD (s : S) : Prop where
  unmarked : s.failed = none
  written : K10Kind.WrittenGroups (K9.recOf s).frame

/-- Chunk D's cut relation: 4.4's relation's cells and a phase cell. -/
def relD : StateRelR (seqD Q ft).σ where
  Cells := ProvablePair (relF Q ft CC absCore).Cells field
  Rel x s := (relF Q ft CC absCore).Rel x.1 s ∧ (x.2 = 0 → EntryD s) ∧ (x.2 = 1 → AfterD s)
  unique x s s' h h' := (relF Q ft CC absCore).unique x.1 s s' h.1 h'.1

/-- Chunk D as chunk 1 of two (chunk 0 empty): position 0 to 1. -/
def cutsD : Cuts (seqD Q ft) 2 where
  pos k := if k ≤ 1 then 0 else 1
  zero := rfl
  last := rfl
  mono i _ := by split_ifs <;> omega

theorem p3 : 1 + 2 < P := by
  have h : P = 18446744069414584321 := Code.pGold_eq
  omega

/-- The cut cells: the core cells, 20 log cells and the phase cell. -/
theorem relD_size : ProvableType.size (relD Q ft CC absCore).Cells = ProvableType.size CC + 20 + 1 := rfl

end Kind

end FlashVerify.Lane.Batch.K10Chunk
