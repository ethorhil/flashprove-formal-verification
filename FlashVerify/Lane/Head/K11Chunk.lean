import FlashVerify.Lane.Head.K11
import FlashVerify.Lane.Head.RoundChannel.Facts
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Lane.Batch.Claims
import FlashVerify.Lane.Head.FirstCoreH

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-C: K11's chunk kind (the merge of the head's claim on the weights)

K11 (`Johnson/Desc/First/Fork/MergeKind.lean`, `headClaimMergeKind`; K11-1: `Lane/Head/K11.lean`) is
one block with `lk + 4` rounds (22 at lk = 18), no opened tree and one claim run. Here it is a
**standard many-row chunk kind** on the G2 VM chain (`ChunkVm.Std.kind`), one step of one position:

* **§1 The part sequence** `seq lab ft mp`: state `S × ChainCarry` (the arm's), one position: the
  block's rounds read from the carry (RC-1's value-level `readRounds`: FlashProve's `queryW`, then
  the view), then upstream's block step `blockStep ft (headClaimMergeKind mp) s (rs, [])` (K11 opens
  no column). `blockStep_iff`: that step is `roundsFit` and `headMergeDecide` (no `StepOfReadyFact`
  needed: K11's groups are empty, `groupsOf_plain`). `segment_decide`: a segment of the sequence
  unpacks to the reads and **`k11_decide`**'s conditions.
* **§2 Cut cells** `Cut R` (RE-STATED 15 Nov, head-6, rulings 242/250/251): the first chain's record in
  its one form `Serial.FirstSplit.firstRelHS Inv H hH` (chain 1's cut law since composite 4): the
  core handle `core : CoreHCut` (one `Digest32`, the k = 3 split's handle of the ERASED core
  `(st, rowsOwed, failed, check, here)`) and the rest's log cells `rest : RestCut` (20), then RC-1's
  carry cut cells `CarryCut R`. `rel R Inv H hH` is a `StateRelR (S × ChainCarry) ErasedEqC`: equal
  cells give erased-equal records and the same carry, or `HashCollision`. The retired form (one handle
  of the whole record under `encS : BlobFor S`) is gone from this file.
  `Inv` is a parameter; the step needs it kept by K11's decision (`InvKept mp Inv`, a NAMED HYPOTHESIS:
  with chain 1's `Inv := InvF ShapeOk RowsValid` it is not proved here). Matching K11's cut cells to
  `cut₁` (hist `withWitH`, `declC`) is not done here either.
* **§3 The step**: two gadget interfaces, threaded on the row's cells:
  - `Rounds lab ds`: the block's rounds through the round channel (RC-1 stage 2b builds it from one
    `RoundReader` per round, `ReadOfSpecFact` per round): its spec gives `readRounds` from the carry
    cells, the carry out, roots and work flag kept;
  - `Merge H mp RG`: K11's decision on the core handle (the cell form of `hear1`,
    `K11.mergeHear_one`): its spec gives `headMergeDecide` on the views and the new erased core's
    handle (`FirstCoreH.coreHdl`).
  The step copies the rest's log cells unchanged. `step_ok`: the step's spec is `ChunkVm.StepOK` (the
  views' fit by RC-1's proved `fitsOfRead`; the rest kept by the decision, `rest_of_decide`, proved;
  the new record behind the cells by `FirstCoreH.rel1_frame`).
* **§4 The kind**: `kind`, for any cut hash, any cut schedule placing K11's position in a chunk that is
  not the arm's first (`hpos : cuts.pos i = 0`, `i ≠ 0` gives the start clause), and
  **`chunkSoundR`/`soundness`** (`Kind.soundness`): every ensemble with the kind's verifier gives
  `ChunkSpecR`. **`accepted_decide`**: `ChunkSpecR` for the K11 chunk gives, for every state behind
  `digIn`, one behind `digOut` reached by the reads and `k11_decide`, or a hash collision.
* **§5 The claim** (CL-1, `Lane/Batch/Claims.lean`): K11's one claim run (`"the merge"`,
  `headMergeClaim`) is one CL-1 message in the claim phase, through the in-chunk channel (no claim
  crosses a cut; `ClaimPos`, no hash). `k11_factB`, `k11_factB_ofDec`: CL-1's `ClaimAppend.FactB`;
  `claimPos_step`: the ledger part's spec (`PosSpecB`, Batch's gadget) + `FactB` + `InvR` give
  `append_stepR`'s claim step on the channel cells; `k11_claim_step`: the same for K11's run, the claim
  being `pscRow`'s form (`K11.k11_claim`).

**Premises carried** (named, never `sorry`): the gadget
structures `Rounds` (RC-1 stage 2b) and `Merge` (K11's decision in cells, a follow-up card); `InvKept`
(K11's decision keeps the relation's `Inv`); Batch's ledger part `PosSpecB` (its circuit is Batch's,
CL-1 answer 1); the claim cells' decode / canonicity.
-/

namespace FlashVerify.Lane.Head.K11Chunk

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK Kind)
open FlashVerify.Lane.Head.RoundChannel
open VerifiableInference.Desc (Block noDigest roundsFit groupsOf need named)
open VerifiableInference.Desc.First (S HeadOwn)
open FlashVerify.Serial (firstRest eraseForms ErasedEqC)
open FlashVerify.Serial.FirstSplit (CoreHCut firstRelHS)
open FlashVerify.Lane.Head.FirstCoreH (coreHdl rel1_core rel1_inv rel1_unique rel1_frame)
open Johnson.Desc.First.ForkMerge (HeadMergeP headMergeDecide headClaimMergeKind mergeEntries
  headMergeClaim mergeTapeE)
open OnBytes.K.Kc (Tape Fl)
open OnBytes.Model (Fork Psc Aff WsClaim WsForkOut)

/-- Upstream's claim. -/
abbrev Cl : Type := VerifiableInference.Desc.Claim

/-! ## 1. The part sequence -/

section Seq

variable (lab ft : ℕ) (mp : HeadMergeP)

/-- K11's block. -/
abbrev blk : Block S Cl := headClaimMergeKind mp

/-- K11's declared rounds. -/
abbrev rounds : List Fmt.DeclaredRound := (blk mp).rounds

theorem rounds_eq : rounds mp = (mergeEntries mp.lay.lk 1 mp.work).map fun e => { entry := e } := rfl

/-- **K11's position**: the rounds read from the carry (`readRounds`), then the block step on the
views, with no column. -/
def k11Step (x : S × ChainCarry) (ws : List (List Fmt.ItemValue × ℕ)) : Option (S × ChainCarry) :=
  (readRounds lab x.2 (rounds mp) ws).bind fun y =>
    (blockStep ft (blk mp) x.1 (y.1, [])).map fun s' => (s', y.2)

/-- **The part sequence**: one position, K11's block. -/
def seq : SeqSpec where
  σ := S × ChainCarry
  ω := fun _ => List (List Fmt.ItemValue × ℕ)
  step := fun _ x ws => k11Step lab ft mp x ws
  len := 1
  inh := fun _ => ⟨[]⟩

/-- Rounds that open nothing have no groups. -/
theorem groupsOf_plain : ∀ (es : List Fmt.Entry) (Rs : List Fmt.Drawn),
    groupsOf ft (es.map fun e => ({ entry := e } : Fmt.DeclaredRound)) Rs = []
  | [], _ => by simp [groupsOf]
  | _ :: _, [] => by simp [groupsOf]
  | _ :: es, _ :: Rs => by simp [groupsOf, groupsOf_plain es Rs]

/-- **K11's block step at no column** is `roundsFit` and `headMergeDecide` on the views. -/
theorem blockStep_iff (s s' : S) (rs : List Fmt.RoundView) :
    blockStep ft (blk mp) s (rs, []) = some s' ↔
      roundsFit (rounds mp) rs = true ∧ headMergeDecide mp s (rs.map noDigest) = .ok s' := by
  have hg := groupsOf_plain ft (mergeEntries mp.lay.lk 1 mp.work) (rs.map (·.drawn))
  unfold blockStep Block.step
  rw [← rounds_eq] at hg
  simp only [hg, List.flatMap_nil, List.length_nil, List.take_zero, List.map_nil, beq_self_eq_true]
  have hdd : (blk mp).decide s (rs.map noDigest) (VerifiableInference.Desc.regroup [] []) =
      headMergeDecide mp s (rs.map noDigest) := rfl
  rw [hdd]
  cases roundsFit (rounds mp) rs <;> cases headMergeDecide mp s (rs.map noDigest) <;>
    simp [need, bind, Except.bind, pure, Except.pure]

/-- Every K11 round counts its non-zero draws (plan side). -/
theorem drawsCounted : ∀ d ∈ rounds mp, DrawsCounted d := by
  intro d hd
  rw [rounds_eq] at hd
  simp only [mergeEntries, List.map_cons, List.map_append, List.map_replicate, List.mem_cons,
    List.mem_append, List.mem_replicate, List.map_nil, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;> simp [DrawsCounted]

/-- **`k11_decide`'s conditions** (K11-1): the head is open, nothing is owed, the tape is the
merge's stretch, the driver `hear1` runs on the laid claim and slot, the stretch is used up, the next
free slot is the plan's, and the new record. -/
def Decided (s s' : S) (rs : List Fmt.RoundView) : Prop :=
  ∃ (a : HeadOwn) (t u : Tape) (cl : WsClaim) (x : _) (wo : WsForkOut) (G : Fork),
    s.here = .head a ∧ a.opened = true ∧ s.noneWaits = true ∧
    mergeTapeE (rs.map noDigest) (mergeEntries mp.lay.lk 1 mp.work) = .ok t ∧
    a.claim = some cl ∧ a.x = some x ∧ K11.hear1 mp.lay cl x.sV a.F t = some (wo, G, u) ∧
    u.isEmpty = true ∧ G.next = mp.nMsg ∧
    s' = { s with rowsOwed := none
                  here := .head { a with wo := some wo, F := { G with planClaimsF := mp.nLin },
                                         Fm := a.F, slot := some G.next } }

/-- `headMergeDecide` on the views is `Decided` (`K11.k11_decide`). -/
theorem decide_iff (s s' : S) (rs : List Fmt.RoundView) :
    headMergeDecide mp s (rs.map noDigest) = .ok s' ↔ Decided mp s s' rs :=
  K11.k11_decide mp s s' (rs.map noDigest)

/-- **K11's decision keeps the rest** `(book, roots, out, req)`: it writes only `rowsOwed` and
`here` (`Decided`'s last clause). -/
theorem rest_of_decide {s s' : S} {rs : List Fmt.RoundView}
    (h : headMergeDecide mp s (rs.map noDigest) = .ok s') : firstRest s' = firstRest s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := (decide_iff mp s s' rs).mp h
  rfl

/-- **NAMED HYPOTHESIS: K11's decision keeps `Inv`** (the relation's invariant; with chain 1's
`InvF ShapeOk RowsValid` it is owed by Head and not proved here). -/
def InvKept (Inv : S → Prop) : Prop :=
  ∀ (s s' : S) (rs : List Fmt.RoundView), Inv s → headMergeDecide mp s (rs.map noDigest) = .ok s' →
    Inv s'

/-- **A segment of the part sequence, unpacked**: the rounds read from the carry give views `rs` and
the carry after, the views fit, and `headMergeDecide` accepts them, which is **`k11_decide`**'s
list: the head is open, nothing is owed, the tape is the merge's stretch, the driver `hear1` runs on
the laid claim and slot, the stretch is used up, the next slot is the plan's, and the new record. -/
theorem segment_decide {s s' : S} {c c' : ChainCarry}
    (h : (seq lab ft mp).Segment 0 1 (s, c) (s', c')) :
    ∃ (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView),
      readRounds lab c (rounds mp) ws = some (rs, c') ∧ roundsFit (rounds mp) rs = true ∧
        Decided mp s s' rs := by
  obtain ⟨wsf, hw⟩ := h
  have hw' : k11Step lab ft mp (s, c) (wsf 0) = some (s', c') := by
    simpa [SeqSpec.runFrom, seq] using hw
  unfold k11Step at hw'
  obtain ⟨⟨rs, c1⟩, hr, hb⟩ := Option.bind_eq_some_iff.mp hw'
  obtain ⟨s1, hs1, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hfit, hdec⟩ := (blockStep_iff ft mp s s1 rs).mp hs1
  exact ⟨wsf 0, rs, hr, hfit, (decide_iff mp s s1 rs).mp hdec⟩

/-- **The converse** (honest runs): reads that fit and an accepting decision make the segment. -/
theorem segment_of_decide {s s' : S} {c c' : ChainCarry} (ws : List (List Fmt.ItemValue × ℕ))
    (rs : List Fmt.RoundView) (hr : readRounds lab c (rounds mp) ws = some (rs, c'))
    (hfit : roundsFit (rounds mp) rs = true) (hdec : headMergeDecide mp s (rs.map noDigest) = .ok s') :
    (seq lab ft mp).Segment 0 1 (s, c) (s', c') := by
  refine ⟨fun _ => ws, ?_⟩
  show (k11Step lab ft mp (s, c) ws).bind (fun x => some x) = _
  unfold k11Step
  rw [hr]
  simp only [Option.bind_some, (blockStep_iff ft mp s s' rs).mpr ⟨hfit, hdec⟩, Option.map_some]
  rfl

end Seq

/-! ## 2. Cut cells and their relation (hash as a parameter) -/

section Cells

variable (R : ℕ)

/-- **K11's cut cells**: the record in `firstRelHS`'s cells (the erased core's handle, the rest's log)
and RC-1's carry cut cells (`R` root slots). -/
structure Cut (R : ℕ) (F : Type) where
  core : CoreHCut F
  rest : Serial.RestCut F
  carry : CarryCut R F
deriving ProvableStruct

variable (Inv : S → Prop) (H : CutHashI) (hH : H.InStatement)

/-- The cells stand for a record and a carry: the core and rest cells stand for the record in chain 1's
one form (`firstRelHS Inv H hH`); the carry cells stand for the carry (RC-1's `CarryCut.Holds`). -/
def Holds (x : Cut R (F P)) (y : S × ChainCarry) : Prop :=
  (firstRelHS Inv H hH).Rel (x.core, x.rest) y.1 ∧ x.carry.Holds y.2

/-- The carry cut cells determine the carry. -/
theorem carry_unique {x : CarryCut R (F P)} {c c' : ChainCarry} (h : x.Holds c) (h' : x.Holds c') :
    c = c' := by
  obtain ⟨a1, a2, -, a4, a5⟩ := h
  obtain ⟨b1, b2, -, b4, b5⟩ := h'
  cases c
  cases c'
  simp only [ChainCarry.mk.injEq]
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a4.trans b4.symm, a5.trans b5.symm⟩

/-- **K11's cut relation**, up to `ErasedEqC` (erased-equal records, the same carry). -/
def rel : StateRelR (S × ChainCarry) ErasedEqC where
  Cells := Cut R
  Rel := Holds R Inv H hH
  unique := fun x _ _ h h' => by
    rcases rel1_unique (x.core, x.rest) h.1 h'.1 with e | e
    · exact Or.inl ⟨e, carry_unique R h.2 h'.2⟩
    · exact Or.inr e

/-- The canonical cut bytes. -/
def sb : StateBytes (Cut R) (8 * ProvableType.size (Cut R)) :=
  (Compose.stateBytesFor (CutDigest.rel (Cut R))).toStateBytes

end Cells

/-! ## 3. The step: the rounds gadget and the merge gadget -/

section Step

/-- The rounds gadget's input: the carry cells and its own cells. -/
structure RdIn (Hr : TypeMap) (F : Type) where
  carry : CarryC F
  h : Hr F
deriving ProvableStruct

/-- **The rounds gadget** for the declared rounds `ds` on the chain labelled `lab` (RC-1 stage 2b:
one `RoundReader` per round, threaded on the carry, `ReadOfSpecFact` per round; K11's items have no
root). From carry cells standing for `c`, the rounds read from the carry with the items and nonces
`wsOf h` give the views `viewsOf h` and a carry `c'` the out-cells stand for; roots and work flag
kept. -/
structure Rounds (lab : ℕ) (ds : List Fmt.DeclaredRound) where
  Hr : TypeMap
  [iHr : ProvableType Hr]
  wsOf : Hr (F P) → List (List Fmt.ItemValue × ℕ)
  viewsOf : Hr (F P) → List Fmt.RoundView
  circuit : GeneralFormalCircuit (F P) (RdIn Hr) CarryC
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ c : ChainCarry, i.carry.Holds c →
    ∃ c', readRounds lab c ds (wsOf i.h) = some (viewsOf i.h, c') ∧ o.Holds c' ∧
      c'.roots = c.roots ∧ c'.work = c.work

attribute [instance] Rounds.iHr

/-- The merge gadget's input: the core handle, the rounds gadget's cells, its own cells. -/
structure MIn (Hr Hm : TypeMap) (F : Type) where
  recH : Digest32 F
  rd : Hr F
  h : Hm F
deriving ProvableStruct

/-- **The merge gadget** (K11's decision on the core handle: the cell form of `K11.hear1`, a later
card): if the input handle is `s`'s erased core's (`coreHdl`), `headMergeDecide` accepts the rounds
gadget's views and the output is the new erased core's handle, or the cut hash collides. -/
structure Merge (H : CutHashI) (mp : HeadMergeP) {lab : ℕ}
    {ds : List Fmt.DeclaredRound} (RG : Rounds lab ds) where
  Hm : TypeMap
  [iHm : ProvableType Hm]
  circuit : GeneralFormalCircuit (F P) (MIn RG.Hr Hm) Digest32
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ s : S, digestOf i.recH = coreHdl H s →
    (∃ s', headMergeDecide mp s ((RG.viewsOf i.rd).map noDigest) = .ok s' ∧
      digestOf o = coreHdl H s') ∨ H.Collision

attribute [instance] Merge.iHm

/-- The step's own cells: the rounds gadget's and the merge gadget's. -/
structure SH (Hr Hm : TypeMap) (F : Type) where
  rd : Hr F
  m : Hm F
deriving ProvableStruct

variable {lab ft : ℕ} {mp : HeadMergeP} {H : CutHashI} (R : ℕ)
  (RG : Rounds lab (rounds mp)) (MG : Merge H mp RG)

/-- **The step row's circuit**: the rounds on the carry cells, the merge on the core handle; the
rest's log cells and the roots are copied. -/
def stepMain (a : Var (KX (Cut R) (SH RG.Hr MG.Hm)) (F P)) : Circuit (F P) (Var (Cut R) (F P)) := do
  let c ← RG.circuit ⟨⟨a.x.carry.r, a.x.carry.rho⟩, a.h.rd⟩
  let d ← MG.circuit ⟨a.x.core.coreH, a.h.rd, a.h.m⟩
  return ⟨⟨d⟩, a.x.rest, ⟨c.r, c.rho, a.x.carry.nRoots, a.x.carry.roots⟩⟩

instance stepElaborated : ElaboratedCircuit (F P) (KX (Cut R) (SH RG.Hr MG.Hm)) (Cut R)
    (stepMain R RG MG) := by
  elaborate_circuit

/-- What the step row says: the two gadgets' specs at the row's cells, the rest and roots copied. -/
def StepSpec (a : KX (Cut R) (SH RG.Hr MG.Hm) (F P)) (o : Cut R (F P)) (d : ProverData (F P)) :
    Prop :=
  RG.circuit.Spec ⟨⟨a.x.carry.r, a.x.carry.rho⟩, a.h.rd⟩ ⟨o.carry.r, o.carry.rho⟩ d ∧
    MG.circuit.Spec ⟨a.x.core.coreH, a.h.rd, a.h.m⟩ o.core.coreH d ∧ o.rest = a.x.rest ∧
    o.carry.nRoots = a.x.carry.nRoots ∧ o.carry.roots = a.x.carry.roots

/-- **The K11 step** as a general circuit. -/
def step : GeneralFormalCircuit (F P) (KX (Cut R) (SH RG.Hr MG.Hm)) (Cut R) where
  main := stepMain R RG MG
  elaborated := stepElaborated R RG MG
  Spec a o d := StepSpec R RG MG a o d
  ProverAssumptions a data hint :=
    RG.circuit.ProverAssumptions ⟨⟨a.x.carry.r, a.x.carry.rho⟩, a.h.rd⟩ data hint ∧
      MG.circuit.ProverAssumptions ⟨a.x.core.coreH, a.h.rd, a.h.m⟩ data hint
  channelsWithRequirements := RG.circuit.channelsWithRequirements ++ MG.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [stepMain, StepSpec]
    obtain ⟨h1, h2⟩ := h_holds
    exact ⟨⟨h1 (RG.assume _ _), h2 (MG.assume _ _)⟩, Or.inr (RG.assume _ _), Or.inr (MG.assume _ _)⟩
  completeness := by
    circuit_proof_start [stepMain]
    obtain ⟨h1, h2⟩ := h_assumptions
    exact ⟨h1, h2⟩

end Step

/-! ## 4. The step's duty, the kind, its soundness -/

section Kind

open Air.Flat

variable {lab ft : ℕ} {mp : HeadMergeP} {H : CutHashI} (R : ℕ) (Inv : S → Prop)
  (RG : Rounds lab (rounds mp)) (MG : Merge H mp RG)

/-- **The step's duty** (`ChunkVm.StepOK`, one step of one position; RC-1's `fitsOfRead` gives the
views' fit): every state the cells stand for goes, by K11's position, to one the out-cells stand for, or the hash
collides. The chunk holds K11's position (`hpos`); K11's decision keeps `Inv` (`hI`, named). The new
record is behind the out cells by `rel1_frame`: the rest kept (`rest_of_decide`), the merge's new
handle, `Inv` kept. -/
theorem step_ok (hH : H.InStatement) (hI : InvKept mp Inv) {N : ℕ} (cuts : Cuts (seq lab ft mp) N)
    (i : Fin N) (hpos : cuts.pos i.val = 0) :
    ∀ a o d, (step R RG MG).Spec a o d → StepOK cuts i (Holds R Inv H hH) 1 1 a.k.val a.x o := by
  rintro a o d ⟨hR, hM, hrest, hn, hrt⟩ hk1 hk2 ⟨s, c⟩ ⟨hrec, hcar⟩
  have hk : a.k.val = 1 := by omega
  obtain ⟨c', hread, hout, hroots, hwork⟩ := RG.sound _ _ _ hR c ⟨hcar.1, hcar.2.1⟩
  rcases MG.sound _ _ _ hM s (rel1_core hrec) with ⟨s', hdec, hd⟩ | hc
  · have hrel : (firstRelHS Inv H hH).Rel (o.core, o.rest) s' := by
      rw [hrest]
      exact rel1_frame hrec (rest_of_decide mp hdec) o.core hd (hI s s' _ (rel1_inv hrec) hdec)
    refine Or.inl ⟨(s', c'), ⟨hrel, hout.1, hout.2, ?_, ?_, ?_⟩, ?_⟩
    · rw [hn]; exact hcar.2.2.1
    · rw [hroots, hn, hrt]; exact hcar.2.2.2.1
    · rw [hwork]; exact hcar.2.2.2.2
    · rw [hk, hpos]
      exact segment_of_decide lab ft mp _ _ hread (fitsOfRead lab c c' _ _ _ hread (drawsCounted mp)) hdec
  · exact Or.inr (hH hc)

/-- The chunk's chain name. -/
def chainName : String := "chain:k11"

open Air.Flat.WitnessGeneration (Cell)

/-- **The K11 chunk kind**: for any cut hash `H` (its cut-digest gadget `G`; `hHs`: it is the
statement's `stateHash`, as `ChunkSpecR` is stated with it), any chunk `i` of a cut schedule that
holds K11's position (`hpos`, `hlen`) and is not the arm's first (`hi`; its start clause is
vacuous). `Inv` is kept by K11's decision (`hI`, a named hypothesis). -/
def kind (hH : H.InStatement) (hI : InvKept mp Inv) (hHs : H.hash = stateHash) (G : CutDigest.Gadget H (Cut R))
    {nP nO N : ℕ} (cuts : Cuts (seq lab ft mp) N) (i : Fin N)
    (hi : i.val ≠ 0) (hpos : cuts.pos i.val = 0) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x) (name : String)
    (hstepN : ∀ ch ∈ (step R RG MG).channelsWithGuarantees ++ (step R RG MG).channelsWithRequirements,
      ch.name ≠ name)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (Cut R)) (F P) → SH RG.Hr MG.Hm (Cell (F P)))
    (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
    (stepPad : StepIn (Cut R) (SH RG.Hr MG.Hm) (F P)) (entryPad : EnIn (Cut R) (F P))
    (exitPad : ExIn (Cut R) unit (F P)) :
    Kind nP nO (rel R Inv H hH) cuts (sb R) Start Finish i (Cut R) (Holds R Inv H hH) 1 1 name :=
  ChunkVm.Std.kind (rel R Inv H hH) G cuts (sb R) Start Finish i (fun _ => rfl) hHs
    (fun h => absurd h hi) hfin 1 1 name
    (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num) hlen (step R RG MG)
    (fun _ _ => trivial) (step_ok R Inv RG MG hH hI cuts i hpos) hstepN hG stepHint entryHint stepPad
    entryPad exitPad

/-- **Ensemble soundness**: every sound VM ensemble whose verifier is the K11 kind's (the hash chips,
the round-fact tables the rounds gadget pulls, the record-blob chips, the kind's VM) gives
`ChunkSpecR` for the K11 chunk at every balance check. -/
theorem soundness (hH : H.InStatement) (hI : InvKept mp Inv) (hHs : H.hash = stateHash) (G : CutDigest.Gadget H (Cut R))
    {nP nO N : ℕ} (cuts : Cuts (seq lab ft mp) N) (i : Fin N)
    (hi : i.val ≠ 0) (hpos : cuts.pos i.val = 0) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x) (name : String)
    (hstepN : ∀ ch ∈ (step R RG MG).channelsWithGuarantees ++ (step R RG MG).channelsWithRequirements,
      ch.name ≠ name)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (Cut R)) (F P) → SH RG.Hr MG.Hm (Cell (F P)))
    (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
    (stepPad : StepIn (Cut R) (SH RG.Hr MG.Hm) (F P)) (entryPad : EnIn (Cut R) (F P))
    (exitPad : ExIn (Cut R) unit (F P)) {balance : Balance (F P)}
    (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kind R Inv RG MG hH hI hHs G cuts i hi hpos hlen Start Finish hfin name hstepN
      hG stepHint entryHint stepPad entryPad exitPad).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (rel R Inv H hH) cuts (sb R) Start Finish i) :=
  (kind R Inv RG MG hH hI hHs G cuts i hi hpos hlen Start Finish hfin name hstepN hG stepHint entryHint
    stepPad entryPad exitPad).soundness ens hv hA

/-- **An accepted K11 chunk, unpacked to `k11_decide`**: for the chunk's public cells, every record
and carry behind `digIn` goes to a record and carry behind `digOut` by the rounds read from the carry
(views `rs`, which fit) and K11's decision, in `k11_decide`'s terms (head open, nothing owed, the
merge's tape, `hear1` on the laid claim and slot, stretch used up, the plan's next slot, the new
record), or a hash collides. -/
theorem accepted_decide (hH : H.InStatement) {nP nO N : ℕ} (cuts : Cuts (seq lab ft mp) N)
    (i : Fin N) (hpos : cuts.pos i.val = 0) (hlen : cuts.pos (i.val + 1) = 1)
    {Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop} {pc : ChunkPub nP nO (F P)}
    (h : ChunkSpecR (rel R Inv H hH) cuts (sb R) Start Finish i pc) (x : Cut R (F P)) (s : S)
    (c : ChainCarry) (hx : digestOf pc.digIn = stateHash ((sb R).enc x)) (hs : Holds R Inv H hH x (s, c)) :
    (∃ (x' : Cut R (F P)) (s' : S) (c' : ChainCarry),
      digestOf pc.digOut = stateHash ((sb R).enc x') ∧ Holds R Inv H hH x' (s', c') ∧
      ∃ (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView),
        readRounds lab c (rounds mp) ws = some (rs, c') ∧ roundsFit (rounds mp) rs = true ∧
        Decided mp s s' rs) ∨ HashCollision := by
  rcases h.2 x (s, c) hx hs with ⟨x', ⟨s', c'⟩, hd, hrel, hseg, -⟩ | hc
  · rw [hpos, hlen] at hseg
    obtain ⟨ws, rs, hr, hf, hdec⟩ := segment_decide lab ft mp hseg
    exact Or.inl ⟨x', s', c', hd, hrel, ws, rs, hr, hf, hdec⟩
  · exact Or.inr hc

/-! ### The instance: today's hash, the cut schedule with K11's chunk second -/

/-- A schedule of two chunks: chunk 0 is the arm's part in front (empty here), chunk 1 holds K11's
position. -/
def cuts2 : Cuts (seq lab ft mp) 2 where
  pos j := if j ≤ 1 then 0 else 1
  zero := rfl
  last := rfl
  mono j _ := by split_ifs <;> omega

/-- `cuts2` holds K11's position in chunk 1. -/
theorem cuts2_pos : (cuts2 (lab := lab) (ft := ft) (mp := mp)).pos (1 : Fin 2).val = 0 := rfl
theorem cuts2_len : (cuts2 (lab := lab) (ft := ft) (mp := mp)).pos ((1 : Fin 2).val + 1) =
    (cuts2 (lab := lab) (ft := ft) (mp := mp)).pos (1 : Fin 2).val + 1 * 1 := rfl

/-- **Today's cut digest** on K11's cut cells (BLAKE2b, `stateHashI`); the size bounds are checked
per instance (`R`, the chain's root slots, is plan data). -/
def gadget (h2 : 2 ≤ ProvableType.size (Cut R)) (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64) :
    CutDigest.Gadget stateHashI (Cut R) :=
  haveI : NeZero (ProvableType.size (Cut R)) := ⟨by omega⟩
  CutDigest.blake2b (Cut R) h2 hL

/-- **The K11 kind today**: hash `stateHashI` (`stateHashI_inStatement`, `rfl`), its BLAKE2b cut
digest, K11's position in chunk 1 of `cuts2`; every ensemble with its verifier gives `ChunkSpecR`. -/
theorem soundness_today (RG : Rounds lab (rounds mp)) (MG : Merge stateHashI mp RG) (hI : InvKept mp Inv)
    (h2 : 2 ≤ ProvableType.size (Cut R)) (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64)
    {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
    (hfin : (1 : Fin 2).val + 1 = 2 → ∀ pub x, Finish pub x) (name : String)
    (hstepN : ∀ ch ∈ (step R RG MG).channelsWithGuarantees ++ (step R RG MG).channelsWithRequirements,
      ch.name ≠ name)
    (hG : ∀ ch ∈ (gadget R h2 hL).circuit.channelsWithGuarantees ++
      (gadget R h2 hL).circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (Cut R)) (F P) → SH RG.Hr MG.Hm (Cell (F P)))
    (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
    (stepPad : StepIn (Cut R) (SH RG.Hr MG.Hm) (F P)) (entryPad : EnIn (Cut R) (F P))
    (exitPad : ExIn (Cut R) unit (F P)) {balance : Balance (F P)}
    (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kind R Inv RG MG stateHashI_inStatement hI rfl (gadget R h2 hL)
      (cuts2 (lab := lab) (ft := ft) (mp := mp)) 1 (by decide)
      (cuts2_pos (lab := lab) (ft := ft) (mp := mp)) (cuts2_len (lab := lab) (ft := ft) (mp := mp))
      Start Finish hfin name hstepN hG stepHint entryHint stepPad entryPad exitPad).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (rel R Inv stateHashI stateHashI_inStatement)
        (cuts2 (lab := lab) (ft := ft) (mp := mp)) (sb R) Start Finish 1) :=
  soundness R Inv RG MG stateHashI_inStatement hI rfl (gadget R h2 hL)
    (cuts2 (lab := lab) (ft := ft) (mp := mp)) 1 (by decide)
    (cuts2_pos (lab := lab) (ft := ft) (mp := mp)) (cuts2_len (lab := lab) (ft := ft) (mp := mp))
    Start Finish hfin name hstepN hG stepHint entryHint stepPad entryPad exitPad ens hv hA

end Kind

/-! ## 5. The claim: CL-1's `FactB`, the in-chunk channel -/

section Claim

open FlashVerify.Lane.Batch (ClaimAppend ClaimAppendC ClaimLedger ClaimPos encClaims canonCls
  decClaims append_stepR)

variable {each : ℕ × String → List Cl → S → Except String Unit} {bs : List (Block S Cl)}
  {order : List (ℕ × String)}

/-- K11's message for its run: index in the order, count handed in, the claim's cells. -/
def k11Msg (run base : ℕ) (ys : List Cl) : ClaimAppend := ⟨run, base, ys.length, encClaims ys⟩

theorem claims_lookup (mp : HeadMergeP) :
    (headClaimMergeKind mp).claims.lookup "the merge" = some headMergeClaim := rfl

/-- **The run part of K11's fact**: K11's block at the order's index, its run `"the merge"` goes to
`(ys, s')`, the link's test passes. -/
theorem k11_runFact (mp : HeadMergeP) {m : ClaimAppend} {j : ℕ} {s s' : S} {ys : List Cl}
    (ho : order[m.run]? = some (j, "the merge")) (hb : bs[j]? = some (headClaimMergeKind mp))
    (hr : headMergeClaim m.base s = .ok (ys, s')) (he : each (j, "the merge") ys s' = .ok ()) :
    m.RunFact each bs order s ys s' :=
  ⟨(j, "the merge"), ho, headMergeClaim, by simp [hb, claims_lookup], hr, he⟩

/-- **K11's fact for a run with flag `b`** (CL-1's `ClaimAppend.FactB`) for the message
`⟨run, base, ys.length, encClaims ys⟩`; canonicity asked only when logged. -/
theorem k11_factB (b : Bool) (mp : HeadMergeP) {run base j : ℕ} {s s' : S} {ys : List Cl}
    (ho : order[run]? = some (j, "the merge")) (hb : bs[j]? = some (headClaimMergeKind mp))
    (hr : headMergeClaim base s = .ok (ys, s')) (he : each (j, "the merge") ys s' = .ok ())
    (hc : b = true → canonCls ys) : (k11Msg run base ys).FactB b each bs order s ys s' :=
  ⟨k11_runFact mp (m := k11Msg run base ys) ho hb hr he, rfl, fun h => ⟨hc h, rfl⟩⟩

/-- **K11's fact from decoding** (CL-1's `FactB.ofDec`): any message whose items decode to the
run's claims; canonicity comes from the decode. -/
theorem k11_factB_ofDec (b : Bool) (mp : HeadMergeP) {m : ClaimAppend} {j : ℕ} {s s' : S}
    {ys : List Cl} (ho : order[m.run]? = some (j, "the merge"))
    (hb : bs[j]? = some (headClaimMergeKind mp)) (hr : headMergeClaim m.base s = .ok (ys, s'))
    (he : each (j, "the merge") ys s' = .ok ()) (hk : m.k = ys.length)
    (hd : b = true → decClaims m.k m.items = some (ys, [])) : m.FactB b each bs order s ys s' :=
  ClaimAppend.FactB.ofDec (k11_runFact mp ho hb hr he) hk hd

/-- **One claim run on the in-chunk channel** (the `ClaimPos` form of CL-1's `claim_chunk_step`):
the ledger part's spec (`PosSpecB`, Batch's gadget), its cells standing for the ledger, the per-run
invariant and the lane's fact give upstream's claim step, the new cells standing for the pushed
ledger, the invariant kept and the counter on (`ClaimPos.holds_push`, then `append_stepR`). -/
theorem claimPos_step {logged : ℕ → Bool} {ys : ℕ → List Cl} {x x' : ClaimPos (F P)}
    {L : ClaimLedger} {y : List Cl × S} {c : ClaimAppendC (F P)} {items : List (F P)} {s' : S}
    (hx : x.Holds L) (hI : L.InvR logged ys y)
    (hs : ClaimLedger.PosSpecB (logged L.run) x c items x')
    (hf : (c.msg items).FactB (logged L.run) each bs order y.2 (ys L.run) s') :
    claimStep each bs order L.run y = some (y.1 ++ ys L.run, s') ∧
      x'.Holds (L.pushB (logged L.run) (c.msg items)) ∧
      (L.pushB (logged L.run) (c.msg items)).InvR logged ys (y.1 ++ ys L.run, s') ∧
      (L.pushB (logged L.run) (c.msg items)).run = L.run + 1 := by
  obtain ⟨ha, hx'⟩ := ClaimPos.holds_push hs hx
  obtain ⟨-, hstep, hI', hr⟩ := append_stepR hI ha hf
  exact ⟨hstep, hx', hI', hr⟩

/-- **K11's claim into the ledger** (the claim phase's step at K11's run): at the ledger's counter
the order names K11's run; the run on the record gives K11's one claim, which is `pscRow`'s form on
the merge's sumcheck (`K11.k11_claim`); the message's items decode to it (if logged). Then upstream's
claim step holds at the ledger's counter, the ledger's channel cells stand for the pushed ledger and
the per-run invariant is kept. -/
theorem k11_claim_step (mp : HeadMergeP) {logged : ℕ → Bool} {ys : ℕ → List Cl}
    {x x' : ClaimPos (F P)} {L : ClaimLedger} {y : List Cl × S} {c : ClaimAppendC (F P)}
    {items : List (F P)} {j : ℕ} {a : HeadOwn} {wo : WsForkOut} {f : Aff} {q : Psc} {G : Fork}
    {u : Tape} (hx : x.Holds L) (hI : L.InvR logged ys y)
    (hs : ClaimLedger.PosSpecB (logged L.run) x c items x')
    (ho : order[L.run]? = some (j, "the merge")) (hb : bs[j]? = some (headClaimMergeKind mp))
    (ha : y.2.here = .head a) (hw : a.wo = some wo)
    (hrow : Fl.pscRow wo.p wo.fvp {} a.F [] = some ((f, q), G, u))
    (hys : ys L.run = [{ form := f }])
    (he : each (j, "the merge") (ys L.run) { y.2 with here := .head { a with F := G } } = .ok ())
    (hk : c.k.val = 1)
    (hd : logged L.run = true → decClaims c.k.val items = some (ys L.run, [])) :
    claimStep each bs order L.run y =
        some (y.1 ++ ys L.run, { y.2 with here := .head { a with F := G } }) ∧
      x'.Holds (L.pushB (logged L.run) (c.msg items)) ∧
      (L.pushB (logged L.run) (c.msg items)).InvR logged ys
        (y.1 ++ ys L.run, { y.2 with here := .head { a with F := G } }) := by
  have hrun : (c.msg items).run = L.run := (ClaimPos.holds_push hs hx).1.1
  have hr : headMergeClaim (c.msg items).base y.2 =
      .ok (ys L.run, { y.2 with here := .head { a with F := G } }) := by
    rw [hys]
    exact (K11.k11_claim _ _ _ _).mpr ⟨a, wo, f, q, G, u, ha, hw, hrow, rfl, rfl⟩
  have hf := k11_factB_ofDec (each := each) (bs := bs) (logged L.run) mp (m := c.msg items)
    (by rw [hrun]; exact ho) hb hr he (by rw [hys]; exact hk) hd
  obtain ⟨h1, h2, h3, -⟩ := claimPos_step hx hI hs hf
  exact ⟨h1, h2, h3⟩

/-! ### If the merge claim crosses a cut (lead b9edd38)

Today it does not: K11's claim run (`headMergeClaim`) is a step of the claim phase, inside K9's
batching block (the door chunk), and reads the merge's output `a.wo` from the record, which crosses
as the record's core handle (`Cut.core`). The claim is produced and consumed in the door chunk, on the in-chunk
channel. Should a schedule produce it in one chunk and consume it in another, it crosses as a
plan-determined skeleton plus a value blob hashed through `CutHashI` (Batch's coming `ClaimCut` over
values, `skeleton_of_plan`). That crossing is the named premise `ClaimCrossFact`, shaped for Batch's
lemma: same skeleton and same value-blob handle give the same claims, or the hash collides. -/

/-- **Premise (Batch's coming lemma)**: claims with the same plan skeleton `skel` and the same handle
of their value cells `vals` (one blob, `BlobFor.cellList`, hash `H`) are the same, or `H` collides. -/
def ClaimCrossFact (H : CutHashI) {α : Type} (skel : List Cl → α) (vals : List Cl → List (F P)) :
    Prop :=
  ∀ ys ys' : List Cl, skel ys = skel ys' →
    Ledger.BlobFor.cellList.handle H (vals ys) = Ledger.BlobFor.cellList.handle H (vals ys') →
    ys = ys' ∨ H.Collision

/-- **K11's claim across a cut**: a reader in another chunk that holds the plan's skeleton and the
value handle K11's chunk wrote reads K11's one claim (`pscRow`'s form), or the hash collides. -/
theorem k11_claim_cross {H : CutHashI} {α : Type} {skel : List Cl → α}
    {vals : List Cl → List (F P)} (hX : ClaimCrossFact H skel vals) (hH : H.InStatement)
    (n : ℕ) {s s' : S} {ys ys' : List Cl} (hr : headMergeClaim n s = .ok (ys, s'))
    (hsk : skel ys' = skel ys)
    (hv : Ledger.BlobFor.cellList.handle H (vals ys') = Ledger.BlobFor.cellList.handle H (vals ys)) :
    (∃ (a : HeadOwn) (wo : WsForkOut) (f : Aff) (q : Psc) (G : Fork) (u : Tape),
      s.here = .head a ∧ a.wo = some wo ∧ Fl.pscRow wo.p wo.fvp {} a.F [] = some ((f, q), G, u) ∧
      ys' = [{ form := f }]) ∨ HashCollision := by
  rcases hX ys' ys hsk hv with rfl | hc
  · obtain ⟨a, wo, f, q, G, u, ha, hw, hrow, hys, -⟩ := (K11.k11_claim n s _ s').mp hr
    exact Or.inl ⟨a, wo, f, q, G, u, ha, hw, hrow, hys⟩
  · exact Or.inr (hH hc)

end Claim

end FlashVerify.Lane.Head.K11Chunk
