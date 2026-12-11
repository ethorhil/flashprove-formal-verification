import FlashVerify.Lane.Head.K6Step
import FlashVerify.Lane.Head.RoundChannel.Facts
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Lane.Head.FirstCoreH

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-C: K6's chunk kind (the output head's own rounds) on the ChunkVm chain

K6 is one block (`HeadCaller.kindWithJoin`, K6-2) with 82 rounds, no oracle and no column, and four
claim runs. Contract 16.2 rule 0 cuts only at block boundaries, so the whole block is **one step of
one position** of a chunk (as K7: `n = 1`, `w = 1`), in the standard many-row form
(`ChunkVm.Std.kind`).

* §1 **K6 owes no column**: `k6_noOpens`, `k6_groupsOf`, `k6_grouped`, `k6_colsMatch`.
* §2 **The block step from the round channel and the decision** (value level):
  `K6Decided` is the right side of K6-2's `k6_decide`; **`k6_blockStep`**: rounds read from the
  chain carry (RC-1's `BlockReads`), with RC-1's facts `ReadyOfReadsFact` and `StepOfReadyFact`, and
  K6's decision accepted (`k6_decide`) give upstream's `Contract.blockStep` at K6's block. RC-1's draw premise is
  proved: `k6_drawsCounted` (every head round counts its draws, `rounds_counted`).
* §3 **The sequence and the cut cells**: `readSeq lab ft bs` is a chain's flat block list read from
  the transcript: position `j` reads block `j`'s rounds at the chain carry (`readRounds`) and runs
  `blockStep` (`Compose.blocksSeq` with the views read, not handed). Cut cells `K6Cells`
  (RE-STATED 15 Nov, head-6, rulings 242/250/251): the record's core handle `core : CoreHCut` and
  rest log `rest : RestCut` (chain 1's one form), and the carry `CarryCut 0` (K6 sends no root). The
  record form is a parameter `RF : RecH6 S` (a relation on the core and rest cells up to `RF.E`, the
  handle `RF.hdl` the core cells hold, and a transport `RF.frame` for a step that keeps `RF.Kept`);
  at the first chain it is **`recH6First Inv H hH`**, i.e. `Serial.FirstSplit.firstRelHS`, up to
  `ErasedEq`, with `hdl := FirstCoreH.coreHdl H`. `rel6 RF` is a `StateRelR` up to `E6 RF` (the
  carry exact, the record up to `RF.E`), unique by RC-1's `carryCutUnique` and `RF.unique`. The
  retired `encS`/`RecBinds`/`split6` form is gone.
* §4 **The row** `K6Row`: the step circuit, given as a gadget (its round readers are RC-1's
  `RoundReader`s, stage 2b; its decision part reads the record's blobs), with two duties stated on
  values: `reads` (the views read at the carry, `readRounds`) and `decides` (`K6Decided` on the
  record behind the handle), and the rest cells copied (`rest`). **`step_ok`**: the duties, and
  `KeptBy6 RF L p` (K6's decision keeps `RF.Kept`: a NAMED HYPOTHESIS), give `ChunkVm.StepOK` at
  K6's position.
* §5 **The kind and its soundness**: `kind` (`ChunkVm.Std.kind`, entry and exit the cut-digest
  gadget `G : CutDigest.Gadget H K6Cells`, the hash a parameter); **`chunkSoundR`**: every sound VM
  ensemble with the kind's verifier gives `Compose.ChunkSpecR` for K6's chunk at every balance
  check: an accepted chunk carries every record behind `digIn` through K6's `blockStep` (whose
  decision is `k6_decide`'s) to a record behind `digOut`, or a collision.
* §6 **The four claims through CL-1's in-chunk channel** (no claim crosses a cut, no hash):
  `pos_chunk_step` (the `ClaimPos` form of CL-1's `claim_chunk_step`) and `k6_pos_step`: a claim
  row's channel spec and K6's `FactB` (K6-2b, by decoding) give upstream's claim step.
  **No K6 claim crosses a cut** (lead decision b9edd38 needs no premise here): K6's four runs are
  `Block.claims` runs, which upstream calls in the link's claim phase (`claimsInBy`, inside K9's
  batching block, rule 0: never cut) on the record K6's decision left. That record crosses from
  K6's chunk as state (`core`, `rest`), not as claims; the runs' claims are made and read by K9 in the
  claim-phase chunk, so they stay on the in-chunk channel.

**Request and reply (ruling 250(b)/266, route (c)), and a padding caveat.** K6's decision reads
tokens only at the checked positions `r+1..e` (upstream `HeadCells`:58), with `r = nP-1` and
`e = nP-1+nO` from `PubIn` (upstream `RequestOfTokens`:45-52), so K6's cut opens only blob 1 of the
core (`here`) and needs no rest-log read gadget. CAVEAT (head-5, `trace-tokens-hwk.md`, INFERRED): upstream
laws that take `htok` over all `t < 1024` (`K06Means`:90, `K6Cut`:308, `K6Own24`:210, `K6Comp`:105,
`K6Index`:140, `LibLetters`:56) need the padding positions to agree too; a route that CITES them pays
that cost even though the decision never reads padding. The all-`T` range test is the start's
(`S.reqOk`), not K6's.

RC-1's facts are used as proved (stage 2a, `RoundChannel/Facts.lean`: `readyOfReads`, `stepOfReady`,
`carryCutUnique`). The row gadget `K6Row` is filled by K6-D (`Lane/Head/K6HearRow.lean`:
`K6Hear.row`, and `K6Hear.chunkSoundR_hear` is `chunkSoundR` at it): its `reads` duty from a rounds
gadget (`K11Chunk.Rounds`, RC-1 stage 2b's round readers, a named structure), its `decides` duty
proved from K6's decision row in cells (`K6Hear.hearC`, `K6Hear.hear_sound`) with the named record
and tape premises `TapeLink6`, `RecOpen6`, `Lay6`. K6-1's `logits_of_digest` (token blob) is not used
by this chunk: the token data is read in the claim phase (K9's batching), not in K6's block step.
-/

namespace FlashVerify.Lane.Head.K6Chunk

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head
open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK)

/-! ## 1. K6 owes no column -/

section NoCols
variable {S Cl : Type}

/-- Declared rounds that read no stored part and open no tree are owed no column group. -/
theorem groupsOf_noReads (ft : ℕ) : ∀ (ds : List Fmt.DeclaredRound) (drs : List Fmt.Drawn),
    (∀ d ∈ ds, d.stored = [] ∧ d.opens = []) → groupsOf ft ds drs = []
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, R :: Rs, h => by
    have hd := h d List.mem_cons_self
    simp only [groupsOf, hd.1, hd.2, List.map_nil, List.nil_append]
    exact groupsOf_noReads ft ds Rs fun d' hd' => h d' (List.mem_cons_of_mem d hd')

/-- **K6's rounds read nothing** (`Par.declare`: "none opens a tree or a stored table"). -/
theorem k6_noOpens (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) :
    ∀ d ∈ (kindWithJoin look L link piece p).rounds, d.stored = [] ∧ d.opens = [] := by
  intro d hd
  change d ∈ p.declare (let _ := p.sizes; Head.rounds) at hd
  simp only [Par.declare, List.mem_map] at hd
  obtain ⟨r, -, rfl⟩ := hd
  exact ⟨rfl, rfl⟩

theorem k6_groupsOf (ft : ℕ) (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par)
    (drs : List Fmt.Drawn) : groupsOf ft (kindWithJoin look L link piece p).rounds drs = [] :=
  groupsOf_noReads ft _ drs (k6_noOpens look L link piece p)

/-- `decide` is handed no group. -/
theorem k6_grouped (ft : ℕ) (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par)
    (rs : List Fmt.RoundView) :
    groupedCols ft (kindWithJoin look L link piece p).rounds rs [] = [] := by
  unfold groupedCols
  rw [k6_groupsOf]
  rfl

/-- No column is owed, none is handed: the column match holds. -/
theorem k6_colsMatch (ft : ℕ) (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par)
    (rs : List Fmt.RoundView) : ColsMatch ft (kindWithJoin look L link piece p).rounds rs [] := by
  unfold ColsMatch wantCols
  rw [k6_groupsOf]
  rfl

end NoCols

/-! ## 2. The block step from the round channel and the decision -/

section Step
variable {S Cl : Type}

/-- **K6's decision accepted** (the right side of `K6Step.k6_decide`). -/
def K6Decided (L : Seat S) (p : Par) (s : S) (rs : List Fmt.RoundView) (s' : S) : Prop :=
  ∃ (g : Given) (y : _) (H : HeardAll) (F : OnBytes.Model.Fork) (left : List Fmt.RoundView)
    (s1 s2 : S),
    given p L s = .ok g ∧
    First.Tape.tapeT { rows := fun e => e.name == "BAT-sigma" } rs
      ((p.declare (Head.rounds)).map (·.entry)) = some y ∧
    Head.hear (L.ledger s) rs = some (H, F, left) ∧
    left.isEmpty = true ∧ L.setLedger s F = .ok s1 ∧ L.setHeard s1 H = .ok s2 ∧
    s' = L.setWeightClaim s2
      ((fun (_ : Given) (_ : Behind) => forTheMerge) g ⟨H.1, H.2.1, H.2.2⟩)

/-- `K6Decided` is K6's decision (`k6_decide`). -/
theorem k6_decided_iff (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) (s s' : S)
    (rs : List Fmt.RoundView) :
    (kindWithJoin look L link piece p).decide s rs [] = .ok s' ↔ K6Decided L p s rs s' :=
  K6Step.k6_decide look L link piece p s s' rs

/-- A head round counts its draws: a draw that is never 0 comes with at least one draw. -/
def Counted (r : Round) : Prop := r.notZero = true → 1 ≤ r.drawn

/-- **Every head round counts its draws** (plan side, any sizes: only "PSC Y" is `notZero`, and it
draws one). -/
theorem rounds_counted [Head.Sizes] : ∀ r ∈ (Head.rounds), Counted r := by
  simp only [Counted]
  simp [Head.rounds, Norm.rounds, FinalNorm.rounds, drawPoint.rounds, sendThenBatch.rounds,
    level.rounds, sumcheck.rounds, K6Step.lNI_one]
  aesop

/-- **K6's rounds count their draws** (`DrawsCounted`; K11-C's `drawsCounted`, here for any `p`):
discharges RC-1's draw premise at K6's block. -/
theorem k6_drawsCounted (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) :
    ∀ d ∈ (kindWithJoin look L link piece p).rounds, DrawsCounted d := by
  intro d hd
  change d ∈ p.declare (let _ := p.sizes; Head.rounds) at hd
  simp only [Par.declare, List.mem_map] at hd
  obtain ⟨r, hr, rfl⟩ := hd
  have hc : Counted r := @rounds_counted p.sizes r hr
  unfold DrawsCounted Round.entry
  dsimp only
  split
  · exact hc ‹_›
  · exact Nat.zero_le _

/-- **K6's block step**: the rounds read in order from the chain carry (`readRounds`, RC-1's
`BlockReads` with no column) and K6's decision accepted at the views without digest give upstream's
`blockStep` (RC-1's `ReadyOfReadsFact`, `StepOfReadyFact`; the draws counted by
`k6_drawsCounted`). -/
theorem k6_blockStep (lab ft : ℕ)
    (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) (c c' : ChainCarry)
    (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView) (s s' : S)
    (hrd : readRounds lab c (kindWithJoin look L link piece p).rounds ws = some (rs, c'))
    (hdec : K6Decided L p s (rs.map noDigest) s') :
    blockStep ft (kindWithJoin look L link piece p) s (rs, []) = some s' := by
  have hready := readyOfReads lab ft _ c ws (rs, []) c' ⟨hrd, k6_colsMatch ft look L link piece p rs⟩
    (k6_drawsCounted look L link piece p)
  refine stepOfReady ft _ s s' (rs, []) hready ?_
  show (kindWithJoin look L link piece p).decide s (rs.map noDigest)
    (groupedCols ft (kindWithJoin look L link piece p).rounds rs []) = .ok s'
  rw [k6_grouped]
  exact (k6_decided_iff look L link piece p s s' _).mpr hdec

/-- **K6's block step at the block at its index** (`K6Step.K6Block`, no wrapper named): as
`k6_blockStep`, at an entry record with `Pre`; the rounds are `kindWithJoin …`'s, and the block's
decision is `kindWithJoin …`'s where that returns. -/
theorem k6_blockStepB (lab ft : ℕ) {Pre : S → Prop} {B : Block S Cl}
    (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par)
    (hB : K6Step.K6Block Pre B look L link piece p) (c c' : ChainCarry)
    (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView) (s s' : S) (hp : Pre s)
    (hrd : readRounds lab c (kindWithJoin look L link piece p).rounds ws = some (rs, c'))
    (hdec : K6Decided L p s (rs.map noDigest) s') :
    blockStep ft B s (rs, []) = some s' := by
  have hready := readyOfReads lab ft B.rounds c ws (rs, []) c'
    ⟨by rw [hB.rounds]; exact hrd, by rw [hB.rounds]; exact k6_colsMatch ft look L link piece p rs⟩
    (by rw [hB.rounds]; exact k6_drawsCounted look L link piece p)
  refine stepOfReady ft _ s s' (rs, []) hready ?_
  show B.decide s (rs.map noDigest) (groupedCols ft B.rounds rs []) = .ok s'
  rw [hB.rounds, k6_grouped]
  exact hB.decide _ _ _ _ hp ((k6_decided_iff look L link piece p s s' _).mpr hdec)

end Step

/-! ## 3. The sequence read from the transcript, and K6's cut cells -/

section Seq
variable {S Cl : Type}

/-- **A chain's flat block list read from the transcript**: position `j` reads block `j`'s rounds
at the chain carry (`readRounds`, with the round witnesses) and runs upstream's `blockStep` on the
views read and the columns handed. (`Compose.blocksSeq` with the views read, not handed.) -/
def readSeq (lab ft : ℕ) (bs : List (Block S Cl)) : SeqSpec where
  σ := ChainCarry × S
  ω := fun _ => List (List Fmt.ItemValue × ℕ) × List OpenedColumn
  step := fun j x w =>
    match bs[j]? with
    | none => none
    | some b => (readRounds lab x.1 b.rounds w.1).bind fun r =>
        (blockStep ft b x.2 (r.1, w.2)).map fun s' => (r.2, s')
  len := bs.length
  inh := fun _ => ⟨([], [])⟩

/-- One position of `readSeq` is a segment of one step. -/
theorem segment_one (lab ft : ℕ) (bs : List (Block S Cl)) (j : ℕ) (x x' : ChainCarry × S)
    (w : List (List Fmt.ItemValue × ℕ) × List OpenedColumn)
    (h : (readSeq lab ft bs).step j x w = some x') : (readSeq lab ft bs).Segment j (j + 1) x x' := by
  refine ⟨fun _ => w, ?_⟩
  rw [Nat.add_sub_cancel_left]
  show ((readSeq lab ft bs).step j x w).bind ((readSeq lab ft bs).runFrom _ (j + 1) 0) = some x'
  rw [h]
  rfl

/-- **K6's position of the sequence** (no column): rounds read, then K6's block step. -/
theorem k6_seq_step (lab ft : ℕ)
    (bs : List (Block S Cl)) (j : ℕ) (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par)
    {Pre : S → Prop} {B : Block S Cl} (hb : bs[j]? = some B)
    (hB : K6Step.K6Block Pre B look L link piece p)
    (c c' : ChainCarry) (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView) (s s' : S)
    (hp : Pre s)
    (hrd : readRounds lab c (kindWithJoin look L link piece p).rounds ws = some (rs, c'))
    (hdec : K6Decided L p s (rs.map noDigest) s') :
    (readSeq lab ft bs).step j (c, s) (ws, []) = some (c', s') := by
  show (match bs[j]? with
    | none => none
    | some b => (readRounds lab c b.rounds ws).bind fun r =>
        (blockStep ft b s (r.1, [])).map fun s' => (r.2, s')) = _
  rw [hb]
  show (readRounds lab c B.rounds ws).bind (fun r => (blockStep ft B s (r.1, [])).map
    fun s' => (r.2, s')) = _
  rw [hB.rounds]
  simp only [hrd, Option.bind_some,
    k6_blockStepB lab ft look L link piece p hB c c' ws rs s s' hp hrd hdec, Option.map_some]

end Seq

/-- **K6's cut cells**: the record's core handle and rest log (chain 1's one form), and the chain
carry (K6 sends no root, so `CarryCut 0`). -/
structure K6Cells (F : Type) where
  core : Serial.FirstSplit.CoreHCut F
  rest : Serial.RestCut F
  carry : CarryCut 0 F
deriving ProvableStruct

section Rel

/-- **A record form on K6's record cells** (head-6, 15 Nov): the relation of the core and rest cells
to a record, up to `E`; the handle `hdl` the core cells hold; and the transport: a record that keeps
`Kept` from one behind the cells is behind the new handle beside the same rest cells. At the first
chain it is `recH6First` (`firstRelHS`). -/
structure RecH6 (S : Type) where
  E : S → S → Prop
  Rel : Serial.FirstSplit.CoreHCut (F P) → Serial.RestCut (F P) → S → Prop
  unique : ∀ c r s s', Rel c r s → Rel c r s' → E s s' ∨ HashCollision
  hdl : S → ByteArray
  core : ∀ {c r s}, Rel c r s → digestOf c.coreH = hdl s
  Kept : S → S → Prop
  frame : ∀ {c r s s'}, Rel c r s → Kept s s' → ∀ c' : Serial.FirstSplit.CoreHCut (F P),
    digestOf c'.coreH = hdl s' → Rel c' r s'

/-- **The first chain's record form**: `firstRelHS Inv H hH` (rulings 242/250/251), up to `ErasedEq`;
the handle is the erased core's (`coreHdl`); a step keeps the rest and `Inv`. -/
def recH6First (Inv : First.S → Prop) (H : CutHashI) (hH : H.InStatement) : RecH6 First.S where
  E := Serial.ErasedEq
  Rel c r s := (Serial.FirstSplit.firstRelHS Inv H hH).Rel (c, r) s
  unique c r _ _ h h' := FirstCoreH.rel1_unique (c, r) h h'
  hdl := FirstCoreH.coreHdl H
  core h := FirstCoreH.rel1_core h
  Kept s s' := Serial.firstRest s' = Serial.firstRest s ∧ (Inv s → Inv s')
  frame h hk c' hc := FirstCoreH.rel1_frame h hk.1 c' hc (hk.2 (FirstCoreH.rel1_inv h))

variable {S : Type} (RF : RecH6 S)

/-- The cells stand for the carry and the record: the carry by `CarryCut.Holds`, the record by the
record form on the core and rest cells. -/
def Rel6 (x : K6Cells (F P)) (st : ChainCarry × S) : Prop :=
  x.carry.Holds st.1 ∧ RF.Rel x.core x.rest st.2

/-- K6's `E`: the carry exact, the record up to the form's `E`. -/
def E6 (a b : ChainCarry × S) : Prop := a.1 = b.1 ∧ RF.E a.2 b.2

/-- **K6's state relation** (`StateRelR` up to `E6 RF`): the carry by RC-1's `carryCutUnique`, the
record by `RF.unique`. -/
def rel6 : StateRelR (ChainCarry × S) (E6 RF) where
  Cells := K6Cells
  Rel := Rel6 RF
  unique := by
    intro x a b h h'
    rcases RF.unique x.core x.rest a.2 b.2 h.2 h'.2 with e | c
    · exact Or.inl ⟨carryCutUnique 0 x.carry a.1 b.1 h.1 h'.1, e⟩
    · exact Or.inr c

end Rel

/-! ## 4. The row -/

section Row
variable {S Cl : Type} (H : CutHashI) (RF : RecH6 S) (lab ft : ℕ) (look : K3.Seat S Cl)
  (L : Seat S) (link piece : ℕ) (p : Par) (name : String)

/-- **K6's step row as a gadget.** Its circuit carries the cut cells; its hint cells hold the round
witnesses and views (`wsOf`, `viewsOf`). Two duties, on values:
* `reads`: at cells standing for a carry `c`, the rounds read from `c` (`readRounds`, RC-1's round
  readers threaded through the carry, stage 2b) are the views, and the out-cells stand for the carry
  after them;
* `decides`: for every record whose handle the in-core cells hold, K6's decision accepts at the
  views (without digest) and the out-core cells hold the new record's handle, or the hash collides;
* `rest`: the rest's log cells are copied.
It uses no channel named `name` (the chain's). -/
structure K6Row where
  HS : TypeMap
  [iHS : ProvableType HS]
  circuit : GeneralFormalCircuit (F P) (KX K6Cells HS) K6Cells
  assume : ∀ a d, circuit.Assumptions a d
  wsOf : HS (F P) → List (List Fmt.ItemValue × ℕ)
  viewsOf : HS (F P) → List Fmt.RoundView
  reads : ∀ a o d, circuit.Spec a o d → ∀ c, a.x.carry.Holds c →
    ∃ c', readRounds lab c (kindWithJoin look L link piece p).rounds (wsOf a.h) =
      some (viewsOf a.h, c') ∧ o.carry.Holds c'
  decides : ∀ a o d, circuit.Spec a o d → ∀ s, digestOf a.x.core.coreH = RF.hdl s →
    (∃ s', K6Decided L p s ((viewsOf a.h).map noDigest) s' ∧ digestOf o.core.coreH = RF.hdl s') ∨
      H.Collision
  rest : ∀ a o d, circuit.Spec a o d → o.rest = a.x.rest
  noChain : ∀ ch ∈ circuit.channelsWithGuarantees ++ circuit.channelsWithRequirements,
    ch.name ≠ name

attribute [instance] K6Row.iHS

/-- **NAMED HYPOTHESIS: K6's decision keeps the record form's `Kept`** (at the first chain: the rest
`(book, roots, out, req)` and `Inv`; `setLedger`/`setHeard` write `here`, `setWeightClaim` is the
identity, so the rest part is expected provable at the stored seat; not proved here). -/
def KeptBy6 (L : Seat S) (p : Par) : Prop :=
  ∀ s (rs : List Fmt.RoundView) s', K6Decided L p s rs s' → RF.Kept s s'

variable {H RF lab ft look L link piece p name}

/-- **The step's duty at K6's position** (`ChunkVm.StepOK`, one step of one position): every state
the cells stand for goes, by `readSeq`'s step at K6's block, to one the out-cells stand for, or a
collision (RC-1's facts named). The new record is behind the out cells by `RF.frame` (rest copied,
`hK`). -/
theorem step_ok (hH : H.InStatement) (hK : KeptBy6 RF L p) (bs : List (Block S Cl)) {N : ℕ}
    (cuts : Cuts (readSeq lab ft bs) N) (i : Fin N)
    {B : Block S Cl} (hb : bs[cuts.pos i.val]? = some B)
    (hB : K6Step.K6Block (fun _ => True) B look L link piece p)
    (row : K6Row H RF lab look L link piece p name) :
    ∀ a o d, row.circuit.Spec a o d →
      StepOK cuts i (rel6 RF).Rel 1 1 a.k.val a.x o := by
  rintro a o d hs hk1 hk2 ⟨c, s⟩ ⟨hc, hr⟩
  have hk : a.k.val = 1 := by omega
  obtain ⟨c', hrd, hc'⟩ := row.reads a o d hs c hc
  rcases row.decides a o d hs s (RF.core hr) with ⟨s', hdec, hr'⟩ | hcol
  · left
    have hrel : RF.Rel o.core o.rest s' := by
      rw [row.rest a o d hs]; exact RF.frame hr (hK s _ s' hdec) o.core hr'
    refine ⟨(c', s'), ⟨hc', hrel⟩, ?_⟩
    rw [hk, show cuts.pos i.val + (1 - 1) * 1 = cuts.pos i.val by omega,
      show cuts.pos i.val + 1 * 1 = cuts.pos i.val + 1 by omega]
    exact segment_one lab ft bs _ _ _ (row.wsOf a.h, [])
      (k6_seq_step lab ft bs _ look L link piece p hb hB c c' _ _ s s' trivial hrd hdec)
  · exact Or.inr (hH hcol)

end Row

/-! ## 5. The kind and its soundness -/

section Kind
variable {S Cl : Type} {H : CutHashI} {RF : RecH6 S} {lab ft : ℕ} {look : K3.Seat S Cl}
  {L : Seat S} {link piece : ℕ} {p : Par} {name : String}

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- K6's cut bytes: the canonical bytes of `K6Cells` (`Compose.stateBytesFor`). -/
def sb6 : StateBytes K6Cells (8 * ProvableType.size K6Cells) :=
  (Compose.stateBytesFor (CutDigest.rel K6Cells)).toStateBytes

variable (hH : H.InStatement) (hK : KeptBy6 RF L p) (hHs : H.hash = stateHash)
  (bs : List (Block S Cl)) {N : ℕ} (cuts : Cuts (readSeq lab ft bs) N) (i : Fin N)
  (hi0 : i.val ≠ 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
  {B : Block S Cl} (hb : bs[cuts.pos i.val]? = some B)
  (hB : K6Step.K6Block (fun _ => True) B look L link piece p)
  (row : K6Row H RF lab look L link piece p name) (G : CutDigest.Gadget H K6Cells)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
    ch.name ≠ name)
  (stepHint : Var (Msg K6Cells) (F P) → row.HS (Cell (F P)))
  (entryHint : Var (Msg K6Cells) (F P) → K6Cells (Cell (F P)))
  (stepPad : StepIn K6Cells row.HS (F P)) (entryPad : EnIn K6Cells (F P))
  (exitPad : ExIn K6Cells unit (F P)) (nP nO : ℕ)

/-- Chunk `i` is not the first when its first position is not the sequence's first (`cuts.zero`). -/
theorem hi0_of_pos {Q : SeqSpec} {N : ℕ} {cuts : Cuts Q N} {i : Fin N} (h : cuts.pos i.val ≠ 0) :
    i.val ≠ 0 :=
  fun e => h (by rw [e]; exact cuts.zero)

/-- **K6's chunk kind**: chunk `i` of `readSeq` (K6's block; not the chain's first chunk, `hi0`; the
last-chunk clause holds as the finish test is `True`), one step of one position; entry and exit are
the cut-digest gadget `G` for the hash `H`. -/
def kind : ChunkVm.Kind nP nO (rel6 RF) cuts sb6 (fun _ _ => True) (fun _ _ => True)
    i K6Cells (rel6 RF).Rel 1 1 name :=
  ChunkVm.Std.kind (rel6 RF) G cuts sb6 (fun _ _ => True) (fun _ _ => True) i
    (fun _ => rfl) hHs (fun h => absurd h hi0) (fun _ _ _ => trivial) 1 1 name
    (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num) hlen row.circuit
    row.assume (step_ok hH hK bs cuts i hb hB row) row.noChain hG stepHint entryHint
    stepPad entryPad exitPad

/-- **K6's chunk is sound** (`ChunkSoundR` for chunk `i`): every sound VM ensemble whose verifier
is the kind's and whose components carry no assumptions (in practice `ChipBase.base` plus the round
facts and the kind's VM) gives `Compose.ChunkSpecR` at every balance check: every record and carry
behind `digIn` is carried by K6's block step (its decision `k6_decide`'s) to ones behind `digOut`,
or a collision. -/
theorem chunkSoundR {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kind hH hK hHs bs cuts i hi0 hlen hb hB row G hG stepHint
      entryHint stepPad entryPad exitPad nP nO).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (rel6 RF) cuts sb6 (fun _ _ => True) (fun _ _ => True) i) :=
  (kind hH hK hHs bs cuts i hi0 hlen hb hB row G hG stepHint entryHint stepPad
    entryPad exitPad nP nO).soundness ens hv hA

end Kind

/-! ## 6. The four claims through CL-1's in-chunk channel -/

section Claims
open FlashVerify.Lane.Batch
variable {S : Type} {each : ℕ × String → List VerifiableInference.Desc.Claim → S → Except String Unit}
  {bs : List (Block S VerifiableInference.Desc.Claim)} {order : List (ℕ × String)}

/-- **One claim run on the channel, in one step** (the `ClaimPos` form of CL-1's
`claim_chunk_step`): the claim row's channel spec, the lane's fact and the per-run invariant give
upstream's claim step, new cells standing for the pushed ledger, the invariant kept and the counter
on. The row's pushes are `(c.msg items).posCells x.off` (`pushB_zipIdx`), which K9's reader pulls
(`channel_read`). -/
theorem pos_chunk_step {logged : ℕ → Bool} {ys : ℕ → List VerifiableInference.Desc.Claim}
    {x x' : ClaimPos (F P)} {Lg : ClaimLedger} {y : List VerifiableInference.Desc.Claim × S}
    {c : ClaimAppendC (F P)} {items : List (F P)} {s' : S}
    (hx : x.Holds Lg) (hI : Lg.InvR logged ys y)
    (hs : ClaimLedger.PosSpecB (logged Lg.run) x c items x')
    (hf : (c.msg items).FactB (logged Lg.run) each bs order y.2 (ys Lg.run) s') :
    claimStep each bs order Lg.run y = some (y.1 ++ ys Lg.run, s') ∧
      x'.Holds (Lg.pushB (logged Lg.run) (c.msg items)) ∧
      (Lg.pushB (logged Lg.run) (c.msg items)).InvR logged ys (y.1 ++ ys Lg.run, s') ∧
      (Lg.pushB (logged Lg.run) (c.msg items)).run = Lg.run + 1 := by
  obtain ⟨ha, hx'⟩ := ClaimPos.holds_push hs hx
  obtain ⟨-, hstep, hI', hr⟩ := FlashVerify.Lane.Batch.append_stepR hI ha hf
  exact ⟨hstep, hx', hI', hr⟩

/-- **A K6 claim run on the channel**: a claim row whose message cells are K6's message for the run
(`K6Step.k6Msg`, items the claims' cells) and K6's fact for it (`k6_fact_*_ofDec`) give upstream's
claim step and the pushed ledger. -/
theorem k6_pos_step {logged : ℕ → Bool} {ys : ℕ → List VerifiableInference.Desc.Claim}
    {x x' : ClaimPos (F P)} {Lg : ClaimLedger} {y : List VerifiableInference.Desc.Claim × S}
    {c : ClaimAppendC (F P)} {items : List (F P)} {s' : S} {base : ℕ}
    (hm : c.msg items = K6Step.k6Msg Lg.run base (ys Lg.run))
    (hx : x.Holds Lg) (hI : Lg.InvR logged ys y)
    (hs : ClaimLedger.PosSpecB (logged Lg.run) x c items x')
    (hf : (K6Step.k6Msg Lg.run base (ys Lg.run)).FactB (logged Lg.run) each bs order y.2
      (ys Lg.run) s') :
    claimStep each bs order Lg.run y = some (y.1 ++ ys Lg.run, s') ∧
      x'.Holds (Lg.pushB (logged Lg.run) (c.msg items)) ∧
      (Lg.pushB (logged Lg.run) (c.msg items)).InvR logged ys (y.1 ++ ys Lg.run, s') :=
  let h := pos_chunk_step hx hI hs (by rw [hm]; exact hf)
  ⟨h.1, h.2.1, h.2.2.1⟩

end Claims

end FlashVerify.Lane.Head.K6Chunk
