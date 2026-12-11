import FlashVerify.Lane.Head.K11MergeRun
import FlashVerify.Lane.Head.K11MergeEps
import FlashVerify.Lane.Head.K11MergeEpsC
import FlashVerify.Lane.Head.K11HaLocal
import FlashVerify.Lane.Head.K11Chunk
import FlashVerify.Pilot.K3Cells

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-D: K11's decision in cells (the `Merge` premise of `K11Chunk`)

`K11Chunk.Merge H mp RG` asks for a circuit on the core handle, the rounds gadget's cells and
its own cells whose spec gives `headMergeDecide` on the views and the new erased core's handle
(`FirstCoreH.coreHdl`; RE-STATED 15 Nov, head-6: the record form is `firstRelHS`, rulings 242/250/251,
and the retired `encS.handle H` is gone from every premise here). This file
builds it (`merge`) from the driver `hear1` in cells and four named premises, and proves `Merge`'s
`sound` (`merge_sound`). So `K11Chunk.soundness_today` holds with `Merge` discharged
(`soundness_today_merge`, below). CORRECTED 15 Nov (head-5): this line named a `soundness_merge`,
which does not exist; the only merge-row theorem here is `soundness_today_merge`.

**Built here (cells, no premise)**, all on one row:
* the start `1 · slot(sv)`: its public part is the shown value (`publicPart_start`, `tw_tOf`; HA-1
  G3 and G6 at one claim are value lemmas, no cells);
* the claim chain: `mu + eps · v` (G4 `HaLocal.Begin`, one `MAdd`), the `lk` plain rounds
  (`HaLocal.Plain lk`, the shared `PscRound 2 1`), the closing round with beta (G5
  `HaLocal.EndRound 1`, `PscRound 1 0` at `atZero 2`);
* the remainder `1 · wsEpsT` (`EpsT`, one `EqEval` and one `Mul`, on the unit's plan lists);
* beta, the challenges `rm`, the end value: wired from the transcript cells into the lay;
* `Fm` kept apart from `F`: the new record is `layS` (old `F` into `Fm`, the new ledger `G`).

**Premises** (named structures, each a `GeneralFormalCircuit` with its soundness as a field):
* `TapeLink RG` (RC-1 2b): the rounds gadget's views are the merge's tape `tape (trOf rho tr)` of
  the transcript cells `tr` (canonical elements).
* `RecOpen` (blob 1 `(here, rowsOwed, failed)` of the core, HA-1 G2 SlotRead + G14 Room + the
  claim's shape): every record whose erased core has the handle is in the head, opened, owes nothing, has the claim and the heard value, its unit is `u`
  and its factors fit (the size test, by the blob's layout), the value shown at `sv` is the cell
  `v`, the end value's slot is free, the slot count after the merge is the plan's, and the pt cells
  are the claim's 'E' coordinates.
* `ADot` (token-derived data, K6's route; `Tables/TokenClaim` computes one such dot): the taken
  'A' groups' column values' product.
* `Lay` (blob 1 re-hashed, HA-1 G13 via `handleC_move`; the end value's write G1 is absorbed into the
  record, never a table write): the output handle is the new record `layS …`'s erased core's.

**What the premises read** (the layer is the gadget's): `Opened`, `ADot` and `Lay` read only
`s.here` (its `opened`, `claim`, `x`, `F`) and `s.rowsOwed` (`noneWaits`), all in blob 1, and
`eraseHere` keeps every field they read; so a premise about every `s` behind a handle is a premise about
blob 1. That a gadget can produce `Lay`'s output from the opened old handles needs `layS`'s erasure
congruence (it keeps `L` and `fr`); that is the instance's burden, not proved here.
-/

namespace FlashVerify.Lane.Head.K11Merge

open FlashVerify.Contract
open FlashVerify.E3 (Ext toE)
open FlashVerify.Round (tw tw_add tw_mul tw_zero tw_one round_tie)
open FlashVerify.Lane.Layers.K4 (pscAfter)
open FlashVerify.Lane.Head.K11
open FlashVerify.Lane.Head.K11Chunk (Rounds Merge MIn)
open FlashVerify.Lane.Head.FirstCoreH (coreHdl)
open FlashVerify.Lane.Head.HaLocal (RndC ChainIn Plain Begin EndRound EndIn plainM rndsM roundP)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Pilot.K3Cells (tw_eOfExt eq_eOfExt canonE_addE canonE_mulE)
open VerifiableInference.Desc (noDigest)
open VerifiableInference.Desc.First (S HeadOwn)
open Johnson.Desc.First.ForkMerge (HeadMergeP headMergeDecide mergeEntries mergeTapeE claimFits)
open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.K.Kc (Tape Fl)
open OnBytes.Model (Fork Psc WsLay WsClaim WsUnit WsForkOut wsForkStart wsRowPart wsEpsT)

/-! ## 1. The transcript cells -/

/-- **The merge's transcript cells**: the beginning's sum and eps, the `lk` plain rounds, the
closing round's coefficient and beta, the end value. (The batching draw is not read: with one row
its coefficient is 1.) -/
structure TrC (lk : ℕ) (F : Type) where
  mu : Ext F
  eps : Ext F
  rs : Vector (RndC F) lk
  sY : Ext F
  beta : Ext F
  vEnd : Ext F
deriving ProvableStruct

/-- The transcript the cells stand for (canonical elements). -/
def trOf {lk : ℕ} (rho : E) (x : TrC lk (F P)) : Tr where
  rho := rho
  mu := eOfExt x.mu
  eps := eOfExt x.eps
  rs := x.rs.toList.map fun y => (y.sent.toList.map eOfExt, eOfExt y.r)
  sY := [eOfExt x.sY]
  beta := eOfExt x.beta
  vEnd := eOfExt x.vEnd

/-! ## 2. The premises -/

section Premises

variable (H : CutHashI) (mp : HeadMergeP)

/-- `TapeLink`'s input: the rounds gadget's cells, the transcript cells, its own. -/
structure TlIn (Hr Ht : TypeMap) (lk : ℕ) (F : Type) where
  rd : Hr F
  tr : TrC lk F
  h : Ht F
deriving ProvableStruct

/-- **Premise (RC-1 2b): the views as the merge's tape.** The rounds gadget's views, under the
merge's entries, make the tape of the transcript cells. -/
structure TapeLink {lab : ℕ} {ds : List Fmt.DeclaredRound} (RG : Rounds lab ds) where
  Ht : TypeMap
  [iHt : ProvableType Ht]
  circuit : GeneralFormalCircuit (F P) (TlIn RG.Hr Ht mp.lay.lk) unit
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∃ rho : E,
    mergeTapeE ((RG.viewsOf i.rd).map noDigest) (mergeEntries mp.lay.lk 1 mp.work) =
      .ok (tape (trOf rho i.tr))

attribute [instance] TapeLink.iHt

/-- `RecOpen`'s input: the record handle, the shown value's cells, the 'E' coordinates, its own. -/
structure RoIn (Ho : TypeMap) (nE : ℕ) (F : Type) where
  recH : Digest32 F
  v : Ext F
  pt : Vector (Ext F) nE
  h : Ho F
deriving ProvableStruct

/-- What the merge reads of the record (G2 SlotRead, G14 Room, the claim's shape and coordinates). -/
def Opened (u : WsUnit) (s : S) {nE : ℕ} (v : Ext (F P)) (pt : Vector (Ext (F P)) nE) : Prop :=
  ∃ (a : HeadOwn) (cl : WsClaim) (x : _) (w : E),
    s.here = .head a ∧ a.opened = true ∧ s.noneWaits = true ∧ a.claim = some cl ∧ a.x = some x ∧
    claimFits mp.lay cl = true ∧ mp.lay.U[cl.ui]? = some u ∧
    a.F.shown x.sV = some w ∧ toE v = tw w ∧
    Room a.F (a.F.next + 2 * mp.lay.lk + 2) ∧ a.F.next + 2 * mp.lay.lk + 3 = mp.nMsg ∧
    ∀ k (hk : k < nE) (hk' : k < (ePairs u).length),
      toE pt[k] = tw ((cl.f.getD ((ePairs u)[k]).1 default).pt.getD ((ePairs u)[k]).2.1 zeroE)

/-- **Premise (record blob): the merge's reads.** -/
structure RecOpen (u : WsUnit) where
  Ho : TypeMap
  [iHo : ProvableType Ho]
  circuit : GeneralFormalCircuit (F P) (RoIn Ho (ePairs u).length) unit
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ s : S, digestOf i.recH = coreHdl H s →
    Opened mp u s i.v i.pt ∨ H.Collision

attribute [instance] RecOpen.iHo

/-- The challenges the cells stand for. -/
def rmOf {lk : ℕ} (rm : Vector (Ext (F P)) lk) : Array E :=
  Array.emptyWithCapacity lk ++ (rm.toList.map eOfExt).toArray

/-- `ADot`'s input: the record handle, the merge's challenges, its own cells. -/
structure AdIn (Ha : TypeMap) (lk : ℕ) (F : Type) where
  recH : Digest32 F
  rm : Vector (Ext F) lk
  h : Ha F
deriving ProvableStruct

/-- **Premise (token-derived data): the taken 'A' groups' product** at the merge's point. -/
structure ADot (u : WsUnit) where
  Ha : TypeMap
  [iHa : ProvableType Ha]
  circuit : GeneralFormalCircuit (F P) (AdIn Ha mp.lay.lk) Ext
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ (s : S) (a : HeadOwn) (cl : WsClaim),
    digestOf i.recH = coreHdl H s → s.here = .head a → a.claim = some cl →
    toE o = ((aGroups u).map fun gi => tw ((cl.f.getD gi default).onColumns (u.g.getD gi default)
      (xOf mp.lay.lk (rmOf i.rm)))).prod ∨ H.Collision

attribute [instance] ADot.iHa

/-- The merge's output cells: the target, eps, the claim, the challenges, beta, the end value, the
remainder's scalar. -/
structure WoC (lk : ℕ) (F : Type) where
  t : Ext F
  eps : Ext F
  claim : Ext F
  rm : Vector (Ext F) lk
  beta : Ext F
  vEnd : Ext F
  ka : Ext F
deriving ProvableStruct

/-- **What the merge leaves, from the cells** (the record gives the claim, the slot `sv` and the
first slot). -/
def woC (lay : WsLay) (cl : WsClaim) (sv first : ℕ) (x : WoC lay.lk (F P)) : WsForkOut :=
  let rm := rmOf x.rm
  { fvp := eOfExt x.vEnd, beta := eOfExt x.beta, rm := rm, sFv := first + 2 * lay.lk + 2
    p := { start := wsForkStart #[sv] #[oneE], target := eOfExt x.t, eps := eOfExt x.eps,
           claim := eOfExt x.claim, first := first, started := true, ended := true,
           vars := (#[] ++ (List.replicate lay.lk w2).toArray).push wY,
           r := (#[] ++ (x.rm.toList.map eOfExt).toArray).push (eOfExt x.beta) }
    recs := [wsRowPart lay cl (eOfExt x.ka)] }

/-- **The new record** (`headMergeDecide`'s): nothing owed, the merge's output laid, the new
ledger `G` (slots for the plan's claims), **`Fm` := the old `F`**, the next free slot. -/
def layS (s : S) (a : HeadOwn) (wo : WsForkOut) (G : Fork) : S :=
  { s with rowsOwed := none
           here := .head { a with wo := some wo, F := { G with planClaimsF := mp.nLin }, Fm := a.F,
                                  slot := some G.next } }

/-- `Lay`'s input: the record handle, the output cells, its own. -/
structure LyIn (Hl : TypeMap) (lk : ℕ) (F : Type) where
  recH : Digest32 F
  wo : WoC lk F
  h : Hl F
deriving ProvableStruct

/-- **Premise (record blob, G13 with the G1 absorb): the new record's handle.** The end value's
write `(F.next + 2 lk + 2, vEnd, beta)` is absorbed into the record's log handle in `C`. -/
structure Lay where
  Hl : TypeMap
  [iHl : ProvableType Hl]
  circuit : GeneralFormalCircuit (F P) (LyIn Hl mp.lay.lk) Digest32
  /-- the blob writer's row has a fixed number of cells (its layout is plan data) -/
  len : ℕ
  hlen : ∀ x, circuit.localLength x = len
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ (s : S) (a : HeadOwn) (cl : WsClaim) (x : _),
    digestOf i.recH = coreHdl H s → s.here = .head a → a.claim = some cl → a.x = some x →
    digestOf o = coreHdl H (layS mp s a (woC mp.lay cl x.sV a.F.next i.wo)
      (endF { a.F with next := a.F.next + 1 + 2 * mp.lay.lk } (eOfExt i.wo.vEnd) (eOfExt i.wo.beta)))
      ∨ H.Collision

attribute [instance] Lay.iHl

end Premises

/-! ## 3. The merge circuit -/

section Circuit

variable {H : CutHashI} {mp : HeadMergeP} {lab : ℕ}
  {ds : List Fmt.DeclaredRound} {RG : Rounds lab ds} {u : WsUnit} [NeZero mp.lay.lk]
  (TL : TapeLink mp RG) (RO : RecOpen H mp u) (AD : ADot H mp u) (LY : Lay H mp)

/-- The column bits of the unit's 'E' pairs. -/
def bsOf (u : WsUnit) (k : Fin (ePairs u).length) : ℕ := ((ePairs u)[k]).2.2

/-- The free column bits, as a vector. -/
def tsOf (lk : ℕ) (u : WsUnit) : Vector ℕ (tailBits lk u).length := ⟨(tailBits lk u).toArray, by simp⟩

/-- The remainder gadget at the unit. -/
abbrev epsU (lk : ℕ) [NeZero lk] (u : WsUnit) :=
  EpsT (ePairs u).length lk (tailBits lk u).length (bsOf u) (tsOf lk u)

/-- The merge's own cells: the transcript, the shown value, the 'E' coordinates, and the premise
gadgets' cells. -/
structure Hm (Ht Ho Ha Hl : TypeMap) (lk nE : ℕ) (F : Type) where
  tr : TrC lk F
  v : Ext F
  pt : Vector (Ext F) nE
  tl : Ht F
  ro : Ho F
  ad : Ha F
  ly : Hl F
deriving ProvableStruct

/-- The merge's own cells at the premises. -/
abbrev HmT := Hm TL.Ht RO.Ho AD.Ha LY.Hl mp.lay.lk (ePairs u).length

/-- The challenges' cells. -/
def rmV {lk : ℕ} (x : Var (TrC lk) (F P)) : Vector (Var Ext (F P)) lk := x.rs.map (·.r)

theorem eval_rmV {lk : ℕ} (env : Environment (F P)) (r : ProvableVector RndC lk (Expression (F P))) :
    eval env (r.map (·.r) : ProvableVector Ext lk (Expression (F P))) = (eval env r).map (·.r) := by
  rw [eval_vector, eval_vector, Vector.map_map, Vector.map_map]
  congr 1
  funext y
  rcases y with ⟨y1, y2⟩
  simp only [Function.comp_apply]
  rw [ProvableStruct.eval_eq_eval (α := RndC)]
  rfl

theorem eval_v1 (env : Environment (F P)) (a b c : Expression (F P)) :
    eval env (#v[⟨a, b, c⟩] : ProvableVector Ext 1 (Expression (F P))) =
      #v[⟨Expression.eval env a, Expression.eval env b, Expression.eval env c⟩] := by
  rw [eval_vector]
  apply Vector.ext
  intro k hk
  obtain rfl : k = 0 := by omega
  simp only [Vector.getElem_map]
  first | rfl | simp [circuit_norm, explicit_provable_type]

/-- **The merge row**: the tape link, the record's reads, the claim chain (begin, `lk` plain
rounds, the closing round), the 'A' product, the remainder, the lay. -/
def mergeMain (i : Var (MIn RG.Hr (HmT TL RO AD LY)) (F P)) : Circuit (F P) (Var Digest32 (F P)) := do
  TL.circuit ⟨i.rd, i.h.tr, i.h.tl⟩
  RO.circuit ⟨i.recH, i.h.v, i.h.pt, i.h.ro⟩
  let c0 ← Begin ⟨i.h.tr.mu, i.h.tr.eps, i.h.v⟩
  let cR ← Plain mp.lay.lk ⟨c0, i.h.tr.rs⟩
  let cF ← EndRound 1 ⟨cR, #v[i.h.tr.sY], i.h.tr.beta⟩
  let a ← AD.circuit ⟨i.recH, rmV i.h.tr, i.h.ad⟩
  let ka ← epsU mp.lay.lk u ⟨a, i.h.pt, rmV i.h.tr⟩
  LY.circuit ⟨i.recH, ⟨i.h.v, i.h.tr.eps, cF, rmV i.h.tr, i.h.tr.beta, i.h.tr.vEnd, ka⟩, i.h.ly⟩

/-- The merge row's elaboration (by hand: the lay's input holds computed cells, so its length is
taken from `Lay.hlen`). -/
instance mergeElaborated : ElaboratedCircuit (F P) (MIn RG.Hr (HmT TL RO AD LY)) Digest32
    (mergeMain TL RO AD LY) where
  localLength i := (mergeMain TL RO AD LY i).localLength 0
  localLength_eq i off := by
    simp only [mergeMain, circuit_norm, LY.hlen]
    rfl
  channelsWithGuarantees := TL.circuit.channelsWithGuarantees ++ RO.circuit.channelsWithGuarantees ++
    Begin.channelsWithGuarantees ++ (Plain mp.lay.lk).channelsWithGuarantees ++
    (EndRound 1).channelsWithGuarantees ++ AD.circuit.channelsWithGuarantees ++
    (epsU mp.lay.lk u).channelsWithGuarantees ++ LY.circuit.channelsWithGuarantees
  channelsLawful := by
    dsimp only [ElaboratedCircuit.ChannelsLawful]
    intro i off
    simp only [mergeMain, circuit_norm, seval]

/-- **What the merge row says**: every gadget's spec at the row's cells (intermediate outputs
named). -/
def MSpec (i : MIn RG.Hr (HmT TL RO AD LY) (F P)) (o : Digest32 (F P)) (d : ProverData (F P)) :
    Prop :=
  TL.circuit.Spec ⟨i.rd, i.h.tr, i.h.tl⟩ () d ∧ RO.circuit.Spec ⟨i.recH, i.h.v, i.h.pt, i.h.ro⟩ () d ∧
  ∃ c0 cR cF a ka : Ext (F P),
    Begin.Spec ⟨i.h.tr.mu, i.h.tr.eps, i.h.v⟩ c0 ∧ (Plain mp.lay.lk).Spec ⟨c0, i.h.tr.rs⟩ cR ∧
    (EndRound 1).Spec ⟨cR, #v[i.h.tr.sY], i.h.tr.beta⟩ cF ∧
    AD.circuit.Spec ⟨i.recH, i.h.tr.rs.map (·.r), i.h.ad⟩ a d ∧
    (epsU mp.lay.lk u).Spec ⟨a, i.h.pt, i.h.tr.rs.map (·.r)⟩ ka ∧
    LY.circuit.Spec ⟨i.recH, ⟨i.h.v, i.h.tr.eps, cF, i.h.tr.rs.map (·.r), i.h.tr.beta, i.h.tr.vEnd, ka⟩,
      i.h.ly⟩ o d

set_option maxHeartbeats 400000 in
/-- **The merge row as a general circuit.** -/
def mergeC : GeneralFormalCircuit (F P) (MIn RG.Hr (HmT TL RO AD LY)) Digest32 where
  main := mergeMain TL RO AD LY
  elaborated := mergeElaborated TL RO AD LY
  Spec := MSpec TL RO AD LY
  ProverAssumptions i data hint :=
    TL.circuit.ProverAssumptions ⟨i.rd, i.h.tr, i.h.tl⟩ data hint ∧
    RO.circuit.ProverAssumptions ⟨i.recH, i.h.v, i.h.pt, i.h.ro⟩ data hint ∧
    AD.circuit.ProverAssumptions ⟨i.recH, i.h.tr.rs.map (·.r), i.h.ad⟩ data hint ∧
    (∀ w, LY.circuit.ProverAssumptions ⟨i.recH, w, i.h.ly⟩ data hint)
  channelsWithRequirements := TL.circuit.channelsWithRequirements ++
    RO.circuit.channelsWithRequirements ++ AD.circuit.channelsWithRequirements ++
    LY.circuit.channelsWithRequirements
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [mergeMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [List.subset_def, FlashVerify.E3.MAdd, EpsT]
    all_goals first | done | tauto
  soundness := by
    circuit_proof_start [mergeMain, MSpec, rmV, eval_rmV, eval_v1]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h_holds
    exact ⟨⟨h1 (TL.assume _ _), h2 (RO.assume _ _), _, _, _, _, _, h3 True.intro, h4 True.intro,
      h5 True.intro, h6 (AD.assume _ _), h7 True.intro, h8 (LY.assume _ _)⟩,
      Or.inr (TL.assume _ _), Or.inr (RO.assume _ _), Or.inr True.intro, Or.inr True.intro,
      Or.inr True.intro, Or.inr (AD.assume _ _), Or.inr True.intro, Or.inr (LY.assume _ _)⟩
  completeness := by
    circuit_proof_start [mergeMain, rmV, eval_rmV]
    obtain ⟨p1, p2, p3, p4⟩ := h_assumptions
    and_intros
    all_goals first | exact p1 | exact p2 | exact p3 | exact p4 _ | trivial

/-! ## 4. The merge's soundness: `Merge.sound` -/

theorem ui_lt_of_fits {lay : WsLay} {cl : WsClaim} (h : claimFits lay cl = true) :
    cl.ui < lay.U.size := by
  unfold claimFits at h
  cases e : lay.U[cl.ui]? with
  | none => rw [e] at h; simp at h
  | some _ => exact (Array.getElem?_eq_some_iff.mp e).1

theorem length_of_fits {lay : WsLay} {cl : WsClaim} {u : WsUnit} (h : claimFits lay cl = true)
    (hu : lay.U[cl.ui]? = some u) : cl.f.length = u.g.length := by
  unfold claimFits at h
  rw [hu] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem ewc_append (n : ℕ) (l : List E) : Array.emptyWithCapacity n ++ l.toArray = l.toArray := by
  apply Array.toList_inj.mp; simp

theorem xOf_rmOf {lk : ℕ} [NeZero lk] (v : Vector (Ext (F P)) lk) (b : ℕ) :
    tw (xOf lk (rmOf v) b) = toE v[sel lk b] := by
  have h : lk - 1 - b < lk := by have := NeZero.pos lk; omega
  unfold xOf rmOf sel
  rw [ewc_append]
  simp [Array.getD, h, tw_eOfExt]

theorem eps_value {lk : ℕ} [NeZero lk] {u : WsUnit} {i : EpsIn (ePairs u).length lk (F P)}
    {o : Ext (F P)} (h : (epsU lk u).Spec i o) :
    toE o = toE i.a *
      (((List.finRange (ePairs u).length).map fun k =>
          Alg.eq1 (toE i.pt[k]) (toE i.rm[sel lk (bsOf u k)])).prod *
        ((tsOf lk u).toList.map fun b => Alg.eq1 0 (toE i.rm[sel lk b])).prod) := h

theorem ePart_eq {lk : ℕ} [NeZero lk] (u : WsUnit) {cl : WsClaim}
    {pt : Vector (Ext (F P)) (ePairs u).length} {rm : Vector (Ext (F P)) lk}
    (hpt : ∀ k (_ : k < (ePairs u).length) (_ : k < (ePairs u).length),
      toE pt[k] = tw ((cl.f.getD ((ePairs u)[k]).1 default).pt.getD ((ePairs u)[k]).2.1 zeroE)) :
    ((ePairs u).map fun q => Alg.eq1 (tw ((cl.f.getD q.1 default).pt.getD q.2.1 zeroE))
        (tw (xOf lk (rmOf rm) q.2.2))).prod =
      ((List.finRange (ePairs u).length).map fun k =>
        Alg.eq1 (toE pt[k]) (toE rm[sel lk (bsOf u k)])).prod := by
  congr 1
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.getElem_fin]
  rw [hpt k (by simpa using h2) (by simpa using h1), xOf_rmOf]
  rfl

theorem tPart_eq {lk : ℕ} [NeZero lk] (u : WsUnit) {rm : Vector (Ext (F P)) lk} :
    ((tailBits lk u).map fun b => Alg.eq1 0 (tw (xOf lk (rmOf rm) b))).prod =
      ((tsOf lk u).toList.map fun b => Alg.eq1 0 (toE rm[sel lk b])).prod := by
  have e : (tsOf lk u).toList = tailBits lk u := by simp [tsOf]
  rw [e]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [xOf_rmOf]

theorem canonE_polyAt (x : E) : ∀ (g : List E), g ≠ [] → canonE (OnBytes.Psc.polyAt g x)
  | [], h => absurd rfl h
  | _ :: _, _ => canonE_addE _ _

/-- **The merge row's spec gives `Merge.sound`**: if the input handle is record `s`'s, then
`headMergeDecide` accepts the rounds gadget's views and the output is the new record's handle, or
the cut hash collides. -/
theorem merge_sound (i : MIn RG.Hr (HmT TL RO AD LY) (F P)) (o : Digest32 (F P)) (d : ProverData (F P))
    (h : MSpec TL RO AD LY i o d) (s : S) (hs : digestOf i.recH = coreHdl H s) :
    (∃ s', headMergeDecide mp s ((RG.viewsOf i.rd).map noDigest) = .ok s' ∧
      digestOf o = coreHdl H s') ∨ H.Collision := by
  obtain ⟨hTL, hRO, c0, cR, cF, a, ka, hB, hP, hE, hA, hK, hL⟩ := h
  rcases RO.sound _ _ _ hRO s hs with
    ⟨ow, cl, x, w, hhere, hop, hnw, hcl, hx, hfit, hu, hsh, hv, hroom, hnext, hpt⟩ | hc
  swap; · exact Or.inr hc
  obtain ⟨rho, htape⟩ := TL.sound _ _ _ hTL
  rcases AD.sound _ _ _ hA s ow cl hs hhere hcl with hA' | hc
  swap; · exact Or.inr hc
  rcases LY.sound _ _ _ hL s ow cl x hs hhere hcl hx with hL' | hc
  swap; · exact Or.inr hc
  -- the driver runs on the tape
  set tr := trOf rho i.h.tr with htr
  have hlk : tr.rs.length = mp.lay.lk := by simp [htr, trOf]
  have hs2 : ∀ y ∈ tr.rs, y.1.length = 2 := by
    intro y hy
    simp only [htr, trOf, List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    simp
  have hrun := hear1_run mp.lay cl x.sV ow.F tr w (ui_lt_of_fits hfit) hfit hsh hlk hs2 rfl hroom
  -- the cells are the driver's values
  have htgt : tOf w = eOfExt i.h.v := eq_eOfExt (canonE_addE _ _) (by rw [tw_tOf]; exact hv.symm)
  have hB' : toE c0 = toE i.h.tr.mu + toE i.h.tr.eps * toE i.h.v := hB
  have hP' : toE cR = plainM (rndsM i.h.tr.rs) (toE c0) := hP
  have hE' := HaLocal.end_tie_spec hE
  have hw2 : w2 = OnBytes.Psc.Weight.plain 3 := rfl
  have hclaim : OnBytes.Psc.polyAt (wY.complete tr.sY
      (pscAfter (List.replicate mp.lay.lk w2) tr.rs (addE tr.mu (mulE tr.eps (tOf w))))) tr.beta =
      eOfExt cF := by
    apply eq_eOfExt (canonE_polyAt _ _ (by simp [OnBytes.Psc.Weight.complete]))
    have hpl := HaLocal.plain_tie tr.rs (addE tr.mu (mulE tr.eps (tOf w)))
    rw [hlk, ← hw2] at hpl
    rw [round_tie wY wY_fixedInv, hE', hpl, hP', hB']
    simp only [htr, trOf, List.map_map, List.map_cons, List.map_nil, Function.comp_def, tw_eOfExt,
      tw_add, tw_mul, tw_tOf, ← hv, rndsM]
    rfl
  have hka : mulE oneE (wsEpsT mp.lay cl (rmOf (i.h.tr.rs.map (·.r)))) = eOfExt ka := by
    apply eq_eOfExt (canonE_mulE _ _)
    rw [tw_mul, tw_one, one_mul, tw_wsEpsT _ _ _ u hu (length_of_fits hfit hu), eps_value hK, hA',
      mul_assoc]
    congr 2
    · exact ePart_eq u hpt
    · exact tPart_eq u
  have hwo : woOf mp.lay cl x.sV ow.F tr w =
      woC mp.lay cl x.sV ow.F.next ⟨i.h.v, i.h.tr.eps, cF, i.h.tr.rs.map (·.r), i.h.tr.beta,
        i.h.tr.vEnd, ka⟩ := by
    have hrm : (Array.emptyWithCapacity mp.lay.lk ++ (tr.rs.map (·.2)).toArray) =
        rmOf (i.h.tr.rs.map (·.r)) := by
      simp [htr, trOf, rmOf, Vector.toList_map, List.map_map, Function.comp_def]
    unfold woOf woC
    dsimp only [p0]
    rw [hrm, hka, hclaim, htgt]
    simp [htr, trOf, rmOf, Vector.toList_map, List.map_map, Function.comp_def]
  refine Or.inl ⟨layS mp s ow (woOf mp.lay cl x.sV ow.F tr w) (Gof mp.lay.lk ow.F tr), ?_, ?_⟩
  · refine (K11.k11_decide mp s _ _).mpr ⟨ow, tape tr, [], cl, x, _, _, hhere, hop, hnw, htape, hcl,
      hx, hrun, rfl, ?_, rfl⟩
    show ow.F.next + 1 + 2 * mp.lay.lk + 2 = mp.nMsg
    omega
  · rw [hL', hwo]
    rfl

/-- **K11's merge gadget**: `K11Chunk`'s `Merge` premise, from the four named premises. -/
def merge : Merge H mp RG where
  Hm := HmT TL RO AD LY
  circuit := mergeC TL RO AD LY
  assume := fun _ _ => trivial
  sound := fun i o d h s hs => merge_sound TL RO AD LY i o d h s hs

end Circuit

/-! ## 5. K11's chunk with `Merge` discharged -/

section Chunk

open FlashVerify.Pilot
open Air.Flat
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Head.K11Chunk (Cut SH step gadget cuts2 cuts2_pos cuts2_len kind rel sb InvKept)
open Air.Flat.WitnessGeneration (Cell)

variable {lab ft : ℕ} {mp : HeadMergeP} {u : WsUnit} [NeZero mp.lay.lk]

/-- **K11's chunk today, with `Merge` built** (`merge`): for the rounds gadget `RG` and the four
named premises, every ensemble with the kind's verifier gives `ChunkSpecR` for K11's chunk
(`K11Chunk.soundness_today` at `MG := merge TL RO AD LY`). -/
theorem soundness_today_merge (R : ℕ) (Inv : S → Prop) (RG : Rounds lab (K11Chunk.rounds mp))
    (TL : TapeLink mp RG) (RO : RecOpen stateHashI mp u) (AD : ADot stateHashI mp u)
    (LY : Lay stateHashI mp) (hI : InvKept mp Inv)
    (h2 : 2 ≤ ProvableType.size (Cut R)) (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64)
    {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
    (hfin : (1 : Fin 2).val + 1 = 2 → ∀ pub x, Finish pub x) (name : String)
    (hstepN : ∀ ch ∈ (step R RG (merge TL RO AD LY)).channelsWithGuarantees ++
      (step R RG (merge TL RO AD LY)).channelsWithRequirements, ch.name ≠ name)
    (hG : ∀ ch ∈ (gadget R h2 hL).circuit.channelsWithGuarantees ++
      (gadget R h2 hL).circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (Cut R)) (F P) → SH RG.Hr (merge TL RO AD LY).Hm (Cell (F P)))
    (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
    (stepPad : StepIn (Cut R) (SH RG.Hr (merge TL RO AD LY).Hm) (F P)) (entryPad : EnIn (Cut R) (F P))
    (exitPad : ExIn (Cut R) unit (F P)) {balance : Balance (F P)}
    (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kind R Inv RG (merge TL RO AD LY) stateHashI_inStatement hI rfl (gadget R h2 hL)
      (cuts2 (lab := lab) (ft := ft) (mp := mp)) 1 (by decide)
      (cuts2_pos (lab := lab) (ft := ft) (mp := mp)) (cuts2_len (lab := lab) (ft := ft) (mp := mp))
      Start Finish hfin name hstepN hG stepHint entryHint stepPad entryPad exitPad).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (rel R Inv stateHashI stateHashI_inStatement)
        (cuts2 (lab := lab) (ft := ft) (mp := mp)) (sb R) Start Finish 1) :=
  K11Chunk.soundness_today R Inv RG (merge TL RO AD LY) hI h2 hL Start Finish hfin name hstepN hG stepHint
    entryHint stepPad entryPad exitPad ens hv hA

end Chunk

end FlashVerify.Lane.Head.K11Merge
