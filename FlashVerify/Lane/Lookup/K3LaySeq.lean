import FlashVerify.Lane.Lookup.K3Lloc
import FlashVerify.Lane.Layers.K5GroupW

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A step 1: the K3-lay chunk's sequence (K3-C extended with the course)

Register row A, "K3-lay chunk obligation" (rulings 76, 150, 156, 160). `K3Chunk` certifies only the
**chain** through a K3 place (`placeQ`); `K3Lloc.decide_ok_of_rows` needs, on top of that, the
course's values about the views the rounds produced (`K3Lloc.LayChunkObl`). This file is the
**sequence** a chunk kind for that must certify, built on the K5 group's template
(`Layers/K5GroupSeq.lean`): each position is one round of the place, and its step is the chain round
**keeping its view** (`K3Lloc.roundStepV`, the same `queryW` call as `K3Chunk.roundStep`) followed by
that round's part of the course, done on the round's view alone (`hstep3`).

`K3Chunk.lean` is not changed (7 importers): this is a new kind beside it.

**Codes** (MS-1's `Fin m`): a code is a round **shape** (`K3Chunk.Shape`: message words, entry,
kind, blocks; it fixes the round channel) and a stage **op** (`Op`). Both are static Lean data per
code — plan-fixed, public (R4.3) — so a circuit family may fix them.

**Plan constants** (MS-1 `aux`, `q = 2`, as K5): the ledger counter at the round (`slot`) and one
op constant (`cst`). Draw rounds use neither (a draw writes no ledger slot); the Sum, Level and Open
ops will.

**Ops built so far** (`send` added by K3 piece 4 (4), ruling 211: K3-lay rows are chain + LOG).
`send k d`: the round sends `k` elements and draws `d`; both are logged as heard values (sent
first), no arithmetic. `draw d`: the round sends nothing and draws `d` elements, which are **logged as
heard values** (`Ev.chal`, K5's `pt`), padded to a whole number of 10-cell blocks. This is stages
S1 (theta, `d = 1`), S2 (alpha, `1`), S5 (rho, `mu`) and S9 (r5, `mu + d`). The heard values are
**log events, not carried cells** (ruling 160), and **a draw round logs no ledger write**, so the
fork equations `F4 = F3 F0` (S1), `F5 = F4`, `F8 = F7`, `F12 = F11` of `LayChunkObl.at1 … at9` hold
by construction, and `c.theta`, `c.alpha`, `c.rho`, `c.r5` are **defined** as the logged values —
`at1 … at9` become lemmas of the tie theorem (row A step 3), not circuit checks (sizing note §1).
**Not built here, by ruling 160:** the Sum stages S3, S4, S10 and the Level stages S6, S7 wait for
Layers' HA-1 Sum/Level composites (interface open, `docs/lane-notes/K3-rowA-sizing.md` §5); S8
(`open`) and the tail come with step 2. Their ops join `Op` then; nothing consumes `Op` exhaustively
outside this lane yet.

**The state** `GS3`: the chain state `TS` (value and counter, as K3-C) and the hearing state `HS3`:
the running claim, β and form value (carried for the Sum stages; draw rounds keep them), and the
event log. **The cut cells** `L3Cut` (27): the chain value (8) and counter (1), as K3-C's `TCut`;
claim, β, form (3 each, `E3.Ext`); the log's digest (8) and closed-block count (1). Everything
per-proof is a **cell**; the only family parameters are the label, the codes and the plan
(`MainStatementB`; the circuit-family-parameter rule). Cut-digest cost: ⌈(27 + 2)/16⌉ = 2
compressions per digest (sizing note §3).
-/

namespace FlashVerify.Lane.Lookup.K3LayC

open OnBytes (E zeroE)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev)
open FlashVerify.Narrow (Word)
open FlashVerify.Log (canonE eOfExt splitOf)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Lane.Lookup.K3Chunk (Shape TS)
open FlashVerify.Lane.Lookup.K3Lloc (roundStepV)
open FlashVerify.Lane.Layers.K5G (padEv padLen cells_mod)

/-! ## 1. Ops and codes -/

/-- **A round's part of the course.** Only the draw stages so far (see the header). -/
inductive Op where
  /-- S1, S2, S5, S9: no message, `d` drawn elements logged as heard values. -/
  | draw (d : ℕ)
  /-- S8 and the other message rounds (ruling 211: chain + LOG): the round sends `k` elements
  (`3 k` message words) and draws `d`; the sent elements, then the drawn ones, are logged as heard
  values. No arithmetic: the record chunk replays the log. -/
  | send (k d : ℕ)
  deriving DecidableEq, Repr

/-- The log cells a round of the op adds before padding (a heard value is 5 cells). -/
def Op.cellsR : Op → ℕ
  | .draw d => 5 * d
  | .send k d => 5 * (k + d)

/-- **The log cells of a round of the op**, padded to a multiple of 10 (`K5G.cells_mod`). -/
def Op.LC (o : Op) : ℕ := o.cellsR + padLen o.cellsR

theorem Op.LC_mod (o : Op) : o.LC % 10 = 0 := cells_mod o.cellsR

/-- **The round's message words are field words** (ruling 297): a send round's words are each below `P`; a draw
round asks nothing. Layer: the CHUNK-CIRCUIT layer states it — the send row's `ElemsW` checks each sent word
`< P` (`K5C.ElemW.Spec`), and this guard makes `Q3L` say it, so a `Q3L` run carries it (`stepAt3_wordsOK`). It
is not a fact about the stored files. -/
def Op.wordsOK : Op → List UInt64 → Bool
  | .draw _, _ => true
  | .send _ _, ws => ws.all fun x => decide (x.toNat < P)

theorem Op.wordsOK_send (k d : ℕ) (ws : List UInt64) :
    (Op.send k d).wordsOK ws = true ↔ ∀ x ∈ ws, x.toNat < P := by
  show (ws.all fun x => decide (x.toNat < P)) = true ↔ _
  rw [List.all_eq_true]
  exact forall₂_congr fun _ _ => decide_eq_true_iff

/-- **A code**: the round's shape (it fixes the round channel) and its stage op. Static data. -/
structure Code where
  sh : Shape
  op : Op

/-! ## 2. The state and the small-step course -/

/-- **The hearing state at a round boundary**: running claim, β, form value, the event log. -/
structure HS3 where
  claim : E
  beta : E
  form : E
  ev : List Ev

/-- **The state of a K3-lay position**: the chain inside the place and the hearing state. -/
structure GS3 where
  ts : TS
  h : HS3

/-- **A round's part of the course**: op `o`, plan constants `slot` (ledger counter) and `cst`, the
round's view `v`. A draw logs its drawn elements and pads; it writes no ledger slot. -/
def hstep3 (o : Op) (_slot _cst : ℕ) (σ : HS3) (v : Fmt.RoundView) : Option HS3 :=
  match o with
  | .draw d =>
    if v.drawn.elems.length = d then
      some { σ with ev := σ.ev ++ (v.drawn.elems.map E.ofTriple).map Ev.chal ++ padEv (5 * d) }
    else none
  | .send k d =>
    match VerifiableInference.Desc.Part.MaskedSum.scalars v.vals with
    | some xs =>
      if xs.length = k ∧ v.drawn.elems.length = d then
        some { σ with ev := (σ.ev ++ (xs ++ v.drawn.elems.map E.ofTriple).map Ev.chal ++
          padEv (5 * (k + d))) }
      else none
    | none => none

variable (lab : ℕ) {m : ℕ} (codes : Fin m → Code) (plan : List (ChunkVmM.PlanE m 2))

/-- **One position**: the plan's code, the chain round keeping its view (`roundStepV`), the round's
part of the course on that view. -/
def stepAt3 (p : ℕ) (σ : GS3) (w : List UInt64 × ℕ) : Option GS3 :=
  match plan[p]? with
  | none => none
  | some (s, a) =>
    if (codes s).op.wordsOK w.1 = true then
      match roundStepV lab (codes s).sh σ.ts w with
      | none => none
      | some (ts', v) => (hstep3 (codes s).op a[0] a[1] σ.h v).map fun h => ⟨ts', h⟩
    else none

/-- **The K3-lay place as a sequence**: one position per round of the plan. -/
abbrev Q3L : SeqSpec where
  σ := GS3
  ω _ := List UInt64 × ℕ
  step := stepAt3 lab codes plan
  len := plan.length
  inh _ := ⟨([], 0)⟩

/-- The step from its pieces. -/
theorem stepAt3_of {p : ℕ} {σ : GS3} {w : List UInt64 × ℕ} {s : Fin m} {a : Vector ℕ 2}
    (hget : plan[p]? = some (s, a)) {ts' : TS} {v : Fmt.RoundView}
    (hc : roundStepV lab (codes s).sh σ.ts w = some (ts', v)) {h' : HS3}
    (hh : hstep3 (codes s).op a[0] a[1] σ.h v = some h') (hw : (codes s).op.wordsOK w.1 = true) :
    stepAt3 lab codes plan p σ w = some ⟨ts', h'⟩ := by
  unfold stepAt3
  rw [hget]
  simp only
  rw [if_pos hw, hc]
  simp only [hh, Option.map_some]

/-- **A `Q3L` step at a code gives the guard** (ruling 297): at a send code, every message word `< P`. -/
theorem stepAt3_wordsOK {p : ℕ} {σ σ' : GS3} {w : List UInt64 × ℕ}
    (h : stepAt3 lab codes plan p σ w = some σ') {s : Fin m} {a : Vector ℕ 2}
    (hget : plan[p]? = some (s, a)) : (codes s).op.wordsOK w.1 = true := by
  unfold stepAt3 at h
  rw [hget] at h
  simp only at h
  by_contra hw
  rw [if_neg hw] at h
  cases h

/-- **At a send code, a `Q3L` step's message words are below `P`.** No caller yet (PROVED, NOT WIRED): its consumer
is the K3 place's `wordsOK` fact for the arm (the analogue of Layers' K5 `WordsAt`, ruling 297). -/
theorem stepAt3_send_lt {p : ℕ} {σ σ' : GS3} {w : List UInt64 × ℕ}
    (h : stepAt3 lab codes plan p σ w = some σ') {s : Fin m} {a : Vector ℕ 2}
    (hget : plan[p]? = some (s, a)) {k d : ℕ} (hop : (codes s).op = .send k d) :
    ∀ x ∈ w.1, x.toNat < P := by
  have hw := stepAt3_wordsOK lab codes plan h hget
  rw [hop] at hw
  exact (Op.wordsOK_send k d w.1).mp hw

/-- **One position of the sequence** from its pieces. -/
theorem seg_of {p : ℕ} {σ : GS3} {w : List UInt64 × ℕ} {s : Fin m} {a : Vector ℕ 2}
    (hget : plan[p]? = some (s, a)) {ts' : TS} {v : Fmt.RoundView}
    (hc : roundStepV lab (codes s).sh σ.ts w = some (ts', v)) {h' : HS3}
    (hh : hstep3 (codes s).op a[0] a[1] σ.h v = some h') (hw : (codes s).op.wordsOK w.1 = true) :
    (Q3L lab codes plan).Segment p (p + 1) σ ⟨ts', h'⟩ := by
  refine ⟨fun _ => w, ?_⟩
  rw [show p + 1 - p = 1 by omega]
  show ((Q3L lab codes plan).step p σ w).bind (fun y => some y) = _
  show (stepAt3 lab codes plan p σ w).bind (fun y => some y) = _
  rw [stepAt3_of lab codes plan hget hc hh hw]
  rfl

/-- A draw round of `d` elements: the log gains the heard values and the pads. -/
theorem hstep3_draw (d slot cst : ℕ) (σ : HS3) (v : Fmt.RoundView) (hl : v.drawn.elems.length = d) :
    hstep3 (.draw d) slot cst σ v =
      some { σ with ev := σ.ev ++ (v.drawn.elems.map E.ofTriple).map Ev.chal ++ padEv (5 * d) } := by
  simp [hstep3, hl]

/-- A send round of `k` sent and `d` drawn elements: the log gains both, as heard values, and the
pads. -/
theorem hstep3_send (k d slot cst : ℕ) (σ : HS3) (v : Fmt.RoundView) (xs : List E)
    (hs : VerifiableInference.Desc.Part.MaskedSum.scalars v.vals = some xs) (hk : xs.length = k)
    (hl : v.drawn.elems.length = d) :
    hstep3 (.send k d) slot cst σ v =
      some { σ with ev := (σ.ev ++ (xs ++ v.drawn.elems.map E.ofTriple).map Ev.chal ++
        padEv (5 * (k + d))) } := by
  simp [hstep3, hs, hk, hl]

/-! ## 3. The cut cells and the state they represent -/

/-- **The carried cells** (27): chain value and counter (as K3-C), claim, β, form value, the log's
digest and closed-block count. The log's open tail is empty at every round boundary. -/
structure L3Cut (F : Type) where
  rho : Vector (Word F) 4
  rc : F
  claim : E3.Ext F
  beta : E3.Ext F
  form : E3.Ext F
  dig : Vector (Word F) 4
  cnt : F
deriving ProvableStruct

theorem l3Cut_size : ProvableType.size L3Cut = 27 := rfl

instance : NeZero (ProvableType.size L3Cut) := ⟨by rw [l3Cut_size]; norm_num⟩

/-- The core of the state (everything but the log). -/
structure Core3 where
  ts : TS
  claim : E
  beta : E
  form : E

/-- The log's stream: the events' codes, one cell each. -/
def stream3 (s : GS3) : List (F P) := (s.h.ev.flatMap Ser.enc).map fun n => (n : F P)

/-- Every number of the state fits a cell. -/
abbrev fits3 (s : GS3) : Prop :=
  canonE s.h.claim ∧ canonE s.h.beta ∧ canonE s.h.form ∧ ∀ n ∈ s.h.ev.flatMap Ser.enc, n < P

instance (s : GS3) : Decidable (fits3 s) := by unfold fits3; infer_instance

/-- The compact core, where every number fits a cell (decidable, so the relation is computable). -/
def compact3 (s : GS3) : Option Core3 :=
  if fits3 s then some ⟨s.ts, s.h.claim, s.h.beta, s.h.form⟩ else none

theorem compact3_inj (s s' : GS3) (c : Core3) (h : compact3 s = some c) (h' : compact3 s' = some c)
    (hs : stream3 s = stream3 s') : s = s' := by
  obtain ⟨ts, ⟨cl, b, f, ev⟩⟩ := s
  obtain ⟨ts', ⟨cl', b', f', ev'⟩⟩ := s'
  unfold compact3 at h h'
  split_ifs at h h' with c1 c2
  have e := (Option.some.inj h).trans (Option.some.inj h').symm
  simp only [Core3.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rw [K3Log.flat_inj ev ev' (K3Log.map_cast_inj _ _ c1.2.2.2 c2.2.2.2 hs)]

/-- The core the cells mean (the chain part exactly as `K3Chunk.tRel`). -/
def coreOf (x : L3Cut (F P)) : Core3 :=
  ⟨⟨wordsBA (x.rho.toList.map wordOf), x.rc.val⟩, eOfExt x.claim, eOfExt x.beta, eOfExt x.form⟩

/-- **The `LogStateFor`**: core cells, one log (digest, closed blocks, empty tail). -/
def logState3 : Ledger.LogStateFor GS3 (Core3 ⊕ GS3) 1 where
  Cells := L3Cut
  abs x := .inl (coreOf x)
  view x := ⟨fun _ => wordsBA (x.dig.toList.map Word.toU), fun _ => x.cnt.val, fun _ => []⟩
  split := splitOf compact3 stream3 compact3_inj

/-- **The cut relation.** -/
def R3L : StateRelR GS3 := logState3.rel

/-! ## 4. The cut relation over one round -/

theorem rel_core {x : L3Cut (F P)} {s : GS3} (h : R3L.Rel x s) : compact3 s = some (coreOf x) := by
  have h1 := h.1
  simp only [R3L, Ledger.LogStateFor.rel, StateRelR.ofLogs, logState3, splitOf] at h1
  revert h1
  cases compact3 s with
  | none => intro h1; cases h1
  | some c => intro h1; rw [Sum.inl.inj h1]

theorem compact_parts {s : GS3} {c : Core3} (h : compact3 s = some c) :
    c = ⟨s.ts, s.h.claim, s.h.beta, s.h.form⟩ ∧ ∀ n ∈ s.h.ev.flatMap Ser.enc, n < P := by
  unfold compact3 at h
  split_ifs at h with hc
  exact ⟨(Option.some.inj h).symm, hc.2.2.2⟩

theorem compact_of {s : GS3} (c1 : canonE s.h.claim) (c2 : canonE s.h.beta) (c3 : canonE s.h.form)
    (c4 : ∀ n ∈ s.h.ev.flatMap Ser.enc, n < P) :
    compact3 s = some ⟨s.ts, s.h.claim, s.h.beta, s.h.form⟩ := by
  unfold compact3
  rw [if_pos ⟨c1, c2, c3, c4⟩]

/-- **What the cells of a represented state mean.** -/
theorem core_eq {x : L3Cut (F P)} {σ : GS3} (h : R3L.Rel x σ) :
    σ.ts = ⟨wordsBA (x.rho.toList.map wordOf), x.rc.val⟩ ∧ σ.h.claim = eOfExt x.claim ∧
      σ.h.beta = eOfExt x.beta ∧ σ.h.form = eOfExt x.form ∧
      ∀ n ∈ σ.h.ev.flatMap Ser.enc, n < P := by
  obtain ⟨hc, hs⟩ := compact_parts (rel_core h)
  simp only [coreOf, Core3.mk.injEq] at hc
  obtain ⟨a, b, c, d⟩ := hc
  exact ⟨a.symm, b.symm, c.symm, d.symm, hs⟩

/-- **The cut relation over one round**: the output cells represent the next state when the log's
update is the new events' codes (`hcells`, a multiple of 10 cells) and the core cells mean the new
core. Copied from `K5G.rel_step`, at this cut. -/
theorem rel_step {x o : L3Cut (F P)} {s : GS3} {h' : HS3} {ts' : TS} {es : List Ev} {L : ℕ}
    {cells : Vector (F P) L} {tl0 : Vector (F P) 10} {otl : Vector (F P) 10}
    (hx : R3L.Rel x s) (hev : h'.ev = s.h.ev ++ es)
    (hcells : cells.toList = (es.flatMap Ser.enc).map fun (n : ℕ) => (n : F P))
    (hsmall : ∀ n ∈ es.flatMap Ser.enc, n < P) (hL : L % 10 = 0)
    (hlog : LogAppend.Spec 0 ⟨x.dig, tl0, cells⟩ ⟨o.dig, otl⟩)
    (hcnt : o.cnt.val = x.cnt.val + L / 10)
    (hcore : coreOf o = ⟨ts', h'.claim, h'.beta, h'.form⟩) :
    R3L.Rel o ⟨ts', h'⟩ := by
  have hc := rel_core hx
  obtain ⟨-, hsm⟩ := compact_parts hc
  have hco : compact3 ⟨ts', h'⟩ = some (coreOf o) := by
    rw [hcore]
    have e := congrArg Core3.claim hcore
    have e2 := congrArg Core3.beta hcore
    have e3 := congrArg Core3.form hcore
    simp only [coreOf] at e e2 e3
    refine compact_of ?_ ?_ ?_ ?_
    · show canonE h'.claim; rw [← e]; exact K3Cells.canonE_eOfExt _
    · show canonE h'.beta; rw [← e2]; exact K3Cells.canonE_eOfExt _
    · show canonE h'.form; rw [← e3]; exact K3Cells.canonE_eOfExt _
    · show ∀ n ∈ h'.ev.flatMap Ser.enc, n < P
      rw [hev, List.flatMap_append]
      intro n hn
      rcases List.mem_append.mp hn with hn | hn
      · exact hsm n hn
      · exact hsmall n hn
  have hst : stream3 ⟨ts', h'⟩ = stream3 s ++ cells.toList := by
    simp only [stream3, hev, List.flatMap_append]
    rw [K3Cells.castL, K3Cells.castL, hcells, List.map_append]
  have hv := (hx.2 0)
  simp only [R3L, Ledger.LogStateFor.rel, StateRelR.ofLogs, logState3] at hv
  obtain ⟨hd, hn, ht⟩ := hv
  have := Layers.HA.view_append compact3 stream3 compact3_inj s ⟨ts', h'⟩ (t := 0) (by norm_num)
    ⟨x.dig, tl0⟩ cells ⟨o.dig, otl⟩ hst hd (by rw [ht]; rfl) hlog
  obtain ⟨d1, d2, d3⟩ := this
  refine ⟨?_, fun j => ?_⟩
  · simp only [R3L, Ledger.LogStateFor.rel, StateRelR.ofLogs, logState3, splitOf, hco]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [R3L, Ledger.LogStateFor.rel, StateRelR.ofLogs, logState3]
    refine ⟨d1, ?_, ?_⟩
    · rw [d2, hn, hcnt, Nat.zero_add]
    · rw [d3, Nat.zero_add, show L % 10 = 0 from hL]; rfl

end FlashVerify.Lane.Lookup.K3LayC
