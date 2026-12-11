import FlashVerify.Lane.Prox.K12ChunkSeq
import FlashVerify.Lane.Prox.K12ChunkSeqG
import FlashVerify.Contract.ChainSeq
import FlashVerify.Arm.Trace
import FlashVerify.Arm.Step

/-!
# K12-LIFT: K12's whole guarded local run lifts to one chain step (`armStepR`'s right-hand side)

**Re-typed onto the run stack (Gate C; rulings 134/184, route (A)).** K12-C's local sequence is
`K12ChunkSeqG.seqGR i K lab ft`: state `K12ChunkSeq.State × Arm.RunCtx`, static `K : Arm.BCfg`, each
part guarded by `armStepB`'s checks at `Arm.BCtx.of K R` for the state's own `R`. A whole run from the
local start `init s` gives, for the chain block `b` that seats K12's kind:

* `readRounds lab s.1.2 b.rounds w.rounds = some (vs, s'.1.2)` (the parts' reads, concatenated:
  `runParts_reads` + `Arm.readRounds_append_some`; `b.rounds` = the parts' rounds by
  `kind_rounds_parts`, `Composed.rounds` of the kind body);
* `Arm.opensOK (BCtx.of K s.2) …` and `Arm.wordsOK …` from the guarded run
  (`K12ChunkSeqG.opensTie_of_runPartsG`);
* `blockStep ft b s.1.1 (vs, cols) = some s'.1.1` (`K12ChunkSeq.whole_kind` + the seat `SeatShape`);
* the context is kept (`s'.2 = s.2`).

That is `ChainSeq.chainSeq_step_iff`'s right-hand side.

Design choices (Prox, (c)): the local start `init` keeps the chain carry and the context
(`seatInitR`); `SeatDone enter leave init s t s'` says the seat entered at `(init s).1.test`, left at
`t.1.test` to `s'.1.1`, the carry is the local one (`s'.1.2 = t.1.chain`), and `s'.2 = s.2`.

Named premises:
* `SeatShape i ft b enter leave` (c), owner 4.4 (stored chain layout): the chain block has the
  kind's rounds and steps as the kind seated by `enter`/`leave`. Closed for
  `bare ((Block.inside enter (kind i) leave).retype)` by `seatShape_inside`.

**`OpensTie` is DELETED (route (A)).** It assumed, of every accepted run, leaves passing `opensOK` and
`wordsOK`; a plain `readPart` run implies neither. The guarded sequence makes them conclusions. Who
pays the guard is now the chunk soundness over `seqGR` (`K12Duty.FwdR`, the guarded `chunkSoundR`
twin; `K12ChunkBaseReadG`, `K12PathHalf`). Its words half is the CIRCUIT'S obligation
(`K12ChunkBaseReadG.WordsObligation`, `canonicalWord` per word; never assumed of prover data).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12ArmLift

open FlashVerify.Contract FlashVerify.Compose
open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Lane.Head.RoundChannel (readRounds)
open Fmt.M1 (Stage)
open K12ChunkSeq (State Input readPart runParts parts seq)

/-! ## 1. The kind's rounds are the parts' rounds -/

theorem composed_rounds {T Cl : Type} {b : Block T Cl} {bs : List (Block T Cl)}
    (c : K12Stages.Composed b bs) : b.rounds = bs.flatMap (·.rounds) := by
  induction c with
  | leaf b => simp
  | @join a b as bs name ca cb iha ihb =>
    rw [List.flatMap_append, ← iha, ← ihb]
    rfl

theorem kind_rounds_eq {T Cl : Type} (X : Parts T) (p : P12) (first : Stage) (rest : List Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) :
    (proximityTestKind X p : Block T Cl).rounds =
      (K12Stages.kindBody X p first rest (ds.zip p.oracles) : Block T Cl).rounds := by
  unfold proximityTestKind
  rw [hs, hr]
  cases he : H2U.testOracles p.nums with
  | none => simp [he] at ho
  | some os => rfl

/-- **K12's kind declares exactly its parts' rounds, in order.** -/
theorem kind_rounds_parts (i : K12Kind.Instance) :
    (K12Kind.kind i).rounds = (parts i).flatMap (·.rounds) :=
  (kind_rounds_eq guardedProximityTestParts (K12Kind.params i) (K12Kind.first i) (K12Kind.rest i)
      (K12Kind.rounds i) (K12Kind.stages_cons i) (K12Kind.rounds_made i)
      (K12Kind.oracles_made i)).trans
    (composed_rounds (K12Stages.kindBody_composed guardedProximityTestParts (K12Kind.params i)
      (K12Kind.first i) (K12Kind.rest i) (K12Kind.laid i)))

/-! ## 2. A local run as `runParts`, and its reads -/

theorem readPart_some (lab ft : Nat) (b : Block T12 Unit) (s s' : State) (w : Input)
    (wit : BWit) (h : readPart lab ft b s w = some (s', wit)) :
    readRounds lab s.chain b.rounds w.rounds = some (wit.1, s'.chain) ∧ wit.2 = w.cols := by
  unfold readPart at h
  cases hr : readRounds lab s.chain b.rounds w.rounds with
  | none => simp [hr] at h
  | some rc =>
    cases hb : blockStep ft b s.test (rc.1, w.cols) with
    | none => simp [hr, hb] at h
    | some test =>
      simp only [hr, hb, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem flatten_cons (x : BWit) (xs : List BWit) :
    K12Stages.flatten (x :: xs) = K12Stages.bwit_append x (K12Stages.flatten xs) := by
  change (x :: xs).foldl K12Stages.bwit_append ([], []) = _
  rw [List.foldl_cons, K12Stages.flatten_acc, K12Stages.bwit_nil_append]

/-- **A successful part run reads the parts' rounds in one go**: the concatenated views are the
flattened witness's views, the columns are the inputs' columns. -/
theorem runParts_reads (lab ft : Nat) (bs : List (Block T12 Unit)) (ws : List Input)
    (s s' : State) (wits : List BWit) (h : runParts lab ft bs ws s = some (s', wits)) :
    readRounds lab s.chain (bs.flatMap (·.rounds)) (ws.flatMap (·.rounds)) =
        some ((K12Stages.flatten wits).1, s'.chain) ∧
      (K12Stages.flatten wits).2 = ws.flatMap (·.cols) := by
  induction bs generalizing ws s s' wits with
  | nil =>
    cases ws with
    | nil =>
      simp only [runParts, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | cons w ws => simp [runParts] at h
  | cons b bs ih =>
    cases ws with
    | nil => simp [runParts] at h
    | cons w ws =>
      simp only [runParts] at h
      cases hr : readPart lab ft b s w with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨r1, r2⟩ := r
        cases ht : runParts lab ft bs ws r1 with
        | none => simp [hr, ht] at h
        | some z =>
          obtain ⟨z1, z2⟩ := z
          simp only [hr, ht, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨h1, hc1⟩ := readPart_some lab ft b s r1 w r2 hr
          obtain ⟨h2, hc2⟩ := ih ws r1 z1 z2 ht
          have hl : w.rounds.length = b.rounds.length :=
            (FlashVerify.Arm.readRounds_length lab _ _ _ _ _ h1).1
          rw [flatten_cons]
          refine ⟨?_, ?_⟩
          · rw [List.flatMap_cons, List.flatMap_cons]
            exact (FlashVerify.Arm.readRounds_append_some lab s.chain z1.chain b.rounds
              (bs.flatMap (·.rounds)) w.rounds (ws.flatMap (·.rounds)) _ hl).2
              ⟨r2.1, r1.chain, (K12Stages.flatten z2).1, h1, h2, rfl⟩
          · show r2.2 ++ (K12Stages.flatten z2).2 = _
            rw [List.flatMap_cons, hc1, hc2]

/-- **A run of K12-C's sequence from position `k` to the end is a `runParts` of the parts from
`k`.** -/
theorem runParts_of_runFrom (i : K12Kind.Instance) (lab ft : Nat)
    (ws : ∀ j, (seq i lab ft).ω j) :
    ∀ (n k : Nat) (x y : State), k + n = (parts i).length →
      (seq i lab ft).runFrom ws k n x = some y →
      ∃ (inputs : List Input) (wits : List BWit),
        runParts lab ft ((parts i).drop k) inputs x = some (y, wits) := by
  intro n
  induction n with
  | zero =>
    intro k x y hk h
    change some x = some y at h
    have h' : x = y := Option.some.inj h
    subst h'
    have hd : (parts i).drop k = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨[], [], by rw [hd]; rfl⟩
  | succ n ih =>
    intro k x y hk h
    have hk' : k < (parts i).length := by omega
    have hp : (parts i)[k]? = some (parts i)[k] := List.getElem?_eq_getElem hk'
    change ((((parts i)[k]?).bind fun b => (readPart lab ft b x (ws k)).map Prod.fst).bind
      ((seq i lab ft).runFrom ws (k + 1) n)) = some y at h
    rw [hp] at h
    cases hr : readPart lab ft (parts i)[k] x (ws k) with
    | none => simp [hr] at h
    | some r =>
      obtain ⟨r1, r2⟩ := r
      have h2 : (seq i lab ft).runFrom ws (k + 1) n r1 = some y := by simpa [hr] using h
      obtain ⟨inputs, wits, hrun⟩ := ih (k + 1) r1 y (by omega) h2
      refine ⟨ws k :: inputs, r2 :: wits, ?_⟩
      rw [List.drop_eq_getElem_cons hk']
      simp [runParts, hr, hrun]

theorem runParts_of_segment (i : K12Kind.Instance) (lab ft : Nat) (x y : State)
    (h : (seq i lab ft).Segment 0 (seq i lab ft).len x y) :
    ∃ (inputs : List Input) (wits : List BWit), runParts lab ft (parts i) inputs x = some (y, wits) := by
  obtain ⟨ws, h⟩ := h
  have := runParts_of_runFrom i lab ft ws ((seq i lab ft).len - 0) 0 x y
    (by show 0 + ((parts i).length - 0) = _; omega) h
  rw [List.drop_zero] at this
  exact this

/-! ## 3. The seat, the local start and the end -/

/-- **(c), owner 4.4: the chain block seats K12's kind.** Its rounds are the kind's, and a kind
step entered and left through the seat is a step of the block. -/
structure SeatShape {S Cl : Type} (i : K12Kind.Instance) (ft : Nat) (b : Block S Cl)
    (enter : S → Except String T12) (leave : S → T12 → Except String S) : Prop where
  rounds : b.rounds = (K12Kind.kind i).rounds
  step : ∀ (s s' : S) (t t' : T12) (w : BWit), enter s = .ok t →
    blockStep ft (K12Kind.kind i) t w = some t' → leave s t' = .ok s' → blockStep ft b s w = some s'

/-- The stored seat form: `bare` of the retyped inside block. -/
theorem seatShape_inside {S Cl : Type} (i : K12Kind.Instance) (ft : Nat)
    (enter : S → Except String T12) (leave : S → T12 → Except String S) :
    SeatShape i ft (ChainSeq.bare ((Block.inside enter (K12Kind.kind i) leave).retype : Block S Cl))
      enter leave where
  rounds := rfl
  step s s' t t' w he hb hl :=
    K12Kind.inside_blockStep ft (K12Kind.kind i) enter leave s s' t t' w he hb hl

/-- The plain seat form (claims type `Unit`). -/
theorem seatShape_inside_unit {S : Type} (i : K12Kind.Instance) (ft : Nat)
    (enter : S → Except String T12) (leave : S → T12 → Except String S) :
    SeatShape i ft (ChainSeq.bare (Block.inside enter (K12Kind.kind i) leave)) enter leave where
  rounds := rfl
  step s s' t t' w he hb hl :=
    K12Kind.inside_blockStep ft (K12Kind.kind i) enter leave s s' t t' w he hb hl

/-- **The local start (Prox design, (c))**: the seat's entered record, the chain carry as is
(`d` only where `enter` refuses; then `SeatDone` cannot hold). -/
def seatInit {S : Type} (enter : S → Except String T12) (d : T12) (s : S × ChainCarry) : State :=
  ⟨match enter s.1 with
    | .ok t => t
    | .error _ => d, s.2⟩

theorem seatInit_chain {S : Type} (enter : S → Except String T12) (d : T12) (s : S × ChainCarry) :
    (seatInit enter d s).chain = s.2 := rfl

/-- **The local start with the context (Gate C)**: `seatInit` on the chain state, the chain's
`RunCtx` carried as is. -/
def seatInitR {S : Type} (enter : S → Except String T12) (d : T12)
    (x : (S × ChainCarry) × Arm.RunCtx) : State × Arm.RunCtx :=
  (seatInit enter d x.1, x.2)

theorem seatInitR_chain {S : Type} (enter : S → Except String T12) (d : T12)
    (x : (S × ChainCarry) × Arm.RunCtx) : (seatInitR enter d x).1.chain = x.1.2 := rfl

theorem seatInitR_ctx {S : Type} (enter : S → Except String T12) (d : T12)
    (x : (S × ChainCarry) × Arm.RunCtx) : (seatInitR enter d x).2 = x.2 := rfl

/-- **The local end (Prox design, (c))**: the seat entered at `(init s).test`, left at `t.test` to
`s'`'s chain state; the chain carry is the local run's, and the context is the start's
(`armStepR_eq_some` forces `R' = R`). -/
def SeatDone {S : Type} (enter : S → Except String T12) (leave : S → T12 → Except String S)
    (init : (S × ChainCarry) × Arm.RunCtx → State × Arm.RunCtx)
    (s : (S × ChainCarry) × Arm.RunCtx) (t : State × Arm.RunCtx)
    (s' : (S × ChainCarry) × Arm.RunCtx) : Prop :=
  enter s.1.1 = .ok (init s).1.test ∧ leave s.1.1 t.1.test = .ok s'.1.1 ∧ s'.1.2 = t.1.chain ∧
    s'.2 = s.2

/-! ## 4. The lift (route (A): no `OpensTie`) -/

/-- **K12's arm lift, context in the state**: a whole run of the guarded sequence `seqGR` from
`init s` ending in `SeatDone` gives one chain witness whose `readRounds` reads the block's rounds
from `s.1.2` to `s'.1.2`, whose leaves pass `opensOK` at `BCtx.of K s.2` (the state's context),
whose views and columns pass `wordsOK`, and whose `blockStep` moves `s.1.1 ↦ s'.1.1`; the context
is kept. This is the right-hand side of `ChainSeq.chainSeq_step_iff`. The leaves, the column tie
`leaves.map colOfLeaf = inputs.flatMap (·.cols)`, `opensOK` and `wordsOK` all come from the guarded
run (`K12ChunkSeqG.opensTie_of_runPartsG`); nothing is assumed of the run (the old `OpensTie`
premise is gone). -/
theorem armLift {S Cl : Type} (K : Arm.BCfg) (lab ft : Nat) (i : K12Kind.Instance)
    (b : Block S Cl) (enter : S → Except String T12) (leave : S → T12 → Except String S)
    (hS : SeatShape i ft b enter leave)
    (init : (S × ChainCarry) × Arm.RunCtx → State × Arm.RunCtx)
    (hinit : ∀ s, (init s).1.chain = s.1.2) (hinitR : ∀ s, (init s).2 = s.2) :
    ∀ (s : (S × ChainCarry) × Arm.RunCtx) (t : State × Arm.RunCtx)
      (s' : (S × ChainCarry) × Arm.RunCtx),
      (K12ChunkSeqG.seqGR i K lab ft).Segment 0 (K12ChunkSeqG.seqGR i K lab ft).len (init s) t →
      SeatDone enter leave init s t s' →
      s'.2 = s.2 ∧ ∃ (w : BlockWit) (vs : List Fmt.RoundView),
        readRounds lab s.1.2 b.rounds w.rounds = some (vs, s'.1.2) ∧
        Arm.opensOK (Arm.BCtx.of K s.2) s.1.2.roots b.rounds (vs.map (·.drawn)) w.rounds
          w.leaves = true ∧
        Arm.wordsOK vs (w.leaves.map Arm.colOfLeaf) = true ∧
        blockStep ft b s.1.1 (vs, w.leaves.map Arm.colOfLeaf) = some s'.1.1 := by
  intro s t s' hseg hD
  obtain ⟨he, hl, hc, hR⟩ := hD
  obtain ⟨-, inputs, wits, hrunG⟩ :=
    K12ChunkSeqG.runPartsG_of_segmentR i K lab ft (init s) t hseg
  rw [hinitR s] at hrunG
  have hrun := K12ChunkSeqG.runPartsG_base _ lab ft (parts i) inputs (init s).1 t.1 wits hrunG
  obtain ⟨hcols, hop, hwd⟩ :=
    K12ChunkSeqG.opensTie_of_runPartsG _ lab ft (parts i) inputs (init s).1 t.1 wits hrunG
  have hk := K12ChunkSeq.whole_kind i lab ft (inputs.map (·.base)) (init s).1 t.1 wits hrun
  obtain ⟨hr, hcol⟩ :=
    runParts_reads lab ft (parts i) (inputs.map (·.base)) (init s).1 t.1 wits hrun
  have hbr : b.rounds = (parts i).flatMap (·.rounds) := by rw [hS.rounds, kind_rounds_parts]
  refine ⟨hR, (⟨(inputs.map (fun x : K12ChunkSeqG.InputG => x.base)).flatMap
      (fun x : Input => x.rounds), inputs.flatMap (fun x : K12ChunkSeqG.InputG => x.leaves)⟩ :
      BlockWit), (K12Stages.flatten wits).1, ?_, ?_, ?_, ?_⟩
  · show readRounds lab s.1.2 b.rounds ((inputs.map (·.base)).flatMap (·.rounds)) = _
    rw [hbr, ← hinit s, hc]
    exact hr
  · show Arm.opensOK (Arm.BCtx.of K s.2) s.1.2.roots b.rounds _
      ((inputs.map (·.base)).flatMap (·.rounds)) (inputs.flatMap (·.leaves)) = true
    rw [hbr, ← hinit s]
    exact hop
  · exact hwd
  · show blockStep ft b s.1.1
      ((K12Stages.flatten wits).1, (inputs.flatMap (·.leaves)).map Arm.colOfLeaf) = some s'.1.1
    rw [hcols, ← hcol]
    exact hS.step s.1.1 s'.1.1 _ _ _ he hk hl

end FlashVerify.Lane.Prox.K12ArmLift
