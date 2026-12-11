import FlashVerify.Contract.Boundary
import FlashVerify.Contract.State
import FlashVerify.Arm.StepR
import Johnson.Desc.Third.Border
import Johnson.Desc.K14.Text
import Johnson.Desc.Key.Chain1
import Johnson.Desc.K15.K15
import Johnson.Desc.ProofFile.Pub

/-!
# RunState v2: the whole run's state for the block-level global `Q` (4.7 design §§1–5)

Design: `docs/reviews/fable52-4-7-design.md` §1 (the global `Q` and `RunSt`), §5 (arm B beyond chain 1).
Types, accessors and tiny lemmas only: no step function, no relations (the block-level `Q` and
`ArmCut` are the next piece). v1 (`FlashVerify/Front/RunState.lean`) is kept as it is.

* **Positions** (`Pos`, `Layout`). One position per block of each chain plus the boundary steps, in
  ride order (`fastStepsT`, `up/Johnson/PV/KitWholeF.lean:43-73`: arms T, L, B):

      front | T₁… | T.c12 | T₂… | T.c23 | T₃… | tl | L… | lb | B₁… | c12 | B₂… | c23 | B₃… | fin

  The design's list writes `T… | T.c12 | T.c23`; the chains run one after the other (chain 2 starts
  from chain 1's join, chain 3 from chain 2's seal, `whole_line`,
  `up/OnBytes/TypedOracleCompiler/Joined/K/RunsLine.lean:351-366`), so `c12` sits between chain 1's
  and chain 2's blocks and `c23` between chain 2's and chain 3's, in both three-chain arms.
  In `SeqSpec` positions are `ℕ`: step `k` takes the state at `k` to the state at `k + 1`, so
  `y.idx p` is the index of step `p`, and the state at `y.idx p` is the state **before** it.
  `Layout` holds the seven block counts only; every boundary index is arithmetic in them (kernel
  rule §5.1: no block list is evaluated).
* **`FrontRec`**: constant along the whole run. The public parts (commitment, prompt, output; tied
  to `pub` by the cut predicate, no cells), the key pair `(cm, rcd)` (its handle is the commitment,
  through the `idOk` chain, v1 `idDig`), and the **leaf pair `(e.cm, e.rcd)`**, which the commitment
  does not bind: it needs its own blob handle in the cells from `tl` on (§1).
* **Arm states by phase** (§1 last bullet, §5):
  - `ArmB`: phase 1 `First.S × ChainCarry`; phase 2 `EndB` (`firstOfS e₁`), the join value `cS`,
    `K14.St × ChainCarry`; phase 3 `S₃ × ChainCarry`. Not `e₁` whole: after `c12` nothing reads
    `s₁` whole. **Every phase keeps the instance record `XRec`** (the public-input parts read after
    `x` is gone: `x.asked`, `words32 x.pub.request`, `x.pub.key`), set at `lb`, kept to `fin`.
    The proof file's last test (`fin`, `up/Johnson/Desc/ProofFile/Frames1.lean:229-231`) reads of
    `s₁` only `finAsked` (`S.fin`, `out.reply`, `rowE`, `reqT`,
    `up/Johnson/Desc/First/State.lean:965-966`) and `req`. `c12` tests those two conjuncts on the
    real `s₁` against the record (legal: `s₁` is final there), and the cut keeps them as the fact
    `FinAskedFacts`; so no part of `s₁`'s reply or request is kept after `c12`.
  - Phases 2 and 3 keep **chain 1's sent trees** `Sent₁` (its run value and sent roots, set at
    `c12`): chain 3 takes chain 1's trees, but `c12` drops chain 1's carry.
  - **Every chain phase STORES its per-proof context `ctx : Arm.RunCtx`** (BCtx split, ruling 134;
    `FlashVerify/Arm/StepR.lean`): the run value, the statement bytes and the taken senders that the
    chain's step reads through `Arm.BCtx.of K ctx`. It is set once, by the boundary that starts the
    chain (with the carry's first value, upstream `startChainW`, `lean/Fmt/Rules4.lean:248-263`):
    proof chain 1 at `lb`, chain 2 at `c12`, chain 3 at `c23` (chain 3's `taken` has TWO senders,
    chain 1's trees and the shared chain's Omega tree); key chains at `front`, `tc12`, `tc23`; the
    link chain at `tl`. It is STORED, not derived from `front`, because a chain lens's `getA_putA`
    must hold for every value (design `export-cut-bctx-split.md` §4 item 5). Its tie to `pub` is a
    class (a) check in the making chunk; the cut digest carries it after that (`ArmCut.RunCtxH`).
  - `ArmT` mirrors it with the key file's chain-1 state `Key.FirstState`; phase 2 keeps what the
    key file's `start₃` reads of `s₁` (`Key.firstOf s₁` and `s₁.lin`,
    `up/Johnson/Desc/Key/Desc.lean:74-77`). `ArmT.pre` is the state before the `front` step.
  - `ArmT.done`: after `tl` (nothing reads arm T then; a T step refuses on it).
  - `ArmL`: the link description's state `Desc.K15.St` with a carry (see open points).
* **`fin`'s three facts: a predicate, not data.** `S.fin s₁` is three Booleans on `s₁`
  (`State.lean:767-768`). As data they would be constant `true` fields; as a `Prop` field they make
  the state type carry proofs (no `DecidableEq`, awkward in step equations). So `c12` checks them on
  the real `s₁` (the step's own refusal: the run history holds them on `s₁` itself), and the state
  keeps only `EndB`. For cuts after `c12`, **`FinFacts e : Prop := ∃ s₁, FinThree s₁ ∧ EndB.of? s₁ = some e`**
  is the cut fact: made at `c12`, read at `c23` and `fin`, carried untouched as a set-once
  `JoinB.Fact` (`FlashVerify/Contract/LaneBnd.lean:77`). `finFacts_of` makes it. The key arm's
  twin is `KeyFinFacts` (`firstEndOk`, `up/Johnson/Desc/Key/Chain1.lean:76`), made at `T.c12`.
* **`RunSt`: a product `FrontRec × ArmT × ArmL × ArmB`, not a sum** (4.4 lead's correction): every
  arm is present; an unstarted arm holds its fixed start value `pre`, a finished one keeps its last
  state. Reason: a lane's `Lens Q L` (`FlashVerify/Contract/LaneLens.lean:33`) needs a total
  `get`/`put` with `get_put`, `frame_put` and `inj`; a sum has none. `Q`'s step is chosen by the
  position, so the arm is `Layout.armAt k`, a function of the position, not of the state. It is a
  four-field structure (named projections, `{ s with armB := t }`, `rfl` lemmas) with the same
  content as the nested product; `RunSt.equivProd` states that.

Open points: see `docs/lane-notes/runst-v2.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.dupNamespace false

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract (ChainCarry)

/-! ## 1. Positions -/

/-- The three chains of a three-chain file (key or proof). -/
inductive Ch
  | one
  | two
  | three
  deriving DecidableEq, Repr

/-- The arm the run is in, in ride order: key T, link L, proof B. -/
inductive ArmTag
  | T
  | L
  | B
  deriving DecidableEq, Repr

/-- **Block-level positions in ride order.** `key c i`: block `i` of the key file's chain `c`;
`link i`: block `i` of the link chain; `proof c i`: block `i` of the proof file's chain `c`. The rest
are the boundary steps of §1's table. -/
inductive Pos
  | front
  | key (c : Ch) (i : ℕ)
  | tc12
  | tc23
  | tl
  | link (i : ℕ)
  | lE
  | lb
  | proof (c : Ch) (i : ℕ)
  | c12
  | c23
  | fin
  deriving DecidableEq, Repr

/-- **The run's layout**: the block counts of the seven chains, nothing else. -/
structure Layout where
  /-- the key file's chains (`F.first/shared/second.blocksInOrder` of the key file) -/
  t₁ : ℕ
  t₂ : ℕ
  t₃ : ℕ
  /-- the link chain's -/
  l : ℕ
  /-- the proof file's chains -/
  b₁ : ℕ
  b₂ : ℕ
  b₃ : ℕ
  deriving DecidableEq, Repr

namespace Layout

variable (y : Layout)

/-- The key file's `c12` step: after `front` and chain 1's blocks. -/
def tc12 : ℕ := 1 + y.t₁
/-- The key file's `c23` step. -/
def tc23 : ℕ := y.tc12 + 1 + y.t₂
/-- `tl`: the key file's `fin`, the leaf pair, `seedJ`, the link chain's start. -/
def tl : ℕ := y.tc23 + 1 + y.t₃
/-- `lE`: the link chain's end test, a refusing identity step (4.4 decision §6.1). -/
def lE : ℕ := y.tl + 1 + y.l
/-- `lb`: `buildReq`, `okStart`, the proof file's `start₁`, the front query. -/
def lb : ℕ := y.lE + 1
/-- The proof file's `c12` step. -/
def c12 : ℕ := y.lb + 1 + y.b₁
/-- The proof file's `c23` step. -/
def c23 : ℕ := y.c12 + 1 + y.b₂
/-- The proof file's last test `F.fin`. -/
def fin : ℕ := y.c23 + 1 + y.b₃
/-- The number of steps of the whole run. -/
def total : ℕ := y.fin + 1

/-- Block `i` of the key file's chain `c`. -/
def keyBlk : Ch → ℕ → ℕ
  | .one, i => 1 + i
  | .two, i => y.tc12 + 1 + i
  | .three, i => y.tc23 + 1 + i

/-- Block `i` of the link chain. -/
def linkBlk (i : ℕ) : ℕ := y.tl + 1 + i

/-- Block `i` of the proof file's chain `c`. -/
def proofBlk : Ch → ℕ → ℕ
  | .one, i => y.lb + 1 + i
  | .two, i => y.c12 + 1 + i
  | .three, i => y.c23 + 1 + i

/-- The key file's block count of chain `c`. -/
def keyCount : Ch → ℕ
  | .one => y.t₁
  | .two => y.t₂
  | .three => y.t₃

/-- The proof file's block count of chain `c`. -/
def proofCount : Ch → ℕ
  | .one => y.b₁
  | .two => y.b₂
  | .three => y.b₃

/-- **The step index of a position.** -/
def idx : Pos → ℕ
  | .front => 0
  | .key c i => y.keyBlk c i
  | .tc12 => y.tc12
  | .tc23 => y.tc23
  | .tl => y.tl
  | .link i => y.linkBlk i
  | .lE => y.lE
  | .lb => y.lb
  | .proof c i => y.proofBlk c i
  | .c12 => y.c12
  | .c23 => y.c23
  | .fin => y.fin

/-- A position names a real block (its block index below its chain's count). -/
def Valid : Pos → Prop
  | .key c i => i < y.keyCount c
  | .link i => i < y.l
  | .proof c i => i < y.proofCount c
  | _ => True

/-- The arm step `k` belongs to (`Q` dispatches on it). A boundary step that hands over (`tl`,
`lb`) belongs to the arm it ends; `front` to arm T; `lE` (the link end test) to arm L. -/
def armAt (k : ℕ) : ArmTag :=
  if k ≤ y.tl then .T else if k ≤ y.lb then .L else .B

/-- The boundary steps come in ride order. -/
theorem boundary_order :
    0 < y.tc12 ∧ y.tc12 < y.tc23 ∧ y.tc23 < y.tl ∧ y.tl < y.lE ∧ y.lE < y.lb ∧ y.lb < y.c12 ∧
      y.c12 < y.c23 ∧ y.c23 < y.fin ∧ y.fin < y.total := by
  simp only [tc12, tc23, tl, lE, lb, c12, c23, fin, total]
  omega

/-- Every valid position is a step of the run. -/
theorem idx_lt_total : ∀ p : Pos, y.Valid p → y.idx p < y.total := by
  intro p hp
  cases p with
  | key c i => cases c <;>
      simp only [Valid, keyCount, idx, keyBlk, total, fin, c23, c12, lb, lE, tl, tc23, tc12] at hp ⊢ <;>
      omega
  | link i => simp only [Valid, idx, linkBlk, total, fin, c23, c12, lb, lE, tl, tc23, tc12] at hp ⊢; omega
  | proof c i => cases c <;>
      simp only [Valid, proofCount, idx, proofBlk, total, fin, c23, c12, lb, lE, tl, tc23, tc12] at hp ⊢ <;>
      omega
  | _ => simp only [idx, total, fin, c23, c12, lb, lE, tl, tc23, tc12]; omega

/-- A valid link block runs in arm L; a valid proof block in arm B. -/
theorem armAt_link {i : ℕ} (h : i < y.l) : y.armAt (y.linkBlk i) = .L := by
  have h1 : ¬ y.linkBlk i ≤ y.tl := by simp only [linkBlk]; omega
  have h2 : y.linkBlk i ≤ y.lb := by simp only [linkBlk, lb, lE]; omega
  simp only [armAt, h1, h2, if_false, if_true]

theorem armAt_proof (c : Ch) (i : ℕ) : y.armAt (y.proofBlk c i) = .B := by
  have h1 : ¬ y.proofBlk c i ≤ y.tl := by
    cases c <;> simp only [proofBlk, c23, c12, lb, lE] <;> omega
  have h2 : ¬ y.proofBlk c i ≤ y.lb := by
    cases c <;> simp only [proofBlk, c23, c12, lb, lE] <;> omega
  simp only [armAt, h1, h2, if_false]

end Layout

/-! ## 2. The front record -/

/-- **The front record**, constant along the run.
* `commitment`, `prompt`, `output`: the public parts (`fastStepsT`'s arguments,
  `up/Johnson/PV/KitWholeF.lean:49`); tied to `pub` by the cut predicate, no cells.
* `cm`, `rcd`: the key pair (`enc ⟨cm, rcd⟩`, `KitWholeF.lean:54`); the commitment is its handle
  (`idOk`, v1 `FlashVerify/Front/RunState.lean:82-84`).
* `leafCm`, `leafRcd`: the leaf pair `(e.cm, e.rcd)` of the entry file
  (`EntryIn`, `up/Johnson/Top/Fire/Code/VerifyVFastD.lean:81-83`; read by `seedJ` and `armLE`,
  `KitWholeF.lean:63-68`, `up/Johnson/Top/Fire/Code/VerifyVFastStepsD.lean:56-63`). The commitment
  does not bind it: its own blob handle from `tl` on. -/
structure FrontRec where
  commitment : VerifiableInference.Commitment
  prompt : List VerifiableInference.Token
  output : List VerifiableInference.Token
  cm : _root_.Iop.Dig 256
  rcd : OnBytes.Flat.RecFull
  leafCm : _root_.Iop.Dig 256
  leafRcd : OnBytes.Flat.RecFull

namespace FrontRec

/-- The key pair. -/
def keyPair (f : FrontRec) : _root_.Iop.Dig 256 × OnBytes.Flat.RecFull := (f.cm, f.rcd)

/-- **The leaf pair** `(e.cm, e.rcd)`. -/
def leafPair (f : FrontRec) : _root_.Iop.Dig 256 × OnBytes.Flat.RecFull := (f.leafCm, f.leafRcd)

/-- The public parts. -/
def pubParts (f : FrontRec) :
    VerifiableInference.Commitment × List VerifiableInference.Token × List VerifiableInference.Token :=
  (f.commitment, f.prompt, f.output)

end FrontRec

/-! ## 3. Arm B (the proof file) -/

/-- **The instance record**: the parts of the proof file's instance `x` (`ProofFile.Inst`,
`up/Johnson/Desc/ProofFile/Pub.lean:136-149`) that the steps after `lb` read, once `x` (and `aux`)
is gone. Set at `lb` (from `x = P.inst front aux`), kept to `fin`.
* `asked`: `x.asked` (`Pub.lean:149`), read by `finAsked` (`up/Johnson/Desc/First/State.lean:965-966`;
  the rest of `finAsked`, `S.fin`, `out.reply`, `rowE`, `reqT`, is read of `s₁`).
* `req`: the request's words `words32 x.pub.request` (`up/OnBytes/Model/VerifyStages.lean:268`), read by
  `fin`'s `req` test (`up/Johnson/Desc/ProofFile/Frames1.lean:230`).
* `key`: `x.pub.key`, read by `start₂ = K14.first P.codes x.key`
  (`up/Johnson/Desc/ProofFile/Lot/K14Seat.lean:60`) at `c12`. -/
structure XRec where
  asked : OnBytes.E
  req : Array UInt32
  key : OnBytes.TableKey

/-- The record of an instance. -/
def XRec.of (x : _root_.ProofFile.Inst) : XRec :=
  ⟨x.asked, OnBytes.Model.Verify.words32 x.pub.request, x.pub.key⟩

/-- **What `c12` keeps of the proof file's chain-1 end `s₁`**: `firstOfS s₁`
(`up/Johnson/Desc/Third/Border.lean:45-48`, all that `start₃` reads of it,
`up/Johnson/Desc/Third/State.lean:180-184`). `fin`'s reads of `s₁` (`finAsked`, `req`) are tested at
`c12` against `XRec` and kept as the fact `FinAskedFacts`. -/
structure EndB where
  first : VerifiableInference.Desc.Third.FirstEnd₃

/-- The projection `c12` takes of `s₁`; nothing where `s₁` names no W. -/
def EndB.of? (s₁ : VerifiableInference.Desc.First.S) : Option EndB :=
  (VerifiableInference.Desc.Third.firstOfS s₁).map fun f => ⟨f⟩

/-- **Chain 1's sent trees**, which chain 3 takes: chain 1's run value and roots, the sender
`(1, ⟨run, roots⟩)` of chain 3's `RunCtx.taken` (`FlashVerify/Arm/StepR.lean`).
Set at `c12` from chain 1's carry (`ChainCarry.roots`, `FlashVerify/Contract/State.lean:230`) and
chain 1's run value (`π.salt`, 32 bytes by a refusal); kept to `fin`. Types as in `BCtx`
(`ByteArray`). -/
structure Sent₁ where
  /-- chain 1's run value (the leaf start of its trees) -/
  run : ByteArray
  /-- chain 1's sent roots, in the order of sending -/
  roots : List ByteArray

/-- Chain 1's sent tree `j` as `BCtx.taken` gives it: (leaf start, root). -/
def Sent₁.taken (t : Sent₁) (j : ℕ) : Option (ByteArray × ByteArray) :=
  t.roots[j]?.map fun r => (t.run, r)

theorem Sent₁.taken_eq_some (t : Sent₁) (j : ℕ) (a r : ByteArray) :
    t.taken j = some (a, r) ↔ t.roots[j]? = some r ∧ a = t.run := by
  unfold Sent₁.taken
  cases t.roots[j]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- Arm B in phase 2 (chain 2, the shared chain). -/
structure ArmB2 where
  /-- what `c12` kept of chain 1's end -/
  e₁ : EndB
  /-- the join value (`whole_line`'s `cS`, `up/OnBytes/TypedOracleCompiler/Joined/K/RunsLine.lean:366`);
  chain 3's carry starts from it at `c23` -/
  cS : _root_.Iop.Dig 256
  /-- the shared chain's state (`up/Johnson/Desc/K14/Text.lean:88`) -/
  st : _root_.Desc.K14.St
  carry : ChainCarry
  /-- the instance record (from `lb`) -/
  xr : XRec
  /-- chain 1's sent trees, for chain 3 (set here at `c12`) -/
  sent₁ : Sent₁
  /-- chain 1's seal (the closing digest of its seal round, read at `c12`), for chain 3's statement
  `Fmt.secondStm seal₁ seal₂` at `c23` (Front run stack (2), `Front/BndSteps.lean`; per proof, so
  state, never a parameter) -/
  seal₁ : ByteArray
  /-- the shared chain's per-proof context (set at `c12`; its run value is the binding tree's root) -/
  ctx : FlashVerify.Arm.RunCtx

/-- Arm B in phase 3 (the last chain). `s.loc.border` holds the shared end
(`up/Johnson/Desc/Third/State.lean:141-161`). -/
structure ArmB3 where
  s : VerifiableInference.Desc.Third.S₃
  carry : ChainCarry
  /-- the instance record (from `lb`) -/
  xr : XRec
  /-- chain 1's sent trees (from `c12`): the taken trees of chain 3 -/
  sent₁ : Sent₁
  /-- chain 3's per-proof context (set at `c23`; `taken` = chain 1's trees and the shared chain's
  Omega tree) -/
  ctx : FlashVerify.Arm.RunCtx

/-- **Arm B's state, by phase.** Phase 1: chain 1's state (`First.S`,
`up/Johnson/Desc/First/State.lean:332`; the stored description has `get = id`,
`up/Johnson/LPFK10R/RoundsLive.lean:56-58`), the carry (`FlashVerify/Contract/State.lean:230`) and
the instance record set at `lb`. -/
inductive ArmB
  /-- not started (before `lb`): the fixed start value -/
  | pre
  | p1 (s : VerifiableInference.Desc.First.S) (c : ChainCarry) (r : XRec) (ctx : FlashVerify.Arm.RunCtx)
  | p2 (x : ArmB2)
  | p3 (x : ArmB3)

/-- `S.fin`'s three facts (`up/Johnson/Desc/First/State.lean:767-768`), as propositions. -/
def FinThree (s : VerifiableInference.Desc.First.S) : Prop :=
  s.failed.isNone = true ∧ s.noneWaits = true ∧
    (s.firstEnd?.map fun e => e.lin.w != OnBytes.noId).getD false = true

theorem fin_iff_three (s : VerifiableInference.Desc.First.S) :
    s.fin = true ↔ FinThree s := by
  simp only [VerifiableInference.Desc.First.S.fin, FinThree, Bool.and_eq_true, and_assoc]

/-- **The cut fact for `fin`'s three facts** after `c12`: some chain-1 end with the three facts
projects to the kept `EndB`. A set-once fact (made at `c12`, read at `c23` and `fin`). -/
def FinFacts (e : EndB) : Prop :=
  ∃ s₁ : VerifiableInference.Desc.First.S, FinThree s₁ ∧ EndB.of? s₁ = some e

theorem finFacts_of {s₁ : VerifiableInference.Desc.First.S} {e : EndB} (hf : s₁.fin = true)
    (he : EndB.of? s₁ = some e) : FinFacts e :=
  ⟨s₁, (fin_iff_three s₁).1 hf, he⟩

/-- **The cut fact for `fin`'s reads of `s₁`** (`Frames1.lean:229-230`: `finAsked x.asked s₁` and
`s₁.req == words32 x.pub.request`), tested at `c12` against the record, read at `fin`. -/
def FinAskedFacts (r : XRec) (e : EndB) : Prop :=
  ∃ s₁ : VerifiableInference.Desc.First.S,
    s₁.finAsked r.asked = true ∧ s₁.req = r.req ∧ EndB.of? s₁ = some e

theorem finAskedFacts_of {s₁ : VerifiableInference.Desc.First.S} {r : XRec} {e : EndB}
    (ha : s₁.finAsked r.asked = true) (hq : s₁.req = r.req) (he : EndB.of? s₁ = some e) :
    FinAskedFacts r e :=
  ⟨s₁, ha, hq, he⟩

/-- `finAsked` contains `S.fin`, so the asked fact gives `FinFacts`. -/
theorem FinAskedFacts.finFacts {r : XRec} {e : EndB} (h : FinAskedFacts r e) : FinFacts e := by
  obtain ⟨s₁, ha, -, he⟩ := h
  refine finFacts_of ?_ he
  simp only [VerifiableInference.Desc.First.S.finAsked, Bool.and_eq_true] at ha
  exact ha.1.1

/-! ## 4. Arm T (the key file) -/

/-- **What `T.c12` keeps of the key file's chain-1 end `s₁`**: what the key file's `start₃` reads
(`up/Johnson/Desc/Key/Desc.lean:74-77`): `Key.firstOf s₁` (`up/Johnson/Desc/Key/State.lean:89`) and
the linear claim's first part `l` with `s₁.lin = some l` (`State.lean:63`). -/
structure EndT where
  first : OnBytes.Statement × OnBytes.TreeBook × ℕ × List OnBytes.TensorRow
  lin : OnBytes.LinFirst

/-- The projection `T.c12` takes of `s₁`; nothing where `s₁` holds no linear claim. -/
def EndT.of? (s₁ : VerifiableInference.Desc.Key.FirstState) : Option EndT :=
  s₁.lin.map fun l => ⟨VerifiableInference.Desc.Key.firstOf s₁, l⟩

/-- Arm T in phase 2. -/
structure ArmT2 where
  e₁ : EndT
  cS : _root_.Iop.Dig 256
  st : _root_.Desc.K14.St
  carry : ChainCarry
  /-- the key file's chain 1's sent trees, for its chain 3's `taken` (set at `tc12`; mirrors
  `ArmB2.sent₁`, Head-5 review RISK-2) -/
  sent₁ : Sent₁
  /-- the key file's chain 1's seal (read at `tc12`), for its chain 3's statement
  `Fmt.secondStm seal₁ seal₂` at `tc23` (mirrors `ArmB2.seal₁`; `Front/BndSteps.lean`) -/
  seal₁ : ByteArray
  /-- the key file's shared chain's per-proof context (set at `tc12`) -/
  ctx : FlashVerify.Arm.RunCtx

/-- **Arm T's state, by phase.** `pre`: before the `front` step (the run's first state). Phase 1:
the key file's chain-1 state (`Key.FirstState`, `up/Johnson/Desc/Key/Link.lean:100`) and the carry;
phase 3: `S₃` and the carry (the key file's `fin` reads `Third.fin₃ s₃`,
`up/Johnson/Desc/Key/Desc.lean:79`). -/
inductive ArmT
  | pre
  | p1 (s : VerifiableInference.Desc.Key.FirstState) (c : ChainCarry) (ctx : FlashVerify.Arm.RunCtx)
  | p2 (x : ArmT2)
  | p3 (s : VerifiableInference.Desc.Third.S₃) (c : ChainCarry) (ctx : FlashVerify.Arm.RunCtx)
  /-- after `tl`: arm T has ended (nothing reads it; every T step refuses on it) -/
  | done

/-- The key file's twin of `FinFacts`: the part of its last test that reads `s₁` (`firstEndOk`,
`up/Johnson/Desc/Key/Chain1.lean:76`; the plan's `OneTime` as parameter), made at `T.c12`, read at
`tl`. -/
def KeyFinFacts (one : OnBytes.Params.OneTime) (e : EndT) : Prop :=
  ∃ s₁ : VerifiableInference.Desc.Key.FirstState,
    VerifiableInference.Desc.Key.firstEndOk one s₁ = true ∧ EndT.of? s₁ = some e

/-! ## 5. Arm L (the link file) -/

/-- **Arm L's state**: the link description's state (`Desc.K15.St := DState Tie`,
`up/Johnson/Desc/K15/K15.lean:76`; `linkDescriptionAt`, `up/Johnson/Desc/Link/LinkDesc.lean:228`)
and the carry. One chain. `pre`: not started (before `tl`), the fixed start value. -/
inductive ArmL
  | pre
  | run (s : _root_.Desc.K15.St) (c : ChainCarry) (ctx : FlashVerify.Arm.RunCtx)

/-! ## 6. The run's state, accessors and the arms' lenses -/

/-- **The whole run's state**: the front record and all three arms (a product; see the module doc). -/
structure RunSt where
  front : FrontRec
  armT : ArmT
  armL : ArmL
  armB : ArmB

namespace RunSt

/-- The same content as the nested product `FrontRec × ArmT × ArmL × ArmB`. -/
def equivProd : RunSt ≃ FrontRec × ArmT × ArmL × ArmB where
  toFun s := (s.front, s.armT, s.armL, s.armB)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The run's first state (before `front`): every arm at its start value. -/
def init (f : FrontRec) : RunSt := ⟨f, .pre, .pre, .pre⟩

/-- The front record. -/
def frontOf (s : RunSt) : FrontRec := s.front

/-- The leaf pair. -/
def leafOf (s : RunSt) : _root_.Iop.Dig 256 × OnBytes.Flat.RecFull := s.front.leafPair

/-- Arm B's chain-1 end projection, where arm B stands in phase 2. -/
def endB? (s : RunSt) : Option EndB :=
  match s.armB with
  | .p2 x => some x.e₁
  | _ => none

/-- Arm B's instance record, from `lb` on. -/
def xr? (s : RunSt) : Option XRec :=
  match s.armB with
  | .p1 _ _ r _ => some r
  | .p2 x => some x.xr
  | .p3 x => some x.xr
  | .pre => none

/-- Chain 1's sent trees, from `c12` on. -/
def sent₁? (s : RunSt) : Option Sent₁ :=
  match s.armB with
  | .p2 x => some x.sent₁
  | .p3 x => some x.sent₁
  | _ => none

/-! ### The arms' get / put / frame (for `Join.Lens`, `FlashVerify/Contract/LaneLens.lean:33`) -/

def getT (s : RunSt) : ArmT := s.armT
def getL (s : RunSt) : ArmL := s.armL
def getB (s : RunSt) : ArmB := s.armB

def putT (s : RunSt) (t : ArmT) : RunSt := { s with armT := t }
def putL (s : RunSt) (t : ArmL) : RunSt := { s with armL := t }
def putB (s : RunSt) (t : ArmB) : RunSt := { s with armB := t }

/-- Each arm's frame: the other components. -/
def frameT (s : RunSt) : FrontRec × ArmL × ArmB := (s.front, s.armL, s.armB)
def frameL (s : RunSt) : FrontRec × ArmT × ArmB := (s.front, s.armT, s.armB)
def frameB (s : RunSt) : FrontRec × ArmT × ArmL := (s.front, s.armT, s.armL)

@[simp] theorem getT_putT (s : RunSt) (t : ArmT) : (s.putT t).getT = t := rfl
@[simp] theorem getL_putL (s : RunSt) (t : ArmL) : (s.putL t).getL = t := rfl
@[simp] theorem getB_putB (s : RunSt) (t : ArmB) : (s.putB t).getB = t := rfl

@[simp] theorem frameT_putT (s : RunSt) (t : ArmT) : (s.putT t).frameT = s.frameT := rfl
@[simp] theorem frameL_putL (s : RunSt) (t : ArmL) : (s.putL t).frameL = s.frameL := rfl
@[simp] theorem frameB_putB (s : RunSt) (t : ArmB) : (s.putB t).frameB = s.frameB := rfl

theorem injT (s s' : RunSt) (h : s.getT = s'.getT) (hf : s.frameT = s'.frameT) : s = s' := by
  rcases s with ⟨f, a, b, c⟩
  rcases s' with ⟨f', a', b', c'⟩
  simp only [getT, frameT, Prod.mk.injEq] at h hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  subst h
  rfl

theorem injL (s s' : RunSt) (h : s.getL = s'.getL) (hf : s.frameL = s'.frameL) : s = s' := by
  rcases s with ⟨f, a, b, c⟩
  rcases s' with ⟨f', a', b', c'⟩
  simp only [getL, frameL, Prod.mk.injEq] at h hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  subst h
  rfl

theorem injB (s s' : RunSt) (h : s.getB = s'.getB) (hf : s.frameB = s'.frameB) : s = s' := by
  rcases s with ⟨f, a, b, c⟩
  rcases s' with ⟨f', a', b', c'⟩
  simp only [getB, frameB, Prod.mk.injEq] at h hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  subst h
  rfl

/-- Putting an arm keeps the front record (and so the leaf pair). -/
@[simp] theorem front_putT (s : RunSt) (t : ArmT) : (s.putT t).front = s.front := rfl
@[simp] theorem front_putL (s : RunSt) (t : ArmL) : (s.putL t).front = s.front := rfl
@[simp] theorem front_putB (s : RunSt) (t : ArmB) : (s.putB t).front = s.front := rfl
@[simp] theorem leafOf_eq (s : RunSt) : s.leafOf = (s.front.leafCm, s.front.leafRcd) := rfl

/-- Each arm is instantiable at every front record, from the run's first state. -/
theorem built_each (f : FrontRec) (st : _root_.Desc.K14.St) (l : _root_.Desc.K15.St)
    (c : ChainCarry) (e : EndB) (cS : _root_.Iop.Dig 256) (r : XRec) (t : Sent₁)
    (R : FlashVerify.Arm.RunCtx) :
    (init f).getT = .pre ∧ ((init f).putL (.run l c R)).getL = .run l c R ∧
      ((init f).putB (.p2 ⟨e, cS, st, c, r, t, ByteArray.empty, R⟩)).endB? = some e ∧
      ((init f).putB (.p2 ⟨e, cS, st, c, r, t, ByteArray.empty, R⟩)).xr? = some r ∧
      ((init f).putB (.p2 ⟨e, cS, st, c, r, t, ByteArray.empty, R⟩)).sent₁? = some t ∧ (init f).frontOf = f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end RunSt

/-- A concrete carry (empty chain value, round 0, no roots, work passed). -/
def carry0 : ChainCarry := ⟨ByteArray.empty, 0, [], true⟩

/-- A concrete phase-1 proof-arm state from upstream's bare start (`S.start`,
`up/Johnson/Desc/First/State.lean:356-358`), an instance's record and chain 1's context. -/
def armB0 (codes : OnBytes.Codes) (check : OnBytes.Model.ChainCheck) (x : _root_.ProofFile.Inst)
    (ctx : FlashVerify.Arm.RunCtx) : ArmB :=
  .p1 (VerifiableInference.Desc.First.S.start codes check) carry0 (XRec.of x) ctx

end FlashVerify.Front.RunSt
