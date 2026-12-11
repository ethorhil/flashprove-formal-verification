import FlashVerify.Front.RunSt
import FlashVerify.Contract.QLens

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `Q`: the block-level global run (4.4, task §6.1 – §6.4)

The one `SeqSpec` of the whole run, over `FlashVerify.Front.RunSt.RunSt`. Its positions are
`Layout`'s (`RunSt.lean` §1): `front`, the key file's three chains with `tc12`, `tc23` between
them, `tl`, the link chain's blocks, `lE`, `lb`, the proof file's three chains with `c12`, `c23`
between them, and `fin`. Cuts inside a block and settle chunks are zero-step and are **not**
positions of `Q`.

* `front` is a ONE-step position (§6.1b): it writes `armT := p1 …`. `FrontVm`'s zero-step chunk
  must be extended, not `Q` weakened.
* `lE` and `fin` are REFUSING IDENTITY positions: they test and leave the state alone. Their
  duties are `JoinB.Duty.idStep` (`QLens.lean` §4).
* ~~`BCtx` is a PARAMETER (§6.3, as corrected 13 Nov): `cfg`, `statement`, `saltB` are public plan
  data and arrive through `pub`, so `X₁ X₂ X₃ : Arm.BCtx` are parameters of the chains, not state.
  `taken` is the only runtime part, and only CHAIN 3 of the proof file reads it: the fact
  `takenFact` made at `c12` ties `X₃.taken` to the state's `Sent₁`.~~ **STRUCK (15 Nov, rulings 105,
  118, 123, 134).** That text omitted `run`, THE per-proof field (32 random bytes of the proof file,
  FORMAT.md:877), was wrong about `statement` (it varies with `pub`'s commitment, and chain 3's holds
  two per-proof seals), and was wrong that chain 3's `taken` is `Sent₁` alone (it has two senders:
  chain 1's trees and the shared chain's Omega tree). Fixing per-proof data as chain parameters puts
  it in `Q`, bound before `∀ pub` in `JoinB.mainStatementB_ofList`: unsound. **Now (BCtx split):**
  only the static `K : Arm.BCfg` (`cfg`, `saltB`) is a chain parameter (`ChainSeq.Lc_i F K lab`);
  the RUNTIME fields are `run`, `statement` and `taken`, carried in each chain phase of `RunSt` as a
  stored `Arm.RunCtx`, set by the boundary that starts the chain, and pinned by the cut's
  `ArmCut.RunCtxH`. `takenFact`, `TakenTied` and `SentFixed` are deleted.

Sections:

1. `Layout.posAt`: which position a step index is, and the three `posAt_*` lemmas the lenses need.
2. `QWit`: the witness family. Every position's witness is `BlockWit × BW k`: a block position
   reads only the `BlockWit` (as `ArmSeq` does), a boundary position only `BW k`, the boundary
   witness family. `BW` is a parameter; §2 documents the fields each boundary's step reads
   (`bnd-key-steps.md`, `bnd-arm-steps.md` §1-4) as the structures `FrontWit … FinWit`.
3. `QSteps`, `Q`: the spec. Block positions delegate to their chain's step through a `Slot`;
   boundary positions are the refusing steps `St.bnd`.
4. `PhaseAt`, `phaseFact`: the position fact that the arm is in the position's chain's phase.
5. `blockLens`: the phase-conditioned lens (`JoinB.QLens`) of a chain into `Q`, and
   `Duty.liftChain`: a `JoinB.Duty` over `Lc_i F K lab` as a `Duty` over `Q`.

**Named hypotheses left open** (like `ChainSeq.BlocksDecomp`; see `docs/lane-notes/q-lenses.md`):
`LayoutFits` (§3) — the `Layout` ↔ `blocksInOrder` length tie.
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract (SeqSpec BlockWit ChainCarry)
open FlashVerify.Contract.JoinB (QLens)

/-! ## 1. Which position a step index is -/

namespace Layout

variable (y : Layout)

/-- **The position of a step index** (the inverse of `idx` on `0 … total - 1`). Out of range it
reports `fin`; `Q.len = y.total` keeps that unreachable. -/
def posAt (k : ℕ) : Pos :=
  if k = 0 then .front
  else if k < y.tc12 then .key .one (k - 1)
  else if k = y.tc12 then .tc12
  else if k < y.tc23 then .key .two (k - (y.tc12 + 1))
  else if k = y.tc23 then .tc23
  else if k < y.tl then .key .three (k - (y.tc23 + 1))
  else if k = y.tl then .tl
  else if k < y.lE then .link (k - (y.tl + 1))
  else if k = y.lE then .lE
  else if k = y.lb then .lb
  else if k < y.c12 then .proof .one (k - (y.lb + 1))
  else if k = y.c12 then .c12
  else if k < y.c23 then .proof .two (k - (y.c12 + 1))
  else if k = y.c23 then .c23
  else if k < y.fin then .proof .three (k - (y.c23 + 1))
  else .fin

section PosAt

variable {y}

theorem posAt_front : y.posAt 0 = .front := by
  unfold posAt
  rw [if_pos rfl]

theorem posAt_key_one {k : ℕ} (h1 : 0 < k) (h2 : k < y.tc12) :
    y.posAt k = .key .one (k - 1) := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_pos (show k < y.tc12 by omega)]

theorem posAt_tc12 : y.posAt y.tc12 = .tc12 := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.tc12 = 0) by omega),
    if_neg (show ¬ (y.tc12 < y.tc12) by omega),
    if_pos (show y.tc12 = y.tc12 by omega)]

theorem posAt_key_two {k : ℕ} (h1 : y.tc12 < k) (h2 : k < y.tc23) :
    y.posAt k = .key .two (k - (y.tc12 + 1)) := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k < y.tc12) by omega),
    if_neg (show ¬ (k = y.tc12) by omega),
    if_pos (show k < y.tc23 by omega)]

theorem posAt_tc23 : y.posAt y.tc23 = .tc23 := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.tc23 = 0) by omega),
    if_neg (show ¬ (y.tc23 < y.tc12) by omega),
    if_neg (show ¬ (y.tc23 = y.tc12) by omega),
    if_neg (show ¬ (y.tc23 < y.tc23) by omega),
    if_pos (show y.tc23 = y.tc23 by omega)]

theorem posAt_key_three {k : ℕ} (h1 : y.tc23 < k) (h2 : k < y.tl) :
    y.posAt k = .key .three (k - (y.tc23 + 1)) := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k < y.tc12) by omega),
    if_neg (show ¬ (k = y.tc12) by omega),
    if_neg (show ¬ (k < y.tc23) by omega),
    if_neg (show ¬ (k = y.tc23) by omega),
    if_pos (show k < y.tl by omega)]

theorem posAt_tl : y.posAt y.tl = .tl := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.tl = 0) by omega),
    if_neg (show ¬ (y.tl < y.tc12) by omega),
    if_neg (show ¬ (y.tl = y.tc12) by omega),
    if_neg (show ¬ (y.tl < y.tc23) by omega),
    if_neg (show ¬ (y.tl = y.tc23) by omega),
    if_neg (show ¬ (y.tl < y.tl) by omega),
    if_pos (show y.tl = y.tl by omega)]

theorem posAt_link {k : ℕ} (h1 : y.tl < k) (h2 : k < y.lE) :
    y.posAt k = .link (k - (y.tl + 1)) := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k < y.tc12) by omega),
    if_neg (show ¬ (k = y.tc12) by omega),
    if_neg (show ¬ (k < y.tc23) by omega),
    if_neg (show ¬ (k = y.tc23) by omega),
    if_neg (show ¬ (k < y.tl) by omega),
    if_neg (show ¬ (k = y.tl) by omega),
    if_pos (show k < y.lE by omega)]

theorem posAt_lE : y.posAt y.lE = .lE := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.lE = 0) by omega),
    if_neg (show ¬ (y.lE < y.tc12) by omega),
    if_neg (show ¬ (y.lE = y.tc12) by omega),
    if_neg (show ¬ (y.lE < y.tc23) by omega),
    if_neg (show ¬ (y.lE = y.tc23) by omega),
    if_neg (show ¬ (y.lE < y.tl) by omega),
    if_neg (show ¬ (y.lE = y.tl) by omega),
    if_neg (show ¬ (y.lE < y.lE) by omega),
    if_pos (show y.lE = y.lE by omega)]

theorem posAt_lb : y.posAt y.lb = .lb := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.lb = 0) by omega),
    if_neg (show ¬ (y.lb < y.tc12) by omega),
    if_neg (show ¬ (y.lb = y.tc12) by omega),
    if_neg (show ¬ (y.lb < y.tc23) by omega),
    if_neg (show ¬ (y.lb = y.tc23) by omega),
    if_neg (show ¬ (y.lb < y.tl) by omega),
    if_neg (show ¬ (y.lb = y.tl) by omega),
    if_neg (show ¬ (y.lb < y.lE) by omega),
    if_neg (show ¬ (y.lb = y.lE) by omega),
    if_pos (show y.lb = y.lb by omega)]

theorem posAt_proof_one {k : ℕ} (h1 : y.lb < k) (h2 : k < y.c12) :
    y.posAt k = .proof .one (k - (y.lb + 1)) := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k < y.tc12) by omega),
    if_neg (show ¬ (k = y.tc12) by omega),
    if_neg (show ¬ (k < y.tc23) by omega),
    if_neg (show ¬ (k = y.tc23) by omega),
    if_neg (show ¬ (k < y.tl) by omega),
    if_neg (show ¬ (k = y.tl) by omega),
    if_neg (show ¬ (k < y.lE) by omega),
    if_neg (show ¬ (k = y.lE) by omega),
    if_neg (show ¬ (k = y.lb) by omega),
    if_pos (show k < y.c12 by omega)]

theorem posAt_c12 : y.posAt y.c12 = .c12 := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.c12 = 0) by omega),
    if_neg (show ¬ (y.c12 < y.tc12) by omega),
    if_neg (show ¬ (y.c12 = y.tc12) by omega),
    if_neg (show ¬ (y.c12 < y.tc23) by omega),
    if_neg (show ¬ (y.c12 = y.tc23) by omega),
    if_neg (show ¬ (y.c12 < y.tl) by omega),
    if_neg (show ¬ (y.c12 = y.tl) by omega),
    if_neg (show ¬ (y.c12 < y.lE) by omega),
    if_neg (show ¬ (y.c12 = y.lE) by omega),
    if_neg (show ¬ (y.c12 = y.lb) by omega),
    if_neg (show ¬ (y.c12 < y.c12) by omega),
    if_pos (show y.c12 = y.c12 by omega)]

theorem posAt_proof_two {k : ℕ} (h1 : y.c12 < k) (h2 : k < y.c23) :
    y.posAt k = .proof .two (k - (y.c12 + 1)) := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k < y.tc12) by omega),
    if_neg (show ¬ (k = y.tc12) by omega),
    if_neg (show ¬ (k < y.tc23) by omega),
    if_neg (show ¬ (k = y.tc23) by omega),
    if_neg (show ¬ (k < y.tl) by omega),
    if_neg (show ¬ (k = y.tl) by omega),
    if_neg (show ¬ (k < y.lE) by omega),
    if_neg (show ¬ (k = y.lE) by omega),
    if_neg (show ¬ (k = y.lb) by omega),
    if_neg (show ¬ (k < y.c12) by omega),
    if_neg (show ¬ (k = y.c12) by omega),
    if_pos (show k < y.c23 by omega)]

theorem posAt_c23 : y.posAt y.c23 = .c23 := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.c23 = 0) by omega),
    if_neg (show ¬ (y.c23 < y.tc12) by omega),
    if_neg (show ¬ (y.c23 = y.tc12) by omega),
    if_neg (show ¬ (y.c23 < y.tc23) by omega),
    if_neg (show ¬ (y.c23 = y.tc23) by omega),
    if_neg (show ¬ (y.c23 < y.tl) by omega),
    if_neg (show ¬ (y.c23 = y.tl) by omega),
    if_neg (show ¬ (y.c23 < y.lE) by omega),
    if_neg (show ¬ (y.c23 = y.lE) by omega),
    if_neg (show ¬ (y.c23 = y.lb) by omega),
    if_neg (show ¬ (y.c23 < y.c12) by omega),
    if_neg (show ¬ (y.c23 = y.c12) by omega),
    if_neg (show ¬ (y.c23 < y.c23) by omega),
    if_pos (show y.c23 = y.c23 by omega)]

theorem posAt_proof_three {k : ℕ} (h1 : y.c23 < k) (h2 : k < y.fin) :
    y.posAt k = .proof .three (k - (y.c23 + 1)) := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k < y.tc12) by omega),
    if_neg (show ¬ (k = y.tc12) by omega),
    if_neg (show ¬ (k < y.tc23) by omega),
    if_neg (show ¬ (k = y.tc23) by omega),
    if_neg (show ¬ (k < y.tl) by omega),
    if_neg (show ¬ (k = y.tl) by omega),
    if_neg (show ¬ (k < y.lE) by omega),
    if_neg (show ¬ (k = y.lE) by omega),
    if_neg (show ¬ (k = y.lb) by omega),
    if_neg (show ¬ (k < y.c12) by omega),
    if_neg (show ¬ (k = y.c12) by omega),
    if_neg (show ¬ (k < y.c23) by omega),
    if_neg (show ¬ (k = y.c23) by omega),
    if_pos (show k < y.fin by omega)]

theorem posAt_fin : y.posAt y.fin = .fin := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (y.fin = 0) by omega),
    if_neg (show ¬ (y.fin < y.tc12) by omega),
    if_neg (show ¬ (y.fin = y.tc12) by omega),
    if_neg (show ¬ (y.fin < y.tc23) by omega),
    if_neg (show ¬ (y.fin = y.tc23) by omega),
    if_neg (show ¬ (y.fin < y.tl) by omega),
    if_neg (show ¬ (y.fin = y.tl) by omega),
    if_neg (show ¬ (y.fin < y.lE) by omega),
    if_neg (show ¬ (y.fin = y.lE) by omega),
    if_neg (show ¬ (y.fin = y.lb) by omega),
    if_neg (show ¬ (y.fin < y.c12) by omega),
    if_neg (show ¬ (y.fin = y.c12) by omega),
    if_neg (show ¬ (y.fin < y.c23) by omega),
    if_neg (show ¬ (y.fin = y.c23) by omega),
    if_neg (show ¬ (y.fin < y.fin) by omega)]

end PosAt

end Layout

/-! ## 2. The witness family

Each boundary's step reads, beside the state and the public plan data, the fields listed below
(`docs/lane-notes/bnd-key-steps.md` §1-4, `docs/lane-notes/bnd-arm-steps.md` §1-4). Those notes do
not pin the upstream TYPE of most of these fields, so each structure below is parameterised over
the types it cannot name; a lane instantiates them when it writes the boundary step. -/

/-- `front`: the front message and the front round. The seed answers are NOT witness (the chunk
recomputes them as oracle outputs); `idOk`, tokens `< V`, `seed0`, `okStart` are tests on
`s.front` and the public kit. -/
structure FrontWit (PF RT : Type) where
  /-- the front message `FileIn.pF` (silent test `pF.answers = ansL rcd`, `pF.copy = 0`) -/
  pF : PF
  /-- the front round's items and nonce: the `chainBX` start and `carry₁` -/
  rtF : RT

/-- `tc12`: the sealing round, the join round, the join message. -/
structure SealJoinWit (SI JI PJ : Type) where
  /-- the sealing round's items -/
  sealItems : SI
  /-- the join round's items (the `.f4` query); they produce `cS` -/
  joinItems : JI
  /-- the join message `FileIn.pJ` (`pJ.answers = ansL rcd`) -/
  pJ : PJ

/-- `tc23` / `c23`: the seam round. -/
structure SeamWit (SI : Type) where
  /-- the seam round's items (chain 3's carry starts from chain 2's seal and `cS`) -/
  seamItems : SI

/-- `tl`: the link file's front data and the leaf-pair cells. The leaf pair itself is NOT witness
(it is in `FrontRec` from `init` on; at `tl` it becomes a handle in the cells).
`leafRoot0` / `leafAnswers0Eq` are refusals here (ruling of 13 Nov), not facts. -/
structure TlWit (EI LB : Type) where
  /-- the link file's front data (`EntryIn`: `e.cfg e.o e.tab e.tx`), for `linkStart` -/
  linkFront : EI
  /-- the leaf-pair cells (6256 words), for `seedJ` and the leaf-handle fact -/
  leafBlob : LB

/-- `lE`: the link chain's end test — the link file's after-chain data (strict 2-7, forests 1-2,
after 1-5). A REFUSING IDENTITY step. No record for `lEnd` exists yet (arm ties A10). -/
structure LEWit (LE : Type) where
  /-- the link file's after-chain data -/
  lEnd : LE

/-- `lb`: `buildReq`, `okStart`, the proof file's `start₁`, the front query (`frontQuery0`). -/
structure LbWit (AX PF RN CF : Type) where
  /-- the aux part of the request (`buildReq`, tokens `< V`) -/
  aux : AX
  /-- the front plains (`pF.answers = ansL leafRcd`) of `frontQuery0` -/
  pF : PF
  /-- chain 1's run value `π.salt` (32 bytes) -/
  run₁ : RN
  /-- the file cfg (`BCtx.cfg`, 32 bytes) -/
  cfg : CF

/-- `c12`: the seal round's output, the binding tree, the join. -/
structure C12Wit (SO PL PJ : Type) where
  /-- the seal round's output (`sO.vals = []`, `sO.drawn.digest = some closing`) -/
  sO : SO
  /-- the closing digest of the seal round (32 bytes) -/
  closing : ByteArray
  /-- the binding placement (`pl.place < 2 ^ logLeaves`) -/
  pl : PL
  /-- the binding Merkle path (`logLeaves` nodes of 32 bytes) -/
  path : List ByteArray
  /-- the binding salt (`saltBytes`), for `rtreq = rootOf cfgB (bindLeaf …) place path` -/
  salt : ByteArray
  /-- the join plains plus run (`pJ.run` 32 bytes) -/
  pJ : PJ

/-- `c23`: chain 3's plains plus run value; no instance is needed (`start₃F` ignores `p`). -/
structure C23Wit (P3 : Type) where
  /-- chain 3's plains plus run value (32 bytes), for the seam query and `c₃.rho` -/
  p3 : P3

/-- `fin`: a REFUSING IDENTITY step. Everything it tests (`fin₃ e₃`, the roots count, strict
6/7, `nOpen`, depth) is read of `armB = .p3 …` and the carry, plus the facts `FinAskedFacts`
(from `c12`) and `ended` (from `c23`). `stored` is witness only if the stored-table openings are
not read per block — not checked; the field stays, parameterised. -/
structure FinWit (ST : Type) where
  /-- the stored-table openings, if they are not read per block -/
  stored : ST

/-- **The witness at step `k` of `Q`**: the block witness and the boundary witness family. A block
position reads `.1` only (`BlockWit`, as `ArmSeq` does); a boundary position reads `.2` only. -/
abbrev QWit (BW : ℕ → Type) (k : ℕ) : Type := BlockWit × BW k

/-! ## 3. The spec -/

/-- **A phase slot of an arm**: the arm `A` in one phase carries a chain state `T` and a rest `R`
(`ArmB.p1 s c r ctx`: `T = (First.S × ChainCarry) × Arm.RunCtx`, `R = XRec`). `dflt` / `dfltR` are the junk values
`get` reports outside the phase. -/
structure Slot (A T R : Type) where
  -- the phase constructor is the field `build` (Lean 4.29 rejects a field named `mk`:
  -- "Invalid field name `mk`: This is the name of the structure constructor")
  get? : A → Option (T × R)
  build : T → R → A
  dflt : T
  dfltR : R
  get_mk : ∀ t r, get? (build t r) = some (t, r)
  mk_get : ∀ a t r, get? a = some (t, r) → build t r = a

namespace Slot

variable {A T R : Type} (sl : Slot A T R)

/-- The arm is in this phase. -/
def InPhase (a : A) : Prop := (sl.get? a).isSome = true

/-- The chain state, junk outside the phase. -/
def val (a : A) : T := ((sl.get? a).map Prod.fst).getD sl.dflt

/-- The rest of the phase's payload, junk outside the phase. -/
def rest (a : A) : R := ((sl.get? a).map Prod.snd).getD sl.dfltR

theorem get?_eq (a : A) (h : sl.InPhase a) : sl.get? a = some (sl.val a, sl.rest a) := by
  rcases ha : sl.get? a with _ | ⟨t, r⟩
  · exfalso
    have hs : (sl.get? a).isSome = true := h
    rw [ha] at hs
    exact Bool.noConfusion hs
  · have hv : sl.val a = t := by
      show ((sl.get? a).map Prod.fst).getD sl.dflt = t
      rw [ha]; rfl
    have hr : sl.rest a = r := by
      show ((sl.get? a).map Prod.snd).getD sl.dfltR = r
      rw [ha]; rfl
    rw [hv, hr]

@[simp] theorem val_mk (t : T) (r : R) : sl.val (sl.build t r) = t := by
  show ((sl.get? (sl.build t r)).map Prod.fst).getD sl.dflt = t
  rw [sl.get_mk]; rfl

@[simp] theorem rest_mk (t : T) (r : R) : sl.rest (sl.build t r) = r := by
  show ((sl.get? (sl.build t r)).map Prod.snd).getD sl.dfltR = r
  rw [sl.get_mk]; rfl

@[simp] theorem inPhase_mk (t : T) (r : R) : sl.InPhase (sl.build t r) := by
  show (sl.get? (sl.build t r)).isSome = true
  rw [sl.get_mk]; rfl

theorem mk_val (a : A) (h : sl.InPhase a) : sl.build (sl.val a) (sl.rest a) = a :=
  sl.mk_get a _ _ (sl.get?_eq a h)

/-- **The arm step of a chain step through the slot**: refuse outside the phase, else run the
chain's step on the chain state and write it back into the phase's constructor. -/
def armStep (stp : ℕ → T → BlockWit → Option T) (i : ℕ) (a : A) (w : BlockWit) : Option A :=
  match sl.get? a with
  | none => none
  | some (t, r) => (stp i t w).map fun t' => sl.build t' r

end Slot

/-- **A lens of one arm into `RunSt`** (`RunSt.getT/putT/frameT` and friends, as a record). -/
structure ArmLens (A FrA : Type) where
  getA : RunSt → A
  putA : RunSt → A → RunSt
  frameA : RunSt → FrA
  getA_putA : ∀ s a, getA (putA s a) = a
  frameA_putA : ∀ s a, frameA (putA s a) = frameA s
  putA_getA : ∀ s, putA s (getA s) = s
  putA_putA : ∀ s a a', putA (putA s a) a' = putA s a'

/-- Arm T's lens. -/
def armLensT : ArmLens ArmT (FrontRec × ArmL × ArmB) where
  getA := RunSt.getT
  putA := RunSt.putT
  frameA := RunSt.frameT
  getA_putA _ _ := rfl
  frameA_putA _ _ := rfl
  putA_getA _ := rfl
  putA_putA _ _ _ := rfl

/-- Arm L's lens. -/
def armLensL : ArmLens ArmL (FrontRec × ArmT × ArmB) where
  getA := RunSt.getL
  putA := RunSt.putL
  frameA := RunSt.frameL
  getA_putA _ _ := rfl
  frameA_putA _ _ := rfl
  putA_getA _ := rfl
  putA_putA _ _ _ := rfl

/-- Arm B's lens. -/
def armLensB : ArmLens ArmB (FrontRec × ArmT × ArmL) where
  getA := RunSt.getB
  putA := RunSt.putB
  frameA := RunSt.frameB
  getA_putA _ _ := rfl
  frameA_putA _ _ := rfl
  putA_getA _ := rfl
  putA_putA _ _ _ := rfl

/-- **The seven chains of the run and their phase slots.** Each chain is a `SeqSpec` whose witness
type is `BlockWit` at every position (`ChainSeq.chainSeq` is, by `ArmSeqR`); its state carries the
chain's `Arm.RunCtx`, which the slot reads from and writes to the phase's stored `ctx`. `RT`/`RL`/`RB` are the
rests the arm's constructor carries beside the chain state (`XRec`, `Sent₁`, `e₁`, `cS`, …). -/
structure QChains where
  /-- the key file's three chains -/
  LT : Ch → SeqSpec
  /-- the link chain -/
  LL : SeqSpec
  /-- the proof file's three chains -/
  LB : Ch → SeqSpec
  ωT : ∀ c j, (LT c).ω j = BlockWit
  ωL : ∀ j, LL.ω j = BlockWit
  ωB : ∀ c j, (LB c).ω j = BlockWit
  RT : Ch → Type
  RL : Type
  RB : Ch → Type
  slT : (c : Ch) → Slot ArmT ((LT c).σ) (RT c)
  slL : Slot ArmL LL.σ RL
  slB : (c : Ch) → Slot ArmB ((LB c).σ) (RB c)

namespace QChains

variable (C : QChains)

/-- The key chain `c`'s step with its witness type rewritten to `BlockWit`. -/
def stpT (c : Ch) (i : ℕ) (t : (C.LT c).σ) (w : BlockWit) : Option ((C.LT c).σ) :=
  (C.LT c).step i t (cast (C.ωT c i).symm w)

/-- The link chain's step with its witness type rewritten to `BlockWit`. -/
def stpL (i : ℕ) (t : C.LL.σ) (w : BlockWit) : Option C.LL.σ :=
  C.LL.step i t (cast (C.ωL i).symm w)

/-- The proof chain `c`'s step with its witness type rewritten to `BlockWit`. -/
def stpB (c : Ch) (i : ℕ) (t : (C.LB c).σ) (w : BlockWit) : Option ((C.LB c).σ) :=
  (C.LB c).step i t (cast (C.ωB c i).symm w)

end QChains

/-- **The steps of `Q`**: the seven chains with their slots, and the nine boundary steps. The
boundary steps are refusing steps of `RunSt` (`bnd-key-steps.md`, `bnd-arm-steps.md` §1-4); they
stay a parameter here, with `BW k` their witness. -/
structure QSteps (BW : ℕ → Type) where
  /-- the chains -/
  C : QChains
  /-- the nine boundary steps, at their own index -/
  bnd : (k : ℕ) → RunSt → BW k → Option RunSt

/-- **The step of `Q` at a position.** Block positions delegate to their chain's step through the
phase slot; the nine boundary positions are the refusing steps `St.bnd`. -/
def stepAt {BW : ℕ → Type} (St : QSteps BW) (p : Pos) (k : ℕ) (s : RunSt) (w : QWit BW k) :
    Option RunSt :=
  match p with
  | .key c i => ((St.C.slT c).armStep (St.C.stpT c) i s.armT w.1).map s.putT
  | .link i => (St.C.slL.armStep St.C.stpL i s.armL w.1).map s.putL
  | .proof c i => ((St.C.slB c).armStep (St.C.stpB c) i s.armB w.1).map s.putB
  | _ => St.bnd k s w.2

/-- **The block-level global run.** -/
def Q (y : Layout) (BW : ℕ → Type) (inhB : ∀ k, Nonempty (BW k)) (St : QSteps BW) : SeqSpec where
  σ := RunSt
  ω k := QWit BW k
  step k s w := stepAt St (y.posAt k) k s w
  len := y.total
  inh k := ⟨(⟨[], []⟩, Classical.choice (inhB k))⟩

/-- `Q`'s step, once the position of `k` is known. -/
theorem Q_step_of_pos {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
    {k : ℕ} {p : Pos} (h : y.posAt k = p) (s : RunSt) (w : QWit BW k) :
    (Q y BW inhB St).step k s w = stepAt St p k s w := by
  show stepAt St (y.posAt k) k s w = _
  rw [h]

/-- At a boundary position `Q`'s step is the boundary step. -/
theorem Q_step_bnd {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
    {k : ℕ} {p : Pos} (h : y.posAt k = p)
    (hb : ∀ (s : RunSt) (w : QWit BW k), stepAt St p k s w = St.bnd k s w.2)
    (s : RunSt) (w : QWit BW k) : (Q y BW inhB St).step k s w = St.bnd k s w.2 := by
  rw [Q_step_of_pos h s w, hb]

/-- `lE` is a refusing identity position: `Q.step` there is `St.bnd`. -/
theorem Q_step_lE {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
    (s : RunSt) (w : QWit BW y.lE) :
    (Q y BW inhB St).step y.lE s w = St.bnd y.lE s w.2 :=
  Q_step_bnd Layout.posAt_lE (fun _ _ => rfl) s w

/-- `fin` is a refusing identity position: `Q.step` there is `St.bnd`. -/
theorem Q_step_fin {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
    (s : RunSt) (w : QWit BW y.fin) :
    (Q y BW inhB St).step y.fin s w = St.bnd y.fin s w.2 :=
  Q_step_bnd Layout.posAt_fin (fun _ _ => rfl) s w

@[simp] theorem Q_σ (y : Layout) (BW : ℕ → Type) (inhB : ∀ k, Nonempty (BW k)) (St : QSteps BW) :
    (Q y BW inhB St).σ = RunSt := rfl

@[simp] theorem Q_len (y : Layout) (BW : ℕ → Type) (inhB : ∀ k, Nonempty (BW k)) (St : QSteps BW) :
    (Q y BW inhB St).len = y.total := rfl

/-- **`LayoutFits`** (an explicit named hypothesis, like `ChainSeq.BlocksDecomp`): the `Layout`
block counts are the chains' block-list lengths. Not proved here. -/
def LayoutFits (y : Layout) (C : QChains) : Prop :=
  (∀ c, (C.LT c).len = y.keyCount c) ∧ C.LL.len = y.l ∧ ∀ c, (C.LB c).len = y.proofCount c

/-! ## 4. `PhaseAt` as a position fact -/

/-- **The phase at a position**: the arm that position's chain belongs to is in that chain's
phase. At a boundary position nothing is required (the boundary step reads the arm itself). -/
def PhaseAt (y : Layout) (C : QChains) (k : ℕ) (s : RunSt) : Prop :=
  match y.posAt k with
  | .key c _ => (C.slT c).InPhase s.armT
  | .link _ => C.slL.InPhase s.armL
  | .proof c _ => (C.slB c).InPhase s.armB
  | _ => True

/-- **`phaseFact`** (§6.4): the phase as a position fact (`made = used = k`). `Bnd` supplies it at
every position, so duties never see the lens's partiality. -/
def phaseFact (y : Layout) (BW : ℕ → Type) (inhB : ∀ k, Nonempty (BW k)) (St : QSteps BW)
    (k : ℕ) : FlashVerify.Contract.JoinB.Fact (Q y BW inhB St) :=
  FlashVerify.Contract.JoinB.posFact (PhaseAt y St.C) k

/-- The whole family of phase facts. -/
def phaseFacts (y : Layout) (BW : ℕ → Type) (inhB : ∀ k, Nonempty (BW k)) (St : QSteps BW) :
    FlashVerify.Contract.JoinB.Facts (Q y BW inhB St) :=
  FlashVerify.Contract.JoinB.Facts.pos (PhaseAt y St.C)

/-- Its invariant at `k` is exactly `PhaseAt k`. -/
theorem inv_phaseFacts (y : Layout) (BW : ℕ → Type) (inhB : ∀ k, Nonempty (BW k))
    (St : QSteps BW) (k : ℕ) (s : RunSt) :
    (phaseFacts y BW inhB St).Inv k s ↔ PhaseAt y St.C k s :=
  FlashVerify.Contract.JoinB.Facts.inv_pos

/-! ## 5. The chain lenses -/

/-- Casting back and forth along one type equality is the identity. -/
@[simp] theorem cast_symm_cast {A B : Type} (h : A = B) (a : A) : cast h.symm (cast h a) = a := by
  subst h; rfl

noncomputable section Lens

variable {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
variable {A FrA R : Type} {L : SeqSpec}

/-- **The phase-conditioned lens of one chain into `Q`** (§6.4). `off` is the index of the
boundary step just before the chain's blocks, so local index `= k - off - 1 + 1`; `lo … hi` the
chain's whole span. `hdisp` is the one tie to `Q`: at the chain's positions, `Q.step` IS the
chain's step through the slot — which is how `Q` is defined, so each instance proves it by
`posAt_*`. -/
def blockLens (al : ArmLens A FrA) (sl : Slot A L.σ R) (hω : ∀ j, L.ω j = BlockWit)
    (off lo hi : ℕ) (hoff : off ≤ lo)
    (hdisp : ∀ (k : ℕ) (s : RunSt) (w : QWit BW k), lo ≤ k → k < hi →
      (Q y BW inhB St).step k s w =
        (sl.armStep (fun i t v => L.step i t (cast (hω i).symm v)) (k - off) (al.getA s) w.1).map
          (al.putA s)) :
    QLens (Q y BW inhB St) L where
  Ph s := sl.InPhase (al.getA s)
  get s := sl.val (al.getA s)
  Fr := FrA × R
  frame s := (al.frameA s, sl.rest (al.getA s))
  put s t := al.putA s (sl.build t (sl.rest (al.getA s)))
  lpos k := k - off
  lo := lo
  hi := hi
  get_put s t := by simp only [al.getA_putA, sl.val_mk]
  frame_put s t := by simp only [al.frameA_putA, al.getA_putA, sl.rest_mk]
  put_put s t t' := by simp only [al.getA_putA, sl.rest_mk, al.putA_putA]
  put_get s h := by rw [sl.mk_val _ h, al.putA_getA]
  ph_put s t := by simp only [al.getA_putA, sl.inPhase_mk]
  lpos_succ k hk _ := by omega
  wit ws k := (cast (hω (k - off)) (ws (k - off)), Classical.choice (inhB k))
  step_eq k s ws hlo hhi hPh := by
    rw [hdisp k s _ hlo hhi]
    simp only [Slot.armStep, sl.get?_eq _ hPh, cast_symm_cast]
    cases L.step (k - off) (sl.val (al.getA s)) (ws (k - off)) with
    | none => rfl
    | some u => rfl

/-- **The key file's chain `c` as a lens into `Q`.** -/
def lensKey (c : Ch) : QLens (Q y BW inhB St) (St.C.LT c) :=
  match c with
  | .one =>
    blockLens armLensT (St.C.slT .one) (St.C.ωT .one) 1 1 y.tc12 le_rfl
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_key_one (by omega) hhi) s w]; rfl)
  | .two =>
    blockLens armLensT (St.C.slT .two) (St.C.ωT .two) (y.tc12 + 1) (y.tc12 + 1) y.tc23 le_rfl
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_key_two (by omega) hhi) s w]; rfl)
  | .three =>
    blockLens armLensT (St.C.slT .three) (St.C.ωT .three) (y.tc23 + 1) (y.tc23 + 1) y.tl le_rfl
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_key_three (by omega) hhi) s w]; rfl)

/-- **The link chain as a lens into `Q`** (§6.6: its blocks are a parameter; if `K15.St` /
`stagesWL` does not fit `chainSeq`, `St.C.LL` is just left abstract). -/
def lensLink : QLens (Q y BW inhB St) St.C.LL :=
  blockLens armLensL St.C.slL St.C.ωL (y.tl + 1) (y.tl + 1) y.lE le_rfl
    (fun k s w hlo hhi => by
      rw [Q_step_of_pos (Layout.posAt_link (by omega) hhi) s w]; rfl)

/-- **The proof file's chain `c` as a lens into `Q`.** This is the lens `Lc_i F K lab → Q` of
§6.4: instantiate `St.C.LB c` with `ChainSeq.Lc₁ / Lc₂ / Lc₃ F K lab` (`K : Arm.BCfg` static; whose
`ω` is `BlockWit` at every position, so `St.C.ωB c` is `rfl`), the slot mapping the phase's
`(state, carry, ctx)` to `((state, carry), ctx)`. -/
def lensProof (c : Ch) : QLens (Q y BW inhB St) (St.C.LB c) :=
  match c with
  | .one =>
    blockLens armLensB (St.C.slB .one) (St.C.ωB .one) (y.lb + 1) (y.lb + 1) y.c12 le_rfl
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_proof_one (by omega) hhi) s w]; rfl)
  | .two =>
    blockLens armLensB (St.C.slB .two) (St.C.ωB .two) (y.c12 + 1) (y.c12 + 1) y.c23 le_rfl
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_proof_two (by omega) hhi) s w]; rfl)
  | .three =>
    blockLens armLensB (St.C.slB .three) (St.C.ωB .three) (y.c23 + 1) (y.c23 + 1) y.fin le_rfl
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_proof_three (by omega) hhi) s w]; rfl)

end Lens

/-! ## 6. What a lane cites -/

noncomputable section Lanes

open FlashVerify.Contract.JoinB

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

/-- **A chain duty becomes a run duty** (the lemma a lane needs, §6.4). `D` is the local
`JoinB.Duty` over `Lc_i F K lab` (built, e.g., by `ChainSeqDuty.blockDuty`); `LD` is the arm layout
(the wrapper chunks, the entry/exit records) with the ONE extra obligation against
`LaneBnd.Duty.lift`: `LD.hin` must give the chain's phase at the entry, which `Bnd` carries as
`phaseFact`. -/
def liftChain {Bq : BFrame nP nO (Q y BW inhB St)} {Fq : Facts (Q y BW inhB St)} {k k' : ℕ}
    (c : Ch) {Bl : BFrame nP nO (St.C.LB c)} {Fl : Facts (St.C.LB c)} {kl kl' : ℕ}
    (D : Duty Bl Fl kl kl') (LD : LiftQData Bq Fq k k' (lensProof c) D)
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s →
      (Q y BW inhB St).Segment k k' s s' → D.Out ((lensProof (y := y) (inhB := inhB) c).get s') →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty Bq Fq k k' :=
  D.liftQ LD makes

/-- **A chain position fact becomes a run position fact** (§6.8, `posFact_lift` at `lensProof`). -/
def posFactChain (c : Ch) (R : ℕ → (St.C.LB c).σ → Prop) (k : ℕ) : Fact (Q y BW inhB St) :=
  posFact_lift (lensProof (y := y) (inhB := inhB) c) R k

/-! ### ~~The one runtime part of `BCtx`~~ (STRUCK 15 Nov, BCtx split, ruling 134)

`TakenTied`, `SentFixed` and `takenFact` are deleted. They asserted that the state's `Sent₁` equals a
FIXED parameter `X₃.taken`, which no chunk can make true for every `pub` (the same shape as K12's
`hrun`). Chain 3's `taken` is now part of the context it stores (`ArmB3.ctx`, made at `c23` from
chain 1's `Sent₁` and the shared chain's Omega root), read by the step through `Arm.BCtx.of K ctx`. -/

end Lanes

end FlashVerify.Front.RunSt
