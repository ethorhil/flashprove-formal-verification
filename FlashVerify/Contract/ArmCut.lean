import FlashVerify.Contract.ChainSeqDuty
import FlashVerify.Contract.PosFact
import FlashVerify.Arm.Trace
import FlashVerify.Serial.ClaimTie
import FlashVerify.Front.PosInv
import FlashVerify.Contract.BlobW
import FlashVerify.Serial.ClaimRelWH

/-!
# The concrete arm cut of the proof arm at chain level (4.4; value law r2b §5.3/§7, r3 `CutW`)

**BCtx split (Front run stack seat, ruling 134; design `export-cut-bctx-split.md`, ruling 118).**
The chain state is `ChainSt St = (St × ChainCarry) × Arm.RunCtx`: the per-proof context (run value,
statement bytes, taken senders) is part of the STATE, not an argument of the sequence
(`Lk K lab ch`, `K : Arm.BCfg` static). The cut layout gets a fourth part, **`RunCtxH`**: one hash
handle over the context, `WitSplit.handleC` under a public encoding `CtxEnc` (the same handle and
lemmas Front 4.4's `wholeRelH` uses for the first chain's core, agreed 15 Nov; the two sit in different
cut parts and do not overlap). So the cut digest carries the context, a chunk that needs a field opens
the handle (`RunCtxH.holds_inj`: unique up to a collision), and the value is tied to `pub` once, by the
chunk that starts the chain. `CtxEnc` (blob/cell split of `RunCtx`, injective) is an instantiation
obligation; it is a public encoding, so a family parameter is sound.

The block-boundary cut of one chain of the proof arm, over the concrete chain sequence
`Lk K lab ch` (`ChainSeq.lean`; `Lc₁ F K lab = Lk K lab F.first` by `rfl`), and the four facts a
block duty over it needs (`K12DutyGen.blockDutyN`'s `hE`, `hX`, `hkeep`, `hmakes`).

1. **Cells.** `CarryCutH` (the carry with the roots' log digest, r2b §5.2), `RunCtxH` (the context's
   handle). `ChainCut St`: one flat layout per chain (cells, byte form, value law on `ChainSt St`).
   `cutOf FC LC FrontOk Law E sb`: the layout `front ‖ law ‖ carry ‖ ctx`. `ChainCut.At C d x`: the digest is the hash of cells
   standing for `x`.
2. **Chain 1 (`Cut1`).** `claimRelD … encD`: r3's claim relation with the declared coins PINNED to the
   STATE's context. **Re-based (ruling 242 (3), composite 4; Composition (3)):** its core is now
   `firstRelH` at the one split (`Serial/FirstSplit.lean`, `ClaimRelWH`), chain 1's ONE record form;
   ~~`ClaimRelW`, the core decoded from raw cells `CC`/`absCore`~~ (STRUCK: the raw decode is option A of
   `abscore-cell-binding.md`, rejected by ruling 126). The declC and hist conjuncts are unchanged. Was: r3's
   `ClaimRelW` with the declared coins PINNED to the
   STATE's context, `encD w.declC = ctx.decl` (ruling 158). ~~PINNED to the run's constant `declC`
   (value-law-r3-delta §22: `declC` is constant for the run and lives in the
   handle; the running claim `T` and `pend` move, so they stay existential per cut).~~ **STRUCK:** a
   `declC` parameter is bound with the family, before `∀ pub`, but the declared coins are the
   prover's, per proof ("constant for the run" is not "constant across `pub`"; the same pattern as
   ruling 105). Now `declC` lives in the chain's `RunCtx.decl`, set once at `lb`, constant along the
   chain (`chainSeq_ctx_const`), carried by `RunCtxH`; every coin drawn later is checked against it
   (`claimTie_close`/`claimTie_stage`). `T` and `pend` move, so they stay existential per cut.
   `cut₁ := cutOf FC _ FrontOk (claimRelD … encD) E sb`. Chains 2 and 3 (`cut₂`, `cut₃`) are the same
   template with their chain's law as a parameter (r2b Q1: `Law₂`, `Law₃` are open).
3. **The frame.** `armB C K lab ch Keep Init : BFrame nP nO (Lk K lab ch)` with
   `ArmCut k pub d x := C.At d x` (position-free; the position facts are the `posFact` family).
   Chain 1: `Keep := Rest₁ T V ∘ Prod.fst` (`keep₁`), `Facts := Facts.pos (posR₁ (roundsBefore bs))`
   (`facts₁`: the round counter and `failed = none` at each boundary, `Front/PosInv.lean` §4).
4. **The four facts.**
   * `hmakes₁`: PROVED for `facts₁` from the step alone (round counter by `readRounds_round` and
     `roundsBefore_succ`) plus the lane's exit `Out → failed = none`.
   * `hkeep₁`: from the block's own keeper (`blockStep` at the block keeps `Rest₁`).
   * `entryTie_of_embed` (`hE`) and `exitTie_of_proj` (`hX`): the arm cut's digest is the hash of
     `C`'s cells, so a lane whose records are hashed differently must read its entry record in, and
     write its exit record out in, `C`'s layout. Both reduce to that layout fact (class (a): the
     lane's first/last chunk) and a value-law lemma of the lane.
   * `frameAt` (r2b §8: the frame handle is the block-start cut digest), `frameAt_open`, `frameAt_copy`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Contract.ArmCut

open FlashVerify.Contract FlashVerify.Contract.ChainSeq
open Air.Flat
open FlashVerify.Contract.JoinB (BFrame Facts Bnd posFact)
open FlashVerify.Narrow (Word)
open FlashVerify.Transcript.Call (wordsBA)
open VerifiableInference.Desc (Block Chain)

/-! ## 1. Cells -/

/-- **The chain carry at a block boundary** (r2b §5.2): RC-1's `CarryC` plus the roots' count and
log digest. -/
structure CarryCutH (F : Type) where
  r : F
  rho : Vector (Word F) 4
  nRoots : F
  rootsL : Digest32 F
deriving ProvableStruct

/-- The carry cells stand for the carry; `work = true` (a round fact exists only where the work test
passed). -/
def CarryCutH.Holds (x : CarryCutH (F P)) (c : ChainCarry) : Prop :=
  c.rho = wordsBA (x.rho.toList.map wordOf) ∧ c.round = x.r.val ∧
    c.roots.length = x.nRoots.val ∧ digestOf x.rootsL = logDigest c.roots ∧ c.work = true

/-- What a round reader takes: RC-1's `CarryC` part. -/
theorem CarryCutH.holds_toC {x : CarryCutH (F P)} {c : ChainCarry} (h : x.Holds c) :
    FlashVerify.Lane.Head.RoundChannel.CarryC.Holds ⟨x.r, x.rho⟩ c :=
  ⟨h.1, h.2.1⟩

/-- **A chain's state**: the block state and carry, and the per-proof context (BCtx split). -/
abbrev ChainSt (St : Type) : Type := (St × ChainCarry) × Arm.RunCtx

/-- **The public encoding of the per-proof context** behind its one handle: the cut hash, a
blob/cell split of `RunCtx` (`WitSplit`) and injective cell bytes. Static (no per-proof data), so a
family parameter; which split is used is an instantiation obligation. -/
structure CtxEnc where
  H : CutHashI
  k : ℕ
  Wc : Type
  ws : WitSplit Arm.RunCtx k Wc
  cb : Wc → ByteArray
  hcb : Function.Injective cb

/-- **The context's cells**: one hash handle over the chain's `RunCtx`. -/
structure RunCtxH (F : Type) where
  h : Digest32 F
deriving ProvableStruct

/-- The handle cells stand for the context. -/
def RunCtxH.Holds (E : CtxEnc) (y : RunCtxH (F P)) (R : Arm.RunCtx) : Prop :=
  digestOf y.h = E.ws.handleC E.H E.cb R

/-- **The handle pins the context**, up to a collision of the cut hash. -/
theorem RunCtxH.holds_inj {E : CtxEnc} {y : RunCtxH (F P)} {R R' : Arm.RunCtx}
    (h : y.Holds E R) (h' : y.Holds E R') : R = R' ∨ E.H.Collision :=
  E.ws.handleC_inj E.H E.cb E.hcb (h.symm.trans h')

/-- **One chain's boundary layout**: the cut cells, their byte form, and the value law tying cells to
the chain state. One layout for every block boundary of the chain (r2b §5). -/
structure ChainCut (St : Type) where
  Cells : TypeMap
  [inst : ProvableType Cells]
  Lb : ℕ
  sb : StateBytes Cells Lb
  Rel : Cells (F P) → ChainSt St → Prop

attribute [instance] ChainCut.inst

/-- **The cut at a digest**: `d` is the hash of cells standing for `x`. -/
def ChainCut.At {St : Type} (C : ChainCut St) (d : Digest32 (F P)) (x : ChainSt St) : Prop :=
  ∃ y : C.Cells (F P), digestOf d = stateHash (C.sb.enc y) ∧ C.Rel y x

/-- **Opening a cut**: any cells hashing to the digest stand for the state, or a collision. -/
theorem ChainCut.at_open {St : Type} {C : ChainCut St} {d : Digest32 (F P)} {x : ChainSt St}
    {y : C.Cells (F P)} (h : C.At d x) (hy : digestOf d = stateHash (C.sb.enc y)) :
    C.Rel y x ∨ HashCollision := by
  obtain ⟨y', h1, h2⟩ := h
  rcases eq_or_collision C.sb (h1.symm.trans hy) with e | hc
  · exact Or.inl (e ▸ h2)
  · exact Or.inr hc

/-- The cell layout: front cells, the chain's law cells, the carry, the context's handle. -/
abbrev CutCells (FC LC : TypeMap) : TypeMap :=
  ProvablePair FC (ProvablePair LC (ProvablePair CarryCutH RunCtxH))

/-- **The template** `front ‖ law ‖ carry ‖ ctx`: the front cells hold the run's front record
(`FrontOk`; constant along the chain), the law cells stand for the block state (`Law`, which also sees
the context, so a law can pin per-proof data such as chain 1's declared coins to it), the carry
cells for the carry, the context cells for the per-proof context (one handle, `E`). -/
def cutOf {St : Type} (FC LC : TypeMap) [ProvableType FC] [ProvableType LC]
    (FrontOk : FC (F P) → Prop) (Law : LC (F P) → St → Arm.RunCtx → Prop) (E : CtxEnc) {Lb : ℕ}
    (sb : StateBytes (CutCells FC LC) Lb) : ChainCut St where
  Cells := CutCells FC LC
  Lb := Lb
  sb := sb
  Rel y x := FrontOk y.1 ∧ Law y.2.1 x.1.1 x.2 ∧ y.2.2.1.Holds x.1.2 ∧ y.2.2.2.Holds E x.2

theorem cutOf_rel_iff {St : Type} {FC LC : TypeMap} [ProvableType FC] [ProvableType LC]
    {FrontOk : FC (F P) → Prop} {Law : LC (F P) → St → Arm.RunCtx → Prop} {E : CtxEnc} {Lb : ℕ}
    {sb : StateBytes (CutCells FC LC) Lb} {y : CutCells FC LC (F P)} {x : ChainSt St} :
    (cutOf FC LC FrontOk Law E sb).Rel y x ↔
      FrontOk y.1 ∧ Law y.2.1 x.1.1 x.2 ∧ y.2.2.1.Holds x.1.2 ∧ y.2.2.2.Holds E x.2 :=
  Iff.rfl

/-- **Two states behind one cut cell record have the same context**, up to a collision. -/
theorem cutOf_ctx_inj {St : Type} {FC LC : TypeMap} [ProvableType FC] [ProvableType LC]
    {FrontOk : FC (F P) → Prop} {Law : LC (F P) → St → Arm.RunCtx → Prop} {E : CtxEnc} {Lb : ℕ}
    {sb : StateBytes (CutCells FC LC) Lb} {y : CutCells FC LC (F P)} {x x' : ChainSt St}
    (h : (cutOf FC LC FrontOk Law E sb).Rel y x) (h' : (cutOf FC LC FrontOk Law E sb).Rel y x') :
    x.2 = x'.2 ∨ E.H.Collision :=
  RunCtxH.holds_inj h.2.2.2 h'.2.2.2

/-- **Chain 2's cut** (`Cut2`): the template, with the chain-1 end `e1` and the join value `cS`
(frozen for the whole chain) among the constant cells `FC`, and chain 2's law `Law₂` (r2b Q1, open). -/
abbrev cut₂ {St : Type} (FC LC : TypeMap) [ProvableType FC] [ProvableType LC]
    (FrontOk : FC (F P) → Prop) (Law₂ : LC (F P) → St → Arm.RunCtx → Prop) (E : CtxEnc) {Lb : ℕ}
    (sb : StateBytes (CutCells FC LC) Lb) : ChainCut St :=
  cutOf FC LC FrontOk Law₂ E sb

/-- **Chain 3's cut** (`Cut3`): the template with chain 3's law `Law₃` (r2b Q1, open). -/
abbrev cut₃ {St : Type} (FC LC : TypeMap) [ProvableType FC] [ProvableType LC]
    (FrontOk : FC (F P) → Prop) (Law₃ : LC (F P) → St → Arm.RunCtx → Prop) (E : CtxEnc) {Lb : ℕ}
    (sb : StateBytes (CutCells FC LC) Lb) : ChainCut St :=
  cutOf FC LC FrontOk Law₃ E sb

/-! ## 2. Chain 1: r3's claim relation with the declared coins pinned -/

section Chain1

open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Serial.ValueLaw
open VerifiableInference.Desc.First (S)

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop)
  (H : CutHashI) (hH : H.InStatement)
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)
  (I : ClaimIface Pl NL StageH ops)
  {kw : Nat} {Wc : Type} (ws : WitSplit (CutW I) kw Wc) (cb : Wc → ByteArray)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)

/-- **Chain 1's law at a boundary**: `ClaimRelWH` (the core behind the one split's handle, ruling 242), with the witness's declared coins encoding to the
STATE's `ctx.decl` (ruling 158; `encD` a public encoding). `T` (`w.claim`) and `pend` move from cut
to cut, so they stay existential; the context is constant along the chain (`chainSeq_ctx_const`), so
every cut of the chain pins the same declared coins (`claimRelD_same`, for an injective `encD`). -/
def claimRelD (encD : I.DeclC → ByteArray)
    (x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P))
    (s : S) (R : Arm.RunCtx) : Prop :=
  (FirstSplit.firstRelHS (InvF ShapeOk RowsValid) H hH).Rel x.1 s ∧
    ∃ w : CutW I, encD w.declC = R.decl ∧ (∃ h, FormTie formVals Pt pl h s ∧ ClaimTie I pl w h s) ∧
      absH x.2 = ws.handleC H cb w

/-- The pinned relation is `ClaimRelWH` (r3's relation on the one-handle core). -/
theorem claimRelWH_of_claimRelD {encD : I.DeclC → ByteArray}
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S} {R : Arm.RunCtx}
    (h : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R) :
    (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s := by
  obtain ⟨h1, w, -, h2, h3⟩ := h
  exact (claimRelWH_rel_iff ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).mpr
    ⟨h1, w, h2, h3⟩

/-- The pinned witness of a chain-1 cut: its declared coins encode to the context's `decl`. -/
theorem claimRelD_declC {encD : I.DeclC → ByteArray}
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S} {R : Arm.RunCtx}
    (h : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R) :
    ∃ w : CutW I, encD w.declC = R.decl ∧ (∃ h, FormTie formVals Pt pl h s ∧ ClaimTie I pl w h s) ∧
      absH x.2 = ws.handleC H cb w :=
  h.2

/-- **Two cuts under the same context see the same declared coins** (what `CoinsOnly` and
`claimTie_sameCoins` need, with no `SameCoins` premise), for an injective encoding. Along a chain the
context is constant (`ChainSeq.chainSeq_ctx_const`), so this holds for any two cuts of chain 1. -/
theorem claimRelD_same {encD : I.DeclC → ByteArray} (hencD : Function.Injective encD)
    {R : Arm.RunCtx} {w w' : CutW I} (h : encD w.declC = R.decl) (h' : encD w'.declC = R.decl) :
    w.declC = w'.declC :=
  hencD (h.trans h'.symm)

/-- **`Cut1`**: front, chain 1's pinned claim relation, carry. -/
def cut₁ (FC : TypeMap) [ProvableType FC] (FrontOk : FC (F P) → Prop)
    (encD : I.DeclC → ByteArray) (E : CtxEnc) {Lb : ℕ}
    (sb : StateBytes
      (CutCells FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells)
      Lb) : ChainCut S :=
  cutOf FC (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells FrontOk
    (claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD) E sb

end Chain1

/-! ## 3. The frame over `Lk K lab ch` -/

section Frame

variable {nP nO : ℕ} {St Cl : Type}

/-- **The boundary frame of one chain**: the arm cut is `C.At` at every block (the position facts
are a `posFact` family, not part of the cut). -/
def armB (C : ChainCut St) (K : Arm.BCfg) (lab : ℕ) (ch : Chain St Cl)
    (Keep : ChainSt St → Prop) (Init : PubIn nP nO (F P) → ChainSt St → Prop) :
    BFrame nP nO (Lk K lab ch) where
  ArmCut _ _ d x := C.At d x
  Keep := Keep
  Init := Init

theorem armB_armCut {C : ChainCut St} {K : Arm.BCfg} {lab : ℕ} {ch : Chain St Cl}
    {Keep : ChainSt St → Prop} {Init : PubIn nP nO (F P) → ChainSt St → Prop} {k : ℕ}
    {pub : PubIn nP nO (F P)} {d : Digest32 (F P)} {x : ChainSt St} :
    (armB C K lab ch Keep Init).ArmCut k pub d x ↔ C.At d x :=
  Iff.rfl

/-- **The frame handle** (r2b §8): a mid-block record frames `s` when its handle field `fh x` is a
cut digest standing for `s`. A `MidFrame.Frame`. -/
def frameAt {Xr : Type} (C : ChainCut St) (fh : Xr → Digest32 (F P)) (x : Xr)
    (s : ChainSt St) : Prop :=
  C.At (fh x) s

/-- A chunk that copies the handle copies the frame (`FrameCopy`). -/
theorem frameAt_copy {Xr : Type} {C : ChainCut St} {fh : Xr → Digest32 (F P)} {x x' : Xr}
    {s : ChainSt St} (he : fh x' = fh x) (h : frameAt C fh x s) : frameAt C fh x' s := by
  unfold frameAt at h ⊢; rw [he]; exact h

/-- **Opening the frame**: cells re-hashed to the handle stand for the block's start state. -/
theorem frameAt_open {Xr : Type} {C : ChainCut St} {fh : Xr → Digest32 (F P)} {x : Xr}
    {s : ChainSt St} {y : C.Cells (F P)} (h : frameAt C fh x s)
    (hy : digestOf (fh x) = stateHash (C.sb.enc y)) : C.Rel y s ∨ HashCollision :=
  ChainCut.at_open h hy

/-- The block at `k` read off a one-step segment of `L_c`. -/
theorem step_of_segment1 {K : Arm.BCfg} {lab : ℕ} {ch : Chain St Cl} {k : ℕ}
    {x x' : ChainSt St} (h : (Lk K lab ch).Segment k (k + 1) x x') :
    ∃ w, (Lk K lab ch).step k x w = some x' := by
  obtain ⟨ws, h⟩ := h
  rw [show k + 1 - k = 1 by omega] at h
  refine ⟨ws k, ?_⟩
  have e : (Lk K lab ch).runFrom ws k 1 x =
      ((Lk K lab ch).step k x (ws k)).bind (fun y => some y) := rfl
  rw [e] at h
  simpa using h

/-- A one-step segment of `L_c` taken apart (`chainSeq_step_iff`). -/
theorem segment1_iff_parts {K : Arm.BCfg} {lab : ℕ} {ch : Chain St Cl} {k : ℕ}
    {s s' : St} {c c' : ChainCarry} {R R' : Arm.RunCtx}
    (h : (Lk K lab ch).Segment k (k + 1) ((s, c), R) ((s', c'), R')) :
    R' = R ∧
    ∃ (b : Block St Cl) (w : BlockWit) (vs : List Fmt.RoundView), ch.blocksInOrder[k]? = some b ∧
      FlashVerify.Lane.Head.RoundChannel.readRounds lab c b.rounds w.rounds = some (vs, c') ∧
      blockStep 0 b s (vs, w.leaves.map Arm.colOfLeaf) = some s' := by
  obtain ⟨w, hw⟩ := step_of_segment1 h
  obtain ⟨hR, b, vs, hb, hr, -, -, hs⟩ :=
    (chainSeq_step_iff K lab 0 ch.blocksInOrder k s s' c c' R R' w).mp hw
  exact ⟨hR, b, w, vs, hb, hr, hs⟩

/-! ### `hE`: the entry tie -/

/-- **`hE` with the entry cut's context** (generalises `entryTie_of_embed`). The lane's entry record
`emb y s` may depend on the cells `y` AND the block's start state `s`, and the lane's `W` at that
record is discharged with the entry cut's own data in hand: `C.Rel y s`, `Fs.Inv k s`, `Keep s` and
the arm digest's equation in `C`'s layout (`digestOf d = stateHash (C.sb.enc y)`). This lets a lane
whose `mf.W` is a conjunction discharge its other conjuncts from the cut. No collision exit. -/
theorem entryTie_of_embedCtx {C : ChainCut St} {K : Arm.BCfg} {lab : ℕ} {ch : Chain St Cl}
    {Keep : ChainSt St → Prop} {Init : PubIn nP nO (F P) → ChainSt St → Prop}
    {Fs : Facts (Lk K lab ch)} {k : ℕ} {Lloc : SeqSpec} (mf : MidFrame nP nO (Lk K lab ch) Lloc)
    (emb : C.Cells (F P) → ChainSt St → mf.X)
    (hW : ∀ pub d y s, C.Rel y s → Fs.Inv k s → Keep s →
      digestOf d = stateHash (C.sb.enc y) → mf.W pub d (emb y s))
    (hrel : ∀ y s, C.Rel y s → Fs.Inv k s → Keep s →
      mf.Frame (emb y s) s ∧ mf.Rel (emb y s) (mf.init s)) :
    ∀ pub d s, Bnd (armB C K lab ch Keep Init) Fs k pub d s →
      (∃ x, mf.W pub d x ∧ mf.Frame x s ∧ mf.Rel x (mf.init s)) ∨ Blake2bCollision := by
  intro pub d s ⟨⟨y, hd, hy⟩, hI, hK⟩
  obtain ⟨hF, hR⟩ := hrel y s hy hI hK
  exact Or.inl ⟨emb y s, hW pub d y s hy hI hK hd, hF, hR⟩

/-- **`hE` (`K12DutyGen.EntryTie`, unfolded) from the lane's entry layout.** The arm cut's digest is
the hash of `C`'s cells; a lane whose records are hashed by `enc` meets it when its entry record
`emb y` has `C`'s bytes (`henc`, class (a): the lane's first chunk reads its input in the cut
layout) and stands for the block's start state (`hrel`, the lane's value law at entry). No
collision exit is needed. -/
theorem entryTie_of_embed {C : ChainCut St} {K : Arm.BCfg} {lab : ℕ} {ch : Chain St Cl}
    {Keep : ChainSt St → Prop} {Init : PubIn nP nO (F P) → ChainSt St → Prop}
    {Fs : Facts (Lk K lab ch)} {k : ℕ} {Lloc : SeqSpec} (mf : MidFrame nP nO (Lk K lab ch) Lloc)
    (enc : mf.X → ByteArray)
    (hW : ∀ pub d x, digestOf d = stateHash (enc x) → mf.W pub d x)
    (emb : C.Cells (F P) → mf.X) (henc : ∀ y, enc (emb y) = C.sb.enc y)
    (hrel : ∀ y s, C.Rel y s → Fs.Inv k s → Keep s →
      mf.Frame (emb y) s ∧ mf.Rel (emb y) (mf.init s)) :
    ∀ pub d s, Bnd (armB C K lab ch Keep Init) Fs k pub d s →
      (∃ x, mf.W pub d x ∧ mf.Frame x s ∧ mf.Rel x (mf.init s)) ∨ Blake2bCollision :=
  entryTie_of_embedCtx mf (fun y _ => emb y)
    (fun pub d y _ _ _ _ hd => hW pub d (emb y) (by rw [henc]; exact hd)) hrel

/-! ### `hX`: the exit tie -/

/-- **`hX` (`K12DutyGen.ExitTie`, unfolded) from the lane's exit layout.** The last record passing
the lane's final check `Fn` has `C`'s bytes (`hlay`, class (a): the lane's last chunk writes its
output in the cut layout), and the lane's value law at exit gives the end state with `C.Rel`
(`hval`). No collision exit is needed. -/
theorem exitTie_of_proj {C : ChainCut St} {K : Arm.BCfg} {lab : ℕ} {ch : Chain St Cl}
    {Keep : ChainSt St → Prop} {Init : PubIn nP nO (F P) → ChainSt St → Prop}
    {k : ℕ} {Lloc : SeqSpec} (mf : MidFrame nP nO (Lk K lab ch) Lloc) (enc : mf.X → ByteArray)
    (hW : ∀ pub d x, mf.W pub d x → digestOf d = stateHash (enc x))
    (Fn : PubIn nP nO (F P) → mf.X → Prop) (Out : (Lk K lab ch).σ → Prop)
    (Done : (Lk K lab ch).σ → Lloc.σ → (Lk K lab ch).σ → Prop)
    (proj : mf.X → C.Cells (F P)) (hlay : ∀ pub x, Fn pub x → enc x = C.sb.enc (proj x))
    (hval : ∀ pub x t s, mf.Frame x s → mf.Rel x t → Fn pub x →
      Lloc.Segment 0 Lloc.len (mf.init s) t → ∃ s', Done s t s' ∧ C.Rel (proj x) s' ∧ Out s') :
    ∀ pub d x t s, mf.W pub d x → mf.Frame x s → mf.Rel x t → Fn pub x →
      Lloc.Segment 0 Lloc.len (mf.init s) t →
      (∃ s', Done s t s' ∧ (armB C K lab ch Keep Init).ArmCut (k + 1) pub d s' ∧ Out s') ∨
        Blake2bCollision := by
  intro pub d x t s hWx hF hR hFn hseg
  obtain ⟨s', hD, hC, hO⟩ := hval pub x t s hF hR hFn hseg
  exact Or.inl ⟨s', hD, ⟨proj x, by rw [← hlay pub x hFn]; exact hW pub d x hWx, hC⟩, hO⟩

end Frame

/-! ## 4. Chain 1: `Keep`, the position facts, `hkeep`, `hmakes` -/

section Facts1

open VerifiableInference.Desc.First (S)
open FlashVerify.Front.PosInv (Rest₁ PosPart₁ posR₁)

variable {nP nO : ℕ} {St Cl : Type}

/-- Rounds read before block `k` of a block list (r2b §6). Never evaluated: a function of the plan. -/
def roundsBefore (bs : List (Block St Cl)) (k : ℕ) : ℕ :=
  ((bs.take k).map (·.rounds.length)).sum

theorem roundsBefore_succ {bs : List (Block St Cl)} {k : ℕ} {b : Block St Cl}
    (h : bs[k]? = some b) : roundsBefore bs (k + 1) = roundsBefore bs k + b.rounds.length := by
  unfold roundsBefore
  rw [List.take_add_one, h]
  simp

/-- **Chain 1's position facts**: `posR₁` (round counter = rounds before `k`, `failed = none`) at
every boundary, as the `posFact` family. -/
@[reducible] def facts₁ (K : Arm.BCfg) (lab : ℕ) (ch : Chain S Cl) : Facts (Lk K lab ch) :=
  Facts.pos (fun k x => posR₁ (roundsBefore ch.blocksInOrder) k x.1)

/-- Chain 1's `Keep`: the position-free half of `PosInv₁`. -/
def keep₁ (T V : ℕ) (x : ChainSt S) : Prop := Rest₁ T V x.1.1

/-- **`hmakes` for chain 1** (the shape of `K12DutyGen.blockDutyN`'s premise, at any `k`): the only
facts of `facts₁` made at `k + 1` are `posR₁ (k+1)`; the round counter follows from the step
(`readRounds_round`, `roundsBefore_succ`), `failed = none` from the lane's exit check (`hOut`). -/
theorem hmakes₁ {K : Arm.BCfg} {lab : ℕ} {ch : Chain S Cl} (B : BFrame nP nO (Lk K lab ch))
    {k : ℕ} (Out : (Lk K lab ch).σ → Prop) (hOut : ∀ x, Out x → x.1.1.failed = none) :
    ∀ i s s', (facts₁ K lab ch).Inv k s → B.Keep s → (Lk K lab ch).Segment k (k + 1) s s' → Out s' →
      ((facts₁ K lab ch).fact i).made = k + 1 → k + 1 ≤ ((facts₁ K lab ch).fact i).used →
      ((facts₁ K lab ch).fact i).P s' := by
  intro i s s' hI _ hseg hO hm _
  have hi : i = k + 1 := hm
  subst hi
  show posR₁ (roundsBefore ch.blocksInOrder) (k + 1) s'.1
  obtain ⟨⟨s0, c0⟩, R0⟩ := s
  obtain ⟨⟨s1, c1⟩, R1⟩ := s'
  have hR : PosPart₁ (roundsBefore ch.blocksInOrder) k s0 c0 := JoinB.Facts.inv_pos.mp hI
  obtain ⟨-, b, w, vs, hb, hr, -⟩ := segment1_iff_parts hseg
  show PosPart₁ (roundsBefore ch.blocksInOrder) (k + 1) s1 c1
  refine ⟨?_, hOut _ hO⟩
  rw [FlashVerify.Arm.readRounds_round lab c0 c1 b.rounds w.rounds vs hr, hR.round,
    roundsBefore_succ hb]

/-- **`hkeep` for chain 1** from the block's keeper: whatever block sits at `k`, its `blockStep`
keeps `Rest₁` from an unmarked state. A statement about the block alone (no carry, no chain). -/
theorem hkeep₁ {K : Arm.BCfg} {lab : ℕ} {ch : Chain S Cl} {T V : ℕ}
    {Init : PubIn nP nO (F P) → ChainSt S → Prop} {C : ChainCut S} {k : ℕ}
    (hK : ∀ b, ch.blocksInOrder[k]? = some b → ∀ s cols s', blockStep 0 b s cols = some s' →
      s.failed = none → Rest₁ T V s → Rest₁ T V s') :
    ∀ s s', (facts₁ K lab ch).Inv k s → (armB C K lab ch (keep₁ T V) Init).Keep s →
      (Lk K lab ch).Segment k (k + 1) s s' → (armB C K lab ch (keep₁ T V) Init).Keep s' := by
  intro s s' hI hKp hseg
  obtain ⟨⟨s0, c0⟩, R0⟩ := s
  obtain ⟨⟨s1, c1⟩, R1⟩ := s'
  have hR : PosPart₁ (roundsBefore ch.blocksInOrder) k s0 c0 := JoinB.Facts.inv_pos.mp hI
  obtain ⟨-, b, w, vs, hb, -, hs⟩ := segment1_iff_parts hseg
  exact hK b hb s0 _ s1 hs hR.failed hKp

end Facts1

end FlashVerify.Contract.ArmCut
