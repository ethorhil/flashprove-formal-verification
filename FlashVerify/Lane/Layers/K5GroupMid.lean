import FlashVerify.Lane.Layers.K5GroupFrame
import FlashVerify.Contract.QBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 group Duty, piece P2: the mid record over `Q` and the framed-chunk adapter (ruling 260)

**Layer: the block-duty layer over the run `Q`** (`ChainSeq.blockDutyL` / `blockDutyPlaced` at
`B := QFrameData.qB D`). It turns P1's chunk-layer fact (`ensembleF_soundness`, a `ChunkSpecR` on
`withFrame (Q5G …) Fr`) into the mid chunk's `ChunkFwd (mf.cut 0) (mf.cut 162) k k` that the block
duty asks for. Nothing here is about the converters (P4/P5) or the whole step (P3).

**Ruling 260.** K5's lane relation `R5G` appears only in the MID record (`relF`); the block's two
ends (`Bnd k`, `ArmCut (k+1)`) are chain-1 cuts, handled by the converters. `n0` is a static
parameter of `Q5G` only: no hypothesis here binds it to prover state (P4 checks `aw.F.next = n0`).

## The record and the frame (generic part, any framed lane)

A mid record is a pair `(x, f)`: `x : FrameCells` are the framed chunk's cut cells (the lane's inner
cut digest and a handle), `f : Fr` is the **frame object** the handle stands for
(`digestOf x.handle = bf.handle stateHashI f`). `f` carries the two things `QBlock.frameQ` needs the
record to hold: the run digest at the block's entry (`hQf f`) and the run frame's handle bytes
(`hxf f`). So:

* `wrF`: cells behind the digest, handle of `f` (the `MidFrame.W`);
* `relF`: the inner digest stands for lane cells related to the local state (the `MidFrame.Rel`;
  `R` only here);
* `midF`: **literally `QBlock.midQ`** with record type `FrameCells × Fr`, `hQ := hQf ∘ snd`,
  `hx := hxf ∘ snd`; so P3 gets `QBlock.wholeStepQ` for it with no glue, and P4's entry converter
  gets `frameQ` from `QBlock.frameQ_of_cutQ`;
* `chunkFwd_midF` (**the adapter**): a framed chunk `i.succ` of `frameCuts cuts` (P1's form) carries
  `mf.cut (cuts.pos i)` to `mf.cut (cuts.pos (i+1))` at one whole position `k … k`.

## The K5 instance (`Fr`/`bf` choice)

* `RunFr`: the frame object is 64 cells, the run digest at entry (`run`) and the run frame handle
  (`hnd`, as cells; `hxf f := digestOf f.hnd`). `bfG := BlobFor.ofProvable RunFr`. So the K5
  handle cell is the hash of `(run, hnd)`'s canonical bytes: **P4** computes it in-circuit from its
  `digIn` and the handle cells it opens from `D.W digIn di₀ (hx x)`; **P5** opens it (witness
  `RunFr`, one hash check) to get the handle cells for `cutQ_put_of_frame`.
* `initG`: the local start is `⟨rhoC t, hc t with ev := []⟩` (empty log by construction). The chain
  state `(St.C.LB .one).σ` is abstract in `QChains` (no concrete instance on main), so the chain
  value view `rhoC` and the hearing start `hc` are PARAMETERS (instantiation: run stack / P4).
* `mfG := midF (lensProof .one) D.W (D.fhB .one) A R5G sbG bfG …`; `A` (the chain digest's
  meaning, e.g. chain 1's cut) is a parameter, chosen by P4 to match `(D.BB .one).ArmCut`.
* `midSound`, `hmPlacedG`: the adapter at `ensembleF`, in `blockDutyPlaced`'s `hm` form
  (`cuts := cuts1`, `j₀ := 0`); `dutyG` wires it into a `Duty (qB D) Fs k (k+1)` with the converter
  chunks `e₀ e₁` and their facts as hypotheses (P4/P5/P6 discharge them).
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Contract
open FlashVerify.Contract.Join (DigPred Wrap ChunkFwd FrameCells frameSb frameRel frameCuts
  withFrame withFrame_segment)
open FlashVerify.Contract.ChainSeq (MidFrame)
open FlashVerify.Front.RunSt
open FlashVerify.Front.RunSt.QBlock
open Air.Flat

/-! ## 1. Generic: the mid record of a framed lane over `Q` -/

section Generic

variable {nP nO : ℕ} {Q L : SeqSpec} (Lloc : SeqSpec)
variable (R : StateRelR Lloc.σ) {Lb : ℕ} (sb : StateBytes R.Cells Lb) {Fr : Type}
  (bf : Ledger.BlobFor Fr)

/-- **The record's digest relation**: the framed cut cells are behind the digest, and their handle
is the handle of the frame object. -/
def wrF : PubIn nP nO (F P) → Digest32 (F P) → FrameCells (F P) × Fr → Prop :=
  fun _ d x => digestOf d = stateHash (frameSb.enc x.1) ∧
    digestOf x.1.handle = bf.handle stateHashI x.2

/-- **The record's local relation**: the inner digest stands for lane cells related (by the lane's
own `R`) to the local state. The lane relation lives only here, mid-block. -/
def relF : FrameCells (F P) × Fr → Lloc.σ → Prop :=
  fun x t => ∃ y, digestOf x.1.inner = stateHash (sb.enc y) ∧ R.Rel y t

variable (ℓ : JoinB.QLens Q L) (W : Wrap) (fh : ℓ.Fr → ByteArray)
  (A : Digest32 (F P) → L.σ → Prop) (hQf : Fr → Digest32 (F P)) (hxf : Fr → ByteArray)
  (init : L.σ → Lloc.σ)

/-- **The framed lane's `MidFrame` over `Q`**: `QBlock.midQ` with record `FrameCells × Fr`, digest
relation `wrF`, local relation `relF`, and the frame `frameQ` read off the frame object. -/
def midF : MidFrame nP nO Q Lloc :=
  midQ ℓ W fh A (FrameCells (F P) × Fr) (fun x => hQf x.2) (fun x => hxf x.2) (wrF bf)
    (relF Lloc R sb) init

/-- **The adapter** (block-duty layer, from the chunk layer). A framed chunk `i.succ` of
`frameCuts cuts` over `withFrame Lloc Fr` (the form `MKind.frame_soundness` gives) carries the mid
cut at local `cuts.pos i` to the mid cut at local `cuts.pos (i + 1)`, at one whole position
`k … k` (zero steps of `Q`), or a BLAKE2b collision. The frame object rides through unchanged
(`withFrame_segment`), so the run frame `frameQ` is kept.

**Non-vacuity.** Both cuts are existentials over records that frame `s` and over a local run from
`init s`; the conclusion demands a record behind `digOut` whose local state is reached from the
input's by `Lloc`'s segment `cuts.pos i … cuts.pos (i+1)`, with the SAME frame object. If it were
false, a chunk could hand the next one a record for a local state no run reaches, or for a
different run frame (another block's handle), and the block duty would accept it. -/
theorem chunkFwd_midF {N : ℕ} (cuts : Cuts Lloc N) (i : Fin N)
    {Start Finish : PubIn nP nO (F P) → FrameCells (F P) → Prop} (k : ℕ)
    (c : ChunkPub nP nO (F P))
    (h : ChunkSpecR (frameRel (L := Lloc) R sb bf) (frameCuts (Fr := Fr) cuts) frameSb Start Finish
      i.succ c) :
    ChunkFwd ((midF (nP := nP) (nO := nO) Lloc R sb bf ℓ W fh A hQf hxf init).cut (cuts.pos i.val))
      ((midF (nP := nP) (nO := nO) Lloc R sb bf ℓ W fh A hQf hxf init).cut (cuts.pos (i.val + 1)))
      k k c := by
  refine (midF (nP := nP) (nO := nO) Lloc R sb bf ℓ W fh A hQf hxf init).fwd_mid
    (cuts.mono i.val i.isLt) k ?_
  rintro ⟨x, f⟩ t s ⟨hd, hh⟩ hF ⟨y, hy, hr⟩
  rcases h.2 x (t, f) hd ⟨⟨y, hy, hr⟩, hh⟩ with ⟨x', ⟨t', f'⟩, hd', ⟨⟨y', hy', hr'⟩, hh'⟩, hseg, -⟩ | hc
  · obtain ⟨hl, rfl⟩ := withFrame_segment.mp hseg
    exact Or.inl ⟨(x', f'), t', ⟨hd', hh'⟩, hF, ⟨y', hy', hr'⟩, hl⟩
  · exact Or.inr hc.toBlake2b

/-- **The adapter at the ensemble** (block-duty layer): an ensemble whose soundness is P1's framed
`ChunkSpecR` at chunk `i.succ` has the mid chunk's `ChunkFwd` soundness. Non-vacuity as for
`chunkFwd_midF`. -/
theorem soundness_midF {N : ℕ} (cuts : Cuts Lloc N) (i : Fin N)
    {Start Finish : PubIn nP nO (F P) → FrameCells (F P) → Prop} (k : ℕ)
    (e : Ensemble (F P) (ChunkPub nP nO))
    (he : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ChunkSpecR (frameRel (L := Lloc) R sb bf) (frameCuts (Fr := Fr) cuts) frameSb Start Finish
        i.succ)) :
    ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ChunkFwd ((midF (nP := nP) (nO := nO) Lloc R sb bf ℓ W fh A hQf hxf init).cut
          (cuts.pos i.val))
        ((midF (nP := nP) (nO := nO) Lloc R sb bf ℓ W fh A hQf hxf init).cut (cuts.pos (i.val + 1)))
        k k) :=
  fun balance c hts ha hst =>
    chunkFwd_midF Lloc R sb bf ℓ W fh A hQf hxf init cuts i k c (he balance c hts ha hst)

end Generic

/-! ## 2. The K5 instance -/

/-- **K5's frame object** (the `Fr` of P1's framed kind): the run digest at the block's entry and the
run frame's handle, as cells. -/
structure RunFr (F : Type) where
  run : Digest32 F
  hnd : Digest32 F
deriving ProvableStruct

/-- **K5's frame blob** (the `bf` of P1's framed kind): `RunFr`'s 64 canonical cells. -/
def bfG : Ledger.BlobFor (RunFr (F P)) := Ledger.BlobFor.ofProvable RunFr

section Inst

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
variable (D : QFrameData nP nO y BW inhB St) (A : Digest32 (F P) → (St.C.LB .one).σ → Prop)
  (rhoC : (St.C.LB .one).σ → ByteArray) (hc : (St.C.LB .one).σ → HS) (lab r0 wk n0 : ℕ)

/-- **K5's local start** read off chain 1's state: the chain value `rhoC t`, the hearing start
`hc t`, and an EMPTY log (by construction: `seated_stored` parts (2)/(3) need `σ.h.ev = []`). -/
def initG (t : (St.C.LB .one).σ) : GS :=
  ⟨rhoC t, { hc t with ev := [] }⟩

theorem initG_ev (t : (St.C.LB .one).σ) : (initG (St := St) rhoC hc t).h.ev = [] := rfl

theorem initG_rho (t : (St.C.LB .one).σ) :
    (initG (St := St) rhoC hc t).rho = rhoC t := rfl

/-- **K5's `MidFrame` over `Q`** (block-duty layer): `midF` at chain 1's lens `lensProof .one`, the
run wrapper `D.W` and handle `D.fhB .one`, lane relation `R5G` with `sbG`, frame object `RunFr` with
`bfG`, start `initG`. Its `Frame` is `QBlock.frameQ`: chain 1's phase, the record's `hnd` cells are
the run frame's handle, and its `run` digest wraps a chain digest meeting `A`. -/
noncomputable def mfG : MidFrame nP nO (Q y BW inhB St) (Q5G lab r0 wk n0) :=
  midF (Q5G lab r0 wk n0) R5G sbG bfG (lensProof .one) D.W (D.fhB .one) A (fun f => f.run)
    (fun f => digestOf f.hnd) (initG rhoC hc)

variable (hwk : wk = 0 ∨ (16 ≤ wk ∧ wk ≤ 32)) (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P)
  (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P) (b : Balance (F P))

/-- The framed K5 group chunk at frame blob `bfG` (P1's `ensembleF`, built at one balance `b`). -/
abbrev emG : Ensemble (F P) (ChunkPub nP nO) :=
  (ensembleF lab r0 wk n0 hwk hlab b hr hA bfG (nP := nP) (nO := nO)).ensemble

/-- **K5's mid chunk, `mf.cut 0 → mf.cut 162`** (block-duty layer): the framed K5 group chunk
(`ensembleF_soundness'`) carries K5's mid cut at local `0` to its mid cut at local `162` at one whole
position `k … k`, at every balance check. Non-vacuity: as `chunkFwd_midF`; here the local segment
is K5's 162 rounds of `Q5G lab r0 wk n0`. -/
theorem midSound (k : ℕ) : ∀ balance : Balance (F P),
    (emG lab r0 wk n0 hwk hlab hr hA b (nP := nP) (nO := nO)).Soundness balance (fun _ _ => True)
      (ChunkFwd ((mfG D A rhoC hc lab r0 wk n0).cut 0) ((mfG D A rhoC hc lab r0 wk n0).cut 162)
        k k) :=
  soundness_midF (Q5G lab r0 wk n0) R5G sbG bfG (lensProof .one) D.W (D.fhB .one) A
    (fun f => f.run) (fun f => digestOf f.hnd) (initG rhoC hc) (cuts1 lab r0 wk n0) i1
    k _ (ensembleF_soundness' lab r0 wk n0 hwk hlab hr hA bfG b)

/-- **`midSound` in `blockDutyPlaced`'s `hm` form** (`cuts := cuts1`, `j₀ := 0`, one mid chunk). -/
theorem hmPlacedG (k : ℕ) : ∀ (i : Fin 1) (balance : Balance (F P)),
    ((fun _ => emG lab r0 wk n0 hwk hlab hr hA b (nP := nP) (nO := nO)) i).Soundness balance
      (fun _ _ => True)
      (ChunkFwd ((mfG D A rhoC hc lab r0 wk n0).cut (0 + (cuts1 lab r0 wk n0).pos i.val))
        ((mfG D A rhoC hc lab r0 wk n0).cut (0 + (cuts1 lab r0 wk n0).pos (i.val + 1))) k k) := by
  intro i balance
  obtain ⟨iv, hi⟩ := i
  obtain rfl : iv = 0 := by omega
  exact midSound D A rhoC hc lab r0 wk n0 hwk hlab hr hA b k balance

/-- **The K5 group block duty at `Q`** (block-duty layer; wiring of the adapter): `blockDutyPlaced`
at `qB D` with K5's `MidFrame`, the local cuts `cuts1` at `j₀ = 0`, and the framed K5 group chunk as
its one mid chunk (`hmPlacedG`). The converter chunks `e₀` (`Bnd k → mf.cut 0`, P4) and `e₁`
(`mf.cut 162 → ArmCut (k+1) ∧ Out`, P5) and the run facts (`hkeep`, `hmakes`, P6) are hypotheses
here: this is the shape P7 instantiates, not a closed duty. -/
noncomputable def dutyG (Fs : JoinB.Facts (Q y BW inhB St)) (k : ℕ) (Out : (Q y BW inhB St).σ → Prop)
    (e₀ e₁ : Ensemble (F P) (ChunkPub nP nO))
    (h₀ : ∀ balance, e₀.Soundness balance (fun _ _ => True)
      (ChunkFwd (JoinB.Bnd D.qB Fs k) ((mfG D A rhoC hc lab r0 wk n0).cut 0) k k))
    (h₁ : ∀ balance, e₁.Soundness balance (fun _ _ => True)
      (ChunkFwd ((mfG D A rhoC hc lab r0 wk n0).cut (0 + (Q5G lab r0 wk n0).len))
        (fun pub d s => D.qB.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)))
    (hkeep : ∀ s s', Fs.Inv k s → D.qB.Keep s → (Q y BW inhB St).Segment k (k + 1) s s' →
      D.qB.Keep s')
    (hmakes : ∀ i s s', Fs.Inv k s → D.qB.Keep s → (Q y BW inhB St).Segment k (k + 1) s s' →
      Out s' → k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    JoinB.Duty D.qB Fs k (k + 1) :=
  ChainSeq.blockDutyPlaced D.qB Fs (mfG D A rhoC hc lab r0 wk n0) k (cuts1 lab r0 wk n0) 0 Out e₀ e₁
    (fun _ => emG lab r0 wk n0 hwk hlab hr hA b (nP := nP) (nO := nO)) h₀
    (hmPlacedG D A rhoC hc lab r0 wk n0 hwk hlab hr hA b k) h₁ hkeep hmakes

end Inst

end FlashVerify.Lane.Layers.K5G
