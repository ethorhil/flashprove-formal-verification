import FlashVerify.Contract.QFrame
import FlashVerify.Contract.ChainSeqBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A lane's block duty directly over `Q` (rulings 213, 216; Front run stack (2))

`ChainSeq.blockDutyPlaced` (ChainSeqBlock.lean) is generic in the sequence `L` and the frame
`B : BFrame nP nO L`, and `ChainSeq.MidFrame` has no chain-specific field. So a block lane (Head, K3,
Layers) builds its duty **directly over `Q`**, with `B := QFrameData.qB D`, and gets a
`Duty (qB D) Fs k (k + 1)` (the shape `Meets.ofSpans` takes). No `liftChain`, no `LiftQData.hwrap`,
no wrapper chunk. This file is the once-written part (revised after Head (5)'s review,
`side-session-notes/head-5/review-qblock.md`):

* `frameQ`: a mid record frames the run state `s` when `s` is in the chain's phase, the record's
  frame-handle cells `hx x` ARE the frame handle of the rest of the run (`fh (ℓ.frame s)`), and its
  run digest `hQ x` wraps (`W`) a chain digest standing for the chain state. Carrying the handle as
  cells is what lets the exit chunk write the next cut without a binding lemma (review item 3).
  `frameQ_copy`: a chunk that copies both keeps the frame.
* `WBind W`: the wrapper's digest relation binds its two parts, up to a collision (a property of a
  hash-shaped `W`; the instance proves it once). `frameQ_of_cutQ` (**entry converter**): a run cut
  in `cutQ` form at `d`, the chain's phase, and the record's opening of `d` into `(di₀, hx x)` frame
  the record, or a collision.
* `ph_of_phaseAt_proof` (review item 2): the chain's phase at a block position, from
  `Q.PhaseAt` (which `phaseFacts` in `Fs` supplies at every position).
* `midQ`, `wholeStepQ`: the lane's `MidFrame` over `Q` and the whole-step lemma at `Q` from the
  lane's at its chain; `Done` sees the chain's START state too (review item 4: K6's local state
  carries no `RunCtx`).
* `cutQ_put`, `cutQ_put_of_frame` (**exit converter**): the run cut after the step at a digest the
  exit chunk wrote from the record's handle cells.
* `Duty.oneChunk` (review item 1): the one-chunk block duty (K6 at 341 and K11 at 346 are each the
  only chunk of their block), entry `Bnd k`, exit `ArmCut (k+1) ∧ Out`.

**First intended caller (ruling 216, so this does not land proved-but-unwired): Head (5)'s K6 block,
link 24 piece 4 of the first chain (`K6Stored.chunkSoundR_wired6C`, whole-run index 341; plan
`side-session-notes/head-5/exits-to-Q-203.md` §1, ruling 203), through `Duty.oneChunk`,
`wholeStepQ`, `cutQ_put_of_frame`; then K11 (index 346) and K3 (Lookup piece 4, the first user of
`frameQ`/`frameQ_copy` in mid chunks). Until one of them calls this file, everything here is PROVED,
NOT WIRED.**

What stays the lane's (class (a), in its first / last chunk): the record's digest relation and
`Rel` at entry and exit, opening the entry digest in-circuit, copying the handle in each mid chunk,
the exit chunk hashing the chain cut's cells with the handle cells; and `WBind` for the instance's
`W` (once).
-/

namespace FlashVerify.Front.RunSt.QBlock

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred Wrap ChunkFwd)
open FlashVerify.Contract.JoinB (QLens BFrame Facts Bnd Duty chunkFwd_mono)
open FlashVerify.Contract.ChainSeq (MidFrame)

variable {nP nO : ℕ} {Q L Lloc : SeqSpec}

/-! ## 1. The frame of a mid record over `Q` -/

/-- **The frame of a mid record over `Q`**: the chain's phase; the record's frame-handle cells are
the rest of the run's frame handle; its run digest wraps a chain digest standing for the chain
state (`A`, the chain's cut, e.g. `ChainCut.At C`). -/
def frameQ {X : Type} (ℓ : QLens Q L) (W : Wrap) (fh : ℓ.Fr → ByteArray)
    (A : Digest32 (F P) → L.σ → Prop) (hQ : X → Digest32 (F P)) (hx : X → ByteArray) (x : X)
    (s : Q.σ) : Prop :=
  ℓ.Ph s ∧ hx x = fh (ℓ.frame s) ∧ ∃ di, W (hQ x) di (hx x) ∧ A di (ℓ.get s)

/-- A chunk that copies the run digest and the handle cells keeps the frame. -/
theorem frameQ_copy {X : Type} {ℓ : QLens Q L} {W : Wrap} {fh : ℓ.Fr → ByteArray}
    {A : Digest32 (F P) → L.σ → Prop} {hQ : X → Digest32 (F P)} {hx : X → ByteArray} {x x' : X}
    {s : Q.σ} (he : hQ x' = hQ x) (hh : hx x' = hx x) (h : frameQ ℓ W fh A hQ hx x s) :
    frameQ ℓ W fh A hQ hx x' s := by
  unfold frameQ at h ⊢; rw [he, hh]; exact h

/-- **The wrapper binds its two parts**, up to a collision. -/
def WBind (W : Wrap) : Prop :=
  ∀ d di di' h h', W d di h → W d di' h' → (di = di' ∧ h = h') ∨ Blake2bCollision

/-- **The entry converter's frame part.** A run cut in `cutQ` form at `d` (whose chain cut gives `A`),
the chain's phase, and the record's opening of `d` into a chain digest `di₀` and its handle cells
(`W d di₀ (hx x)`, computed in the entry chunk) frame the record whose run digest is `d`; or a
collision. -/
theorem frameQ_of_cutQ {X : Type} {ℓ : QLens Q L} {W : Wrap} (hWB : WBind W)
    {fh : ℓ.Fr → ByteArray} {A : Digest32 (F P) → L.σ → Prop} {hQ : X → Digest32 (F P)}
    {hx : X → ByteArray} {B : DigPred nP nO L} (hB : ∀ pub di t, B pub di t → A di t)
    {pub : PubIn nP nO (F P)} {d : Digest32 (F P)} {s : Q.σ} (hc : cutQ ℓ fh W B pub d s)
    (hPh : ℓ.Ph s) {x : X} (hd : hQ x = d) {di₀ : Digest32 (F P)} (ho : W d di₀ (hx x)) :
    frameQ ℓ W fh A hQ hx x s ∨ Blake2bCollision := by
  obtain ⟨di, hW, hBd⟩ := hc
  rcases hWB d di di₀ _ _ hW ho with ⟨rfl, hh⟩ | hcol
  · exact Or.inl ⟨hPh, hh.symm, di, hd ▸ ho, hB pub di _ hBd⟩
  · exact Or.inr hcol

/-! ## 2. The phase at a block position -/

/-- **The proof chain's phase at one of its block positions**, from `Q.PhaseAt` (which a `Facts`
family containing `phaseFacts` gives through its `Inv`). -/
theorem ph_of_phaseAt_proof {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)}
    {St : QSteps BW} (c : Ch) {k i : ℕ} (hk : y.posAt k = .proof c i) {s : RunSt}
    (h : PhaseAt y St.C k s) : (lensProof (y := y) (inhB := inhB) (St := St) c).Ph s := by
  unfold PhaseAt at h
  rw [hk] at h
  cases c <;> exact h

/-! ## 3. The lane's `MidFrame` and its whole step at `Q` -/

/-- **The lane's `MidFrame` over `Q`**: its records, their digest relation and local relation, the
frame `frameQ`, and the local start read off the chain state. -/
def midQ (ℓ : QLens Q L) (W : Wrap) (fh : ℓ.Fr → ByteArray) (A : Digest32 (F P) → L.σ → Prop)
    (X : Type) (hQ : X → Digest32 (F P)) (hx : X → ByteArray)
    (Wr : PubIn nP nO (F P) → Digest32 (F P) → X → Prop) (Rel : X → Lloc.σ → Prop)
    (init : L.σ → Lloc.σ) : MidFrame nP nO Q Lloc where
  X := X
  W := Wr
  Frame := frameQ ℓ W fh A hQ hx
  Rel := Rel
  init s := init (ℓ.get s)

/-- **The whole-step lemma at `Q`** from the lane's at its chain: if a whole local run from
`init t₀` to `t` with `Done t₀ t u` is one chain step from `lpos k` (so `Done` may read the chain's
start state `t₀`), then at `Q` a whole local run with "phase, and `Done (ℓ.get s) t u`, and
`s' = ℓ.put s u`" is one step at `k`. -/
theorem wholeStepQ (ℓ : QLens Q L) (W : Wrap) (fh : ℓ.Fr → ByteArray)
    (A : Digest32 (F P) → L.σ → Prop) (X : Type) (hQ : X → Digest32 (F P)) (hx : X → ByteArray)
    (Wr : PubIn nP nO (F P) → Digest32 (F P) → X → Prop) (Rel : X → Lloc.σ → Prop)
    (init : L.σ → Lloc.σ) {k : ℕ} (hlo : ℓ.lo ≤ k) (hhi : k < ℓ.hi)
    {Done : L.σ → Lloc.σ → L.σ → Prop}
    (hW : ∀ t₀ t u, Lloc.Segment 0 Lloc.len (init t₀) t → Done t₀ t u →
      L.Segment (ℓ.lpos k) (ℓ.lpos k + 1) t₀ u) :
    (midQ (nP := nP) (nO := nO) ℓ W fh A X hQ hx Wr Rel init).WholeStepW k
      (fun s t _ s' => ℓ.Ph s ∧ ∃ u, Done (ℓ.get s) t u ∧ s' = ℓ.put s u) := by
  intro s t _ s' hseg ⟨hPh, u, hD, hs'⟩
  subst hs'
  have hl : L.Segment (ℓ.lpos k) (ℓ.lpos (k + 1)) (ℓ.get s) u := by
    rw [ℓ.lpos_succ k hlo hhi]; exact hW (ℓ.get s) t u hseg hD
  exact ℓ.law k (k + 1) s u hlo (Nat.le_succ k) hhi hPh hl

/-! ## 4. The exit converter -/

/-- **The run cut after the step**: at `ℓ.put s u` it is the chain's cut at `u` under the frame
handle of `s`'s other arms. -/
theorem cutQ_put {ℓ : QLens Q L} {fh : ℓ.Fr → ByteArray} {W : Wrap} {B : DigPred nP nO L}
    {pub : PubIn nP nO (F P)} {d : Digest32 (F P)} {s : Q.σ} {u : L.σ} :
    cutQ ℓ fh W B pub d (ℓ.put s u) ↔ ∃ di, W d di (fh (ℓ.frame s)) ∧ B pub di u := by
  unfold cutQ
  rw [ℓ.frame_put, ℓ.get_put]

/-- **The exit converter**: a record framing the block's start state `s`, and an exit digest `d'`
the exit chunk wrote by wrapping a chain digest `di'` (standing for the end chain state `u`) with
the record's handle cells, give the run cut at `ℓ.put s u`. No binding lemma is needed: the handle
is a cell of the record. -/
theorem cutQ_put_of_frame {X : Type} {ℓ : QLens Q L} {W : Wrap} {fh : ℓ.Fr → ByteArray}
    {A : Digest32 (F P) → L.σ → Prop} {hQ : X → Digest32 (F P)} {hx : X → ByteArray}
    {B : DigPred nP nO L} {x : X} {s : Q.σ} (hF : frameQ ℓ W fh A hQ hx x s)
    {pub : PubIn nP nO (F P)} {d' di' : Digest32 (F P)} {u : L.σ} (hW : W d' di' (hx x))
    (hB : B pub di' u) : cutQ ℓ fh W B pub d' (ℓ.put s u) :=
  cutQ_put.mpr ⟨di', hF.2.1 ▸ hW, hB⟩

/-! ## 5. The one-chunk block duty -/

/-- **A block in one chunk** (K6 at 341, K11 at 346: the only chunk of their block): entry
`Bnd k`, exit `ArmCut (k+1) ∧ Out`, one forward chunk over `k … k + 1`. -/
def Duty.oneChunk (B : BFrame nP nO Q) (Fs : Facts Q) {k : ℕ} (Out : Q.σ → Prop)
    (e : Ensemble (F P) (ChunkPub nP nO))
    (fwd : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)))
    (keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s')
    (makes : ∀ i s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → Out s' →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    Duty B Fs k (k + 1) where
  M := 1
  hM := Nat.one_pos
  Mid := fun _ => Bnd B Fs k
  Out := Out
  posAt := fun j => min (k + j) (k + 1)
  pos0 := by omega
  posM := by omega
  mono := by intro i j hij _; omega
  ens := fun _ => e
  fwd i balance := fun c hts ha hst => by
    have hi0 : i.val = 0 := by have := i.isLt; omega
    rw [hi0]
    have h0 : min (k + 0) (k + 1) = k := by omega
    have h1 : min (k + (0 + 1)) (k + 1) = k + 1 := by omega
    rw [h0, h1]
    refine chunkFwd_mono ?_ ?_ (fwd balance c hts ha hst)
    · exact fun pub d s h => h
    · exact fun pub d s h => h
  keeps := keeps
  makes := makes

end FlashVerify.Front.RunSt.QBlock
