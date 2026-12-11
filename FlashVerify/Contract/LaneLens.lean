import FlashVerify.Contract.LaneDuty
import FlashVerify.Contract.Blob

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# DRAFT (12 Nov 2026, branch `draft/laneduty`): the generic frame lift, block-level `Q`, K3 → K6

**Not frozen.** Notes: docs/lane-notes/laneduty-draft.md ("Frame lift" section).

1. `Lens Q L`: a lane's local `SeqSpec L` inside the whole run `Q`: `get`, a frame `frame` (the
   rest of the state), `put`, and the **lens law** `law`: a local segment at the lane's positions is
   a whole-run segment of `put s ·`, the frame fixed. `get_put` holds for the `t` the local
   sequence REACHES from `ℓ.get s`, not for every `t` (4.4's K7 ruling, 14 Nov; see the field's
   docstring, and `LensDerived.lean` for the way to meet it). `Lens.split`: the whole-run
   `PartSplit` with one frame blob; `Lens.partRel_put`: the frame blob carries over (via
   `partRel_frame`).
2. `liftB`: a local digest predicate as a whole-run one (outer digest wraps an inner digest and the
   frame handle). `chunkFwd_lift`: a local `ChunkFwd` plus "the wrapper copies the handle" gives
   the whole-run `ChunkFwd`. Proved.
3. `blockQ`: one position per upstream block plus boundary steps; arm state `A` a parameter.
4. K3 → K6: `Handover`, the `PosInv` at K6's entry block, and `K3LayOwes` (TODO statement).
-/

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat

/-! ## 1. Lenses -/

/-- **A lane's lens** into the whole run. `get`/`frame` split the whole state (injective together),
`put s t` replaces the lane's part. `law p p' lp lp'`: whole positions `p … p'` are the lane's local
positions `lp … lp'` (its "positions"); a local segment there is a whole-run segment. -/
structure Lens (Q L : SeqSpec) where
  get : Q.σ → L.σ
  Fr : Type
  frame : Q.σ → Fr
  put : Q.σ → L.σ → Q.σ
  /-- **`get` recovers a `t` that the local sequence can reach from `get s`** (weakened 14 Nov
  2026; 4.4's K7 ruling). The unconditional form `∀ s t, get (put s t) = t` is FALSE for a lens
  whose `get` derives a field from state OUTSIDE the lens image: K7's `ent` comes from `s.here`
  (`Lane/Head/K7Tie.entS`), so `get` is not surjective and no `put` can meet the universal law.
  The alternative -- letting `put` rewrite `here` -- would break `frame_put` for every lens whose
  frame contains `here`, which is what `CopiesHandle` below means by "changes nothing outside its
  own slice". Nothing is lost: every consumer feeds `put` a `t` taken from a local segment out of
  `ℓ.get s`, and that is the only set the composition ever puts. -/
  get_put : ∀ j j' s t, L.Segment j j' (get s) t → get (put s t) = t
  frame_put : ∀ s t, frame (put s t) = frame s
  inj : ∀ s s', get s = get s' → frame s = frame s' → s = s'
  /-- the lane's positions: whole block `p` is local position `lpos p` -/
  lpos : ℕ → ℕ
  /-- **the lens law** (on the lane's span `[lo, hi]`) -/
  lo : ℕ
  hi : ℕ
  law : ∀ p p' s t, lo ≤ p → p ≤ p' → p' ≤ hi →
    L.Segment (lpos p) (lpos p') (get s) t → Q.Segment p p' s (put s t)

namespace Lens

variable {Q L : SeqSpec} (ℓ : Lens Q L)

/-- **The whole-run split**: core = the lane's local state, one blob = the frame's bytes. -/
def split (fb : ℓ.Fr → ByteArray) (hfb : Function.Injective fb) : PartSplit Q.σ L.σ 0 1 :=
  PartSplit.ofBlobs ℓ.get (fun s _ => fb (ℓ.frame s))
    (fun s s' hc hb => ℓ.inj s s' hc (hfb (congrFun hb 0)))

/-- **The frame carries over** (`partRel_frame` with nothing touched but the core): cells `x'` whose
handle cell is `x`'s and whose core abstracts to `t` stand for `put s t`. -/
theorem partRel_put (H : CutHashI) {Cells : TypeMap} (abs : Cells (F P) → L.σ)
    (view : Cells (F P) → PartView 0 1) (fb : ℓ.Fr → ByteArray) (hfb : Function.Injective fb)
    {x x' : Cells (F P)} {s : Q.σ} {t : L.σ} {j j' : ℕ}
    (h : partRel H abs view (ℓ.split fb hfb) x s)
    (hc : abs x' = t) (hseg : L.Segment j j' (ℓ.get s) t)
    (hh : (view x').handle 0 = (view x).handle 0) :
    partRel H abs view (ℓ.split fb hfb) x' (ℓ.put s t) := by
  refine partRel_frame H abs view (ℓ.split fb hfb) (fun _ => False) (fun _ => False) h ?_
    (fun j => j.elim0) (fun j => j.elim0) (fun _ f => f.elim) (fun i _ => ?_)
  · show ℓ.get (ℓ.put s t) = abs x'; rw [ℓ.get_put _ _ _ _ hseg, hc]
  · have : i = 0 := Fin.ext (by omega)
    subst this
    refine ⟨hh, ?_⟩
    show fb (ℓ.frame (ℓ.put s t)) = fb (ℓ.frame s); rw [ℓ.frame_put]

end Lens

/-! ## 2. The digest-level frame lift -/

variable {nP nO : ℕ}

/-- **The wrapper's digest shape** (abstract): outer digest `d` wraps inner digest `di` and frame
handle `h`. The real wrapper is `stateHash (inner cells ++ handle cells)`; stays a parameter. -/
abbrev Wrap : Type := Digest32 (F P) → Digest32 (F P) → ByteArray → Prop

/-- A local cut predicate as a whole-run one: the outer digest wraps a local digest standing for
the lane's part and the frame's handle. -/
def liftB {Q L : SeqSpec} (ℓ : Lens Q L) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (B : DigPred nP nO L) : DigPred nP nO Q :=
  fun pub d s => ∃ di, W d di (fh (ℓ.frame s)) ∧ B pub di (ℓ.get s)

/-- **"The wrapper copies the handle"** for an outer chunk `c`: for every inner digest of its
entry, an inner digest of its exit with the same handle, and the inner chunk's local spec holds;
or a collision (a second opening of a hash-shaped wrapper digest, contract §19.2). -/
def CopiesHandle (W : Wrap) (Inner : ChunkPub nP nO (F P) → Prop) (c : ChunkPub nP nO (F P)) :
    Prop :=
  ∀ di h, W c.digIn di h → (∃ dO, W c.digOut dO h ∧ Inner ⟨c.pub, di, dO⟩) ∨ Blake2bCollision

/-- **The frame lift.** A local forward chunk at local positions `lpos p … lpos p'`, wrapped by a
handle-copying circuit, is a whole-run forward chunk at `p … p'`. -/
theorem chunkFwd_lift {Q L : SeqSpec} (ℓ : Lens Q L) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (Bin Bout : DigPred nP nO L) {p p' : ℕ} (hlo : ℓ.lo ≤ p) (hp : p ≤ p') (hhi : p' ≤ ℓ.hi)
    (c : ChunkPub nP nO (F P))
    (hw : CopiesHandle W (ChunkFwd Bin Bout (ℓ.lpos p) (ℓ.lpos p')) c) :
    ChunkFwd (liftB ℓ fh W Bin) (liftB ℓ fh W Bout) p p' c := by
  intro s ⟨di, hW, hB⟩
  rcases hw di _ hW with ⟨dO, hW', hin⟩ | hc
  · rcases hin (ℓ.get s) hB with ⟨t, hBt, hseg⟩ | hc
    · refine Or.inl ⟨ℓ.put s t, ⟨dO, ?_, ?_⟩, ℓ.law p p' s t hlo hp hhi hseg⟩
      · rw [ℓ.frame_put]; exact hW'
      · rw [ℓ.get_put _ _ _ _ hseg]; exact hBt
    · exact Or.inr hc
  · exact Or.inr hc

/-! ## 3. The block-level `Q` skeleton -/

/-- **The block-level run**: positions `0 … nB - 1` are the upstream blocks (the arm step, a
parameter), positions `nB … nB + nBd - 1` the boundary steps (`c12`, `c23`, `fin`, …). The arm
state `A` and both step families are parameters until `RunQ.lean` (4.7 task 3) fixes them. -/
def blockQ (A : Type) (nB nBd : ℕ) (Wb : ℕ → Type) (Wd : ℕ → Type)
    (inhB : ∀ k, Nonempty (Wb k)) (inhD : ∀ k, Nonempty (Wd k))
    (armStep : (k : ℕ) → A → Wb k → Option A) (bdStep : (j : ℕ) → A → Wd j → Option A) :
    SeqSpec where
  σ := A
  ω k := if k < nB then Wb k else Wd (k - nB)
  step k a w := if h : k < nB then armStep k a (cast (if_pos h) w)
    else bdStep (k - nB) a (cast (if_neg h) w)
  len := nB + nBd
  inh k := by
    by_cases h : k < nB
    · rw [if_pos h]; exact inhB k
    · rw [if_neg h]; exact inhD _

/-! ## 4. The K3 → K6 handover -/

/-- **The K3 → K6 handover at K6's entry block `k₆`** over a block-level whole run `Q`.
`recOf : Q.σ → R` reads the record (`S` on `lane/head`); `FromK3Lay6 : R → Prop` is
`K6Hear.FromK3Lay6 p L lt lPd` (seat `∃ g, Head.given p L s = .ok g` and `Room6 lt lPd (L.ledger s)`),
a parameter here because `lane/head` is not on this branch. `ℓ3`, `ℓ6`: K3's lens (local state `TS`)
and K6's (`ChainCarry × S`). -/
structure Handover (Q L3 L6 : SeqSpec) (R : Type) where
  ℓ3 : Lens Q L3
  ℓ6 : Lens Q L6
  recOf : Q.σ → R
  FromK3Lay6 : R → Prop
  k₆ : ℕ
  /-- K3's span ends where K6's starts -/
  k3_end : ℓ3.hi = k₆
  k6_start : ℓ6.lo = k₆

/-- **The `PosInv` K6 needs**: at its entry block only. -/
def Handover.PosInv {Q L3 L6 : SeqSpec} {R : Type} (h : Handover Q L3 L6 R) (k : ℕ) (s : Q.σ) :
    Prop :=
  k = h.k₆ → h.FromK3Lay6 (h.recOf s)

/-- **What K3's layer step owes K6 (4.7).** The record `R` is part of K3's local state
(`rec3 : L3.σ → R`; premise (c): K3-lay writes the seat and the ledger, so `recOf` factors through
`ℓ3.get`, field `hrec`). The owed fact is a **K3 exit conjunct**: every local K3 segment over its whole
span `lpos lo … lpos hi` from a K3-entry local state ends in a record with `FromK3Lay6`
(`seat : ∃ g, given … = .ok g`, `room : Room6 lt lPd (ledger)`). It is premise (b) for K6
(an earlier chunk's guarantee) and must be proved by K3-lay from its circuit checks (a):
the lay of the lookup points (seat) and the ledger room check (`Room6`). Not proved here:
no K3-lay chunk exists on `lane/lookup` or `lane/head` yet. -/
structure K3LayOwes {Q L3 L6 : SeqSpec} {R : Type} (h : Handover Q L3 L6 R) (Entry3 : L3.σ → Prop)
    where
  rec3 : L3.σ → R
  hrec : ∀ s, h.recOf s = rec3 (h.ℓ3.get s)
  owes : ∀ t t', Entry3 t → L3.Segment (h.ℓ3.lpos h.ℓ3.lo) (h.ℓ3.lpos h.k₆) t t' →
    h.FromK3Lay6 (rec3 t')

/-- **The handover through the lens.** A local K3 segment over its span, lifted by the lens law,
is a whole-run segment `lo … k₆` ending in `put s t'`, and that state has K6's `PosInv` at `k₆`.

**⚠️ TRAP: do NOT use this to wire `K3LayOwes` to K6's `PosInv`** (lead-2's ruling, 15 Nov 2026;
`docs/obligations.md`, row "`Handover.posInv_of_owes` is a TRAP"). The theorem is correct for any
`L3` that carries the chain. But at the K3 instantiation `L3 = layQ` (record only, no chain) its
`h.ℓ3.law` can never be met: the chain sits in the frame, `frame_put` keeps it fixed, and K3's
positions are rounds, which advance it. So a `Handover` at `L3 = layQ` that this theorem could take
cannot be built. It type-checks and carries an audit line, and that is exactly why it is a trap.
**Nothing uses it.** The live route is `Handover.posInv_of_bnd` → `Handover.posInv_of_liftB`
(`Contract/LaneBnd.lean`), which does not use the law. Do not delete it (ruled): the warning is the
remedy. -/
theorem Handover.posInv_of_owes {Q L3 L6 : SeqSpec} {R : Type} (h : Handover Q L3 L6 R)
    {Entry3 : L3.σ → Prop} (ho : K3LayOwes h Entry3) (hlo : h.ℓ3.lo ≤ h.k₆)
    {s : Q.σ} {t' : L3.σ} (he : Entry3 (h.ℓ3.get s))
    (hseg : L3.Segment (h.ℓ3.lpos h.ℓ3.lo) (h.ℓ3.lpos h.k₆) (h.ℓ3.get s) t') :
    Q.Segment h.ℓ3.lo h.k₆ s (h.ℓ3.put s t') ∧ h.PosInv h.k₆ (h.ℓ3.put s t') := by
  refine ⟨h.ℓ3.law _ _ s t' le_rfl hlo (h.k3_end ▸ le_rfl) hseg, fun _ => ?_⟩
  rw [ho.hrec, h.ℓ3.get_put _ _ _ _ hseg]
  exact ho.owes _ _ he hseg

/-- **K3's exit cut with the owed conjunct** (local): K3-C's exit `Bout` and `FromK3Lay6` of the record. -/
def K3LayOwes.exitB {Q L3 L6 : SeqSpec} {R : Type} {h : Handover Q L3 L6 R} {Entry3 : L3.σ → Prop}
    (ho : K3LayOwes h Entry3) (Bout : DigPred nP nO L3) : DigPred nP nO L3 :=
  fun pub d t => Bout pub d t ∧ h.FromK3Lay6 (ho.rec3 t)

/-- **K6's entry is discharged from the lifted K3 exit cut.** Any whole-run state in
`liftB ℓ3 … (exitB Bout)` (the frame-lifted K3 exit) has K6's `PosInv` at `k₆`; so a K6 duty whose
entry is `BlockCut k₆` gets `FromK3Lay6` with no `RecOpen6.lay`. -/
theorem Handover.posInv_of_liftB {Q L3 L6 : SeqSpec} {R : Type} (h : Handover Q L3 L6 R)
    {Entry3 : L3.σ → Prop} (ho : K3LayOwes h Entry3) (fh : h.ℓ3.Fr → ByteArray) (W : Wrap)
    (Bout : DigPred nP nO L3) {pub : PubIn nP nO (F P)} {d : Digest32 (F P)} {s : Q.σ}
    (hs : liftB h.ℓ3 fh W (ho.exitB Bout) pub d s) : h.PosInv h.k₆ s := by
  obtain ⟨_, _, _, hF⟩ := hs
  intro _; rw [ho.hrec]; exact hF

end FlashVerify.Contract.Join
