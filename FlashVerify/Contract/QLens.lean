import FlashVerify.Contract.PosFact
import FlashVerify.Contract.LaneLens

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Phase-conditioned lenses into the block-level global run (4.4, task §6.4, §6.8, §6.9)

`Join.Lens` (`LaneLens.lean`) is a **total** lens: `get`, `frame`, `put` with `get_put`,
`frame_put`, `inj` and the segment law, all unconditional. A chain of the global run does **not**
have one. The whole state `RunSt` carries each arm as a *sum over phases* (`ArmB.pre | p1 | p2 |
p3`), and a chain's local state is one summand. For a sum there is no total lens:

* if `put s t` always writes the chain's constructor, then `frame (put s t) = frame s` forces
  `frame` to forget which constructor `s` was in, and then `inj` fails;
* if `put s t` is the identity outside that constructor, `get_put` fails.

(Proof sketch: `put s t` is always in the phase, so `frame (put s t) = frame s` makes `frame s`
the frame of an in-phase state; if `frame` also determined `s` out of phase it would determine
two different arm constructors from one value.)

So this file introduces `QLens Q L`, a lens whose only phase-conditioned law is
`put_get : Ph s → put s (get s) = s`, and which **derives** the segment law instead of
postulating it (`QLens.law`), from a step equation `step_eq` saying that the whole run's step at
the chain's positions *is* the chain's step read through the lens. `Ph` is supplied at each
position by `Bnd` as a position fact (`phaseFact`, `Q.lean`), so duties never see the partiality.

What is here:

1. `QLens`, `QLens.lpos_add`, `QLens.runFrom_lift`, `QLens.law` (the derived segment law).
2. `liftQ` (the phase-aware `Join.liftB`), `chunkFwd_liftQ` (the phase-aware
   `Join.chunkFwd_lift`), `LiftQData` and `Duty.liftQ` — the phase-aware twins of `LaneBnd.lean`'s
   `LiftData` / `Duty.lift`. The ONLY new obligation against `Duty.lift` is `Ph` at the entry,
   inside `hin`; everything downstream gets it from `ph_put`.
3. `posFact_lift` (§6.8): a position fact over the chain is one over the whole run.
4. `Duty.idStep` (§6.9): a `k → k + 1` one-chunk refusing duty for an identity position.

`Join.Lens.inj` is **not** available for these lenses (see above), so `Join.Lens.split` and
`Join.Lens.partRel_put` — the cell-level part split — do not apply to a chain of the global run.
A lane that needs the cell-level split must state it for the phase-restricted state itself.
-/

namespace FlashVerify.Contract.JoinB

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd Wrap CopiesHandle)

variable {nP nO : ℕ} {Q L : SeqSpec}

/-! ## 1. The phase-conditioned lens -/

/-- **A phase-conditioned lens** of the chain `L` into the whole run `Q`.

* `Ph s`: the whole state is in this chain's phase (its arm is in the chain's constructor).
* `get`/`put`/`frame`: as for `Join.Lens`, with `get` junk and `frame` lossy outside `Ph`.
* `lpos k`: the chain's local index of whole position `k`; `lo … hi` the chain's whole span.
* `wit`: a local witness family as a whole-run one (for `chainSeq` every local witness type is
  `BlockWit`, so this is a plain reindexing).
* `step_eq`: **the whole step at a chain position is the chain's step through the lens.** This is
  how `Q.lean` builds `Q`, and it makes the segment law a theorem (`QLens.law`) instead of a
  field.

`put_get` is the one law that needs `Ph`; everything else is unconditional. -/
structure QLens (Q L : SeqSpec) where
  /-- the chain's phase -/
  Ph : Q.σ → Prop
  get : Q.σ → L.σ
  Fr : Type
  frame : Q.σ → Fr
  put : Q.σ → L.σ → Q.σ
  /-- the chain's local index of a whole position -/
  lpos : ℕ → ℕ
  /-- the chain's whole span -/
  lo : ℕ
  hi : ℕ
  get_put : ∀ s t, get (put s t) = t
  frame_put : ∀ s t, frame (put s t) = frame s
  put_put : ∀ s t t', put (put s t) t' = put s t'
  /-- the only phase-conditioned law -/
  put_get : ∀ s, Ph s → put s (get s) = s
  ph_put : ∀ s t, Ph (put s t)
  lpos_succ : ∀ k, lo ≤ k → k < hi → lpos (k + 1) = lpos k + 1
  wit : (∀ j, L.ω j) → (∀ j, Q.ω j)
  step_eq : ∀ (k : ℕ) (s : Q.σ) (ws : ∀ j, L.ω j), lo ≤ k → k < hi → Ph s →
    Q.step k s (wit ws k) = (L.step (lpos k) (get s) (ws (lpos k))).map (put s)

namespace QLens

variable (ℓ : QLens Q L)

/-- `lpos` is `+ n` on the chain's span. -/
theorem lpos_add (ℓ : QLens Q L) : ∀ (n k : ℕ), ℓ.lo ≤ k → k + n ≤ ℓ.hi → ℓ.lpos (k + n) = ℓ.lpos k + n
  | 0, k, _, _ => by rw [Nat.add_zero, Nat.add_zero]
  | n + 1, k, hk, hn => by
    have h1 : ℓ.lpos (k + n) = ℓ.lpos k + n := lpos_add ℓ n k hk (by omega)
    have h2 : ℓ.lpos (k + n + 1) = ℓ.lpos (k + n) + 1 :=
      ℓ.lpos_succ (k + n) (by omega) (by omega)
    rw [show k + (n + 1) = k + n + 1 by omega, h2, h1]
    omega

/-- **The chain's run lifted to the whole run**, witness family and all: the same local witnesses,
reindexed by `wit`, carry the whole run from `s` to `put s t`. At `n = 0` this is `put_get`, the
one place the phase is needed. -/
theorem runFrom_lift (ℓ : QLens Q L) : ∀ (n p : ℕ) (s : Q.σ) (t : L.σ) (ws : ∀ j, L.ω j), ℓ.lo ≤ p →
    p + n ≤ ℓ.hi → ℓ.Ph s → L.runFrom ws (ℓ.lpos p) n (ℓ.get s) = some t →
    Q.runFrom (ℓ.wit ws) p n s = some (ℓ.put s t)
  | 0, p, s, t, ws, _, _, hPh, hr => by
    simp only [SeqSpec.runFrom, Option.some.injEq] at hr
    subst hr
    simp only [SeqSpec.runFrom, Option.some.injEq]
    exact (ℓ.put_get s hPh).symm
  | n + 1, p, s, t, ws, hlo, hhi, hPh, hr => by
    rw [show (n + 1) = n + 1 from rfl] at hr
    simp only [SeqSpec.runFrom] at hr
    rcases hst : L.step (ℓ.lpos p) (ℓ.get s) (ws (ℓ.lpos p)) with _ | u
    · rw [hst] at hr; simp only [Option.bind] at hr; exact absurd hr (by simp)
    · rw [hst] at hr
      simp only [Option.bind] at hr
      have hq : Q.step p s (ℓ.wit ws p) = some (ℓ.put s u) := by
        rw [ℓ.step_eq p s ws hlo (by omega) hPh, hst]; rfl
      have hIH := runFrom_lift ℓ n (p + 1) (ℓ.put s u) t ws (by omega) (by omega)
        (ℓ.ph_put s u) (by
          rw [ℓ.lpos_succ p hlo (by omega), ℓ.get_put]; exact hr)
      simp only [SeqSpec.runFrom, hq, Option.bind, hIH, ℓ.put_put]

/-- **The segment law** (`Join.Lens.law`, derived, under the phase at the entry). -/
theorem law (p p' : ℕ) (s : Q.σ) (t : L.σ) (hlo : ℓ.lo ≤ p) (hp : p ≤ p') (hhi : p' ≤ ℓ.hi)
    (hPh : ℓ.Ph s) (h : L.Segment (ℓ.lpos p) (ℓ.lpos p') (ℓ.get s) t) :
    Q.Segment p p' s (ℓ.put s t) := by
  obtain ⟨ws, hws⟩ := h
  refine ⟨ℓ.wit ws, ?_⟩
  have hl : ℓ.lpos p' = ℓ.lpos p + (p' - p) := by
    obtain ⟨d, hd⟩ : ∃ d, p' = p + d := ⟨p' - p, by omega⟩
    subst hd
    rw [Nat.add_sub_cancel_left]
    exact lpos_add ℓ d p hlo hhi
  rw [hl] at hws
  simp only [Nat.add_sub_cancel_left] at hws
  exact runFrom_lift ℓ (p' - p) p s t ws hlo (by omega) hPh hws

end QLens

/-! ## 2. Lifting a chain's duty -/

/-- **A local cut predicate as a whole-run one** (`Join.liftB`, plus the phase). -/
def liftQ (ℓ : QLens Q L) (fh : ℓ.Fr → ByteArray) (W : Wrap) (B : DigPred nP nO L) :
    DigPred nP nO Q :=
  fun pub d s => ℓ.Ph s ∧ ∃ di, W d di (fh (ℓ.frame s)) ∧ B pub di (ℓ.get s)

/-- **The frame lift** (`Join.chunkFwd_lift`, phase-aware): a local forward chunk at the chain's
positions, wrapped by a handle-copying circuit, is a whole-run forward chunk. -/
theorem chunkFwd_liftQ (ℓ : QLens Q L) (fh : ℓ.Fr → ByteArray) (W : Wrap)
    (Bin Bout : DigPred nP nO L) {p p' : ℕ} (hlo : ℓ.lo ≤ p) (hp : p ≤ p') (hhi : p' ≤ ℓ.hi)
    (c : ChunkPub nP nO (F P))
    (hw : CopiesHandle W (ChunkFwd Bin Bout (ℓ.lpos p) (ℓ.lpos p')) c) :
    ChunkFwd (liftQ ℓ fh W Bin) (liftQ ℓ fh W Bout) p p' c := by
  intro s ⟨hPh, di, hW, hB⟩
  rcases hw di _ hW with ⟨dO, hW', hin⟩ | hc
  · rcases hin (ℓ.get s) hB with ⟨t, hBt, hseg⟩ | hc
    · refine Or.inl ⟨ℓ.put s t, ⟨ℓ.ph_put s t, dO, ?_, ?_⟩, ℓ.law p p' s t hlo hp hhi hPh hseg⟩
      · rw [ℓ.frame_put]; exact hW'
      · rw [ℓ.get_put]; exact hBt
    · exact Or.inr hc
  · exact Or.inr hc

/-- **The arm layout of one chain** (`LaneBnd.LiftData`, phase-aware). The only new obligation is
inside `hin`: the whole entry record must give the chain's phase — that is what the position fact
`phaseFact` of `Q.lean` is for. -/
structure LiftQData (Bq : BFrame nP nO Q) (Fq : Facts Q) (k k' : ℕ) (ℓ : QLens Q L)
    {Bl : BFrame nP nO L} {Fl : Facts L} {kl kl' : ℕ} (D : Duty Bl Fl kl kl') where
  fh : ℓ.Fr → ByteArray
  W : Wrap
  wpos : ℕ → ℕ
  hwpos : ∀ i, i ≤ D.M → ℓ.lpos (wpos i) = D.posAt i
  wpos0 : wpos 0 = k
  wposM : wpos D.M = k'
  wmono : ∀ i j, i ≤ j → j ≤ D.M → wpos i ≤ wpos j
  hlo : ℓ.lo ≤ k
  hhi : k' ≤ ℓ.hi
  wrap : Fin D.M → Ensemble (F P) (ChunkPub nP nO)
  hwrap : ∀ (i : Fin D.M) (balance : Balance (F P)),
    (wrap i).Soundness balance (fun _ _ => True) (WrapsStmt W (D.ens i))
  /-- the whole entry record unwraps to the local one **and gives the phase** -/
  hin : ∀ pub d s, Bnd Bq Fq k pub d s → liftQ ℓ fh W (Bnd Bl Fl kl) pub d s ∨ Blake2bCollision
  hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) → Bl.ArmCut kl' pub di (ℓ.get s) →
    Bq.ArmCut k' pub d s ∨ Blake2bCollision
  keeps : ∀ s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → Bq.Keep s'

/-- **`Duty.liftQ`:** a chain's local duty, lifted through its phase-conditioned lens, is a duty on
the whole run (`LaneBnd.Duty.lift`, phase-aware). -/
def Duty.liftQ {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} {ℓ : QLens Q L}
    {Bl : BFrame nP nO L} {Fl : Facts L} {kl kl' : ℕ} (D : Duty Bl Fl kl kl')
    (X : LiftQData Bq Fq k k' ℓ D)
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → D.Out (ℓ.get s') →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty Bq Fq k k' where
  M := D.M
  hM := D.hM
  Mid j := JoinB.liftQ ℓ X.fh X.W (D.Mid j)
  Out s := D.Out (ℓ.get s)
  posAt := X.wpos
  pos0 := X.wpos0
  posM := X.wposM
  mono := X.wmono
  ens := X.wrap
  fwd i balance := fun c hts ha hst => by
    have hws := X.hwrap i balance c hts ha hst
    have hcop : CopiesHandle X.W (ChunkFwd (dcut Bl Fl kl kl' D.M D.Mid D.Out i.val)
        (dcut Bl Fl kl kl' D.M D.Mid D.Out (i.val + 1)) (ℓ.lpos (X.wpos i.val))
        (ℓ.lpos (X.wpos (i.val + 1)))) c := by
      intro di h hW
      rcases hws di h hW with ⟨dO, hW', bal, hts', hst'⟩ | hc
      · refine Or.inl ⟨dO, hW', ?_⟩
        rw [X.hwpos i.val (Nat.le_of_lt i.isLt), X.hwpos (i.val + 1) i.isLt]
        exact D.fwd i bal _ hts' trivial hst'
      · exact Or.inr hc
    have hk : k ≤ X.wpos i.val := by
      have := X.wmono 0 i.val (Nat.zero_le _) (Nat.le_of_lt i.isLt); rwa [X.wpos0] at this
    have hk' : X.wpos (i.val + 1) ≤ k' := by
      have := X.wmono (i.val + 1) D.M i.isLt le_rfl; rwa [X.wposM] at this
    have hl := chunkFwd_liftQ ℓ X.fh X.W _ _ (le_trans X.hlo hk)
      (X.wmono i.val (i.val + 1) (Nat.le_succ _) i.isLt) (le_trans hk' X.hhi) c hcop
    refine chunkFwd_monoC ?_ ?_ hl
    · intro pub d s hs
      by_cases h0 : i.val = 0
      · simp only [dcut, if_pos h0] at hs ⊢
        exact X.hin pub d s hs
      · have hM : i.val ≠ D.M := Nat.ne_of_lt i.isLt
        simp only [dcut, if_neg h0, if_neg hM] at hs ⊢
        exact Or.inl hs
    · intro pub d s hs
      have h0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
      by_cases hM : i.val + 1 = D.M
      · simp only [dcut, if_neg h0, if_pos hM] at hs ⊢
        obtain ⟨hPh, di, hW, hA, hO⟩ := hs
        rcases X.hout pub d s di hW hA with hA' | hc
        · exact Or.inl ⟨hA', hO⟩
        · exact Or.inr hc
      · simp only [dcut, if_neg h0, if_neg hM] at hs ⊢
        exact Or.inl hs
  keeps := X.keeps
  makes := makes

/-- The lifted duty's chunk `i` is the wrapper around the chain's chunk `i`. -/
theorem Duty.liftQ_ens {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} {ℓ : QLens Q L}
    {Bl : BFrame nP nO L} {Fl : Facts L} {kl kl' : ℕ} (D : Duty Bl Fl kl kl')
    (X : LiftQData Bq Fq k k' ℓ D) (makes) (i : Fin D.M) :
    (D.liftQ X makes).ens i = X.wrap i := rfl

/-! ## 3. `posFact_lift` (§6.8) -/

/-- **A position fact of the chain is one of the whole run** (§6.8): read the chain's state
through the lens. `made = used = k`, so the frame law stays vacuous and the lens needs no
further property. -/
def posFact_lift (ℓ : QLens Q L) (R : ℕ → L.σ → Prop) (k : ℕ) : Fact Q :=
  posFact (fun j s => R j (ℓ.get s)) k

@[simp] theorem posFact_lift_P (ℓ : QLens Q L) (R : ℕ → L.σ → Prop) (k : ℕ) (s : Q.σ) :
    (posFact_lift ℓ R k).P s ↔ R k (ℓ.get s) := Iff.rfl

@[simp] theorem posFact_lift_made (ℓ : QLens Q L) (R : ℕ → L.σ → Prop) (k : ℕ) :
    (posFact_lift ℓ R k).made = k := rfl

@[simp] theorem posFact_lift_used (ℓ : QLens Q L) (R : ℕ → L.σ → Prop) (k : ℕ) :
    (posFact_lift ℓ R k).used = k := rfl

/-- The whole-run family of a chain's position facts. -/
def Facts.posLift (ℓ : QLens Q L) (R : ℕ → L.σ → Prop) : Facts Q :=
  Facts.pos (fun j s => R j (ℓ.get s))

/-- Its invariant at `k` is exactly the chain's `R k` read through the lens. -/
theorem Facts.inv_posLift (ℓ : QLens Q L) (R : ℕ → L.σ → Prop) (k : ℕ) (s : Q.σ) :
    (Facts.posLift ℓ R).Inv k s ↔ R k (ℓ.get s) := Facts.inv_pos

/-! ## 4. `Duty.idStep` (§6.9) -/

variable (B : BFrame nP nO Q) (Fs : Facts Q)

/-- **The one-chunk duty of an identity position** `k → k + 1` (§6.9; `Duty.zeroStep` is `k = k`
only and does not cover `fin` / `lE`). The step refuses but does not change the state (`hid`), so
`keeps` is `keeps_of_idStep`; `makes` is **not** free — a fact made at `k + 1` must be proved of
the entry state, which is `hmk`. -/
def Duty.idStep {k : ℕ} (Out : Q.σ → Prop) (e : Ensemble (F P) (ChunkPub nP nO))
    (hid : ∀ s s', Q.Segment k (k + 1) s s' → s' = s)
    (fwd : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)))
    (hmk : ∀ (i : Fs.ι) (s : Q.σ), Fs.Inv k s → B.Keep s → Out s → k < (Fs.fact i).made →
      (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s) :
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
  keeps := keeps_of_idStep hid
  makes := by
    intro i s s' hI hK hseg hO hlt hle hu
    rw [hid s s' hseg] at hO ⊢
    exact hmk i s hI hK hO hlt hle hu

/-- **An identity position's step**: a refusing step that never changes the state (`lE`, `fin`)
gives the `hid` of `Duty.idStep`. -/
theorem idStep_of_refuse {k : ℕ} (h : ∀ (s : Q.σ) (w : Q.ω k),
    Q.step k s w = some s ∨ Q.step k s w = none) :
    ∀ s s', Q.Segment k (k + 1) s s' → s' = s := by
  rintro s s' ⟨ws, hws⟩
  simp only [Nat.add_sub_cancel_left, SeqSpec.runFrom] at hws
  rcases h s (ws k) with hk | hk
  · rw [hk] at hws
    simp only [Option.bind, Option.some.injEq] at hws
    exact hws.symm
  · rw [hk] at hws
    simp only [Option.bind] at hws
    exact absurd hws (by simp)

end FlashVerify.Contract.JoinB
