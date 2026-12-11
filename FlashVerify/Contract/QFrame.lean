import FlashVerify.Contract.Q

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The run-level boundary frame over `Q` (`qB`; Front run stack, rulings 140, 166)

`Q` (`Q.lean`) is the run's one `SeqSpec`; `ArmCut.armB` is a frame of ONE chain. `mainB`'s join
table (`MeetsSpans.lean`, ruling 166) needs **one** `BFrame` over `Q` for its one duty per position
`k … k + 1`: the block duties (~~each a chain duty lifted by `liftChain`~~ STRUCK, ruling 213: nothing produces
`liftChain`'s `hwrap` wrappers; a block duty is `ChainSeq.blockDutyPlaced` built directly over `Q` with this frame,
`Contract/QBlock.lean`; framed-chunk lanes use `Duty.ofFramedConvQ`) and the six boundary duties
`tc12, tc23, tl, lb, c12, c23` (owner of record: this seat; builder: Composition (2)). This file is
that frame.

**The cut at index `k`** is the state before step `k`. By `Layout`'s order:

| `k` | phase of the state | `qCut D k` |
|---|---|---|
| `0` | before `front` | `D.front` |
| `1 … tc12` | key chain 1 (local `k - 1`; `tc12` is its end, local `t₁`) | `cutQ (lensKey .one) …` |
| `tc12 + 1 … tc23` | key chain 2 | `cutQ (lensKey .two) …` |
| `tc23 + 1 … tl` | key chain 3 | `cutQ (lensKey .three) …` |
| `tl + 1 … lE` | the link chain | `cutQ lensLink …` |
| `lb = lE + 1` | still the link chain's end (`lE` is a refusing identity) | link at local `l` |
| `lb + 1 … c12` | proof chain 1 | `cutQ (lensProof .one) …` |
| `c12 + 1 … c23` | proof chain 2 | `cutQ (lensProof .two) …` |
| `c23 + 1 … fin` | proof chain 3 | `cutQ (lensProof .three) …` |
| `total = fin + 1` | still chain 3's end (`fin` is a refusing identity) | chain 3 at local `b₃` |

So a boundary duty at `k ∈ {tc12, tc23, tl, lb, c12, c23}` reads the previous chain's END cut and
writes the next chain's START cut (`qB_bnd_*` below give both sides). Each chain's local frame is a
parameter (`D.BB c` etc.); for the proof chains it is `ArmCut.armB C K lab F.… Keep Init`, whose cut
`ChainCut.At` includes `RunCtxH.Holds E ctx`: so **the boundary chunk that starts a chain writes the
context's handle cells**, and what that context must be is the RISK-3 table of
`docs/lane-notes/front-run-stack.md` (a class (a) check in that chunk).

**`cutQ` carries no phase conjunct** (unlike `JoinB.liftQ`): `LiftQData.hout` gets no phase at the
exit, so a frame whose cut demanded the phase could not be met there. The phase comes from `Bnd`'s
facts instead (`phaseFacts`, as `Q.lean` §4 says): `hin_of_cut` asks for it from `Fq.Inv k`.

**Parameters, by provenance.** `W` (the wrapper's digest shape), the seven `fh` (frame handles) and
`front` are public encodings/definitions; the seven local frames are each chain's own frame. None
is per-proof data. **Not done here:** the run-level `Keep` and `Init` (parameters), the `Facts`
family (phase facts plus the chains' lifted facts, `Facts.sum`), and `front_exported`'s use.
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred Wrap)
open FlashVerify.Contract.JoinB (BFrame Facts Bnd QLens liftQ)

/-! ## 1. A local cut on the whole run, without the phase -/

section CutQ

variable {nP nO : ℕ} {Q' L : SeqSpec}

/-- **A chain's cut predicate on the whole run** (`JoinB.liftQ` without `ℓ.Ph`): the run digest
wraps a local digest under the frame's handle, and that local digest is the chain's cut at the
lens's view of the state. -/
def cutQ (ℓ : QLens Q' L) (fh : ℓ.Fr → ByteArray) (W : Wrap) (B : DigPred nP nO L) :
    DigPred nP nO Q' :=
  fun pub d s => ∃ di, W d di (fh (ℓ.frame s)) ∧ B pub di (ℓ.get s)

theorem liftQ_iff_cutQ {ℓ : QLens Q' L} {fh : ℓ.Fr → ByteArray} {W : Wrap} {B : DigPred nP nO L}
    {pub : PubIn nP nO (F P)} {d : Digest32 (F P)} {s : Q'.σ} :
    liftQ ℓ fh W B pub d s ↔ ℓ.Ph s ∧ cutQ ℓ fh W B pub d s :=
  Iff.rfl

/-- **`LiftQData.hin` from a cut equation**: if the run frame's cut at `k` is the chain's cut at
`kl` (a `qB_*` lemma), the run facts give the phase and the chain's facts, and the run keeper the
chain's keeper, then the whole entry record unwraps to the local one with the phase. No collision
exit is needed. -/
theorem hin_of_cut {ℓ : QLens Q' L} {fh : ℓ.Fr → ByteArray} {W : Wrap}
    {Bq : BFrame nP nO Q'} {Fq : Facts Q'} {Bl : BFrame nP nO L} {Fl : Facts L} {k kl : ℕ}
    (hcut : Bq.ArmCut k = cutQ ℓ fh W (Bl.ArmCut kl))
    (hph : ∀ s, Fq.Inv k s → ℓ.Ph s)
    (hinv : ∀ s, Fq.Inv k s → Fl.Inv kl (ℓ.get s))
    (hkeep : ∀ s, Bq.Keep s → Bl.Keep (ℓ.get s)) :
    ∀ pub d s, Bnd Bq Fq k pub d s → liftQ ℓ fh W (Bnd Bl Fl kl) pub d s ∨ Blake2bCollision := by
  intro pub d s ⟨hA, hI, hK⟩
  rw [hcut] at hA
  obtain ⟨di, hW, hB⟩ := hA
  exact Or.inl ⟨hph s hI, di, hW, hB, hinv s hI, hkeep s hK⟩

/-- **`LiftQData.hout` from a cut equation**: if the run frame's cut at `k'` is the chain's cut at
`kl'`, the local exit cut under the wrapped handle is the run's exit cut. No collision exit. -/
theorem hout_of_cut {ℓ : QLens Q' L} {fh : ℓ.Fr → ByteArray} {W : Wrap}
    {Bq : BFrame nP nO Q'} {Bl : BFrame nP nO L} {k' kl' : ℕ}
    (hcut : Bq.ArmCut k' = cutQ ℓ fh W (Bl.ArmCut kl')) :
    ∀ pub d s di, W d di (fh (ℓ.frame s)) → Bl.ArmCut kl' pub di (ℓ.get s) →
      Bq.ArmCut k' pub d s ∨ Blake2bCollision := by
  intro pub d s di hW hB
  rw [hcut]
  exact Or.inl ⟨di, hW, hB⟩

end CutQ

/-! ## 2. The frame's data and the cut at each index -/

noncomputable section QFrame

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

variable (nP nO y BW inhB St) in
/-- **The data of the run frame**: the wrapper's digest shape, the cut before `front`, and for each
of the seven chains its local frame and the handle over its lens's frame. -/
structure QFrameData where
  /-- the wrapper's digest shape (one for the whole run) -/
  W : Wrap
  /-- the cut before `front` (index `0`) -/
  front : DigPred nP nO (Q y BW inhB St)
  /-- the key chains' local frames and frame handles -/
  BT : (c : Ch) → BFrame nP nO (St.C.LT c)
  fhT : (c : Ch) → (lensKey (y := y) (inhB := inhB) (St := St) c).Fr → ByteArray
  /-- the link chain's -/
  BL : BFrame nP nO St.C.LL
  fhL : (lensLink (y := y) (inhB := inhB) (St := St)).Fr → ByteArray
  /-- the proof chains' -/
  BB : (c : Ch) → BFrame nP nO (St.C.LB c)
  fhB : (c : Ch) → (lensProof (y := y) (inhB := inhB) (St := St) c).Fr → ByteArray
  /-- the run's chain-wide conjuncts and start states -/
  Keep : RunSt → Prop
  Init : PubIn nP nO (F P) → RunSt → Prop

namespace QFrameData

variable (D : QFrameData nP nO y BW inhB St)

/-- Key chain `c`'s cut at local index `i`, on the run. -/
def cT (c : Ch) (i : ℕ) : DigPred nP nO (Q y BW inhB St) :=
  cutQ (lensKey c) (D.fhT c) D.W ((D.BT c).ArmCut i)

/-- The link chain's cut at local index `i`, on the run. -/
def cL (i : ℕ) : DigPred nP nO (Q y BW inhB St) :=
  cutQ lensLink D.fhL D.W (D.BL.ArmCut i)

/-- Proof chain `c`'s cut at local index `i`, on the run. -/
def cB (c : Ch) (i : ℕ) : DigPred nP nO (Q y BW inhB St) :=
  cutQ (lensProof c) (D.fhB c) D.W ((D.BB c).ArmCut i)

/-- **The run's cut at index `k`** (the table in the module doc). -/
def qCut (k : ℕ) : DigPred nP nO (Q y BW inhB St) :=
  if k = 0 then D.front
  else if k ≤ y.tc12 then D.cT .one (k - 1)
  else if k ≤ y.tc23 then D.cT .two (k - (y.tc12 + 1))
  else if k ≤ y.tl then D.cT .three (k - (y.tc23 + 1))
  else if k ≤ y.lb then D.cL (min (k - (y.tl + 1)) y.l)
  else if k ≤ y.c12 then D.cB .one (k - (y.lb + 1))
  else if k ≤ y.c23 then D.cB .two (k - (y.c12 + 1))
  else D.cB .three (min (k - (y.c23 + 1)) y.b₃)

/-- **The run-level boundary frame over `Q`.** -/
def qB : BFrame nP nO (Q y BW inhB St) where
  ArmCut := D.qCut
  Keep := D.Keep
  Init := D.Init

theorem qB_armCut (k : ℕ) : D.qB.ArmCut k = D.qCut k := rfl

/-! ### The cut in each region (stated at the lens's local index) -/

theorem qCut_front : D.qCut 0 = D.front := by
  unfold qCut
  rw [if_pos rfl]

theorem qCut_keyOne {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ y.tc12) :
    D.qCut k = D.cT .one ((lensKey (y := y) (inhB := inhB) (St := St) .one).lpos k) := by
  unfold qCut
  rw [if_neg (show ¬ (k = 0) by omega), if_pos h2]
  rfl

theorem qCut_keyTwo {k : ℕ} (h1 : y.tc12 + 1 ≤ k) (h2 : k ≤ y.tc23) :
    D.qCut k = D.cT .two ((lensKey (y := y) (inhB := inhB) (St := St) .two).lpos k) := by
  have ho := y.boundary_order
  unfold qCut
  rw [if_neg (show ¬ (k = 0) by omega), if_neg (show ¬ (k ≤ y.tc12) by omega), if_pos h2]
  rfl

theorem qCut_keyThree {k : ℕ} (h1 : y.tc23 + 1 ≤ k) (h2 : k ≤ y.tl) :
    D.qCut k = D.cT .three ((lensKey (y := y) (inhB := inhB) (St := St) .three).lpos k) := by
  have ho := y.boundary_order
  unfold qCut
  rw [if_neg (show ¬ (k = 0) by omega), if_neg (show ¬ (k ≤ y.tc12) by omega),
    if_neg (show ¬ (k ≤ y.tc23) by omega), if_pos h2]
  rfl

theorem qCut_link {k : ℕ} (h1 : y.tl + 1 ≤ k) (h2 : k ≤ y.lE) :
    D.qCut k = D.cL ((lensLink (y := y) (inhB := inhB) (St := St)).lpos k) := by
  have ho := y.boundary_order
  have hl : k - (y.tl + 1) ≤ y.l := by simp only [Layout.lE] at h2; omega
  unfold qCut
  rw [if_neg (show ¬ (k = 0) by omega), if_neg (show ¬ (k ≤ y.tc12) by omega),
    if_neg (show ¬ (k ≤ y.tc23) by omega), if_neg (show ¬ (k ≤ y.tl) by omega),
    if_pos (show k ≤ y.lb by omega), Nat.min_eq_left hl]
  rfl

/-- At `lb` the state is still the link chain's end (`lE` is a refusing identity). -/
theorem qCut_lb : D.qCut y.lb = D.cL y.l := by
  have ho := y.boundary_order
  have hl : y.lb - (y.tl + 1) = y.l + 1 := by simp only [Layout.lb, Layout.lE]; omega
  unfold qCut
  rw [if_neg (show ¬ (y.lb = 0) by omega), if_neg (show ¬ (y.lb ≤ y.tc12) by omega),
    if_neg (show ¬ (y.lb ≤ y.tc23) by omega), if_neg (show ¬ (y.lb ≤ y.tl) by omega),
    if_pos le_rfl, hl, Nat.min_eq_right (Nat.le_succ _)]

theorem qCut_proofOne {k : ℕ} (h1 : y.lb + 1 ≤ k) (h2 : k ≤ y.c12) :
    D.qCut k = D.cB .one ((lensProof (y := y) (inhB := inhB) (St := St) .one).lpos k) := by
  have ho := y.boundary_order
  unfold qCut
  rw [if_neg (show ¬ (k = 0) by omega), if_neg (show ¬ (k ≤ y.tc12) by omega),
    if_neg (show ¬ (k ≤ y.tc23) by omega), if_neg (show ¬ (k ≤ y.tl) by omega),
    if_neg (show ¬ (k ≤ y.lb) by omega), if_pos h2]
  rfl

theorem qCut_proofTwo {k : ℕ} (h1 : y.c12 + 1 ≤ k) (h2 : k ≤ y.c23) :
    D.qCut k = D.cB .two ((lensProof (y := y) (inhB := inhB) (St := St) .two).lpos k) := by
  have ho := y.boundary_order
  unfold qCut
  rw [if_neg (show ¬ (k = 0) by omega), if_neg (show ¬ (k ≤ y.tc12) by omega),
    if_neg (show ¬ (k ≤ y.tc23) by omega), if_neg (show ¬ (k ≤ y.tl) by omega),
    if_neg (show ¬ (k ≤ y.lb) by omega), if_neg (show ¬ (k ≤ y.c12) by omega), if_pos h2]
  rfl

theorem qCut_proofThree {k : ℕ} (h1 : y.c23 + 1 ≤ k) (h2 : k ≤ y.fin) :
    D.qCut k = D.cB .three ((lensProof (y := y) (inhB := inhB) (St := St) .three).lpos k) := by
  have ho := y.boundary_order
  have hl : k - (y.c23 + 1) ≤ y.b₃ := by simp only [Layout.fin] at h2; omega
  unfold qCut
  rw [if_neg (show ¬ (k = 0) by omega), if_neg (show ¬ (k ≤ y.tc12) by omega),
    if_neg (show ¬ (k ≤ y.tc23) by omega), if_neg (show ¬ (k ≤ y.tl) by omega),
    if_neg (show ¬ (k ≤ y.lb) by omega), if_neg (show ¬ (k ≤ y.c12) by omega),
    if_neg (show ¬ (k ≤ y.c23) by omega), Nat.min_eq_left hl]
  rfl

/-- At `total` the state is still chain 3's end (`fin` is a refusing identity). -/
theorem qCut_total : D.qCut y.total = D.cB .three y.b₃ := by
  have ho := y.boundary_order
  have hl : y.total - (y.c23 + 1) = y.b₃ + 1 := by simp only [Layout.total, Layout.fin]; omega
  unfold qCut
  rw [if_neg (show ¬ (y.total = 0) by omega), if_neg (show ¬ (y.total ≤ y.tc12) by omega),
    if_neg (show ¬ (y.total ≤ y.tc23) by omega), if_neg (show ¬ (y.total ≤ y.tl) by omega),
    if_neg (show ¬ (y.total ≤ y.lb) by omega), if_neg (show ¬ (y.total ≤ y.c12) by omega),
    if_neg (show ¬ (y.total ≤ y.c23) by omega), hl, Nat.min_eq_right (Nat.le_succ _)]

/-! ### The two sides of each boundary duty (ruling 166's six positions)

A boundary duty at `k` spans `k … k + 1`: its entry is the run cut at `k` (the previous chain's END,
local index = that chain's block count), its exit the run cut at `k + 1` (the next chain's START,
local index `0`). -/

theorem qB_bnd_tc12 :
    D.qB.ArmCut y.tc12 = D.cT .one y.t₁ ∧ D.qB.ArmCut (y.tc12 + 1) = D.cT .two 0 := by
  have ho := y.boundary_order
  refine ⟨?_, ?_⟩
  · rw [qB_armCut, D.qCut_keyOne (by omega) le_rfl]
    show D.cT .one (y.tc12 - 1) = _
    simp only [Layout.tc12, Nat.add_sub_cancel_left]
  · rw [qB_armCut, D.qCut_keyTwo le_rfl (by omega)]
    show D.cT .two (y.tc12 + 1 - (y.tc12 + 1)) = _
    rw [Nat.sub_self]

theorem qB_bnd_tc23 :
    D.qB.ArmCut y.tc23 = D.cT .two y.t₂ ∧ D.qB.ArmCut (y.tc23 + 1) = D.cT .three 0 := by
  have ho := y.boundary_order
  refine ⟨?_, ?_⟩
  · rw [qB_armCut, D.qCut_keyTwo (by omega) le_rfl]
    show D.cT .two (y.tc23 - (y.tc12 + 1)) = _
    congr 1
    simp only [Layout.tc23]; omega
  · rw [qB_armCut, D.qCut_keyThree le_rfl (by omega)]
    show D.cT .three (y.tc23 + 1 - (y.tc23 + 1)) = _
    rw [Nat.sub_self]

theorem qB_bnd_tl :
    D.qB.ArmCut y.tl = D.cT .three y.t₃ ∧ D.qB.ArmCut (y.tl + 1) = D.cL 0 := by
  have ho := y.boundary_order
  refine ⟨?_, ?_⟩
  · rw [qB_armCut, D.qCut_keyThree (by omega) le_rfl]
    show D.cT .three (y.tl - (y.tc23 + 1)) = _
    congr 1
    simp only [Layout.tl]; omega
  · rw [qB_armCut, D.qCut_link le_rfl (by omega)]
    show D.cL (y.tl + 1 - (y.tl + 1)) = _
    rw [Nat.sub_self]

theorem qB_bnd_lb :
    D.qB.ArmCut y.lb = D.cL y.l ∧ D.qB.ArmCut (y.lb + 1) = D.cB .one 0 := by
  have ho := y.boundary_order
  refine ⟨D.qCut_lb, ?_⟩
  rw [qB_armCut, D.qCut_proofOne le_rfl (by omega)]
  show D.cB .one (y.lb + 1 - (y.lb + 1)) = _
  rw [Nat.sub_self]

theorem qB_bnd_c12 :
    D.qB.ArmCut y.c12 = D.cB .one y.b₁ ∧ D.qB.ArmCut (y.c12 + 1) = D.cB .two 0 := by
  have ho := y.boundary_order
  refine ⟨?_, ?_⟩
  · rw [qB_armCut, D.qCut_proofOne (by omega) le_rfl]
    show D.cB .one (y.c12 - (y.lb + 1)) = _
    congr 1
    simp only [Layout.c12]; omega
  · rw [qB_armCut, D.qCut_proofTwo le_rfl (by omega)]
    show D.cB .two (y.c12 + 1 - (y.c12 + 1)) = _
    rw [Nat.sub_self]

theorem qB_bnd_c23 :
    D.qB.ArmCut y.c23 = D.cB .two y.b₂ ∧ D.qB.ArmCut (y.c23 + 1) = D.cB .three 0 := by
  have ho := y.boundary_order
  refine ⟨?_, ?_⟩
  · rw [qB_armCut, D.qCut_proofTwo (by omega) le_rfl]
    show D.cB .two (y.c23 - (y.c12 + 1)) = _
    congr 1
    simp only [Layout.c23]; omega
  · rw [qB_armCut, D.qCut_proofThree le_rfl (by omega)]
    show D.cB .three (y.c23 + 1 - (y.c23 + 1)) = _
    rw [Nat.sub_self]

/-- The two refusing identities: `lE` keeps the link chain's end cut, `fin` chain 3's. -/
theorem qB_id_lE : D.qB.ArmCut y.lE = D.cL y.l ∧ D.qB.ArmCut (y.lE + 1) = D.cL y.l := by
  have ho := y.boundary_order
  refine ⟨?_, D.qCut_lb⟩
  rw [qB_armCut, D.qCut_link (by omega) le_rfl]
  show D.cL (y.lE - (y.tl + 1)) = _
  congr 1
  simp only [Layout.lE]; omega

theorem qB_id_fin :
    D.qB.ArmCut y.fin = D.cB .three y.b₃ ∧ D.qB.ArmCut (y.fin + 1) = D.cB .three y.b₃ := by
  have ho := y.boundary_order
  refine ⟨?_, D.qCut_total⟩
  rw [qB_armCut, D.qCut_proofThree (by omega) le_rfl]
  show D.cB .three (y.fin - (y.c23 + 1)) = _
  congr 1
  simp only [Layout.fin]; omega

/-! ### A proof chain's block duty lifted onto `qB`: the two cut-shaped `LiftQData` fields -/

/-- `hout` for a proof-chain block duty ending at run index `k'` inside chain `c`'s cut span. -/
theorem hout_proof (c : Ch) {k' : ℕ}
    (hk : D.qB.ArmCut k' = D.cB c ((lensProof (y := y) (inhB := inhB) (St := St) c).lpos k')) :
    ∀ pub d s di, D.W d di (D.fhB c ((lensProof (y := y) (inhB := inhB) (St := St) c).frame s)) →
      (D.BB c).ArmCut ((lensProof (y := y) (inhB := inhB) (St := St) c).lpos k') pub di
        ((lensProof (y := y) (inhB := inhB) (St := St) c).get s) →
      D.qB.ArmCut k' pub d s ∨ Blake2bCollision :=
  hout_of_cut hk

end QFrameData

end QFrame

end FlashVerify.Front.RunSt
