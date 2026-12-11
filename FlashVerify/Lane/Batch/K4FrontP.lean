import FlashVerify.Lane.Batch.ClaimPlanShape
import Johnson.Desc.First.K4.Returns.RunShape
import Johnson.Desc.ProofFile.Honest.K3.Shape.ClaimRuns

/-!
# K4-front's plan premise `P` as two (a) checks on the stored constant

Design: `docs/lane-notes/k4-skel-design.md` §5 (supersedes §4), `docs/lane-notes/k4-skel-bc-cut.md`.

K4-front's skeleton law holds only under two stable facts about the PLAN (`plan s = chainSh s`):
the ledger is sized (`vp.size = mf.size = gotF.size = ns`, upstream `sizedB` on the ledger's
shape) and every degree of the K4 owner's two sumchecks (`ow.H.tV.p`, `ow.H.fo.leaves`) is at
least 1. The run never checks either, so `SkelLaw` is false as specified; Batch carries them as the
plan premise `P` of `ClaimSplit.SkelLawP`.

* **The two checks** (`sizedCk`, `degCk`): Bool tests on a `ChainSh`, decided by chunk C's circuit
  on the stored constant `pl₀` (the shape at the claim point, `ClaimPlanShape.claimPoint_shape`).
  0 witness cells, 0 compressions: `pl₀` is plan data. `FrontPCk pl₀` bundles them.
* **`P`** (`FrontP`): the two checks hold. `frontP_of_ck` turns the (a) checks into `P pl₀`;
  `FrontP.sized`, `FrontP.degV`, `FrontP.degL` are what Layers reads off `P (chainSh s)` for
  `open_of_B` (with the run's own tests).
* **`hpres`**: every run on shapes the K4-front order names keeps `P`: K3's `objectsG` (sets only
  `owed`), `guestsG` (identity), K4's `k4RunG (frontG …)` (its own `openB` tests give the sizes
  behind `fillB`; `own` is untouched); also `backG`. `frontOrderG_keeps` is the order-level form.
* **`skeleton_of_storedP`**: `ClaimPlanShape.skeleton_of_stored` with `SkelLawP`, `P` discharged
  by `FrontPCk pl₀`.
-/

-- STATUS (13 Nov): UNCHECKED. No Lean check of this file has completed: a local scratch check
-- (sections 1-2 only, SkRun inlined) printed nothing, not even for a deliberately false `example`,
-- so it did not run; build server job chk-batch-20261113-122831-54402 queued, no result. See
-- docs/lane-notes/k4front-p-state.md. No `sorry` written; every proof below is unverified.

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K4FrontP

open VerifiableInference.Desc (Block claimsInBy Claim)
open VerifiableInference.Desc.First.Shape (ChainSh chainSh LedSh OwnSh PscSh AffSh ClaimSh
  sizedB freeB fillB takenSh openB paidB)
open OnBytes.Desc.First.K4.Rt (filledBy frontG backG k4RunG)
open FlashVerify.Lane.Batch.ClaimSplit (Skel skel SkRun SkelLawP skelIn skeleton_of_planP_in)

/-! ## 1. The two checks and `P` -/

/-- Every degree of a sumcheck's shape is at least 1. -/
def degOkB (p : PscSh) : Bool := p.degrees.all fun d => decide (1 ≤ d)

/-- Both K4 owner sumchecks (`H.tV.p`, `H.fo.leaves`) have all degrees at least 1. -/
def ownDegB (ow : OwnSh) : Bool := degOkB ow.H.tV.p && degOkB ow.H.fo.leaves

/-- **Check 1 ((a), chunk C, on the stored constant): the ledger is sized**
(`vp.size = mf.size = gotF.size = ns`, upstream `sizedB`), where a ledger is laid. -/
def sizedCk (pl : ChainSh) : Bool := pl.led.all sizedB

/-- **Check 2 ((a), chunk C, on the stored constant): the K4 owner's degrees are at least 1**,
where an owner is laid. -/
def degCk (pl : ChainSh) : Bool := pl.own.all ownDegB

/-- Chunk C's two (a) checks on the stored constant `pl₀`. -/
structure FrontPCk (pl₀ : ChainSh) : Prop where
  sized : sizedCk pl₀ = true
  deg : degCk pl₀ = true

/-- **K4-front's plan premise `P`**: the ledger is sized and the owner's degrees are at least 1. -/
def FrontP (pl : ChainSh) : Prop := sizedCk pl = true ∧ degCk pl = true

/-- **The checks give `P`.** -/
theorem frontP_of_ck {pl : ChainSh} (h : FrontPCk pl) : FrontP pl := ⟨h.sized, h.deg⟩

theorem FrontP.sized {pl : ChainSh} (h : FrontP pl) {L : LedSh} (hL : pl.led = some L) :
    sizedB L = true := by
  have h1 := h.1
  unfold sizedCk at h1
  rw [hL] at h1
  exact h1

theorem FrontP.own {pl : ChainSh} (h : FrontP pl) {ow : OwnSh} (ho : pl.own = some ow) :
    ownDegB ow = true := by
  have h2 := h.2
  unfold degCk at h2
  rw [ho] at h2
  exact h2

theorem FrontP.degV {pl : ChainSh} (h : FrontP pl) {ow : OwnSh} (ho : pl.own = some ow) :
    ∀ d ∈ ow.H.tV.p.degrees, 1 ≤ d := by
  have h2 := h.own ho
  simp only [ownDegB, degOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  exact h2.1

theorem FrontP.degL {pl : ChainSh} (h : FrontP pl) {ow : OwnSh} (ho : pl.own = some ow) :
    ∀ d ∈ ow.H.fo.leaves.degrees, 1 ≤ d := by
  have h2 := h.own ho
  simp only [ownDegB, degOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  exact h2.2

/-! ## 2. Preservation (`hpres`) -/

/-- A run on shapes keeps `FrontP`. -/
def Keeps (G : SkRun ChainSh) : Prop :=
  ∀ n p ys p', FrontP p → G n p = some (ys, p') → FrontP p'

/-- Setting the owed marks keeps the sizes. -/
theorem sizedB_setOwed (L : LedSh) (o : List Bool) : sizedB (L.setOwed o) = sizedB L := rfl

/-- `fillB` keeps the length where the filled slots lie within the marks. -/
theorem fillB_length (got : List Bool) (first n : Nat) (h : first + n ≤ got.length) :
    (fillB got first n).length = got.length := by
  simp only [fillB, List.length_append, List.length_take, List.length_replicate,
    List.length_drop]
  omega

/-- A ledger whose slots `p` names are free stays sized when they are filled. -/
theorem sizedB_filledBy {p : PscSh} {L : LedSh} (h : freeB L p.first (takenSh p.degrees) = true) :
    sizedB (filledBy p L) = true := by
  simp only [freeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hn⟩, -⟩ := h
  have hs' := hs
  simp only [sizedB, Bool.and_eq_true, beq_iff_eq] at hs'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs'
  simp only [filledBy, sizedB, LedSh.setGot, LedSh.mk, LedSh.shown, LedSh.ns, LedSh.factors,
    LedSh.got, Bool.and_eq_true, beq_iff_eq] at h1 h2 h3 ⊢
  refine ⟨⟨h1, h2⟩, ?_⟩
  -- the bound is `hn` once `h3` turns `got.length` into `L.ns`; omega alone does not connect them.
  rw [fillB_length _ _ _ (by rw [h3]; exact hn), h3]

theorem freeB_of_openB {p : PscSh} {L : LedSh} (h : openB p L = true) :
    freeB L p.first (takenSh p.degrees) = true := by
  simp only [openB, Bool.and_eq_true] at h
  exact h.2

/-- **K4's "front" on shapes leaves a sized ledger** (its own `openB` tests). -/
theorem frontG_sized {Pb : OnBytes.Model.Layer.Pub} {g : Nat} {ow : OwnSh} {L : LedSh}
    {z : List AffSh × LedSh} (h : frontG Pb g ow L = some z) : sizedB z.2 = true := by
  unfold frontG at h
  split at h
  case isFalse => cases h
  case isTrue hb =>
    simp only [Bool.and_eq_true] at hb
    obtain ⟨-, b3⟩ := hb
    obtain ⟨pp, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨fs, -, rfl⟩ := Option.map_eq_some_iff.1 h
    show sizedB (LedSh.setOwed _ _) = true
    rw [sizedB_setOwed]
    exact sizedB_filledBy (freeB_of_openB b3)

/-- **K4's "back" on shapes leaves a sized ledger.** -/
theorem backG_sized {y : OnBytes.Model.Layer.Lay} {sc : OnBytes.Model.Layer.Scales} {ow : OwnSh}
    {L : LedSh} {z : List AffSh × LedSh} (h : backG y sc ow L = some z) : sizedB z.2 = true := by
  unfold backG at h
  split at h
  case isFalse => cases h
  case isTrue hb =>
    cases h
    show sizedB (LedSh.setOwed _ _) = true
    rw [sizedB_setOwed]
    exact sizedB_filledBy (freeB_of_openB hb)

/-- **A K4 run on the chain's shape keeps `P`** when its listing on shapes leaves a sized ledger:
it lays the new ledger and the count of rows, never the owner. -/
theorem keeps_k4RunG (fG : OwnSh → LedSh → Option (List AffSh × LedSh))
    (hf : ∀ ow L z, fG ow L = some z → sizedB z.2 = true) :
    Keeps fun _ a => (k4RunG fG a).toOption := by
  intro n p ys p' hp h
  -- `unfold` leaves the body unapplied, so `split` cannot see the match; `simp only` beta-reduces.
  simp only [k4RunG] at h
  split at h
  · cases h
  · split at h
    · rename_i ow L hown hled
      split at h
      · rename_i z hz
        simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨?_, ?_⟩
        · show (((p.setLed z.2).setRowsOwed _).led.all sizedB) = true
          show ((p.led.map fun _ => z.2).all sizedB) = true
          rw [hled]
          exact hf ow L z hz
        · show (((p.setLed z.2).setRowsOwed _).own.all ownDegB) = true
          exact hp.2
      · simp [Except.toOption] at h
    · simp [Except.toOption] at h

theorem keeps_front (Pb : OnBytes.Model.Layer.Pub) (g : Nat) :
    Keeps fun _ a => (k4RunG (frontG Pb g) a).toOption :=
  keeps_k4RunG _ fun _ _ _ h => frontG_sized h

theorem keeps_back (y : OnBytes.Model.Layer.Lay) (sc : OnBytes.Model.Layer.Scales) :
    Keeps fun _ a => (k4RunG (backG y sc) a).toOption :=
  keeps_k4RunG _ fun _ _ _ h => backG_sized h

/-- **K3's "objects" on shapes keeps `P`**: it sets only the owed marks. -/
theorem keeps_objects (d : Bool) :
    Keeps fun n p => (ProofFile.Honest.K3.Shape.objectsG d n p).toOption := by
  intro n p ys p' hp h
  simp only [ProofFile.Honest.K3.Shape.objectsG] at h
  split at h
  · rename_i L hh hled hhd
    simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · show ((p.led.map fun _ => L.setOwed _).all sizedB) = true
      rw [hled]
      show sizedB (L.setOwed _) = true
      rw [sizedB_setOwed]
      exact hp.sized hled
    · exact hp.2
  · simp [Except.toOption] at h

/-- **K3's "guests" on shapes keeps `P`**: it is the identity. -/
theorem keeps_guests : Keeps fun n p => (ProofFile.Honest.K3.Shape.guestsG n p).toOption := by
  intro n p ys p' hp h
  simp only [ProofFile.Honest.K3.Shape.guestsG, Except.toOption, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact hp

/-- The runs on shapes of the layers link's B/C stretch `[(1,"objects"),(1,"guests"),(2,"front")]`
(`Lookup.K3Skel.layers_front_order`): K3a's objects and guests (`Lookup.K3Skel.objectsG false`,
`guestsG`), K4's front. Any other key: no run. -/
def frontOrderG (d : Bool) (Pb : OnBytes.Model.Layer.Pub) (g : Nat) : ℕ × String → SkRun ChainSh
  | (_, "objects") => fun n p => (ProofFile.Honest.K3.Shape.objectsG d n p).toOption
  | (_, "guests") => fun n p => (ProofFile.Honest.K3.Shape.guestsG n p).toOption
  | (_, "front") => fun _ a => (k4RunG (frontG Pb g) a).toOption
  | _ => fun _ _ => none

/-- **`hpres` for the K4-front order** (any order, in fact): every `G o` keeps `P`. -/
theorem frontOrderG_keeps (d : Bool) (Pb : OnBytes.Model.Layer.Pub) (g : Nat)
    (order : List (ℕ × String)) :
    ∀ o ∈ order, ∀ n p ys p', FrontP p → frontOrderG d Pb g o n p = some (ys, p') → FrontP p' := by
  intro o _
  obtain ⟨i, k⟩ := o
  -- the match is on `k` under the `∀`, so introduce first and split the hypothesis, applying each
  -- `Keeps` lemma pointwise.
  intro n p ys p' hp h
  by_cases h1 : k = "objects"
  · subst h1; exact keeps_objects d n p ys p' hp h
  by_cases h2 : k = "guests"
  · subst h2; exact keeps_guests n p ys p' hp h
  by_cases h3 : k = "front"
  · subst h3; exact keeps_front Pb g n p ys p' hp h
  -- `k` is none of the three names, so `frontOrderG` gives `none` and `h` is contradictory.
  simp [frontOrderG, h1, h2, h3] at h

/-! ## 3. The skeleton from the stored constant, under `P` -/

section Stored

open VerifiableInference.Desc.K9 (Where atS drawAlone batch)
open VerifiableInference.Desc.K9.Shape (drawG)
open FlashVerify.Lane.Batch.ClaimPlanShape (ShLaw segG segRun claimPoint_shape)
-- The first arm's state (structure at Johnson/Desc/First/State.lean:332), as upstream opens it.
open VerifiableInference.Desc.First (S)

/-- **The claims' skeletons from the stored constant, under K4-front's plan premise**
(`ClaimPlanShape.skeleton_of_stored` with `SkelLawP`): `P pl₀` is chunk C's two (a) checks
`hck` on the stored constant; `hpres` is the order's preservation (`frontOrderG_keeps`). -/
theorem skeleton_of_storedP {p : Where}
    {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)}
    (fg : List ((S → Except String S) × (ChainSh → Except String ChainSh)))
    (hl : ∀ x ∈ fg, ShLaw chainSh x.1 x.2)
    (Inv : S → Prop) (G : ℕ × String → SkRun ChainSh)
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLawP chainSh Inv FrontP run (G o))
    (hpres : ∀ o ∈ order, ∀ n p ys p', FrontP p → G o n p = some (ys, p') → FrontP p')
    {sCut s t : S} {plCut pl₀ : ChainSh} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (hcut : chainSh sCut = plCut)
    (hpl : (segG (fg.map Prod.snd) plCut).bind (drawG p.rows) = .ok pl₀)
    (hck : FrontPCk pl₀)
    (hseg : segRun (fg.map Prod.fst) sCut = .ok s)
    (hInv : ∀ s₁, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ → Inv s₁)
    (hb : (batch atS p (claimsInBy each bs order)).decide s rs gs = .ok t) :
    ∃ s₁ xs s₂, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ ∧
      claimsInBy each bs order s₁ = .ok (xs, s₂) ∧ chainSh s₁ = pl₀ ∧
      skelIn G order ([], pl₀) = some (xs.map skel, chainSh s₂) := by
  obtain ⟨s₁, xs, s₂, hd, hc, hs⟩ := claimPoint_shape fg hl hcut hpl hseg hb
  refine ⟨s₁, xs, s₂, hd, hc, hs, ?_⟩
  rw [← hs]
  exact skeleton_of_planP_in each bs chainSh Inv FrontP G order hlaw hpres (hInv s₁ hd)
    (by rw [hs]; exact frontP_of_ck hck) hc

/-- `skeleton_of_storedP` at the K4-front order's runs on shapes (`frontOrderG`): `hpres` is
discharged. -/
theorem skeleton_of_storedP_front (d : Bool) (Pb : OnBytes.Model.Layer.Pub) (g : Nat)
    {p : Where} {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)}
    (fg : List ((S → Except String S) × (ChainSh → Except String ChainSh)))
    (hl : ∀ x ∈ fg, ShLaw chainSh x.1 x.2) (Inv : S → Prop)
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLawP chainSh Inv FrontP run (frontOrderG d Pb g o))
    {sCut s t : S} {plCut pl₀ : ChainSh} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (hcut : chainSh sCut = plCut)
    (hpl : (segG (fg.map Prod.snd) plCut).bind (drawG p.rows) = .ok pl₀)
    (hck : FrontPCk pl₀)
    (hseg : segRun (fg.map Prod.fst) sCut = .ok s)
    (hInv : ∀ s₁, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ → Inv s₁)
    (hb : (batch atS p (claimsInBy each bs order)).decide s rs gs = .ok t) :
    ∃ s₁ xs s₂, (drawAlone (Cl := Claim) atS p).decide s rs gs = .ok s₁ ∧
      claimsInBy each bs order s₁ = .ok (xs, s₂) ∧ chainSh s₁ = pl₀ ∧
      skelIn (frontOrderG d Pb g) order ([], pl₀) = some (xs.map skel, chainSh s₂) :=
  skeleton_of_storedP fg hl Inv (frontOrderG d Pb g) hlaw (frontOrderG_keeps d Pb g order)
    hcut hpl hck hseg hInv hb

end Stored

end FlashVerify.Lane.Batch.K4FrontP
