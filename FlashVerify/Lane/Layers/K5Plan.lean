import Johnson.Desc.First.Att.K5Shape
import Johnson.Desc.First.Att.SeatN

/-!
# Step 4.6 K5-3a: K5's `planOk`, in plain arithmetic

Upstream `planOk` (`First/Att/K5AttentionKind.lean`) folds `MaskedSum.shapeOk` over `script`;
upstream `planOk_shape` (`K5Shape.lean`) gives the part's test at each sum stage. Here the fold is
worked out to numbers on the plan record `Params.AttentionRounds`:

* `products_shapeOk`: a product stage `products n m` passes the part's test iff `m ≠ 0`.
* `keyStage_shapeOk`: the key-at-index stage passes iff `lt ≤ 63` when `lt > 0`, `lt ≤ 62` when
  `lgk > 0`, and `Lam + pairs·lt ≥ 1`.
* `planOk_iff`: `planOk p` iff the score list is not empty, `pairs ≠ 0`, every score unit has a
  piece, and the key stage's three facts.
* `planOk_sum_degrees`: every variable of every sum stage has degree in `[2, 65]`, and every sum's
  ends have `dY ≥ 1`, `n ≥ 1` (at every lead), the shape facts the round gadget needs.
* `k5AtN_planOk`: the live block's plan test is `planOk && claimsOkAtO`, so its yes gives both.

The `hear`/`script` agreement and `rounds`/`entriesOf` are K5-2's (`K5Rounds.lean`), not here.
-/

namespace FlashVerify.Lane.Layers.K5
open OnBytes OnBytes.Model
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.Part.MaskedSum (Var Ends)

/-- The key-at-index stage of `script`. -/
def keyStage (x : Params.AttentionRounds) : VerifiableInference.Desc.First.Att.P.Stage :=
  .sum ((List.replicate x.lt 3 ++ List.replicate x.lgk (x.lt + 3) ++ List.replicate x.lt (x.lt + 2)).map
    .plain) ⟨x.lt + 1, x.Lam + x.pairs * x.lt⟩

/-- The part's test on one stage, as `planOk` folds it. -/
def stageOk : VerifiableInference.Desc.First.Att.P.Stage → Bool
  | .sum vs e => MaskedSum.shapeOk ⟨0, vs, some e⟩
  | _ => true

@[simp] theorem stageOk_scalars (n : Nat) : stageOk (.scalars n) = true := rfl
@[simp] theorem stageOk_batch (n : Nat) : stageOk (.batch n) = true := rfl
@[simp] theorem stageOk_point (n : Nat) : stageOk (.point n) = true := rfl

theorem stageOk_sum (vs : List Var) (e : Ends) :
    stageOk (.sum vs e) = true ↔ (∀ v ∈ vs, 2 ≤ v.d ∧ v.d ≤ 65) ∧ 1 ≤ e.dY ∧ 1 ≤ e.n := by
  simp [stageOk, MaskedSum.shapeOk]

/-- A product stage passes the part's test iff it has a pair. -/
@[simp] theorem products_shapeOk (n m : Nat) : stageOk (products n m) = true ↔ m ≠ 0 := by
  unfold products
  rw [stageOk_sum]
  constructor
  · rintro ⟨_, _, h⟩
    dsimp only at h
    omega
  · intro h
    refine ⟨fun v hv => ?_, by show 1 ≤ 2; omega, ?_⟩
    · rw [List.mem_replicate] at hv
      rw [hv.2]
      decide
    · show 1 ≤ 2 * m
      omega

/-- The key-at-index stage passes iff its degrees are at most 65 and it has an end. -/
theorem keyStage_shapeOk (x : Params.AttentionRounds) :
    stageOk (keyStage x) = true ↔
      (0 < x.lt → x.lt ≤ 63) ∧ (0 < x.lgk → x.lt ≤ 62) ∧ 1 ≤ x.Lam + x.pairs * x.lt := by
  unfold keyStage
  rw [stageOk_sum]
  simp only [List.mem_map, List.mem_append, List.mem_replicate]
  constructor
  · rintro ⟨hv, _, h5⟩
    refine ⟨fun h => ?_, fun h => ?_, h5⟩
    · have := (hv _ ⟨_, Or.inr ⟨by omega, rfl⟩, rfl⟩).2
      simp only [Var.d] at this
      omega
    · have := (hv _ ⟨_, Or.inl (Or.inr ⟨by omega, rfl⟩), rfl⟩).2
      simp only [Var.d] at this
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, by show 1 ≤ x.lt + 1; omega, h3⟩
    rintro v ⟨d, hd, rfl⟩
    simp only [Var.d]
    rcases hd with (⟨_, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩
    · omega
    · have := h2 (by omega); omega
    · have := h1 (by omega); omega

theorem planOk_eq (p : Par) :
    planOk p = (!p.own.score.isEmpty && p.own.pairs != 0 && (script p.own).all stageOk) := by
  unfold planOk
  congr 2
  try (funext st; cases st <;> rfl)

theorem script_all (x : Params.AttentionRounds) :
    (script x).all stageOk = true ↔
      (∀ u ∈ x.score, u.2 ≠ 0) ∧ x.pairs ≠ 0 ∧ stageOk (keyStage x) = true := by
  simp [script, List.all_flatMap, List.all_replicate, keyStage]
  intro _ hp
  first
    | exact fun _ => hp
    | exact ⟨And.left, fun h => ⟨h, hp⟩⟩

/-- **`planOk` in plain arithmetic.** -/
theorem planOk_iff (p : Par) :
    planOk p = true ↔ p.own.score ≠ [] ∧ p.own.pairs ≠ 0 ∧ (∀ u ∈ p.own.score, u.2 ≠ 0) ∧
      (0 < p.own.lt → p.own.lt ≤ 63) ∧ (0 < p.own.lgk → p.own.lt ≤ 62) ∧
      1 ≤ p.own.Lam + p.own.pairs * p.own.lt := by
  rw [planOk_eq]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq,
    script_all, keyStage_shapeOk]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h2, h4⟩

/-- The shape facts a round gadget needs, at every sum stage and every lead. -/
theorem planOk_sum_degrees {p : Par} (h : planOk p = true) {vs : List Var} {e : Ends}
    (hm : VerifiableInference.Desc.First.Att.P.Stage.sum vs e ∈ script p.own) :
    (∀ v ∈ vs, 2 ≤ v.d ∧ v.d ≤ 65) ∧ 1 ≤ e.dY ∧ 1 ≤ e.n := by
  rw [planOk_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact (stageOk_sum vs e).1 (h.2 _ hm)

/-- K5's record at the live block (as in `k5AtN`). -/
def parAt (W : OnBytes.Model.Verify.Public) (l : Nat) (before : List (Nat × Nat))
    (A : Attention.Plan) : Par :=
  { link := l, piece := 3, work := (Params.settingOf W.P.frame).workOf .field .request
    own := A.own, before := before }

/-- **The live block's test on the plan** (`k5AtN`) is K5's `planOk` and the claims' `claimsOkAtO`. -/
theorem k5AtN_planOk {W : OnBytes.Model.Verify.Public} {l g : Nat} {before : List (Nat × Nat)}
    {b : VerifiableInference.Desc.Block VerifiableInference.Desc.First.S VerifiableInference.Desc.Claim}
    (hb : k5AtN W l g before = some b) :
    ∃ A, W.A[g]? = some A ∧
      (b.planOk = true ↔ planOk (parAt W l before A) = true ∧ claimsOkAtO A = true) := by
  unfold k5AtN at hb
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact ⟨A, hA, by simp [attentionKind, parAt]⟩

end FlashVerify.Lane.Layers.K5
