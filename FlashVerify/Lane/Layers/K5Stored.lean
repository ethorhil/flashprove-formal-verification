import FlashVerify.Lane.Layers.K5Tables
import FlashVerify.Lane.Layers.K5PlanStored

/-!
# Step 4.6 K5 (c-audit H2, E1, D8): the K5 premises closed at the stored public files

* **H2.** Every group g < 12 of the attention at the stored files has a configuration
  `Attention.fill Stored.PWc yFull sW l g = .ok cf` and a shape `Attention.shape cf = .ok S`, where
  `l` is what `Attention.readLines` returns at the stored parameter file (`fill_shape_stored`). Read
  off upstream's `AtFull.Public.publicOfO_zFull_of_rest` (`Johnson/AtFull/Public/Join.lean:63`),
  whose groups run `Attention.groupS ttR PW yFull sc (mqOf yFull) l`: unfold `groupS` for the fill,
  then `planS`, `shapeHidS` for `shapeS ttR cf = .ok S`; `shape cf` is `shapeS (expTable 12 8) cf`
  (`AttLaws.shape_eq`, S = 12 and rx = 8 by `Stored.cfg_stored`) and `expTable 12 8 = ttR`
  (`AttLaws.expTable_W`). The scales `sc` are `sW` (`scales_stored`, `yFull.h = hW`). So
  `AttAt.stored` gives the premises of K5's tables with no `fill` / `shape` premise.
* **E1 (the `hp` part).** At the stored public value W, `W.A[g]? = some p` for every g < 12
  (`A_stored`, from `planOk_stored'`).
* **D8 (existence half).** At the stored W, K5's live block `k5AtN W l g before` exists for every
  g < 12 and every `l`, `before` (`k5AtN_stored`). Which block of the contract's list it is stays
  open (class b, see the c-audit).
-/

set_option maxRecDepth 100000

namespace FlashVerify.Lane.Layers.K5
open OnBytes OnBytes.Model OnBytes.Model.Layer FlashVerify.Tables
open OnBytes.Road.K4.Trial
open VerifiableInference.Desc.First.Att.P

/-- **H2: the stored groups' configurations and shapes.** At the lines `l` the stored parameter
file's attention calls read, every group g < 12 fills a configuration `cf` at the stored layout and
scales, and `cf` has an attention shape. -/
theorem fill_shape_stored : ∃ l, Attention.readLines Stored.PWc.polCallsA = .ok l ∧
    ∀ g < 12, ∃ cf S, Attention.fill Stored.PWc Values.yFull sW l g = .ok cf ∧
      Attention.shape cf = .ok S := by
  obtain ⟨sc, -, -, l, ps, -, -, -, -, e1, -, -, e4, ⟨e5, -⟩, -, -, -, -, -, -⟩ :=
    AtFull.Public.publicOfO_zFull_of_rest Johnson.Unfolds.Layout.lay_size
  have hsc : sc = sW := by
    rw [Values.hFull_W] at e1
    exact Except.ok.inj (e1.symm.trans scales_stored)
  subst hsc
  refine ⟨l, e4, fun g hg => ?_⟩
  obtain ⟨X, -, hX⟩ := OnBytes.Road.Hd.mapM_ok _ _ _ e5 g g (by simp [hg])
  unfold Attention.groupS at hX
  obtain ⟨cf, hf, hX⟩ := OnBytes.Road.L5.bind_ok hX
  obtain ⟨X', hP, -⟩ := OnBytes.Road.L5.bind_ok hX
  unfold Attention.planS at hP
  obtain ⟨-, hP⟩ := OnBytes.Road.L5.jp_ok hP
  obtain ⟨-, hP⟩ := OnBytes.Road.L5.jp_ok hP
  obtain ⟨-, hP⟩ := OnBytes.Road.L5.jp_ok hP
  obtain ⟨r, hr, -⟩ := OnBytes.Road.L5.bind_ok hP
  unfold Attention.shapeHidS at hr
  obtain ⟨A, hA, -⟩ := OnBytes.Road.L5.bind_ok hr
  have hf' : Attention.fill Stored.PWc Values.yFull sW l g = .ok cf := hf
  obtain ⟨h12, h8, -⟩ := Stored.cfg_stored hf' scales_stored (by rw [yFull_Lam]; omega)
  refine ⟨cf, A, hf', ?_⟩
  rw [AttLaws.shape_eq, h12, h8, AttLaws.expTable_W]
  exact hA

/-- **H2: K5's table premises at the stored files, with no `fill` / `shape` premise.** At the lines
the stored parameter file reads, every group g < 12 has a configuration and shape with `AttAt`. -/
theorem AttAt.stored : ∃ l, Attention.readLines Stored.PWc.polCallsA = .ok l ∧
    ∀ g < 12, ∃ cf S, AttAt Values.yFull sW l g cf S := by
  obtain ⟨l, hl, h⟩ := fill_shape_stored
  refine ⟨l, hl, fun g hg => ?_⟩
  obtain ⟨cf, S, hf, hS⟩ := h g hg
  exact ⟨cf, S, AttAt.ofStored hf hg hS⟩

/-- **H2, at given lines**: if `lines` are what the stored parameter file reads, group g < 12 has a
configuration and shape with `AttAt`. -/
theorem AttAt.ofLines {lines : List Attention.Line}
    (hl : Attention.readLines Stored.PWc.polCallsA = .ok lines) {g : ℕ} (hg : g < 12) :
    ∃ cf S, AttAt Values.yFull sW lines g cf S := by
  obtain ⟨l, hl', h⟩ := AttAt.stored
  obtain rfl : l = lines := Except.ok.inj (hl'.symm.trans hl)
  exact h g hg

/-- **E1 (`hp`): the stored plans.** At the stored public value W every group g < 12 has its
attention plan `W.A[g]`, with the stored own rounds. -/
theorem A_stored {W : Verify.Public}
    (hW : VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok W) {g : ℕ} (hg : g < 12) :
    ∃ p, W.A[g]? = some p ∧ p.own = ownW := by
  obtain ⟨W', hW', -, hall⟩ := planOk_stored'
  obtain rfl : W = W' := Except.ok.inj (hW.symm.trans hW')
  obtain ⟨p, hp, ho, -⟩ := hall g hg
  exact ⟨p, hp, ho⟩

/-- **D8 (existence half): K5's live block at the stored files.** At the stored public value W,
`k5AtN W l g before` returns a block for every group g < 12 and every `l`, `before`, at the plan
`W.A[g]`, whose `planOk` holds. -/
theorem k5AtN_stored {W : Verify.Public}
    (hW : VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok W) {g : ℕ} (hg : g < 12)
    (l : ℕ) (before : List (ℕ × ℕ)) :
    ∃ b p, k5AtN W l g before = some b ∧ W.A[g]? = some p ∧ planOk (parAt W l before p) = true := by
  obtain ⟨W', hW', -, hall⟩ := planOk_stored'
  obtain rfl : W = W' := Except.ok.inj (hW.symm.trans hW')
  obtain ⟨p, hp, -, hok⟩ := hall g hg
  have hs : (k5AtN W l g before).isSome = true := by
    unfold k5AtN
    rw [hp]
    rfl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨b, p, hb, hp, hok l before⟩

end FlashVerify.Lane.Layers.K5
