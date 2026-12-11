import FlashVerify.Lane.Prox.K12ShapeBatchGuard
import Johnson.Desc.K12.Law.SwTies

/-! Actual theta-batch and terminal BASE checkpoints.  Envelopes come
from the pre-beginRun producer certificate, not an output form guard. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK
open H2K.FoldLaw (bind_ok got_ok)

/-- The mask accumulator's length is fixed even when there are no source
rows. This property of the maker needs no form-validity premise. -/
theorem batch_mask_size {S : Statement} {g : Nat} {input : RunInput}
    {chi : E} {row : GroupRow} (h : Own.batch S g input chi = some row) :
    row.d.size = 2 ^ (input.layout.h + input.layout.logEllZk) := by
  have hb : Bat.combine S g input chi = some row := (Own.batch_agrees S g input chi).trans h
  unfold Bat.combine at hb
  simp only [← Array.foldlM_toList, Option.bind_eq_bind] at hb
  obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  have hi := OnBytes.Means.foldlM_inv
    (fun s : GroupRow × Row × E => OnBytes.MaskReady input.layout s.1) _
    input.rows.toList (fun r _ b b' hb hp => by
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
      obtain ⟨acc, ha, rfl⟩ := hb
      exact Or.inr (ProofFile.Honest.K10.RowFit.lays_dsize _ _ _ hp ha)) _ s h1 (Or.inl rfl)
  exact ProofFile.Honest.K10.RowFit.lays_dsize _ _ _ hi h2

/-- Theta batching retains its actual layout after consuming the rows.
The certificate is obtained before consumption; only public layout tests
remain in the implication. -/
theorem behindJ_certificate (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12)
    (rs : List Fmt.RoundView) (gs : Gs)
    (hi : InOrder t.st) (hs : BeginShapeCertificate (First.Close.onSt t.st))
    (h : (behindJ p j cur cut).decide t rs gs = .ok t') :
    ∃ row L dest, t'.pass = .claim row L ∧ t'.st.layout dest = some L ∧
      row.d.size = 2 ^ (L.h + L.logEllZk) ∧
      ((∀ i, L.kept.getD i false = false) → L.k + L.logEll ≤ 63 →
        Safe (L.k + L.logEll) row.c) := by
  unfold behindJ at h
  dsimp only at h
  split at h
  · obtain ⟨result, hr, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    have hr := H2K.Sw.named_ok hr
    have hs' : BeginShapeCertificate
        (lay p [] (cut.getLast?.map (·.entry)) t rs gs).d := by
      intro g input d hb hk hw chi row hbatch
      have hb0 := beginRunP_at
        (lay p [] (cut.getLast?.map (·.entry)) t rs gs).d (First.Close.onSt t.st) rfl hb
      exact hs g input _ hb0 hk hw chi row hbatch
    unfold Test.csTest at hr
    dsimp only [H2K.csParts] at hr
    split at hr
    · cases hr
    · rename_i input s2 hbeg
      cases ha : (H2K.askOwedE input.rows.size s2).toOption with
      | none => rw [ha] at hr; cases hr
      | some s3 =>
        rw [ha] at hr
        dsimp only at hr
        cases hbat : Own.batch s3.d.st _ input _ with
        | none => rw [hbat] at hr; cases hr
        | some row =>
          rw [hbat] at hr
          cases hr
          have hd := H2K.Sw.askOwedE_ok ha
          have hb := beginRunE_call hbeg
          rw [hd] at hbat ⊢
          obtain ⟨_, _, hL, _, _⟩ := beginRun_sources hi hb
          exact ⟨row, input.layout, _, rfl, hL, batch_mask_size hbat,
            fun hk hw => (hs' _ input s2.d hb hk hw _ row hbat).1⟩
  · cases h

/-- A producer envelope with BASE's extra row bit discharges the entire
form clause, uniformly in coefficients and in the number of present tensors. -/
theorem base_guard_of_safe {n : Nat} {f : Form} (h : Safe (1 + n) f) :
    Own.formFits (f.fixLow [zeroE]) n = true := by
  have hs := safe_fixLow h [zeroE] oneE (by simp)
  exact safe_fit (by simpa using hs)

/-- The actual fold creates the empty destination group named by the
next public code pair. This is the source of the no-kept theta layout. -/
theorem foldJ_fresh_group (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12)
    (rs : List Fmt.RoundView) (gs : Gs)
    (h : (foldJ p j cur cut).decide t rs gs = .ok t') :
    ∃ old dest n, t'.pass = .single old dest ∧ p.idx[j + 1]? = some n ∧
      t'.st.groups[dest]? = some { code := n.1, maskCode := n.2 } := by
  unfold foldJ at h
  dsimp only at h
  split at h
  · rename_i row L cu n hp hc hn
    obtain ⟨pair, _, h⟩ := bind_ok h
    rcases pair with ⟨old, s⟩
    obtain ⟨pair, hg, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    unfold H2K.newGroupE at hg
    cases hnew : Ground.newGroupP s.d n.1 n.2 with
    | none => simp only [hnew, H2K.opt, Except.map] at hg; cases hg
    | some v =>
      simp only [hnew, H2K.opt, Except.map] at hg
      cases hg
      unfold Ground.newGroupP at hnew
      split at hnew
      · cases hnew
        exact ⟨old, s.d.st.groups.size, n, rfl, hn, by
          change (s.d.st.groups.push _)[s.d.st.groups.size]? = _
          simp⟩
      · cases hnew
  · cases h

end FlashVerify.Lane.Prox.K12Shape
