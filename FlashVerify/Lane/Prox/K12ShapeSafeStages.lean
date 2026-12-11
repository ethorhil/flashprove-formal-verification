import FlashVerify.Lane.Prox.K12ShapeBatchCert
import FlashVerify.Lane.Prox.K12ShapeFold
import FlashVerify.Lane.Prox.K12ShapeOkPlan
import Johnson.Desc.K12.Law.Calls

/-! Numeric envelopes through actual batch and fold makers. Source validity
is used before beginRun consumes rows. Neither lemma spends a form guard on
the output it certifies. Layout bounds remain explicit public metadata. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc
open H2K.Out
open H2K.FoldLaw (bind_ok got_ok)
open VerifiableInference.Desc.K12 H2K.JointK

/-- The stage's group guard reads only public codes and layout numbers.
Once the actual layout is attached, it fixes the batch's total width. -/
theorem layout_stage_width {S : Statement} {g : Nat} {G : Group}
    {L : GroupLayout} {c z : OnBytes.Code} {stage : Fmt.M1.Stage}
    (hg : S.groups[g]? = some G) (hl : S.layout g = some L)
    (hc : S.codes.base[G.code]? = some c)
    (hf : firstFits stage (⟨c.logN, c.ell, c.r⟩,
      ⟨z.logN, z.ell, z.r⟩, L.k, L.h) = true) :
    L.k + L.logEll = stage.k + ceilLog2 stage.C.l := by
  have hlog : L.logEll = c.logEll := by
    have he := hl
    unfold Statement.layout at he
    rw [hg] at he
    have he := Option.some.inj he
    rw [← he]
    change (S.codes.base.getD G.code default).logEll = c.logEll
    rw [Array.getD_eq_getD_getElem?, hc]
    rfl
  simp only [firstFits, Bool.and_eq_true, beq_iff_eq] at hf
  have hell : c.ell = stage.C.l := congrArg (fun v : Fmt.M1.Code => v.l) hf.1.1.1
  rw [hf.1.2, hlog]
  change stage.k + ceilLog2 c.ell = _
  rw [hell]

theorem claim_stage_width {t : T12} {row : GroupRow} {L : GroupLayout}
    {stage : Fmt.M1.Stage} (hp : t.pass = .claim row L)
    (hl : t.st.layout t.g = some L)
    (hg : (guardedProximityTestParts.group t).any (firstFits stage) = true) :
    L.k + L.logEll = stage.k + ceilLog2 stage.C.l := by
  change (match t.pass, t.st.groups[t.g]? with
    | .claim _ L, some G =>
      match t.st.codes.base[G.code]?, t.st.codes.mask[G.maskCode]? with
      | some c, some z => some ((⟨c.logN, c.ell, c.r⟩ : Fmt.M1.Code),
          (⟨z.logN, z.ell, z.r⟩ : Fmt.M1.Code), L.k, L.h)
      | _, _ => none
    | _, _ => none).any (firstFits stage) = true at hg
  rw [hp] at hg
  cases hG : t.st.groups[t.g]? with
  | none => rw [hG] at hg; cases hg
  | some G =>
    rw [hG] at hg
    dsimp only at hg
    cases hc : t.st.codes.base[G.code]? with
    | none => rw [hc] at hg; cases hg
    | some c =>
      rw [hc] at hg
      cases hz : t.st.codes.mask[G.maskCode]? with
      | none => rw [hz] at hg; cases hg
      | some z =>
        rw [hz] at hg
        exact layout_stage_width hG hl hc hg

theorem claim_stored_width_bound {t : T12} {row : GroupRow} {L : GroupLayout}
    {inst : StoredInstance} {stage : Fmt.M1.Stage}
    (hp : t.pass = .claim row L) (hl : t.st.layout t.g = some L)
    (hg : (guardedProximityTestParts.group t).any (firstFits stage) = true)
    (hm : stage ∈ storedStages inst) : L.k + L.logEll ≤ 63 := by
  rw [claim_stage_width hp hl hg]
  exact (Nat.add_le_add_right (Nat.le_max_right 1 stage.k) _).trans
    (stored_width_bounds inst stage hm).1

/-- The live layout is the statement's layout AFTER consumption as well
as before it. This is needed to read logEll from public group metadata. -/
theorem bat_layout {S S' : Statement} {g : Nat} {e : Fmt.Entry} {r : Fmt.RoundView}
    {row : GroupRow} {L : GroupLayout} (hs : InOrder S)
    (hb : First.Close.bat S g e r = .ok (row, L, S')) : S'.layout g = some L := by
  unfold First.Close.bat at hb
  obtain ⟨_, _, hb⟩ := bind_ok hb
  obtain ⟨pair, hbeg, hb⟩ := bind_ok hb
  rcases pair with ⟨input, d⟩
  obtain ⟨chi, _, hb⟩ := bind_ok hb
  obtain ⟨_, _, hb⟩ := bind_ok hb
  obtain ⟨out, _, hb⟩ := bind_ok hb
  cases hb
  obtain ⟨_, _, hL, _, _⟩ := beginRun_sources hs (got_ok hbeg)
  exact hL

/-- The actual first batching, with no per-row premises. Its only numerical
premises concern the returned layout, not the resulting c. -/
theorem bat_safe {S S' : Statement} {g : Nat} {e : Fmt.Entry} {r : Fmt.RoundView}
    {row : GroupRow} {L : GroupLayout} (hs : BeginShapeCertificate (First.Close.onSt S))
    (hb : First.Close.bat S g e r = .ok (row, L, S'))
    (hk : ∀ i, L.kept.getD i false = false) (hw : L.k + L.logEll ≤ 63) :
    Safe (L.k + L.logEll) row.c ∧
      ∀ k ∈ row.kept.toList, Safe (S'.tableBits k.oracle .main) k.c := by
  unfold First.Close.bat at hb
  obtain ⟨_, _, hb⟩ := bind_ok hb
  obtain ⟨pair, hbeg, hb⟩ := bind_ok hb
  rcases pair with ⟨input, d⟩
  obtain ⟨chi, _, hb⟩ := bind_ok hb
  obtain ⟨_, _, hb⟩ := bind_ok hb
  obtain ⟨out, hbatch, hb⟩ := bind_ok hb
  cases hb
  exact hs g input d (got_ok hbeg) hk hw chi _ (got_ok hbatch)

/-- Width equality transports only public numbers; no equality between
the actual form and a recipe is required. -/
theorem bat_safe_at_stage {S S' : Statement} {g : Nat} {e : Fmt.Entry}
    {r : Fmt.RoundView} {row : GroupRow} {L : GroupLayout}
    {inst : StoredInstance} {s : Fmt.M1.Stage}
    (hs : BeginShapeCertificate (First.Close.onSt S))
    (hb : First.Close.bat S g e r = .ok (row, L, S'))
    (hk : ∀ i, L.kept.getD i false = false)
    (hstage : s ∈ storedStages inst) (hwidth : L.k + L.logEll = stageWidth s) :
    Safe (stageWidth s) row.c := by
  have hw := (stored_width_bounds inst s hstage).1
  have hw' : L.k + L.logEll ≤ 63 := by rw [hwidth]; exact hw
  have h := (bat_safe hs hb hk hw').1
  rwa [hwidth] at h

/-- Attaches both the width reader and the envelope to the live initial
batch wrapper. This is stronger than a form-only preservation statement:
the returned layout is tied to the carried statement after consumption. -/
theorem batJ_certificate (p : P12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hi : InOrder t.st) (hs : BeginShapeCertificate (First.Close.onSt t.st))
    (h : (batJ p cut).decide t rs gs = .ok t') :
    ∃ row L, t'.pass = .claim row L ∧ t'.st.layout t'.g = some L ∧
      ((∀ i, L.kept.getD i false = false) → L.k + L.logEll ≤ 63 →
        Safe (L.k + L.logEll) row.c) := by
  unfold batJ at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨pair, hb, h⟩ := bind_ok h
    rcases pair with ⟨⟨row, L⟩, s⟩
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    unfold H2K.batE at hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok hb
      obtain ⟨value, hr, hb⟩ := bind_ok hb
      cases hb
      have hr := mapError_ok hr
      exact ⟨_, _, rfl, bat_layout hi hr, fun hk hw => (bat_safe hs hr hk hw).1⟩
    · cases hb
  · cases h

/-- The width bound for ANY of the nine stored stage lists is discharged
by the live non-form group guard. Only no-kept metadata remains. -/
theorem batJ_stored_safe (p : P12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hi : InOrder t.st) (hs : BeginShapeCertificate (First.Close.onSt t.st))
    (h : (batJ p cut).decide t rs gs = .ok t')
    (inst : StoredInstance) (stage : Fmt.M1.Stage) (hm : stage ∈ storedStages inst)
    (hg : (guardedProximityTestParts.group t').any (firstFits stage) = true)
    (hk : ∀ row L, t'.pass = .claim row L → ∀ i, L.kept.getD i false = false) :
    ∃ row L, t'.pass = .claim row L ∧ Safe (stage.k + ceilLog2 stage.C.l) row.c := by
  obtain ⟨row, L, hp, hl, hc⟩ := batJ_certificate p cut t t' rs gs hi hs h
  have hb := hc (hk row L hp) (claim_stored_width_bound hp hl hg hm)
  rw [claim_stage_width hp hl hg] at hb
  exact ⟨row, L, hp, hb⟩

/-- A successful fold's challenges have the planned length. Validity of
the output follows from fixLow, independently of the live row-fit guard. -/
theorem foldD_safe {L : Type} {ft : Nat} {d d' : _root_.Desc.Plain.DState L}
    {F : FoldShape} {row : GroupRow} {mask : Option Nat}
    {es : List Fmt.Entry} {rs : List Fmt.RoundView} {old : SingleRows}
    {n : Nat} (hs : Safe (F.layout.k + n) row.c)
    (h : First.Close.foldD ft d F row mask es rs = .ok (old, d')) : Safe n old.c := by
  obtain ⟨fresh, eps, gamma, claim, hlen, he⟩ :=
    foldD_maker ft d d' F row mask es rs old h
  rw [he]
  change Safe n (row.c.fixLow gamma eps)
  have hg : gamma.length ≤ F.layout.k + n := by omega
  have hout := safe_fixLow hs gamma eps hg
  simpa only [hlen, Nat.add_sub_cancel_left] using hout

/-- In particular, a folded closing needs no coefficient data or fixed
tensor count to give its main carried-form check. -/
theorem foldD_formFits {L : Type} {ft : Nat} {d d' : _root_.Desc.Plain.DState L}
    {F : FoldShape} {row : GroupRow} {mask : Option Nat}
    {es : List Fmt.Entry} {rs : List Fmt.RoundView} {old : SingleRows}
    {n : Nat} (hs : Safe (F.layout.k + n) row.c)
    (h : First.Close.foldD ft d F row mask es rs = .ok (old, d')) :
    Own.formFits old.c n = true := safe_fit (foldD_safe hs h)

/-- The wrapper threads the actual safe carried form to the fresh
destination group. No form-fit success is used to obtain its envelope. -/
theorem foldJ_safe (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12) (rs : List Fmt.RoundView)
    (gs : Gs) (row : GroupRow) (L : GroupLayout) (cu : Params.IoppStage)
    (hp : t.pass = .claim row L) (hc : stageAt p j cur = some cu)
    (n : Nat) (hs : Safe (cu.k + n) row.c)
    (h : (foldJ p j cur cut).decide t rs gs = .ok t') :
    ∃ old dest, t'.pass = .single old dest ∧ Safe n old.c := by
  simp only [foldJ, hp, hc] at h
  cases hn : p.idx[j + 1]? with
  | none => rw [hn] at h; cases h
  | some nd =>
    rw [hn] at h
    obtain ⟨pair, hf, h⟩ := bind_ok h
    rcases pair with ⟨old, s⟩
    obtain ⟨next, _, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    unfold H2K.foldE at hf
    obtain ⟨_, _, hf⟩ := bind_ok hf
    obtain ⟨_, _, hf⟩ := bind_ok hf
    obtain ⟨pair, hfd, hf⟩ := bind_ok hf
    rcases pair with ⟨out, d⟩
    cases hf
    exact ⟨out, next.1, rfl, foldD_safe hs (mapError_ok hfd)⟩

/-- Theta batching behind a switch is the same actual beginRun/batch
pair. Only nonkept layout metadata and width are left for the plan. -/
theorem csTest_safe (s : H2K.PS) (out : Switched) (theta : E) (dest : Nat)
    (result : (Switched × GroupRow × GroupLayout) × H2K.PS)
    (hs : BeginShapeCertificate s.d) (hi : InOrder s.d.st)
    (hr : Test.csTest { H2K.csParts with switch := fun _ _ _ _ _ s => some ((out, theta), s) }
      {} (switchTargetStage 0 0 0 0 0) dest #[] s = some result)
    (hk : ∀ i, result.1.2.2.kept.getD i false = false)
    (hw : result.1.2.2.k + result.1.2.2.logEll ≤ 63) :
    Safe (result.1.2.2.k + result.1.2.2.logEll) result.1.2.1.c ∧
      result.2.d.st.layout dest = some result.1.2.2 := by
  unfold Test.csTest at hr
  dsimp only [H2K.csParts] at hr
  cases hbeg : (H2K.beginRunE dest s).toOption with
  | none => simp only [hbeg] at hr; cases hr
  | some pair =>
    rcases pair with ⟨input, s2⟩
    rw [hbeg] at hr
    dsimp only at hr
    cases ha : (H2K.askOwedE input.rows.size s2).toOption with
    | none => rw [ha] at hr; cases hr
    | some s3 =>
      rw [ha] at hr
      dsimp only at hr
      cases hbat : Own.batch s3.d.st dest input theta with
      | none => rw [hbat] at hr; cases hr
      | some row =>
        rw [hbat] at hr
        cases hr
        have hd := H2K.Sw.askOwedE_ok ha
        have hb := beginRunE_call hbeg
        rw [hd] at hbat ⊢
        refine ⟨(hs dest input s2.d hb hk hw theta row hbat).1, ?_⟩
        obtain ⟨_, _, hL, _, _⟩ := beginRun_sources hi hb
        exact hL

end FlashVerify.Lane.Prox.K12Shape
