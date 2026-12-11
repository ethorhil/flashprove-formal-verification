import FlashVerify.Lane.Prox.K12ShapeRunBatch
import FlashVerify.Lane.Prox.K12ShapeSwitchDid
import FlashVerify.Lane.Prox.K12ShapeRunCodes
import FlashVerify.Lane.Prox.K12ShapeRunFold

/-! A fold followed by its actual switch and theta batch. The empty
destination and all no-kept metadata are derived from the real fold maker. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Slice VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK
open H2K.FoldLaw (bind_ok got_ok)

structure SwitchCheckpoint (p : P12) (j : Nat) (nxt : Fmt.M1.Stage) (last : Bool)
    (cut : List Fmt.DeclaredRound) (t1 t3 : T12) (gs : Gs) where
  old : SingleRows
  dest : Nat
  nx : Params.IoppStage
  out : Switched
  row : GroupRow
  layout : GroupLayout
  theta : E
  taken : H2K.Sw.Taken
  pass : t1.pass = .single old dest
  next : stageAt p (j + 1) nxt = some nx
  did : H2K.Sw.Did p.nums.firstTree (keyed p cut gs) old
    (switchTargetStage nx.code nx.maskCode nx.k nx.h 1) dest
    (H2K.Sw.othersOf last nx) t1.st t1.book t1.roots t3.st t3.book
    out row layout theta taken
  claim : t3.pass = .claim row layout
  fresh : taken.G = { code := nx.code, maskCode := nx.maskCode }

theorem fold_switch_checkpoint (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (j : Nat) (cur nxt : Fmt.M1.Stage) (last : Bool)
    (fc sc : List Fmt.DeclaredRound) (t t1 t2 t3 : T12)
    (fr sr : List Fmt.RoundView) (fg sg : Gs) (hlen : sr.length ≤ 2)
    (hf : (foldJ p j cur fc).decide t fr fg = .ok t1)
    (hs : (switchJ p j cur nxt last sc).decide t1 sr sg = .ok t2)
    (hb : (behindJ p (j + 1) nxt sc).decide t2 [] [] = .ok t3) :
    Nonempty (SwitchCheckpoint p j nxt last sc t1 t3 sg) := by
  obtain ⟨old, dest, n, hp, hi, hg⟩ := foldJ_fresh_group p j cur fc t t1 fr fg hf
  have hx := hs
  unfold switchJ at hx
  dsimp only at hx
  split at hx
  · rename_i old' dest' nx hp' hn
    obtain ⟨eo, ed⟩ := Passing.single.inj (hp'.symm.trans hp)
    subst eo
    subst ed
    obtain ⟨pair, hsw, _⟩ := bind_ok hx
    obtain ⟨rS, rC, rest, hrs⟩ := H2K.Out.switchE_two hsw
    have hrs' : sr = rS :: rC :: rest := hrs
    have hnrest : rest = [] := by
      rw [hrs'] at hlen
      exact List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst hnrest
    subst sr
    obtain ⟨out, row, L, theta, D, _, _, hd, hp3, _⟩ :=
      H2K.Sw.switchUnfolds p j cur nxt last sc t1 t2 t3 rS rC sg old' dest' nx
        he ha hp' hn hs hb
    have hn' := hn
    unfold stageAt at hn'
    rw [hi] at hn'
    have hnx := Option.some.inj hn'
    have hG : D.G = { code := n.1, maskCode := n.2 } :=
      Option.some.inj (hd.group0.symm.trans hg)
    have hG' : D.G = { code := nx.code, maskCode := nx.maskCode } := by
      rw [← hnx]
      exact hG
    exact ⟨⟨old', dest', nx, out, row, L, theta, D, hp', hn, hd, hp3, hG'⟩⟩
  · cases hx

namespace SwitchCheckpoint

def Checked {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs) : Prop :=
  ∃ G, (c.taken.stJ (switchTargetStage c.nx.code c.nx.maskCode c.nx.k c.nx.h 1)
    c.dest (H2K.Sw.othersOf last c.nx) t1.st).groups[c.dest]? = some G ∧
    ∀ r ∈ c.taken.rows,
      K12Shape.g28 (c.taken.stJ (switchTargetStage c.nx.code c.nx.maskCode c.nx.k c.nx.h 1)
        c.dest (H2K.Sw.othersOf last c.nx) t1.st) G r = true

theorem layout_eq {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs) :
    c.layout = {
      k := max (max c.nx.k c.nx.h) 1, h := c.nx.h,
      logEll := (t1.st.codes.base.getD c.nx.code default).logEll,
      logEllZk := (t1.st.codes.mask.getD c.nx.maskCode default).logEll,
      members := #[t1.st.oracles.size], kept := #[false],
      mainFirst := #[some 0], maskFirst := #[some 0] } := by
  have h := c.did.lay_eq (by rw [c.fresh]) (by rw [c.fresh])
  simpa only [c.fresh] using h

theorem layout_noKept {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs) :
    ∀ i, c.layout.kept.getD i false = false := by
  rw [c.layout_eq]
  intro i
  cases i <;> rfl

theorem row_noKept {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs) : c.row.kept = #[] :=
  c.did.noKept (by rw [c.fresh]) (by rw [c.fresh]) (by rw [c.fresh])

/-- All layout numbers are now plan-derived, including the terminal
theta batch's one extra row bit. -/
theorem width_eq {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs)
    (inst : StoredInstance) (hm : nxt ∈ storedStages inst)
    (hidx : p.nums.stages[j + 1]? = some nxt) (hcodes : codesFit p t1.st = true) :
    c.layout.k + c.layout.logEll = stageWidth nxt := by
  obtain ⟨hb, _, hk, hh⟩ := codesFit_at hcodes hidx c.next
  have hle := (stored_stage_dimensions hm).1
  rw [c.layout_eq]
  dsimp only
  rw [hb, hk, hh]
  change max (max nxt.k nxt.h) 1 + ceilLog2 nxt.C.l =
    max 1 nxt.k + ceilLog2 nxt.C.l
  congr 1
  omega

/-- The complete actual theta-batch envelope with no caller-supplied
width or kept facts. It applies at every stored nonterminal transition. -/
theorem theta_safe {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t2 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs)
    (inst : StoredInstance) (hm : nxt ∈ storedStages inst)
    (hidx : p.nums.stages[j + 1]? = some nxt) (hcodes : codesFit p t1.st = true)
    (hi : OnBytes.Means.InOrder t2.st)
    (hs : BeginShapeCertificate (First.Close.onSt t2.st))
    (hb : (behindJ p (j + 1) nxt cut).decide t2 [] [] = .ok t3) :
    Safe (stageWidth nxt) c.row.c := by
  obtain ⟨row, L, dest, hp, _, _, hsafe⟩ :=
    behindJ_certificate p (j + 1) nxt cut t2 t3 [] [] hi hs hb
  obtain ⟨er, eL⟩ := Passing.claim.inj (hp.symm.trans c.claim)
  subst row
  subst L
  have hw := c.width_eq inst hm hidx hcodes
  have hn : c.layout.k + c.layout.logEll ≤ 63 := by
    rw [hw]
    exact (stored_width_bounds inst nxt hm).1
  have h := hsafe c.layout_noKept hn
  rwa [hw] at h

theorem g28 {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs)
    (hc : Safe (t1.st.codes.base.getD c.old.code default).logEll c.old.c)
    (hk : c.old.kept = #[])
    (hw : switchRowBits (switchTargetStage c.nx.code c.nx.maskCode c.nx.k c.nx.h 1) .main +
      (t1.st.codes.base.getD c.nx.code default).logEll ≤ 63) :
    ∃ G, (c.taken.stJ (switchTargetStage c.nx.code c.nx.maskCode c.nx.k c.nx.h 1)
      c.dest (H2K.Sw.othersOf last c.nx) t1.st).groups[c.dest]? = some G ∧
      ∀ r ∈ c.taken.rows,
        K12Shape.g28 (c.taken.stJ (switchTargetStage c.nx.code c.nx.maskCode c.nx.k c.nx.h 1)
          c.dest (H2K.Sw.othersOf last c.nx) t1.st) G r = true :=
  switchDid_g28 c.did (by rw [c.fresh]) (Nat.two_pow_pos _) hc hk hw

theorem theta_envelope {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t2 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs)
    (inst : StoredInstance) (hm : nxt ∈ storedStages inst)
    (hidx : p.nums.stages[j + 1]? = some nxt) (hcodes : codesFit p t1.st = true)
    (hi : OnBytes.Means.InOrder t2.st)
    (hs : BeginShapeCertificate (First.Close.onSt t2.st))
    (hb : (behindJ p (j + 1) nxt cut).decide t2 [] [] = .ok t3) :
    ClaimEnvelope nxt c.row := by
  refine ⟨c.theta_safe inst hm hidx hcodes hi hs hb, ?_, c.row_noKept⟩
  obtain ⟨row, L, _, hp, _, hmask, _⟩ :=
    behindJ_certificate p (j + 1) nxt cut t2 t3 [] [] hi hs hb
  obtain ⟨er, eL⟩ := Passing.claim.inj (hp.symm.trans c.claim)
  subst row
  subst L
  obtain ⟨_, hz, _, hh⟩ := codesFit_at hcodes hidx c.next
  rw [c.layout_eq] at hmask
  dsimp only at hmask
  rw [hz, hh] at hmask
  exact hmask

theorem g28_stored {p : P12} {j : Nat} {nxt : Fmt.M1.Stage} {last : Bool}
    {cut : List Fmt.DeclaredRound} {t1 t3 : T12} {gs : Gs}
    (c : SwitchCheckpoint p j nxt last cut t1 t3 gs)
    (inst : StoredInstance) (hm : nxt ∈ storedStages inst)
    (hidx : p.nums.stages[j + 1]? = some nxt) (hcodes : codesFit p t1.st = true)
    (hc : Safe (t1.st.codes.base.getD c.old.code default).logEll c.old.c)
    (hk : c.old.kept = #[]) :
    ∃ G, (c.taken.stJ (switchTargetStage c.nx.code c.nx.maskCode c.nx.k c.nx.h 1)
      c.dest (H2K.Sw.othersOf last c.nx) t1.st).groups[c.dest]? = some G ∧
      ∀ r ∈ c.taken.rows,
        K12Shape.g28 (c.taken.stJ (switchTargetStage c.nx.code c.nx.maskCode c.nx.k c.nx.h 1)
          c.dest (H2K.Sw.othersOf last c.nx) t1.st) G r = true := by
  apply c.g28 hc hk
  obtain ⟨hb, _, hck, _⟩ := codesFit_at hcodes hidx c.next
  simp only [switchRowBits, switchTargetStage, OracleShape.rows, ceilLog2_two_pow, hb, hck]
  exact (Nat.add_le_add_right (Nat.le_max_right 1 nxt.k) _).trans
    (stored_width_bounds inst nxt hm).1

end SwitchCheckpoint
end FlashVerify.Lane.Prox.K12Shape
