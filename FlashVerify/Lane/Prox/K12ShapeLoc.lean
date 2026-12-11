import FlashVerify.Lane.Prox.K12ShapeSwitchPlan

/-! Draw counts are read from the public CS/LOC cut, including duplicate
draws. They are never the size of Positions.all (the deduplicated list). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open H2K.FoldLaw (bind_ok)
open H2K.Sw

/-- The L9 LOC guard pins the ordered draw-list length to the entry. -/
theorem locPositions_draw_count {i : Tw.L9.SwIn} {logN : Nat} {pos : Positions}
    (h : Tw.L9.locPositions i logN = .ok pos) : pos.draws.size = i.entry.poss := by
  have hx := h
  unfold Tw.L9.locPositions at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx
    · split at hx
      · cases hx
      · split at hx
        · cases hx
        · split at hx
          · cases hx
          · rename_i hfit
            have hf : i.drawn.elems.length = i.entry.drawE ∧
                i.drawn.poss.length = i.entry.poss ∧
                i.drawn.trits.length = i.entry.trits := by
              simpa only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true,
                beq_iff_eq, and_assoc] using hfit
            rw [(locPositions_ok h).2]
            simpa only [Positions.ofDraws, List.size_toArray] using hf.2.1

/-- In a block's actual round cut every position count is its public count. -/
theorem roundsFit_poss {ds : List Fmt.DeclaredRound} {rs : List Fmt.RoundView}
    (h : roundsFit ds rs = true) :
    rs.map (fun r => r.drawn.poss.length) = ds.map (fun d => d.entry.poss) := by
  induction ds generalizing rs with
  | nil => cases rs <;> simp_all [roundsFit]
  | cons d ds ih =>
    cases rs with
    | nil => cases h
    | cons r rs =>
      have hf := h
      simp only [roundsFit, Bool.and_eq_true, beq_iff_eq] at hf
      have hc : r.drawn.poss.length = d.entry.poss := hf.1.1.1.1.1.2
      simp only [List.map_cons, hc, ih hf.2]

/-- The concrete draw count in a successful switch's Did record is its CS
round's count, even when the positions repeat. -/
theorem did_draw_count (ft : Nat) (cols : List Tw.L9.Col) (old : SingleRows)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (S S' : Statement)
    (B B' : TreeBook) (roots : Nat) (out : Switched) (row : GroupRow) (L : GroupLayout)
    (theta : E) (D : Taken)
    (h : Did ft cols old T gp others S B roots S' B' out row L theta D) :
    out.positions.draws.size = D.rC.drawn.poss.length := by
  rw [h.positions]
  exact List.size_toArray

/-- Counts from the real switch call itself, before any block Fits
hypothesis is introduced. -/
theorem switchBehind_poss_count (i : Tw.L9.SwIn) (out : Tw.L9.SwOut)
    (h : Tw.L9.switchBehind i = .ok out) : i.drawn.poss.length = i.entry.poss := by
  rw [H2K.Sw.switchBehind_eq] at h
  cases hc : i.st.codes.base[i.old.code]? with
  | none => simp only [hc] at h; cases h
  | some c =>
    simp only [hc, pure_bind] at h
    obtain ⟨pos, hp, _⟩ := bind_ok h
    have hn := locPositions_draw_count hp
    rw [(H2K.Sw.locPositions_ok hp).2] at hn
    exact hn

/-- The CS draw count is fixed by its entry even for the bare H2K call.
The LOC view merely renames CS and removes theta; it retains poss. -/
theorem switchE_poss_count (old : SingleRows) (T : SwitchTarget) (gp : Nat)
    (others : Array OracleNotice) (withTheta : Bool) (s s' : H2K.PS)
    (out : Switched) (theta : E) (rS rC : Fmt.RoundView)
    (hrs : s.rounds = [rS, rC])
    (h : H2K.switchE old T gp others withTheta s = .ok ((out, theta), s')) :
    (s.entries[1]?).map (·.poss) = some rC.drawn.poss.length := by
  unfold H2K.switchE at h
  rw [hrs] at h
  split at h
  · rename_i e1 e2 es r1 r2 rs he hr
    cases hr
    dsimp only at h
    iterate 9 obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨sent, _, h⟩ := bind_ok h
    split at h
    · simp only [pure_bind] at h
      obtain ⟨sw, hs, hh⟩ := bind_ok h
      have hn := switchBehind_poss_count _ sw (H2K.JointK.mapError_ok hs)
      rw [he]
      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map]
      exact congrArg some hn.symm
    · cases h
  · cases h

/-- The actual K12 switch wrapper retains the link to its public cut. -/
theorem switchJ_poss_count (p : K12.P12) (j : Nat) (cur nxt : Fmt.M1.Stage)
    (last : Bool) (cut : List Fmt.DeclaredRound) (t t' : K12.T12)
    (rS rC : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (h : (K12.switchJ p j cur nxt last cut).decide t [rS, rC] gs = .ok t') :
    (cut[1]?).map (fun d => d.entry.poss) = some rC.drawn.poss.length := by
  unfold K12.switchJ at h
  dsimp only at h
  split at h
  · obtain ⟨pair, hs, _⟩ := bind_ok h
    rcases pair with ⟨⟨out, theta⟩, s'⟩
    have hc := switchE_poss_count _ _ _ _ _ _ s' out theta rS rC rfl hs
    change (((cut.map (·.entry))[1]?).map (·.poss)) = _ at hc
    rw [List.getElem?_map, Option.map_map] at hc
    exact hc
  · cases h

/-- Resolve the next closing using the public second entry of the cut. -/
theorem switchClosing_cut (ft : Nat) (cols : List Tw.L9.Col) (old : SingleRows)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (S S' : Statement)
    (B B' : TreeBook) (roots : Nat) (out : Switched) (row : GroupRow) (L : GroupLayout)
    (theta : E) (D : Taken) (dS dC : Fmt.DeclaredRound) (count : Nat)
    (hfit : roundsFit [dS, dC] [D.rS, D.rC] = true)
    (h : Did ft cols old T gp others S B roots S' B' out row L theta D) :
    ∃ p, switchClosing (Ground.Sh.stSh S) (First.Shape.formsOf S)
      (First.Shape.singleSh old) T gp others dC.entry.poss count = some p ∧
      p.batch = some (First.Shape.groupMk row) := by
  have hc := roundsFit_poss hfit
  have hn : out.positions.draws.size = dC.entry.poss :=
    (did_draw_count ft cols old T gp others S S' B B' roots out row L theta D h).trans
      (List.cons.inj (List.cons.inj hc).2).1
  rw [← hn]
  exact switchClosing_did ft cols old T gp others S S' B B' roots out row L theta D count h

end FlashVerify.Lane.Prox.K12Shape
