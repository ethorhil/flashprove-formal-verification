import FlashVerify.Lane.Prox.K12LiveParts

/-! The frame's two additional guards also respect the common live relation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc
open FlashVerify.Contract FlashVerify.Compose

noncomputable section

def groupMeta (S : Statement) (g : Nat) (L : GroupLayout) :
    Option (Fmt.M1.Code × Fmt.M1.Code × Nat × Nat) :=
  match S.groups[g]? with
  | some G =>
    match S.codes.base[G.code]?, S.codes.mask[G.maskCode]? with
    | some c, some z => some (⟨c.logN, c.ell, c.r⟩, ⟨z.logN, z.ell, z.r⟩, L.k, L.h)
    | _, _ => none
  | none => none

theorem groupMeta_frontStatement (S : Statement) (g : Nat) (L : GroupLayout) :
    groupMeta (frontStatement S) g L = groupMeta S g L := by
  simp only [groupMeta, frontStatement, Array.getElem?_map]
  cases S.groups[g]? <;> rfl

private theorem group_claim_eq (t : K12.T12) (r : GroupRow) (L : GroupLayout) :
    K12.guardedProximityTestParts.group { t with pass := .claim r L } =
      groupMeta t.st t.g L := by
  simp only [K12.guardedProximityTestParts]
  unfold groupMeta
  cases t.st.groups[t.g]? <;> rfl

theorem group_view {t t' : K12.T12} (h : SEquiv t t') :
    K12.guardedProximityTestParts.group t = K12.guardedProximityTestParts.group t' := by
  have hp := h.2.2
  have hg := congrArg K12.T12.g h.1
  dsimp only at hg
  cases hx : t.pass <;> cases hy : t'.pass <;> simp only [hx, hy, passObs] at hp
  all_goals try (cases hp; done)
  case nothing.nothing => simp only [K12.guardedProximityTestParts, hx, hy]
  case single.single => simp only [K12.guardedProximityTestParts, hx, hy]
  case switched.switched => simp only [K12.guardedProximityTestParts, hx, hy]
  case claim.claim r L r' L' =>
    obtain ⟨_, rfl⟩ := PassObs.claim.inj hp
    simp only [K12.guardedProximityTestParts, hx, hy]
    calc
      _ = groupMeta t.st t.g L := by
        simpa only [K12.guardedProximityTestParts] using group_claim_eq t r L
      _ = groupMeta t'.st t'.g L := by
        rw [← groupMeta_frontStatement t.st, frontStatement_congr h.2.1, hg,
          groupMeta_frontStatement]
      _ = _ := by
        simpa only [K12.guardedProximityTestParts] using (group_claim_eq t' r' L).symm

theorem maskCame_view {t t' : K12.T12} (h : SEquiv t t') :
    K12.guardedProximityTestParts.maskCame t =
      K12.guardedProximityTestParts.maskCame t' := by
  have hm := congrArg K12.T12.mask h.1
  change t.mask = t'.mask at hm
  exact congrArg Option.isSome hm

theorem asks_view (ft : Nat) (plan : List Fmt.M1.Stage) (name : String) (place : Place)
    (test : K12.T12 → Bool) (h : ∀ t t', SEquiv t t' → test t = test t') :
    Composition.PartTransport ft (LiveRel plan) (K12.asks name place test) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (need name (test t)).map (fun _ => t) = .ok out at hd
  change ∃ out', (need name (test t')).map (fun _ => t') = .ok out' ∧ _
  rw [← h t t' hr.1.2.1.1.1]
  cases hn : need name (test t) with
  | error err => simp only [hn, Except.map] at hd; cases hd
  | ok u =>
    simp only [hn, Except.map, Except.ok.injEq] at hd
    subst out
    exact ⟨t', rfl, hr⟩

namespace Live

theorem group_guard_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12)
    (first : Fmt.M1.Stage) :
    Composition.PartTransport ft (LiveRel plan)
      (K12.asks "the group is not the first stage's" p.place
        (fun t => (K12.guardedProximityTestParts.group t).any (K12.firstFits first))) :=
  asks_view ft plan _ _ _ (fun _ _ h => congrArg (Option.any (K12.firstFits first)) (group_view h))

theorem mask_guard_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12) :
    Composition.PartTransport ft (LiveRel plan)
      (K12.asks "the next mask has not come" p.place
        (fun t => !p.early || K12.guardedProximityTestParts.maskCame t)) :=
  asks_view ft plan _ _ _ (fun _ _ h => congrArg (fun x => !p.early || x) (maskCame_view h))

end Live
end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
