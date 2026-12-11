import FlashVerify.Lane.Prox.K12FoldTransport
import FlashVerify.Lane.Prox.K12LiveGuards
import FlashVerify.Lane.Prox.K12ShapeRunSwitch

/-! Whole-kind composition with stage-indexed relations. Input relation: LiveRel
on the stored plan. Per part: FRONT, BAT (adds codesFit and no kept form), the
group guard (adds the first stage's row bits), then per stage FOLD, SWITCH,
BEHIND and the mask guard, which re-establish the next stage's tie from the
actual fold/switch/behind runs on each side (K12-6S's switch checkpoint), and
finally BASE. The SWITCH transport is an explicit premise (`SwitchTransport`). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc
open FlashVerify.Contract FlashVerify.Compose K12Stages

noncomputable section

/-! ### Lists of blocks between two relations -/

def StepsT (ft : Nat) (bs : List (Block K12.T12 Unit)) (R R' : K12.T12 → K12.T12 → Prop) :
    Prop :=
  ∀ (ws : List BWit) (t t' out : K12.T12), R t t' → steps ft bs ws t = some out →
    ∃ out', steps ft bs ws t' = some out' ∧ R' out out'

theorem stepsT_nil {ft : Nat} {R R' : K12.T12 → K12.T12 → Prop}
    (h : ∀ t t', R t t' → R' t t') : StepsT ft [] R R' := by
  intro ws t t' out hr hs
  cases ws with
  | nil => cases hs; exact ⟨t', rfl, h _ _ hr⟩
  | cons _ _ => simp [steps] at hs

theorem stepsT_cons {ft : Nat} {b : Block K12.T12 Unit} {bs : List (Block K12.T12 Unit)}
    {R M R' : K12.T12 → K12.T12 → Prop} (hb : PartTransport2 ft R M b)
    (hs : StepsT ft bs M R') : StepsT ft (b :: bs) R R' := by
  intro ws t t' out hr h
  cases ws with
  | nil => simp [steps] at h
  | cons w ws =>
    obtain ⟨mid, hm, he⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨mid', hm', hr'⟩ := hb w t t' mid hr hm
    obtain ⟨out', he', hr''⟩ := hs ws mid mid' out hr' he
    exact ⟨out', by simp only [steps, hm', Option.bind_some]; exact he', hr''⟩

theorem stepsT_append {ft : Nat} {as bs : List (Block K12.T12 Unit)}
    {R M R' : K12.T12 → K12.T12 → Prop} (ha : StepsT ft as R M) (hb : StepsT ft bs M R') :
    StepsT ft (as ++ bs) R R' := by
  intro ws t t' out hr h
  have hl := steps_length h
  have hn : (ws.take as.length).length = as.length := by
    simp only [List.length_take, List.length_append] at hl ⊢; omega
  have hs := steps_append (ft := ft) as bs (ws.take as.length) (ws.drop as.length) t hn
  rw [List.take_append_drop] at hs
  rw [hs] at h
  obtain ⟨mid, hm, he⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨mid', hm', hr'⟩ := ha _ t t' mid hr hm
  obtain ⟨out', he', hr''⟩ := hb _ mid mid' out hr' he
  refine ⟨out', ?_, hr''⟩
  rw [← List.take_append_drop as.length ws]
  exact steps_append_of hm' he'

theorem partTransport2_mono {ft : Nat} {b : Block K12.T12 Unit}
    {R0 R R' R1 : K12.T12 → K12.T12 → Prop} (h0 : ∀ t t', R0 t t' → R t t')
    (h1 : ∀ t t', R' t t' → R1 t t') (h : PartTransport2 ft R R' b) :
    PartTransport2 ft R0 R1 b := by
  intro w t t' out hr hs
  obtain ⟨out', hs', hr'⟩ := h w t t' out (h0 _ _ hr) hs
  exact ⟨out', hs', h1 _ _ hr'⟩

/-- Add a per-side property that a successful step establishes. -/
theorem partTransport2_side {ft : Nat} {b : Block K12.T12 Unit}
    {R R' : K12.T12 → K12.T12 → Prop} {P Q : K12.T12 → Prop}
    (h : PartTransport2 ft R R' b) (hl : ∀ t t', R t t' → P t) (hr : ∀ t t', R t t' → P t')
    (hq : ∀ x w out, P x → blockStep ft b x w = some out → Q out) :
    PartTransport2 ft R (fun a a' => R' a a' ∧ Q a ∧ Q a') b := by
  intro w t t' out hrel hs
  obtain ⟨out', hs', hr'⟩ := h w t t' out hrel hs
  exact ⟨out', hs', hr', hq t w out (hl _ _ hrel) hs, hq t' w out' (hr _ _ hrel) hs'⟩

private theorem need_true {n : String} {b : Bool} {u : Unit} (h : need n b = .ok u) :
    b = true := by
  cases b
  · cases h
  · rfl

private theorem named_ok {α : Type} {x : Option α} {a : α} {msg : String}
    (h : named msg x = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem decide_of_step {ft : Nat} {b : Block K12.T12 Unit} {t u : K12.T12} {w : BWit}
    (h : blockStep ft b t w = some u) : ∃ rs gs, b.decide t rs gs = .ok u ∧
      rs.length = b.rounds.length := by
  have hx := Block.step_ok.1 (blockStep_eq_some.1 h)
  refine ⟨_, _, hx.2.2.1, ?_⟩
  rw [List.length_map]
  exact rounds_length_of_step h

/-! ### Codes are never changed -/

theorem begun_codes (S : Statement) (g : Nat) (G : Group) :
    (OnBytes.Slice.begun S g G).codes = S.codes := by
  unfold OnBytes.Slice.begun
  rw [OnBytes.Slice.closeLedgers_codes]

def BatSide (p : K12.P12) (t : K12.T12) : Prop :=
  CodesOk p t ∧ ∀ r L, t.pass = .claim r L → r.kept = #[]

def BatRel (p : K12.P12) (t t' : K12.T12) : Prop :=
  LiveRel p.nums.stages t t' ∧ BatSide p t ∧ BatSide p t'

theorem batJ_side {p : K12.P12} {cut : List Fmt.DeclaredRound} {t u : K12.T12}
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : (K12.batJ p cut).decide t rs gs = .ok u) : CodesOk p u := by
  unfold K12.batJ at h
  dsimp only at h
  split at h
  · obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨e, r, b, _, _, hst⟩ := batE_checkpoint hx
    obtain ⟨G, _, _, hd⟩ := beginRunP_inv b.begin_eq
    have hc : u.st.codes = t.st.codes := by
      rw [(back_fields h).1, hst, hd, begun_codes]; rfl
    show K12.codesFit p u.st = true
    unfold K12.codesFit
    rw [hc]
    exact need_true h1
  · cases h

theorem bat_side {ft : Nat} {p : K12.P12} {l : K12.Laid} {t u : K12.T12} {w : BWit}
    (h : blockStep ft (K12.batAt K12.guardedProximityTestParts p l : Block K12.T12 Unit) t w =
      some u) : BatSide p u := by
  obtain ⟨rs, gs, hd, _⟩ := decide_of_step h
  change (K12.ranged _ _).decide t rs gs = .ok u at hd
  unfold K12.ranged at hd
  dsimp only at hd
  obtain ⟨_, _, hd⟩ := bind_ok hd
  obtain ⟨_, _, hd⟩ := bind_ok hd
  obtain ⟨v, hv, hd⟩ := bind_ok hd
  obtain ⟨_, hk, hd⟩ := bind_ok hd
  obtain ⟨_, _, hd⟩ := bind_ok hd
  simp only [pure, Except.pure, Except.ok.injEq] at hd
  subst hd
  refine ⟨batJ_side hv, fun r L hp => ?_⟩
  have hk' : K12.noKept v = true := need_true hk
  simp only [K12.noKept, hp, Bool.and_eq_true] at hk'
  exact Array.isEmpty_iff.mp hk'.1

theorem behindJ_codes {p : K12.P12} {j : Nat} {next : Fmt.M1.Stage}
    {cut : List Fmt.DeclaredRound} {t u : K12.T12} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (h : (K12.behindJ p j next cut).decide t rs gs = .ok u) : u.st.codes = t.st.codes := by
  unfold K12.behindJ at h
  dsimp only at h
  split at h
  · rename_i out theta dest hp
    obtain ⟨z, hz, hback⟩ := bind_ok h
    have hcs := named_ok hz
    obtain ⟨input, d', hb, _, _, hps⟩ := csBehind_inv _ out theta dest hcs
    obtain ⟨G, _, _, hd⟩ := beginRunP_inv hb
    rw [(back_fields hback).1, hps]
    change d'.st.codes = _
    rw [hd, begun_codes]
    rfl
  · cases h

/-! ### The head: FRONT, BAT and the group guard -/

theorem head_transport (ft : Nat) (p : K12.P12) (first : Fmt.M1.Stage) (l : K12.Laid) :
    StepsT ft (headParts K12.guardedProximityTestParts p first l)
      (LiveRel p.nums.stages) (FoldRel p first) := by
  unfold headParts
  refine stepsT_cons (partTransport2_of_one ft (Live.front_view ft _ p [] _ _)) ?_
  refine stepsT_cons (M := BatRel p) ?_ ?_
  · have hb := partTransport2_of_one ft (Live.bat_view ft p.nums.stages p
      ((l.take 1).map (·.1)) (l.take 1) "the batching" p.place)
    exact partTransport2_side (P := fun _ => True) hb (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ _ hs => bat_side hs)
  refine stepsT_cons ?_ (stepsT_nil fun _ _ h => h)
  intro w t t' out hr hs
  obtain ⟨out', hs', hr'⟩ := Live.group_guard_view ft p.nums.stages p first w t t' out hr.1 hs
  have side : ∀ x y w, BatSide p x →
      blockStep ft (K12.asks "the group is not the first stage's" p.place
        (fun t => (K12.guardedProximityTestParts.group t).any (K12.firstFits first)) :
          Block K12.T12 Unit) x w = some y → FoldSide p first y := by
    intro x y w hx hy
    obtain ⟨rs, gs, hd, _⟩ := decide_of_step hy
    change (need _ _).map (fun _ => x) = .ok y at hd
    cases hn : need "the group is not the first stage's"
        ((K12.guardedProximityTestParts.group x).any (K12.firstFits first)) with
    | error e => rw [hn] at hd; cases hd
    | ok _ =>
      rw [hn] at hd
      simp only [Except.map, Except.ok.injEq] at hd
      subst hd
      have hg : ((K12.guardedProximityTestParts.group x).any (K12.firstFits first)) = true :=
        need_true hn
      refine ⟨hx.1, fun r L hp => ⟨fun _ => ?_, hx.2 r L hp⟩⟩
      revert hg
      simp only [K12.guardedProximityTestParts, hp]
      cases x.st.groups[x.g]? with
      | none => simp
      | some G =>
        dsimp only
        cases x.st.codes.base[G.code]? <;> cases x.st.codes.mask[G.maskCode]?
        · simp
        · simp
        · simp
        · intro h
          simp only [Option.any_some, K12.firstFits, Bool.and_eq_true] at h
          exact beq_iff_eq.mp h.1.2
  exact ⟨out', hs', hr', side t out w hr.2.1 hs, side t' out' w hr.2.2 hs'⟩

/-! ### A stage: FOLD, SWITCH, BEHIND, mask guard -/

/-- **Open premise (SWITCH)**: the guarded switch block transports CodesRel. -/
def SwitchTransport (ft : Nat) (p : K12.P12) : Prop :=
  ∀ (j : Nat) (cur next : Fmt.M1.Stage) (last : Bool) (l : K12.Laid),
    PartTransport2 ft (CodesRel p) (CodesRel p)
      (K12.switchAt K12.guardedProximityTestParts p j cur next last l : Block K12.T12 Unit)

def FoldHist (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage) (fc : List Fmt.DeclaredRound)
    (t1 : K12.T12) : Prop :=
  ∃ t0 fr fg, (K12.foldJ p j cur fc).decide t0 fr fg = .ok t1

def SwitchHist (p : K12.P12) (j : Nat) (cur next : Fmt.M1.Stage) (last : Bool)
    (fc sc : List Fmt.DeclaredRound) (t2 : K12.T12) : Prop :=
  ∃ t1, FoldHist p j cur fc t1 ∧ ∃ (sr : List Fmt.RoundView) (sg : List (List (Nat × List UInt64))),
    sr.length ≤ 2 ∧ (K12.switchJ p j cur next last sc).decide t1 sr sg = .ok t2

def BehindHist (p : K12.P12) (j : Nat) (cur next : Fmt.M1.Stage) (last : Bool)
    (fc sc : List Fmt.DeclaredRound) (t3 : K12.T12) : Prop :=
  ∃ t2, SwitchHist p j cur next last fc sc t2 ∧
    (K12.behindJ p (j + 1) next sc).decide t2 [] [] = .ok t3

theorem stageBounds_h {plan : List Fmt.M1.Stage} (h : PlanBounds plan) {s : Fmt.M1.Stage}
    (hs : s ∈ plan) : s.h ≤ stageRowBits s := by
  have hb := List.all_eq_true.mp h.1 s hs
  simp only [stageBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.2

/-- The next stage's tie, from the actual fold, switch and behind runs (K12-6S). -/
theorem tie_of_hist {p : K12.P12} (he : p.early = true) (ha : p.answers = 1)
    (hpb : PlanBounds p.nums.stages) {j : Nat} {cur next : Fmt.M1.Stage} {last : Bool}
    {fc sc : List Fmt.DeclaredRound} (hnx : p.nums.stages[j + 1]? = some next)
    {t3 : K12.T12} (h : BehindHist p j cur next last fc sc t3) :
    ∀ r L, t3.pass = .claim r L → (next.k ≠ 0 → L.k = next.k) ∧ r.kept = #[] := by
  obtain ⟨t2, ⟨t1, ⟨t0, fr, fg, hf⟩, sr, sg, hlen, hs⟩, hb⟩ := h
  obtain ⟨c⟩ := K12Shape.fold_switch_checkpoint p he ha j cur next last fc sc t0 t1 t2 t3
    fr sr fg sg hlen hf hs hb
  intro r L hp
  have hc := c.claim
  rw [hp] at hc
  obtain ⟨rfl, rfl⟩ := K12.Passing.claim.inj hc
  refine ⟨fun hk => ?_, c.row_noKept⟩
  have hl := congrArg GroupLayout.k c.layout_eq
  obtain ⟨i, _, hnx'⟩ := stageAt_inv c.next
  have hk' : c.nx.k = next.k := by rw [hnx']
  have hh' : c.nx.h = next.h := by rw [hnx']
  have hb' := stageBounds_h hpb (List.mem_of_getElem? hnx)
  simp only [stageRowBits] at hb'
  rw [hl]
  dsimp only
  rw [hk', hh']
  omega

theorem behind_decide_nil {ft : Nat} {p : K12.P12} {j : Nat} {next : Fmt.M1.Stage}
    {cut : List Fmt.DeclaredRound} {name : String} {place : Place} {t u : K12.T12} {w : BWit}
    (h : blockStep ft ((K12.guardedProximityTestParts.batBehind p j next cut).at name place [] :
      Block K12.T12 Unit) t w = some u) :
    (K12.behindJ p j next cut).decide t [] [] = .ok u := by
  have hx := Block.step_ok.1 (blockStep_eq_some.1 h)
  have h1 := hx.1
  cases hr : w.1 with
  | nil =>
    have := hx.2.2.1
    rw [hr] at this
    exact this
  | cons r rs =>
    rw [hr] at h1
    simp [roundsFit, K12.Part.at] at h1

theorem stage_transport (ft : Nat) (p : K12.P12) (he : p.early = true) (ha : p.answers = 1)
    (hsw : SwitchTransport ft p) (j : Nat) (cur next : Fmt.M1.Stage) (last : Bool)
    (l : K12.Laid) (hpb : PlanBounds p.nums.stages)
    (hj : p.nums.stages[j]? = some cur) (hnx : p.nums.stages[j + 1]? = some next) :
    StepsT ft (stageParts K12.guardedProximityTestParts p j cur next last l)
      (FoldRel p cur) (FoldRel p next) := by
  let fc := (l.take (1 + cur.k)).map (·.1)
  let sc := ((l.drop (1 + cur.k)).take 2).map (·.1)
  unfold stageParts
  -- FOLD
  refine stepsT_cons (M := fun a a' => CodesRel p a a' ∧ FoldHist p j cur fc a ∧
    FoldHist p j cur fc a') ?_ ?_
  · refine partTransport2_side (P := fun _ => True)
      (fold_view ft p j cur next fc (l.take (1 + cur.k)) "the fold" p.place hj hnx)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) ?_
    intro x w out _ hs
    obtain ⟨rs, gs, hd, _⟩ := decide_of_step hs
    change (K12.ranged fc (K12.foldJ p j cur fc)).decide x rs gs = .ok out at hd
    unfold K12.ranged at hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    exact ⟨x, rs, gs, hd⟩
  -- SWITCH
  refine stepsT_cons (M := fun a a' => CodesRel p a a' ∧ SwitchHist p j cur next last fc sc a ∧
    SwitchHist p j cur next last fc sc a') ?_ ?_
  · refine partTransport2_side (P := FoldHist p j cur fc)
      (partTransport2_mono (fun _ _ h => h.1) (fun _ _ h => h) (hsw j cur next last l))
      (fun _ _ h => h.2.1) (fun _ _ h => h.2.2) ?_
    intro x w out hx hs
    obtain ⟨rs, gs, hd, hlen⟩ := decide_of_step hs
    change (K12.ranged sc (K12.switchJ p j cur next last sc)).decide x rs gs = .ok out at hd
    unfold K12.ranged at hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    refine ⟨x, hx, rs, gs, ?_, hd⟩
    rw [hlen]
    change (((l.drop (1 + cur.k)).take 2).map (·.1)).length ≤ 2
    simp only [List.length_map, List.length_take]
    omega
  -- BEHIND
  refine stepsT_cons (M := fun a a' => LiveRel p.nums.stages a a' ∧
    (CodesOk p a ∧ BehindHist p j cur next last fc sc a) ∧
    (CodesOk p a' ∧ BehindHist p j cur next last fc sc a')) ?_ ?_
  · refine partTransport2_side
      (P := fun x => CodesOk p x ∧ SwitchHist p j cur next last fc sc x)
      (partTransport2_mono (fun _ _ h => h.1.1) (fun _ _ h => h)
        (partTransport2_of_one ft (Live.behind_view ft p.nums.stages p (j + 1) next sc []
          "the batching behind the switch" p.place)))
      (fun _ _ h => ⟨h.1.2.1, h.2.1⟩) (fun _ _ h => ⟨h.1.2.2, h.2.2⟩) ?_
    intro x w out hx hs
    have hd := behind_decide_nil hs
    refine ⟨?_, x, hx.2, hd⟩
    show K12.codesFit p out.st = true
    unfold K12.codesFit
    rw [behindJ_codes hd]
    exact hx.1
  -- the mask guard
  refine stepsT_cons ?_ (stepsT_nil fun _ _ h => h)
  intro w t t' out hr hs
  obtain ⟨out', hs', hr'⟩ := Live.mask_guard_view ft p.nums.stages p w t t' out hr.1 hs
  have same : ∀ x y w, blockStep ft (K12.asks "the next mask has not come" p.place
      (fun t => !p.early || K12.guardedProximityTestParts.maskCame t) :
        Block K12.T12 Unit) x w = some y → y = x := by
    intro x y w hy
    obtain ⟨rs, gs, hd, _⟩ := decide_of_step hy
    change (need _ _).map (fun _ => x) = .ok y at hd
    cases hn : need "the next mask has not come"
        (!p.early || K12.guardedProximityTestParts.maskCame x) with
    | error e => rw [hn] at hd; cases hd
    | ok _ =>
      rw [hn] at hd
      simp only [Except.map, Except.ok.injEq] at hd
      exact hd.symm
  have e1 := same t out w hs
  have e2 := same t' out' w hs'
  refine ⟨out', hs', hr', ?_, ?_⟩
  · rw [e1]; exact ⟨hr.2.1.1, tie_of_hist he ha hpb hnx hr.2.1.2⟩
  · rw [e2]; exact ⟨hr.2.2.1, tie_of_hist he ha hpb hnx hr.2.2.2⟩

theorem getElem?_of_drop {l : List Fmt.M1.Stage} {j : Nat} {cur : Fmt.M1.Stage}
    {rest : List Fmt.M1.Stage} (h : l.drop j = cur :: rest) : l[j]? = some cur := by
  have := congrArg (fun x => x[0]?) h
  simpa [List.getElem?_drop] using this

theorem drop_succ_of {l : List Fmt.M1.Stage} {j : Nat} {cur : Fmt.M1.Stage}
    {rest : List Fmt.M1.Stage} (h : l.drop j = cur :: rest) : l.drop (j + 1) = rest := by
  rw [← List.drop_drop, h]
  rfl

theorem partsFrom_transport (ft : Nat) (p : K12.P12) (he : p.early = true) (ha : p.answers = 1)
    (hsw : SwitchTransport ft p) (hpb : PlanBounds p.nums.stages) :
    ∀ (rest : List Fmt.M1.Stage) (j : Nat) (cur : Fmt.M1.Stage) (l : K12.Laid),
      p.nums.stages.drop j = cur :: rest →
      StepsT ft (partsFrom K12.guardedProximityTestParts p j cur rest l)
        (FoldRel p cur) (LiveRel p.nums.stages) := by
  intro rest
  induction rest with
  | nil =>
    intro j cur l _
    unfold partsFrom
    refine stepsT_cons ?_ (stepsT_nil fun _ _ h => h)
    exact partTransport2_mono (fun _ _ h => h.1) (fun _ _ h => h)
      (partTransport2_of_one ft (Live.base_view ft p.nums.stages p j cur _ l "the base case"
        p.place))
  | cons next rest ih =>
    intro j cur l hd
    unfold partsFrom
    have hj := getElem?_of_drop hd
    have hd' := drop_succ_of hd
    have hnx := getElem?_of_drop hd'
    exact stepsT_append (stage_transport ft p he ha hsw j cur next rest.isEmpty l hpb hj hnx)
      (ih (j + 1) next _ hd')

theorem k12Parts_transport (ft : Nat) (p : K12.P12) (he : p.early = true) (ha : p.answers = 1)
    (hsw : SwitchTransport ft p) (hpb : PlanBounds p.nums.stages) (first : Fmt.M1.Stage)
    (rest : List Fmt.M1.Stage) (hs : p.nums.stages = first :: rest) (l : K12.Laid) :
    StepsT ft (k12Parts K12.guardedProximityTestParts p first rest l)
      (LiveRel p.nums.stages) (LiveRel p.nums.stages) := by
  unfold k12Parts
  exact stepsT_append (head_transport ft p first l)
    (partsFrom_transport ft p he ha hsw hpb rest 0 first _ (by rw [hs]; rfl))

/-- **Whole guarded K12 kind, forward transport** under LiveRel on the stored plan. -/
theorem kind_live_transport (ft : Nat) (p : K12.P12) (first : Fmt.M1.Stage)
    (rest : List Fmt.M1.Stage) (ds : List Fmt.DeclaredRound)
    (hs : p.nums.stages = first :: rest) (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) (he : p.early = true) (ha : p.answers = 1)
    (hpb : PlanBounds p.nums.stages) (hsw : SwitchTransport ft p)
    (w : BWit) (t t' out : K12.T12) (hrel : LiveRel p.nums.stages t t')
    (h : blockStep ft (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit)
      t w = some out) :
    ∃ out', blockStep ft (K12.proximityTestKind K12.guardedProximityTestParts p :
      Block K12.T12 Unit) t' w = some out' ∧ LiveRel p.nums.stages out out' := by
  obtain ⟨ws, hw, hsteps⟩ := k12_steps_inv K12.guardedProximityTestParts p first rest ds hs hr ho
    w t out h
  obtain ⟨out', he', hr'⟩ := k12Parts_transport ft p he ha hsw hpb first rest hs _ ws t t' out
    hrel hsteps
  refine ⟨out', ?_, hr'⟩
  rw [← hw]
  exact k12_steps K12.guardedProximityTestParts p first rest ds hs hr ho ws t' out' he'

/-- **Whole guarded K12 kind**: LiveRel-related inputs give two refusals or two
LiveRel-related outputs. Only the SWITCH transport is an open premise. -/
theorem kind_live_outcomes (ft : Nat) (p : K12.P12) (first : Fmt.M1.Stage)
    (rest : List Fmt.M1.Stage) (ds : List Fmt.DeclaredRound)
    (hs : p.nums.stages = first :: rest) (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) (he : p.early = true) (ha : p.answers = 1)
    (hpb : PlanBounds p.nums.stages) (hsw : SwitchTransport ft p)
    (w : BWit) (t t' : K12.T12) (hrel : LiveRel p.nums.stages t t') :
    match blockStep ft (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit) t w,
      blockStep ft (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit) t' w with
    | none, none => True
    | some out, some out' => LiveRel p.nums.stages out out'
    | _, _ => False := by
  cases h : blockStep ft (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit)
      t w with
  | none =>
    cases h' : blockStep ft (K12.proximityTestKind K12.guardedProximityTestParts p :
        Block K12.T12 Unit) t' w with
    | none => trivial
    | some out' =>
      obtain ⟨out, he', _⟩ := kind_live_transport ft p first rest ds hs hr ho he ha hpb hsw
        w t' t out' (liveRel_symm _ hrel) h'
      rw [h] at he'
      cases he'
  | some out =>
    obtain ⟨out', he', hro⟩ := kind_live_transport ft p first rest ds hs hr ho he ha hpb hsw
      w t t' out hrel h
    rw [he']
    exact hro

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
