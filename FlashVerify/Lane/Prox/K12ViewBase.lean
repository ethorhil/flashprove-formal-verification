import FlashVerify.Lane.Prox.K12PlanBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes OnBytes.Means VerifiableInference.Desc

theorem list_modify_all {α : Type} (P : α → Prop) (f : α → α)
    (hf : ∀ x, P x → P (f x)) (xs : List α) (hx : ∀ x ∈ xs, P x) (i : Nat) :
    ∀ x ∈ xs.modify i f, P x := by
  induction xs generalizing i with
  | nil => simp only [List.modify_nil, List.not_mem_nil, false_implies, implies_true]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, List.forall_mem_cons]
      exact ⟨hf x (hx x (List.mem_cons_self ..)),
        fun y hy => hx y (List.mem_cons_of_mem x hy)⟩
    | succ i =>
      simp only [List.modify_succ_cons, List.forall_mem_cons]
      exact ⟨hx x (List.mem_cons_self ..),
        ih (fun y hy => hx y (List.mem_cons_of_mem x hy)) i⟩

theorem list_modify_obs {α β : Type} (obs : α → β) (f : α → α)
    (hf : ∀ x y, obs x = obs y → obs (f x) = obs (f y))
    {xs ys : List α} (h : xs.map obs = ys.map obs) (i : Nat) :
    (xs.modify i f).map obs = (ys.modify i f).map obs := by
  induction xs generalizing ys i with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.map_nil, List.map_cons, List.cons_ne_nil] at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases i with
      | zero =>
        simp only [List.modify_zero_cons, List.map_cons, List.cons.injEq]
        exact ⟨hf x y h.1, h.2⟩
      | succ i =>
        simp only [List.modify_succ_cons, List.map_cons, List.cons.injEq]
        exact ⟨h.1, ih h.2 i⟩

def maskSpent (S : Statement) (o : Nat) : Statement :=
  { S with oracles := S.oracles.modify o fun x => { x with spentAsMask := true } }

theorem maskSpent_extends (S : Statement) (o : Nat) : Extends S (maskSpent S o) :=
  Extends.of_shapes rfl (fun i => map_modify _ _ _ _ _ (fun _ => rfl))

theorem maskSpent_tableBits (S : Statement) (o i : Nat) (p : OnBytes.Part) :
    (maskSpent S o).tableBits i p = S.tableBits i p := by
  simp only [Statement.tableBits, Statement.rowBits, Statement.placeBits,
    maskSpent, Array.getElem?_modify]
  by_cases h : o = i
  · simp only [if_pos h]
    cases S.oracles[i]? <;> rfl
  · simp only [if_neg h]

theorem maskSpent_layout (S : Statement) (hi : InOrder S) (o g : Nat) :
    (maskSpent S o).layout g = S.layout g := by
  cases hg : S.groups[g]? with
  | none => simp only [← Own.layoutMade_eq, Own.layoutMade, maskSpent, hg]; rfl
  | some G =>
    rw [layout_eq S g G hg,
      layout_eq (maskSpent S o) g G (by exact hg),
      layoutOf_extends (maskSpent_extends S o) (hi.groups g G hg) rfl rfl rfl rfl]

theorem maskSpent_obs {S S' : Statement} (hs : statementObs S = statementObs S') (o : Nat) :
    statementObs (maskSpent S o) = statementObs (maskSpent S' o) := by
  have hc := congrArg Prod.fst hs
  have ho := congrArg (fun x => x.2.1) hs
  have hg := congrArg (fun x => x.2.2) hs
  have hm := list_modify_obs oracleObs (fun x => { x with spentAsMask := true })
    (fun x y he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      exact Prod.ext (congrArg (fun z => { z with spentAsMask := true }) h1) h2) ho o
  exact Prod.ext hc (Prod.ext (by simpa [maskSpent, statementObs, Array.toList_modify] using hm) hg)

def baseDone (t : K12.T12) (star a : Nat) : K12.T12 :=
  { t with st := maskSpent t.st star, book := { t.book with trees := t.book.trees.modify a fun x => { x with lists := x.lists + 1 } }, pass := .nothing, mask := none }

theorem baseDone_view {t t' : K12.T12} (h : SEquiv t t') (star a : Nat) :
    SEquiv (baseDone t star a) (baseDone t' star a) := by
  have hb := congrArg K12.T12.book h.1
  have hg := congrArg K12.T12.g h.1
  have hr := congrArg K12.T12.roots h.1
  dsimp only at hb hg hr
  refine ⟨?_, maskSpent_obs h.2.1 star, rfl⟩
  simp only [baseDone, hb, hg, hr]

theorem baseDone_invariant {t : K12.T12} (hs : StateShape t) (ho : StateOrder t)
    (hi : StateRows t) (hb : StateBounds t) (star a : Nat) :
    StateShape (baseDone t star a) ∧ StateOrder (baseDone t star a) ∧
      StateRows (baseDone t star a) ∧ StateBounds (baseDone t star a) := by
  have he (i : Nat) (p : OnBytes.Part) := maskSpent_tableBits t.st star i p
  have hr (r : Row) : RowShape (maskSpent t.st star) r = RowShape t.st r := by
    simp only [RowShape, K12Shape.ShapeOk, he]
  have hrb (r : Row) : RowBounds (maskSpent t.st star) r = RowBounds t.st r := by
    simp only [RowBounds, he]
  have samples {P : Row → Prop}
      (hp : ∀ o ∈ t.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, P r) :
      ∀ o ∈ (maskSpent t.st star).oracles.toList, ∀ r ∈ o.sampleRows.toList, P r := by
    rw [maskSpent, Array.toList_modify]
    exact list_modify_all (fun o : OnBytes.Oracle => ∀ r ∈ o.sampleRows.toList, P r)
      (fun x => { x with spentAsMask := true }) (fun _ h => h) _ hp star
  refine ⟨⟨?_, ?_, trivial⟩, ⟨ho.1, samples ho.2.1, trivial⟩,
    hi.onOracle star _ (fun _ => rfl) (fun _ => rfl), ?_⟩
  · change ∀ g ∈ t.st.groups.toList, ∀ r ∈ g.rows.toList, RowShape (maskSpent t.st star) r
    simpa only [hr] using hs.1
  · simpa only [baseDone, hr] using samples hs.2.1
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [baseDone, he] using hb.1
    · intro g L hL
      exact hb.2.1 g L ((maskSpent_layout t.st hi star g) ▸ hL)
    · change ∀ g ∈ t.st.groups.toList, ∀ r ∈ g.rows.toList, RowBounds (maskSpent t.st star) r
      simpa only [hrb] using hb.2.2.1
    · simpa only [baseDone, hrb] using samples hb.2.2.2

theorem baseDone_planRel {plan : List Fmt.M1.Stage} {t t' : K12.T12}
    (h : PlanRel plan SEquiv t t') (star a : Nat) :
    PlanRel plan SEquiv (baseDone t star a) (baseDone t' star a) := by
  have h1 := baseDone_invariant h.2.1.1.2.1.1 h.2.1.1.2.1.2 h.2.1.2.1 h.2.2.1 star a
  have h2 := baseDone_invariant h.2.1.1.2.2.1 h.2.1.1.2.2.2 h.2.1.2.2 h.2.2.2 star a
  exact ⟨h.1, ⟨⟨baseDone_view h.2.1.1.1 star a,
    ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩, h1.2.2.1, h2.2.2.1⟩,
    h1.2.2.2, h2.2.2.2⟩

theorem claimObs_fields {r r' : GroupRow} (h : claimObs r = claimObs r') :
    r.d = r'.d ∧ r.target = r'.target ∧ r.kept.isEmpty = r'.kept.isEmpty ∧
      SameDeltaView r.c r'.c := by
  have hm := congrArg Prod.fst h
  have hd := congrArg GroupRow.d hm
  have ht := congrArg GroupRow.target hm
  have hk := congrArg List.length (congrArg (fun x => x.2.2) h)
  change r.d = r'.d at hd
  change r.target = r'.target at ht
  simp only [claimObs, List.length_map, Array.length_toList] at hk
  exact ⟨hd, ht, by simp only [Array.isEmpty, hk],
    (formObs_eq_iff _ _).mp (congrArg (fun x => x.2.1) h)⟩

theorem passObs_claim {t t' : K12.T12} (h : SEquiv t t')
    {r : GroupRow} {L : GroupLayout} (hp : t.pass = .claim r L) :
    ∃ r', t'.pass = .claim r' L ∧ claimObs r = claimObs r' := by
  have hh := h.2.2
  rw [hp] at hh
  cases hp' : t'.pass <;> simp only [hp', passObs] at hh
  case nothing => cases hh
  case single => cases hh
  case switched => cases hh
  case claim r' L' =>
    have he := PassObs.claim.inj hh
    obtain ⟨he, hL⟩ := he
    subst L'
    exact ⟨r', rfl, he⟩

/-- A successful lastMember check supplies the extra row bit used by BASE. -/
theorem lastMember_k {L : GroupLayout} {m : Nat} (h : K12.lastMember L = some m) : L.k = 1 := by
  unfold K12.lastMember at h
  split at h
  · rename_i hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact hb.1.1.1.1.1
  · cases h

/-- Raw BASE arrays agree from the common state invariant and the successful
form-fit guard, even when the Statement contains other differing forms. -/
theorem base_dense_view {t t' : K12.T12} (h : RowsRel SEquiv t t')
    {r r' : GroupRow} {L : GroupLayout} (hp : t.pass = .claim r L)
    (hp' : t'.pass = .claim r' L) (hr : claimObs r = claimObs r')
    (hk : L.k = 1) (n : Nat)
    (hf : Own.formFits (r.c.fixLow [zeroE]) n = true) :
    K12.dense (r.c.fixLow [zeroE]) n = K12.dense (r'.c.fixLow [zeroE]) n := by
  have hs := h.1.2.1.1
  have hs' := h.1.2.2.1
  have ho := h.1.2.1.2
  have ho' := h.1.2.2.2
  simp only [StateShape, hp, hp', StateOrder] at hs hs' ho ho'
  have hv := (claimObs_fields hr).2.2.2
  have hshape : K12Shape.shape r.c = K12Shape.shape r'.c := hv.1
  have hfit := K12Shape.safe_fit ⟨hs.2.2.1, ho.2.2.1⟩
  have hfit' := K12Shape.safe_fit ⟨hs'.2.2.1, ho'.2.2.1⟩
  have hf' : Own.formFits (r'.c.fixLow [zeroE]) n = true := by
    rw [← formFits_congr (K12Shape.order_fixLow ho.2.2.1 [zeroE] oneE)
      (K12Shape.order_fixLow ho'.2.2.1 [zeroE] oneE)
      (by rw [K12Shape.shape_fixLow, K12Shape.shape_fixLow, hshape]) n]
    exact hf
  apply dense_congr_of_delta
    (fixLow_value_congr hv.2 [zeroE] oneE
      (fixOk_of_formFits [zeroE] (by simp [hk]) hfit)
      (fixOk_of_formFits [zeroE] (by simp [hk]) hfit')) n
  · intro v hv
    exact ((Own.formFits_iff _ _).mp hf).1 v hv |>.1
  · intro v hv
    exact ((Own.formFits_iff _ _).mp hf').1 v hv |>.1

theorem lastPairOk_frontStatement (P : Prox.BasePar) (S : Statement)
    (c : Params.IoppStage) (m star : Nat) :
    K12.lastPairOk P (frontStatement S) c m star = K12.lastPairOk P S c m star := by
  unfold K12.lastPairOk
  simp only [frontStatement, Array.getElem?_map]
  cases S.codes.base[c.code]? <;> cases S.codes.mask[c.maskCode]? <;>
    cases S.oracles[m]? <;> cases S.oracles[star]? <;> rfl

private theorem ci_bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ci_named_ok {α : Type} {x : Option α} {a : α} {msg : String}
    (h : named msg x = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem ci_need_ok {b : Bool} {u : Unit} {msg : String}
    (h : need msg b = .ok u) : b = true := by
  cases b with
  | false => cases h
  | true => rfl

def basePositions (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) : Bool :=
  match rs, gs with
  | [_, rB], [g] => g.map (·.1) == Fmt.listOf rB.drawn.poss
  | _, _ => false

/-- The actual successful BASE guard data; no view-transport assumption. -/
structure BaseReady (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : K12.T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) where
  row : GroupRow
  layout : GroupLayout
  stage : Params.IoppStage
  eL : Fmt.DeclaredRound
  eB : Fmt.DeclaredRound
  cl : Prox.BaseClaim
  cl' : Prox.BaseClaim
  m : Nat
  star : Nat
  a : Nat
  pass_eq : t.pass = .claim row layout
  stage_eq : K12.stageAt p j cur = some stage
  cut_eq : cut = [eL, eB]
  claim_eq : K12.claimAt t.st.codes stage row = some cl
  fit : (t.st.codes.base[stage.code]?).any
    (fun k => Own.formFits (row.c.fixLow [zeroE]) (ceilLog2 k.ell)) = true
  base_ok : Prox.baseDecide (K12.basePar p cur) cl rs gs = .ok cl'
  positions : basePositions rs gs = true
  member : K12.lastMember layout = some m
  mask_eq : t.mask = some star
  pair : K12.lastPairOk (K12.basePar p cur) t.st stage m star = true
  tree : K12.lastTree (K12.basePar p cur) t.book m star = some a

theorem baseReady_of_success (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t out : K12.T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64)))
    (h : (K12.baseJ5 p j cur cut).decide t rs gs = .ok out) :
    ∃ b : BaseReady p j cur cut t rs gs, out = baseDone t b.star b.a := by
  unfold K12.baseJ5 at h
  dsimp only at h
  split at h
  · rename_i row L c eL eB hp hc
    obtain ⟨cl, hcl, h⟩ := ci_bind_ok h
    obtain ⟨_, hfit, h⟩ := ci_bind_ok h
    obtain ⟨cl', hb, h⟩ := ci_bind_ok h
    obtain ⟨_, hpos, h⟩ := ci_bind_ok h
    obtain ⟨m, hm, h⟩ := ci_bind_ok h
    obtain ⟨star, hstar, h⟩ := ci_bind_ok h
    obtain ⟨_, hpair, h⟩ := ci_bind_ok h
    obtain ⟨a, ha, h⟩ := ci_bind_ok h
    have hout : out = baseDone t star a := (Except.ok.inj h).symm
    exact ⟨⟨row, L, c, eL, eB, cl, cl', m, star, a, hp, hc, rfl,
      ci_named_ok hcl, ci_need_ok hfit, hb, ci_need_ok hpos,
      ci_named_ok hm, ci_named_ok hstar, ci_need_ok hpair, ci_named_ok ha⟩, hout⟩
  · cases h

theorem BaseReady.success {p : K12.P12} {j : Nat} {cur : Fmt.M1.Stage}
    {cut : List Fmt.DeclaredRound} {t : K12.T12} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (b : BaseReady p j cur cut t rs gs) :
    (K12.baseJ5 p j cur cut).decide t rs gs = .ok (baseDone t b.star b.a) := by
  simp only [K12.baseJ5, b.pass_eq, b.stage_eq, b.cut_eq]
  simp only [b.claim_eq, named, bind, Except.bind, b.fit, need, b.base_ok,
    b.member, b.mask_eq, b.pair, b.tree, pure, Except.pure, ite_true]
  change (need "the base case: the columns do not stand at the list of the drawn positions"
    (basePositions rs gs) >>= fun _ => .ok (baseDone t b.star b.a)) = _
  have hp : need "the base case: the columns do not stand at the list of the drawn positions"
      (basePositions rs gs) = .ok () := by
    unfold need
    rw [b.positions]
    rfl
  rw [hp]
  rfl

theorem BaseReady.view {p : K12.P12} {j : Nat} {cur : Fmt.M1.Stage}
    {cut : List Fmt.DeclaredRound} {t t' : K12.T12} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (b : BaseReady p j cur cut t rs gs)
    (h : RowsRel SEquiv t t') :
    ∃ b' : BaseReady p j cur cut t' rs gs, b'.star = b.star ∧ b'.a = b.a := by
  obtain ⟨r', hp', hr⟩ := passObs_claim h.1.1 b.pass_eq
  have fields := claimObs_fields hr
  have hshape : K12Shape.shape b.row.c = K12Shape.shape r'.c := fields.2.2.2.1
  have hc : t.st.codes = t'.st.codes := congrArg Prod.fst h.1.1.2.1
  have hbook := congrArg K12.T12.book h.1.1.1
  have hmask := congrArg K12.T12.mask h.1.1.1
  dsimp only at hbook hmask
  obtain ⟨code, hcode, hfit⟩ := (Option.any_eq_true _ _).1 b.fit
  have hd := base_dense_view h b.pass_eq hp' hr (lastMember_k b.member) _ hfit
  have ho := h.1.2.1.2
  have ho' := h.1.2.2.2
  simp only [StateOrder, b.pass_eq, hp'] at ho ho'
  have hf' : Own.formFits (r'.c.fixLow [zeroE]) (ceilLog2 code.ell) = true := by
    rw [← formFits_congr (K12Shape.order_fixLow ho.2.2.1 [zeroE] oneE)
      (K12Shape.order_fixLow ho'.2.2.1 [zeroE] oneE)
      (by rw [K12Shape.shape_fixLow, K12Shape.shape_fixLow, hshape])]
    exact hfit
  have hcl : K12.claimAt t'.st.codes b.stage r' = some b.cl := by
    rw [← hc]
    have he : K12.claimAt t.st.codes b.stage b.row = K12.claimAt t.st.codes b.stage r' := by
      simp only [K12.claimAt, hcode, bind, Option.bind, fields.2.2.1, hd,
        fields.1, fields.2.1]
    rw [← he]
    exact b.claim_eq
  have hp : K12.lastPairOk (K12.basePar p cur) t'.st b.stage b.m b.star = true := by
    rw [← lastPairOk_frontStatement, ← frontStatement_congr h.1.1.2.1,
      lastPairOk_frontStatement]
    exact b.pair
  refine ⟨{ b with row := r', pass_eq := hp', claim_eq := hcl, fit := ?_, mask_eq := hmask ▸ b.mask_eq, pair := hp, tree := hbook ▸ b.tree }, rfl, rfl⟩
  rw [← hc, hcode]
  exact hf'

open FlashVerify.Contract FlashVerify.Compose

/-- Full guarded BASE transport for the common state relation. All stored
forms may differ; no terminal exact-Statement restriction is used. -/
theorem base_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (PlanRel plan SEquiv)
      ((K12.guardedProximityTestParts.base p j cur cut).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (K12.ranged cut (K12.baseJ5 p j cur cut)).decide t rs gs = .ok out at hd
  change ∃ out', (K12.ranged cut (K12.baseJ5 p j cur cut)).decide t' rs gs = .ok out' ∧ _
  unfold K12.ranged at hd ⊢
  dsimp only at hd ⊢
  obtain ⟨u, hu, hd⟩ := ci_bind_ok hd
  obtain ⟨b, rfl⟩ := baseReady_of_success p j cur cut t out rs gs hd
  obtain ⟨b', hs, ha⟩ := b.view hr.2.1
  refine ⟨baseDone t' b.star b.a, ?_, baseDone_planRel hr b.star b.a⟩
  rw [hu]
  simpa only [bind, Except.bind, hs, ha] using b'.success

end FlashVerify.Lane.Prox.K12CoeffIndep
