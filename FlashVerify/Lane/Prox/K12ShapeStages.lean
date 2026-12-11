import FlashVerify.Lane.Prox.K12ShapeOrder

/-! Order through the actual guarded K12 stage traversal, including theta batching.
The incoming store invariant is supplied once, at test entry. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12
open OnBytes.Slice.ProxRun (OrderForm OrderRow)
open VerifiableInference.Desc.First.Shape
open H2K.FoldLaw (bind_ok got_ok)
open H2K.Out (like_P5)
open H2K.JointK

def SingleOrder (old : SingleRows) : Prop :=
  OrderForm old.c ∧ ∀ k ∈ old.kept.toList, OrderForm k.c

def PassingOrder : Passing → Prop
  | .nothing => True
  | .claim row _ => OrderG row
  | .single old _ => SingleOrder old
  | .switched _ _ _ => True

def TestOrder (t : T12) : Prop := StoreOrder t.st ∧ PassingOrder t.pass

theorem bat_order (S S' : Statement) (g : Nat) (e : Fmt.Entry) (r : Fmt.RoundView)
    (row : GroupRow) (L : GroupLayout) (ho : StoreOrder S)
    (h : First.Close.bat S g e r = .ok (row, L, S')) :
    StoreOrder S' ∧ OrderG row ∧
      ∃ p, storeClosing (Ground.Sh.stSh S) (formsOf S) g 0 = some p ∧
        p.batch = some (groupMk row) := by
  unfold First.Close.bat at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨pair, hb, h⟩ := bind_ok h
  rcases pair with ⟨input, d⟩
  dsimp only at h
  obtain ⟨chi, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨row', hr, he⟩ := bind_ok h
  cases he
  have hb := got_ok hb
  have hr := got_ok hr
  have hs := storeOrder_beginRunP (First.Close.onSt S) d g input ho hb
  have hi := storeOrder_beginRun (First.Close.onSt S) d g input ho hb
  obtain ⟨p, hp, hm⟩ := storeClosing_beginRun_after (First.Close.onSt S) d g input
    (Ground.Sh.stSh S) (formsOf S) rfl rfl [] hb
  have heq := shape_batch d.st g input chi
  rw [hr, Option.map_some, hm.bits, hm.group, hm.layout, hm.rows] at heq
  exact ⟨hs, batch_order hi hr, p, hp, heq.symm⟩

theorem batJ_order (p : P12) (cut : List Fmt.DeclaredRound) (t t' : T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) (ho : StoreOrder t.st)
    (h : (batJ p cut).decide t rs gs = .ok t') : TestOrder t' := by
  unfold batJ at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨pair, hb, h⟩ := bind_ok h
    rcases pair with ⟨⟨row, L⟩, s⟩
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := H2K.JointK.back_ok h
    unfold H2K.batE at hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok hb
      obtain ⟨value, hr, hb⟩ := bind_ok hb
      cases hb
      obtain ⟨hs, ho', _⟩ := bat_order t.st _ t.g _ _ _ _ ho (H2K.JointK.mapError_ok hr)
      exact ⟨hs, ho'⟩
    · cases hb
  · cases h

theorem foldJ_order (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (ho : TestOrder t)
    (h : (foldJ p j cur cut).decide t rs gs = .ok t') :
    TestOrder t' ∧ ∃ old dest, t'.pass = .single old dest ∧ SingleOrder old := by
  unfold foldJ at h
  dsimp only at h
  split at h
  · rename_i row L cu n hp hc hn
    have hrow : OrderG row := by
      have hh := ho.2
      rw [hp] at hh
      exact hh
    obtain ⟨pair, hf, h⟩ := bind_ok h
    rcases pair with ⟨old, s⟩
    obtain ⟨next, hg, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := H2K.JointK.back_ok h
    unfold H2K.foldE at hf
    obtain ⟨_, _, hf⟩ := bind_ok hf
    obtain ⟨_, _, hf⟩ := bind_ok hf
    obtain ⟨pair, hfd, hf⟩ := bind_ok hf
    rcases pair with ⟨out, d⟩
    cases hf
    have hfd := H2K.JointK.mapError_ok hfd
    have hstore := storeOrder_foldD _ _ _ _ _ _ _ _ _ ho.1 hfd
    obtain ⟨_, hc', _, hk'⟩ := foldD_shape_order _ _ _ _ _ _ _ _ _ hrow hfd
    unfold H2K.newGroupE at hg
    cases hnew : Ground.newGroupP d n.1 n.2 with
    | none => simp only [hnew, H2K.opt, Except.map] at hg; cases hg
    | some v =>
      simp only [hnew, H2K.opt, Except.map] at hg
      cases hg
      unfold Ground.newGroupP at hnew
      split at hnew
      · cases hnew
        exact ⟨⟨storeOrder_withGroup d.st hstore n.1 n.2, hc', hk'⟩,
          out, d.st.groups.size, rfl, hc', hk'⟩
      · cases hnew
  · cases h

theorem switchDid_order (ft : Nat) (cols : List Tw.L9.Col) (old : SingleRows)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (S S' : Statement)
    (B B' : TreeBook) (roots : Nat) (out : Switched) (row : GroupRow) (L : GroupLayout)
    (theta : E) (D : H2K.Sw.Taken) (ho : StoreOrder S) (hc : SingleOrder old)
    (h : H2K.Sw.Did ft cols old T gp others S B roots S' B' out row L theta D) :
    StoreOrder S' ∧ OrderG row := by
  have hsmp : OrderRow D.sample := send_order S.codes T.shape S.oracles.size
    ⟨D.z T S, D.beta⟩ 0 D.smp h.form
  have ha : StoreOrder (D.stA T others S) :=
    storeOrder_admitted _ (storeOrder_stSent S ho _) _ _ _ _ (by
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact hsmp)
  have hj : StoreOrder (D.stJ T gp others S) :=
    storeOrder_joined _ (storeOrder_ledgerShut _ ha T _) gp _ false D.G
  have hr : ∀ r ∈ D.rows, OrderRow r :=
    swRows_order _ old T _ #[] out.positions D.y D.rows hc.1 hc.2 hj.2 h.rows
  have hR : StoreOrder (D.stR T gp others S) := storeOrder_withRows _ hj gp D.rows hr
  have hG : (D.stR T gp others S).groups[gp]? = some (D.grown S) := by
    exact OnBytes.Slice.withRows_group gp D.rows (D.stJ T gp others S) _
      (OnBytes.Slice.joined_group _ gp S.oracles.size false D.G h.group)
  have hinput := storeOrder_runRows hR gp (D.grown S) hG
  rw [h.st]
  exact ⟨storeOrder_begun _ hR gp (D.grown S), batch_order hinput h.row⟩

theorem switchBehindJ_order (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (j : Nat) (cur nxt : Fmt.M1.Stage) (last : Bool) (cut : List Fmt.DeclaredRound)
    (t1 t2 t3 : T12) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (hlen : rs.length ≤ 2) (ho : TestOrder t1)
    (h1 : (switchJ p j cur nxt last cut).decide t1 rs gs = .ok t2)
    (h2 : (behindJ p (j + 1) nxt cut).decide t2 [] [] = .ok t3) : TestOrder t3 := by
  have hx := h1
  unfold switchJ at hx
  dsimp only at hx
  split at hx
  · rename_i old gp nx hp hn
    have hc : SingleOrder old := by
      have hh := ho.2
      rw [hp] at hh
      exact hh
    obtain ⟨pair, hsw, _⟩ := bind_ok hx
    obtain ⟨rS, rC, rest, hrs⟩ := H2K.Out.switchE_two hsw
    have hrs' : rs = rS :: rC :: rest := hrs
    have hrest : rest = [] := by
      rw [hrs'] at hlen
      exact List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst hrest
    subst hrs'
    obtain ⟨out, row, L, theta, D, _, _, hd, hp', _⟩ :=
      H2K.Sw.switchUnfolds p j cur nxt last cut t1 t2 t3 rS rC gs old gp nx
        he ha hp hn h1 h2
    obtain ⟨hs, hr⟩ := switchDid_order p.nums.firstTree (keyed p cut gs) old
      (switchTargetStage nx.code nx.maskCode nx.k nx.h 1) gp (H2K.Sw.othersOf last nx)
      t1.st t3.st t1.book t3.book t1.roots out row L theta D ho.1 hc hd
    exact ⟨hs, by rw [hp']; exact hr⟩
  · cases hx

theorem baseJ5_order (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (ho : TestOrder t)
    (h : (baseJ5 p j cur cut).decide t rs gs = .ok t') : TestOrder t' := by
  unfold baseJ5 at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨star, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h
    exact ⟨storeOrder_spent t.st ho.1 star, trivial⟩
  · cases h

/-- No per-stage order premise: it is threaded through every actual part. -/
theorem stages_order (p : P12) (he : p.early = true) (ha : p.answers = 1) :
    ∀ (rest : List Fmt.M1.Stage) (j : Nat) (cur : Fmt.M1.Stage) (la : Laid)
      (t t' : T12) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))),
      TestOrder t →
      (stagesFrom guardedProximityTestParts p j cur rest la : Blk').decide t rs gs = .ok t' →
      TestOrder t'
  | [], j, cur, la, t, t', rs, gs, ho, h => by
    rw [stagesFrom_last] at h
    exact baseJ5_order p j cur _ t t' rs gs ho (ranged_ok _ _ _ _ _ _ h).1
  | nxt :: rest, j, cur, la, t, t', rs, gs, ho, h => by
    obtain ⟨t1, t2, t3, hf, hsw, hbehind, _, hrest⟩ :=
      (stagesFrom_ok guardedProximityTestParts p j cur nxt rest la t t' rs gs).1 h
    have ho1 := (foldJ_order p j cur _ t t1 _ _ ho ((like_P5 p).fold _ _ _ _ _ _ _ hf)).1
    have hlen : ((rs.drop (foldAt guardedProximityTestParts p j cur la : Blk').rounds.length).take
        (switchAt guardedProximityTestParts p j cur nxt rest.isEmpty la : Blk').rounds.length).length ≤ 2 := by
      refine (List.length_take_le _ _).trans ?_
      show (((la.drop (1 + cur.k)).take 2).map (·.1)).length ≤ 2
      rw [List.length_map]
      exact List.length_take_le _ _
    have ho3 := switchBehindJ_order p he ha j cur nxt rest.isEmpty _ t1 t2 t3 _ _ hlen ho1
      ((like_P5 p).switch _ _ _ _ _ _ _ _ _ hsw) ((like_P5 p).behind _ _ _ _ _ hbehind)
    exact stages_order p he ha rest (j + 1) nxt _ t3 t' _ _ ho3 hrest

/-- Whole guarded test: all primitive makers preserve store order. -/
theorem guarded_order (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (ho : StoreOrder t.st)
    (h : (proximityTestKind guardedProximityTestParts p : Blk').decide t rs gs = .ok t') :
    TestOrder t' := by
  obtain ⟨first, rest, ds, tF, t1, _, _, hfront, hbat, _, hst⟩ :=
    k12_ok guardedProximityTestParts p t t' rs gs h
  have ht : tF = t := by
    have hf := (like_P5 p).front _ _ hfront
    unfold frontJ at hf
    dsimp only at hf
    split at hf
    · obtain ⟨_, _, hf⟩ := bind_ok hf
      cases hf
      rfl
    · cases hf
  subst ht
  have ho1 := batJ_order p _ tF t1 _ _ ho ((like_P5 p).bat _ _ _ _ _ hbat)
  exact stages_order p he ha rest 0 first _ t1 t' _ _ ho1 hst

/-- Identities of all form checks at a boundary, with the order invariant removed. -/
def PassingChecks (S : Statement) : Passing → Prop
  | .nothing => True
  | .claim row _ =>
      (∀ F, Own.foldRowFits S F row = foldRowFitsS
        (S.codes.base.getD F.code default).ell (S.codes.mask.getD F.maskCode default).ell
        (fun o => S.tableBits o .main) F (groupMk row)) ∧
      (∀ v, Own.formFits (row.c.fixLow [zeroE]) v = formFitsS ((shape row.c).fixLow 1) v)
  | .single old _ =>
      (∀ v, Own.formFits old.c v = formFitsS (shape old.c) v) ∧
      ∀ k ∈ old.kept.toList, ∀ v, Own.formFits k.c v = formFitsS (shape k.c) v
  | .switched _ _ _ => True

theorem passing_checks (t : T12) (ho : TestOrder t) : PassingChecks t.st t.pass := by
  cases hp : t.pass with
  | nothing => trivial
  | switched out theta dest => trivial
  | claim row L =>
    have hrow : OrderG row := by have hh := ho.2; rw [hp] at hh; exact hh
    exact ⟨fun _ => foldRowFits_eq hrow, fun v => base_formFits_eq hrow.1 v⟩
  | single old dest =>
    have hc : SingleOrder old := by have hh := ho.2; rw [hp] at hh; exact hh
    exact ⟨fun v => formFits_eq hc.1 v, fun k hk v => formFits_eq (hc.2 k hk) v⟩

/-- An extracted trace of the actual stage calls. It certifies intermediate
boundaries too, rather than just the final (empty) passing field. -/
inductive StageOrderTrace (p : P12) : List Fmt.M1.Stage → Nat → Fmt.M1.Stage → T12 → T12 → Prop
  | base {j cur t t'} (cut : List Fmt.DeclaredRound) (rs : List Fmt.RoundView)
      (gs : List (List (Nat × List UInt64))) (ho : TestOrder t)
      (hcheck : PassingChecks t.st t.pass)
      (h : (baseJ5 p j cur cut).decide t rs gs = .ok t') :
      StageOrderTrace p [] j cur t t'
  | next {j cur nxt rest t t1 t2 t3 t'}
      (fc sc : List Fmt.DeclaredRound) (fr sr : List Fmt.RoundView)
      (fg sg : List (List (Nat × List UInt64)))
      (ho : TestOrder t) (ho1 : TestOrder t1) (ho3 : TestOrder t3)
      (hcheck : PassingChecks t.st t.pass) (hcheck1 : PassingChecks t1.st t1.pass)
      (hf : (foldJ p j cur fc).decide t fr fg = .ok t1)
      (hs : (switchJ p j cur nxt rest.isEmpty sc).decide t1 sr sg = .ok t2)
      (hb : (behindJ p (j + 1) nxt sc).decide t2 [] [] = .ok t3)
      (tail : StageOrderTrace p rest (j + 1) nxt t3 t') :
      StageOrderTrace p (nxt :: rest) j cur t t'

theorem stages_order_trace (p : P12) (he : p.early = true) (ha : p.answers = 1) :
    ∀ (rest : List Fmt.M1.Stage) (j : Nat) (cur : Fmt.M1.Stage) (la : Laid)
      (t t' : T12) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))),
      TestOrder t →
      (stagesFrom guardedProximityTestParts p j cur rest la : Blk').decide t rs gs = .ok t' →
      StageOrderTrace p rest j cur t t'
  | [], j, cur, la, t, t', rs, gs, ho, h => by
    rw [stagesFrom_last] at h
    exact .base _ rs gs ho (passing_checks t ho) (ranged_ok _ _ _ _ _ _ h).1
  | nxt :: rest, j, cur, la, t, t', rs, gs, ho, h => by
    obtain ⟨t1, t2, t3, hf, hsw, hbehind, _, hrest⟩ :=
      (stagesFrom_ok guardedProximityTestParts p j cur nxt rest la t t' rs gs).1 h
    have hf' := (like_P5 p).fold _ _ _ _ _ _ _ hf
    have hs' := (like_P5 p).switch _ _ _ _ _ _ _ _ _ hsw
    have hb' := (like_P5 p).behind _ _ _ _ _ hbehind
    have ho1 := (foldJ_order p j cur _ t t1 _ _ ho hf').1
    have hlen : ((rs.drop (foldAt guardedProximityTestParts p j cur la : Blk').rounds.length).take
        (switchAt guardedProximityTestParts p j cur nxt rest.isEmpty la : Blk').rounds.length).length ≤ 2 := by
      refine (List.length_take_le _ _).trans ?_
      show (((la.drop (1 + cur.k)).take 2).map (·.1)).length ≤ 2
      rw [List.length_map]
      exact List.length_take_le _ _
    have ho3 := switchBehindJ_order p he ha j cur nxt rest.isEmpty _ t1 t2 t3 _ _ hlen ho1 hs' hb'
    exact .next _ _ _ _ _ _ ho ho1 ho3 (passing_checks t ho) (passing_checks t1 ho1)
      hf' hs' hb' (stages_order_trace p he ha rest (j + 1) nxt _ t3 t' _ _ ho3 hrest)

theorem guarded_order_trace (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (ho : StoreOrder t.st)
    (h : (proximityTestKind guardedProximityTestParts p : Blk').decide t rs gs = .ok t') :
    ∃ first rest t1, p.nums.stages = first :: rest ∧
      TestOrder t1 ∧ StageOrderTrace p rest 0 first t1 t' := by
  obtain ⟨first, rest, ds, tF, t1, hs, _, hfront, hbat, _, hst⟩ :=
    k12_ok guardedProximityTestParts p t t' rs gs h
  have ht : tF = t := by
    have hf := (like_P5 p).front _ _ hfront
    unfold frontJ at hf
    dsimp only at hf
    split at hf
    · obtain ⟨_, _, hf⟩ := bind_ok hf
      cases hf
      rfl
    · cases hf
  subst ht
  have ho1 := batJ_order p _ tF t1 _ _ ho ((like_P5 p).bat _ _ _ _ _ hbat)
  exact ⟨first, rest, t1, hs, ho1, stages_order_trace p he ha rest 0 first _ t1 t' _ _ ho1 hst⟩

end FlashVerify.Lane.Prox.K12Shape
