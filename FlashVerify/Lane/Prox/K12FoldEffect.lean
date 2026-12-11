import FlashVerify.Lane.Prox.K12StoreGrow
import FlashVerify.Lane.Prox.K12FoldView
import FlashVerify.Lane.Prox.K12MetadataView
import Johnson.Desc.K10.Honest.OnShape
import Johnson.Desc.Own.FoldMean
import Johnson.Desc.First.Close.Law.CloseMeans

/-! The actual FOLD maker `First.Close.foldD` under the normalized observation:
receive (both mask branches), mask guards, spending, the row guard and the
complete output. Metadata guards are compared through the coefficient-free
statement shape `stSh`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section

/-! ### Coefficient-free metadata -/

theorem stSh_front (S : Statement) : Ground.Sh.stSh (frontStatement S) = Ground.Sh.stSh S := by
  simp [Ground.Sh.stSh, frontStatement, Ground.Sh.orcSh, Ground.Sh.grpSh, Function.comp_def]

theorem stSh_congr {S S' : Statement} (h : statementObs S = statementObs S') :
    Ground.Sh.stSh S = Ground.Sh.stSh S' := by
  rw [← stSh_front S, ← stSh_front S', frontStatement_congr h]

theorem foldShapeFits_congr {S S' : Statement} (h : statementObs S = statementObs S')
    (F : FoldShape) : Own.foldShapeFits S F = Own.foldShapeFits S' F := by
  rw [← ProofFile.Honest.K10.YesFree.foldShapeFitsS_eq, ← ProofFile.Honest.K10.YesFree.foldShapeFitsS_eq,
    stSh_congr h]

theorem foldMaskFits_congr {S S' : Statement} (h : statementObs S = statementObs S')
    (F : FoldShape) (fresh : Nat) : Own.foldMaskFits S F fresh = Own.foldMaskFits S' F fresh := by
  rw [← ProofFile.Honest.K10.YesFree.foldMaskFitsS_eq,
    ← ProofFile.Honest.K10.YesFree.foldMaskFitsS_eq, stSh_congr h]

theorem spend_ok_congr {S S' : Statement} (h : statementObs S = statementObs S') (o : Nat) :
    Ground.ok (Ground.spendAsMaskL S o) = Ground.ok (Ground.spendAsMaskL S' o) := by
  rw [← Ground.Sh.spendG_eq, ← Ground.Sh.spendG_eq, stSh_congr h]

theorem named_ok_of_ok {l : Ground.Clauses} (h : Ground.ok l = true) :
    First.Close.named l = .ok () :=
  (First.Close.named_ok_iff l ()).2 (List.all_eq_true.mp h)

theorem ok_of_named_ok {l : Ground.Clauses} {u : Unit} (h : First.Close.named l = .ok u) :
    Ground.ok l = true :=
  List.all_eq_true.mpr ((First.Close.named_ok_iff l u).1 h)

/-! ### Statement effects of FOLD -/

theorem statementObs_stSent {S S' : Statement} (h : statementObs S = statementObs S')
    (sent : Array OracleNotice) :
    statementObs (OnBytes.Slice.stSent S sent) = statementObs (OnBytes.Slice.stSent S' sent) := by
  have hc := congrArg (fun x => x.1) h
  have ho := congrArg (fun x => x.2.1) h
  have hg := congrArg (fun x => x.2.2) h
  dsimp only [statementObs] at hc ho hg
  simp only [statementObs, OnBytes.Slice.stSent, Array.toList_append, List.map_append, hc, ho, hg]

def spendOracle (x : OnBytes.Oracle) : OnBytes.Oracle := { x with spentAsMask := true }

theorem oracleObs_spend (x : OnBytes.Oracle) :
    oracleObs (spendOracle x) = ({ (oracleObs x).1 with spentAsMask := true }, (oracleObs x).2) :=
  rfl

theorem statementObs_spend {S S' : Statement} (h : statementObs S = statementObs S') (o : Nat) :
    statementObs { S with oracles := S.oracles.modify o spendOracle } =
      statementObs { S' with oracles := S'.oracles.modify o spendOracle } := by
  have hc := congrArg (fun x => x.1) h
  have ho := congrArg (fun x => x.2.1) h
  have hg := congrArg (fun x => x.2.2) h
  dsimp only [statementObs] at hc ho hg
  have hoi : ∀ i : Nat, (S.oracles[i]?).map oracleObs = (S'.oracles[i]?).map oracleObs := by
    intro i
    have := congrArg (fun l => l[i]?) ho
    simpa only [List.getElem?_map, Array.getElem?_toList] using this
  have hm : (S.oracles.modify o spendOracle).toList.map oracleObs =
      (S'.oracles.modify o spendOracle).toList.map oracleObs := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_modify]
    have hi := hoi i
    split
    · cases hA : S.oracles[i]? <;> cases hB : S'.oracles[i]? <;>
        simp only [hA, hB, Option.map_none, Option.map_some, Option.some.injEq,
          reduceCtorEq] at hi ⊢
      rw [oracleObs_spend, oracleObs_spend, hi]
    · exact hi
  simp only [statementObs, hc, hg, hm]

theorem statementObs_withGroup {S S' : Statement} (h : statementObs S = statementObs S')
    (a b : Nat) :
    statementObs (Ground.withGroup S a b) = statementObs (Ground.withGroup S' a b) := by
  have hc := congrArg (fun x => x.1) h
  have ho := congrArg (fun x => x.2.1) h
  have hg := congrArg (fun x => x.2.2) h
  dsimp only [statementObs] at hc ho hg
  simp only [statementObs, Ground.withGroup, Array.toList_push, List.map_append, hc, ho, hg]

theorem dstate_parts {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d') :
    statementObs d.st = statementObs d'.st ∧ d.book = d'.book ∧ d.roots = d'.roots ∧
      d.opened = d'.opened := by
  have hs := congrArg Prod.fst h
  have hd : ({ d with st := {} } : _root_.Desc.Plain.DState Unit) = { d' with st := {} } :=
    congrArg Prod.snd h
  have hb := congrArg _root_.Desc.Plain.DState.book hd
  have hr := congrArg _root_.Desc.Plain.DState.roots hd
  have ho := congrArg _root_.Desc.Plain.DState.opened hd
  exact ⟨hs, hb, hr, ho⟩

theorem dstateObs_mk {d d' : _root_.Desc.Plain.DState Unit}
    (hs : statementObs d.st = statementObs d'.st) (hb : d.book = d'.book)
    (hr : d.roots = d'.roots) (ho : d.opened = d'.opened) : dstateObs d = dstateObs d' := by
  rcases d with ⟨st, book, roots, opened, loc⟩
  rcases d' with ⟨st', book', roots', opened', loc'⟩
  dsimp only at hs hb hr ho
  subst hb hr ho
  cases loc; cases loc'
  exact Prod.ext hs rfl

theorem recvP_view {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d')
    (firstTree : Nat) (sent : Array OracleNotice) {ids : Array Nat}
    {d1 : _root_.Desc.Plain.DState Unit}
    (hr : Ground.recvP firstTree d sent = some (ids, d1)) :
    ∃ d1', Ground.recvP firstTree d' sent = some (ids, d1') ∧ dstateObs d1 = dstateObs d1' ∧
      d1.st = OnBytes.Slice.stSent d.st sent := by
  obtain ⟨hs, hb, hro, ho⟩ := dstate_parts h
  have hm : dmeta d = dmeta d' := by
    rcases d with ⟨st, book, roots, opened, loc⟩
    rcases d' with ⟨st', book', roots', opened', loc'⟩
    dsimp only at hs hb hro ho
    subst hb hro ho
    simp only [dmeta, frontStatement_congr hs]
  have he := recvP_meta hm firstTree sent
  rw [hr] at he
  cases hr' : Ground.recvP firstTree d' sent with
  | none => rw [hr'] at he; cases he
  | some y =>
    rw [hr'] at he
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨hid, hmeta⟩ := he
    have hst1 : d1.st = OnBytes.Slice.stSent d.st sent := by
      unfold Ground.recvP at hr
      split at hr
      · obtain ⟨lay, _, hx⟩ := Option.map_eq_some_iff.mp hr
        cases hx
        rfl
      · cases hr
    have hst2 : y.2.st = OnBytes.Slice.stSent d'.st sent := by
      unfold Ground.recvP at hr'
      split at hr'
      · obtain ⟨lay, _, hx⟩ := Option.map_eq_some_iff.mp hr'
        cases hx
        rfl
      · cases hr'
    refine ⟨y.2, by rw [hid], ?_, hst1⟩
    have hb1 := congrArg _root_.Desc.Plain.DState.book hmeta
    have hr1 := congrArg _root_.Desc.Plain.DState.roots hmeta
    have ho1 := congrArg _root_.Desc.Plain.DState.opened hmeta
    dsimp only [dmeta] at hb1 hr1 ho1
    exact dstateObs_mk (by rw [hst1, hst2]; exact statementObs_stSent hs sent) hb1 hr1 ho1

theorem spendAsMaskP_eq {d d2 : _root_.Desc.Plain.DState Unit} {o : Nat}
    (h : Ground.spendAsMaskP d o = some d2) :
    Ground.ok (Ground.spendAsMaskL d.st o) = true ∧
      d2 = { d with st := { d.st with oracles := d.st.oracles.modify o spendOracle } } := by
  unfold Ground.spendAsMaskP at h
  split at h
  · rename_i hok
    exact ⟨hok, (Option.some.inj h).symm⟩
  · cases h

theorem spendAsMaskP_view {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d')
    {o : Nat} {d2 : _root_.Desc.Plain.DState Unit} (hp : Ground.spendAsMaskP d o = some d2) :
    ∃ d2', Ground.spendAsMaskP d' o = some d2' ∧ dstateObs d2 = dstateObs d2' := by
  obtain ⟨hs, hb, hr, ho⟩ := dstate_parts h
  obtain ⟨hok, rfl⟩ := spendAsMaskP_eq hp
  have hok' : Ground.ok (Ground.spendAsMaskL d'.st o) = true := by
    rw [← spend_ok_congr hs o]; exact hok
  refine ⟨{ d' with st := { d'.st with oracles := d'.st.oracles.modify o spendOracle } }, ?_, ?_⟩
  · unfold Ground.spendAsMaskP
    rw [if_pos hok']
    rfl
  · exact dstateObs_mk (statementObs_spend hs o) hb hr ho

/-- The fold's challenge rounds return one challenge per round. -/
theorem rounds_length : ∀ (es : List Fmt.Entry) (rs : List Fmt.RoundView) (c : E)
    {gamma : List E} {claim : E}, First.Close.rounds es rs c = .ok (gamma, claim) →
    gamma.length = es.length
  | [], [], _, gamma, claim, h => by
    simp only [First.Close.rounds, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | [], _ :: _, _, _, _, h => by simp [First.Close.rounds] at h
  | _ :: _, [], _, _, _, h => by simp [First.Close.rounds] at h
  | e :: es, r :: rs, c, gamma, claim, h => by
    unfold First.Close.rounds at h
    obtain ⟨x, _, h⟩ := First.Close.ok_bind h
    split at h
    · rename_i c0 c2 g
      obtain ⟨y, hy, h⟩ := First.Close.ok_bind h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_cons, rounds_length es rs _ hy, List.length_cons]
    · cases h

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section

/-! ### The two halves of `foldD` -/

/-- The mask step of `foldD` as a proposition (both branches). -/
def MaskStepOk (ft : Nat) (d : _root_.Desc.Plain.DState Unit) (F : FoldShape) :
    Option Nat → Nat → _root_.Desc.Plain.DState Unit → Prop
  | some i, id, d1 => i = id ∧ d1 = d
  | none, id, d1 => Ground.ok (Ground.recvL d.st d.book #[foldMaskNotice F]) = true ∧
      ∃ ids : Array Nat, Ground.recvP ft d #[foldMaskNotice F] = some (ids, d1) ∧ ids[0]? = some id

/-- Everything of `foldD` behind the mask step, written out. -/
def foldFinish (d : _root_.Desc.Plain.DState Unit) (F : FoldShape) (row : GroupRow)
    (eE : Fmt.Entry) (rE : Fmt.RoundView) (eR : List Fmt.Entry) (rR : List Fmt.RoundView)
    (id : Nat) (d1 : _root_.Desc.Plain.DState Unit) :
    Except String (SingleRows × _root_.Desc.Plain.DState Unit) := do
  First.Close.need "K10.maskfits" (Own.foldMaskFits d1.st F id)
  First.Close.named (Ground.spendAsMaskL d1.st id)
  let d2 ← First.Close.got "K10.maskfits" (Ground.spendAsMaskP d1 id)
  match ← First.Close.heard "FOLD epsilon" 1 eE rE (d1.roots - d.roots) with
  | ([sum], eps) => do
    First.Close.need "K10.rowfits" (Own.foldRowFits d2.st F row)
    let (gamma, claim) ← First.Close.rounds eR rR (maddE sum eps row.target)
    pure (foldOutput d2.st F row id eps gamma claim, d2)
  | _ => .error "K10.items"

/-- Per-side decomposition of a successful `foldD`. -/
theorem foldD_effect {ft : Nat} {d : _root_.Desc.Plain.DState Unit} {F : FoldShape}
    {row : GroupRow} {mask : Option Nat} {es : List Fmt.Entry} {rs : List Fmt.RoundView}
    {out : SingleRows} {d2 : _root_.Desc.Plain.DState Unit}
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d2)) :
    ∃ eE eR rE rR, es = eE :: eR ∧ rs = rE :: rR ∧ eR.length = F.layout.k ∧
      rR.length = F.layout.k ∧ (eE :: eR).all (·.rows == 0) = true ∧
      Own.foldShapeFits d.st F = true ∧
      ∃ id d1, MaskStepOk ft d F mask id d1 ∧
        foldFinish d F row eE rE eR rR id d1 = .ok (out, d2) := by
  cases es with
  | nil => cases h
  | cons eE eR =>
    cases rs with
    | nil => cases h
    | cons rE rR =>
      unfold First.Close.foldD at h
      obtain ⟨_, h1, h⟩ := First.Close.ok_bind h
      obtain ⟨_, h2, h⟩ := First.Close.ok_bind h
      obtain ⟨_, h3, h⟩ := First.Close.ok_bind h
      have hl := First.Close.need_ok h1
      simp only [Bool.and_eq_true, beq_iff_eq] at hl
      refine ⟨eE, eR, rE, rR, rfl, rfl, hl.1, hl.2, First.Close.need_ok h2,
        First.Close.need_ok h3, ?_⟩
      cases mask with
      | some i =>
        exact ⟨i, d, ⟨rfl, rfl⟩, h⟩
      | none =>
        dsimp only at h
        obtain ⟨_, hl, h⟩ := First.Close.ok_bind h
        obtain ⟨pr, hpr, h⟩ := First.Close.ok_bind h
        rcases pr with ⟨ids, d1⟩
        obtain ⟨id, hid, h⟩ := First.Close.ok_bind h
        exact ⟨id, d1, ⟨ok_of_named_ok hl, ids, First.Close.got_ok hpr, First.Close.got_ok hid⟩, h⟩

/-- Reassembly of `foldD` from its checked pieces. -/
theorem foldD_of {ft : Nat} {d : _root_.Desc.Plain.DState Unit} {F : FoldShape}
    {row : GroupRow} {mask : Option Nat} {eE : Fmt.Entry} {eR : List Fmt.Entry}
    {rE : Fmt.RoundView} {rR : List Fmt.RoundView} {y : SingleRows × _root_.Desc.Plain.DState Unit}
    (h1 : eR.length = F.layout.k) (h1' : rR.length = F.layout.k)
    (h2 : (eE :: eR).all (·.rows == 0) = true) (h3 : Own.foldShapeFits d.st F = true)
    {id : Nat} {d1 : _root_.Desc.Plain.DState Unit} (hm : MaskStepOk ft d F mask id d1)
    (hf : foldFinish d F row eE rE eR rR id d1 = .ok y) :
    First.Close.foldD ft d F row mask (eE :: eR) (rE :: rR) = .ok y := by
  unfold First.Close.foldD
  refine (First.Close.ok_bind_iff _ _ _).2 ⟨(), by simp [First.Close.need, h1, h1'], ?_⟩
  refine (First.Close.ok_bind_iff _ _ _).2 ⟨(), by rw [h2]; rfl, ?_⟩
  refine (First.Close.ok_bind_iff _ _ _).2 ⟨(), by rw [h3]; rfl, ?_⟩
  cases mask with
  | some i =>
    obtain ⟨rfl, rfl⟩ := hm
    exact hf
  | none =>
    obtain ⟨hl, ids, hr, hi⟩ := hm
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨(), named_ok_of_ok hl, ?_⟩
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨(ids, d1), by rw [hr]; rfl, ?_⟩
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨id, by rw [hi]; rfl, ?_⟩
    exact hf

theorem maskStep_view {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d')
    (ft : Nat) (F : FoldShape) (mask : Option Nat) {id : Nat} {d1 : _root_.Desc.Plain.DState Unit}
    (hx : MaskStepOk ft d F mask id d1) :
    ∃ d1', MaskStepOk ft d' F mask id d1' ∧ dstateObs d1 = dstateObs d1' ∧
      ((mask.isSome ∧ d1 = d) ∨ d1.st = OnBytes.Slice.stSent d.st #[foldMaskNotice F]) := by
  cases mask with
  | some i =>
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨d', ⟨rfl, rfl⟩, h, Or.inl ⟨rfl, rfl⟩⟩
  | none =>
    obtain ⟨hs, hb, _, _⟩ := dstate_parts h
    obtain ⟨hl, ids, hrecv, hid⟩ := hx
    obtain ⟨d1', hrecv', hview, hst⟩ := recvP_view h ft _ hrecv
    have hl' : Ground.ok (Ground.recvL d'.st d'.book #[foldMaskNotice F]) = true := by
      rw [← recvL_frontStatement d'.st, ← frontStatement_congr hs, recvL_frontStatement, ← hb]
      exact hl
    exact ⟨d1', ⟨hl', ids, hrecv', hid⟩, hview, Or.inr hst⟩

/-- Per-side shape of the finish: the spent statement and the actual maker output. -/
theorem foldFinish_effect {d d1 : _root_.Desc.Plain.DState Unit} {F : FoldShape}
    {row : GroupRow} {eE : Fmt.Entry} {rE : Fmt.RoundView} {eR : List Fmt.Entry}
    {rR : List Fmt.RoundView} {id : Nat} {out : SingleRows}
    {d2 : _root_.Desc.Plain.DState Unit}
    (h : foldFinish d F row eE rE eR rR id d1 = .ok (out, d2)) :
    Own.foldMaskFits d1.st F id = true ∧
      d2 = { d1 with st := { d1.st with oracles := d1.st.oracles.modify id spendOracle } } ∧
      ∃ eps gamma claim, gamma.length = eR.length ∧
        out = foldOutput d2.st F row id eps gamma claim := by
  unfold foldFinish at h
  obtain ⟨_, h1, h⟩ := First.Close.ok_bind h
  obtain ⟨_, _, h⟩ := First.Close.ok_bind h
  obtain ⟨e2, h3, h⟩ := First.Close.ok_bind h
  obtain ⟨he, _, h⟩ := First.Close.ok_bind h
  have hsp := (spendAsMaskP_eq (First.Close.got_ok h3)).2
  rcases he with ⟨l, eps⟩
  rcases l with _ | ⟨sum, _ | ⟨_, _⟩⟩
  · cases h
  · dsimp only at h
    obtain ⟨_, _, h⟩ := First.Close.ok_bind h
    obtain ⟨gc, h6, h⟩ := First.Close.ok_bind h
    rcases gc with ⟨gamma, claim⟩
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h7, h8⟩ := h
    subst h8
    exact ⟨First.Close.need_ok h1, hsp, eps, gamma, claim, rounds_length eR rR _ h6, h7.symm⟩
  · cases h

theorem foldFinish_view {d d' d1 d1' : _root_.Desc.Plain.DState Unit}
    (hd1 : dstateObs d1 = dstateObs d1') (hroots : d.roots = d'.roots)
    (F : FoldShape) {row row' : GroupRow} (hr : claimObs row = claimObs row')
    (hk : row.kept = #[]) (hk' : row'.kept = #[]) {n : Nat}
    (hs : K12Shape.Safe n row.c) (hs' : K12Shape.Safe n row'.c)
    (hn : n = F.layout.k + ceilLog2 (d1.st.codes.base.getD F.code default).ell)
    (eE : Fmt.Entry) (rE : Fmt.RoundView) (eR : List Fmt.Entry) (rR : List Fmt.RoundView)
    (heR : eR.length ≤ n) (id : Nat) {out : SingleRows} {d2 : _root_.Desc.Plain.DState Unit}
    (h : foldFinish d F row eE rE eR rR id d1 = .ok (out, d2)) :
    ∃ out' d2', foldFinish d' F row' eE rE eR rR id d1' = .ok (out', d2') ∧
      singleObs out = singleObs out' ∧ dstateObs d2 = dstateObs d2' := by
  obtain ⟨hs1, _, hr1, _⟩ := dstate_parts hd1
  have hf0 := foldFinish_effect h
  obtain ⟨hmf, hd2e, eps, gamma, claim, hglen, hout0⟩ := hf0
  unfold foldFinish at h
  obtain ⟨_, _, h⟩ := First.Close.ok_bind h
  obtain ⟨_, h2, h⟩ := First.Close.ok_bind h
  obtain ⟨e2, h3, h⟩ := First.Close.ok_bind h
  obtain ⟨he, h4, h⟩ := First.Close.ok_bind h
  have hsp := First.Close.got_ok h3
  have he2 : e2 = d2 := by
    rw [hd2e]; exact (spendAsMaskP_eq hsp).2
  subst he2
  obtain ⟨d2', hsp', hd2⟩ := spendAsMaskP_view hd1 hsp
  obtain ⟨hs2, _, _, _⟩ := dstate_parts hd2
  have hcodes : e2.st.codes = d1.st.codes := by rw [(spendAsMaskP_eq hsp).2]
  have hcodes' : e2.st.codes = d2'.st.codes := congrArg Prod.fst hs2
  have hfront := frontStatement_congr hs2
  rcases he with ⟨l, eps'⟩
  rcases l with _ | ⟨sum, _ | ⟨_, _⟩⟩
  · cases h
  · dsimp only at h
    obtain ⟨_, h5, h⟩ := First.Close.ok_bind h
    obtain ⟨gc, h6, h⟩ := First.Close.ok_bind h
    rcases gc with ⟨gamma', claim'⟩
    have hglen' : gamma'.length = eR.length := rounds_length eR rR _ h6
    have hm : K12Shape.FormOk (F.layout.k + ceilLog2 (e2.st.codes.base.getD F.code default).ell)
        (K12Shape.shape row.c) := by rw [hcodes, ← hn]; exact hs.1
    have hm' : K12Shape.FormOk (F.layout.k + ceilLog2 (d2'.st.codes.base.getD F.code default).ell)
        (K12Shape.shape row'.c) := by rw [← hcodes', hcodes, ← hn]; exact hs'.1
    have hkeep (S : Statement) (r : GroupRow) (hr0 : r.kept = #[]) : KeptShape S r.kept := by
      intro k hk0; rw [hr0] at hk0; simp at hk0
    have hord (r : GroupRow) (hr0 : r.kept = #[]) (ho : StoreOrder r.c) :
        K12Shape.Sh.OrderG r := ⟨ho, by intro k hk0; rw [hr0] at hk0; simp at hk0⟩
    have hfits := foldRowFits_view hfront F hr hm hm' (hkeep _ _ hk) (hkeep _ _ hk')
      (hord _ hk hs.2) (hord _ hk' hs'.2)
    have hout := foldOutput_view hfront F hr hs hs' id eps' gamma' claim' (by omega)
    have htarget : row.target = row'.target := (claimObs_iff.mp hr).2.2.1
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h7, _⟩ := h
    refine ⟨foldOutput d2'.st F row' id eps' gamma' claim', d2', ?_, by rw [← h7]; exact hout, hd2⟩
    unfold foldFinish
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨(), ?_, ?_⟩
    · rw [← foldMaskFits_congr hs1, hmf]; rfl
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨(), ?_, ?_⟩
    · exact named_ok_of_ok (by rw [← spend_ok_congr hs1]; exact ok_of_named_ok h2)
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨d2', by rw [hsp']; rfl, ?_⟩
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨([sum], eps'), ?_, ?_⟩
    · rw [← hr1, ← hroots]; exact h4
    dsimp only
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨(), ?_, ?_⟩
    · rw [← hfits, First.Close.need_ok h5]; rfl
    refine (First.Close.ok_bind_iff _ _ _).2 ⟨(gamma', claim'), by rw [← htarget]; exact h6, rfl⟩
  · cases h

/-- FOLD's complete maker, under the normalized observation. The pending claim
needs only its oracle-bound envelope at the fold's actual check width. -/
theorem foldD_view {d d' : _root_.Desc.Plain.DState Unit} (hd : dstateObs d = dstateObs d')
    (ft : Nat) (F : FoldShape) {row row' : GroupRow} (hr : claimObs row = claimObs row')
    (hk : row.kept = #[]) (hk' : row'.kept = #[]) {n : Nat}
    (hs : K12Shape.Safe n row.c) (hs' : K12Shape.Safe n row'.c)
    (hn : Own.foldShapeFits d.st F = true →
      n = F.layout.k + ceilLog2 (d.st.codes.base.getD F.code default).ell)
    (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    {out : SingleRows} {d2 : _root_.Desc.Plain.DState Unit}
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d2)) :
    ∃ out' d2', First.Close.foldD ft d' F row' mask es rs = .ok (out', d2') ∧
      singleObs out = singleObs out' ∧ dstateObs d2 = dstateObs d2' := by
  obtain ⟨eE, eR, rE, rR, rfl, rfl, heR, hrR, hno, hshape, id, d1, hx, hfin⟩ := foldD_effect h
  obtain ⟨hs0, _, hroots, _⟩ := dstate_parts hd
  obtain ⟨d1', hx', hd1, hwhich⟩ := maskStep_view hd ft F mask hx
  have hcodes1 : d1.st.codes = d.st.codes := by
    rcases hwhich with ⟨_, he⟩ | he
    · rw [he]
    · rw [he]; rfl
  have hn' := hn hshape
  obtain ⟨out', d2', hfin', hout, hd2⟩ := foldFinish_view hd1 hroots F hr hk hk' hs hs'
    (by rw [hcodes1]; exact hn') eE rE eR rR (by omega) id hfin
  have hsh' : Own.foldShapeFits d'.st F = true := by rw [← foldShapeFits_congr hs0]; exact hshape
  exact ⟨out', d2', foldD_of heR hrR hno hsh' hx' hfin', hout, hd2⟩

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
