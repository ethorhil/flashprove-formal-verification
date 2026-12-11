import FlashVerify.Lane.Prox.K12FoldEffect

/-! Complete guarded FOLD transport. The input relation is LiveRel plus a
per-side stage tie (codesFit, the pending layout's row bits are the stage's,
no kept form); the output relation is LiveRel plus codesFit. Both ties are
public metadata. No coefficient value or transport proposition is assumed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section

/-! ### Stage-indexed transport and the stage ties -/

section Transport2
open FlashVerify.Contract FlashVerify.Compose K12Stages

/-- Transport between an input and an output relation. -/
def PartTransport2 (ft : Nat) (R R' : K12.T12 → K12.T12 → Prop) (b : Block K12.T12 Unit) : Prop :=
  ∀ (w : BWit) (t t' out : K12.T12), R t t' → blockStep ft b t w = some out →
    ∃ out', blockStep ft b t' w = some out' ∧ R' out out'

theorem partTransport2_of_decide (ft : Nat) (R R' : K12.T12 → K12.T12 → Prop)
    (b : Block K12.T12 Unit)
    (hd : ∀ t t', R t t' → ∀ rs gs out, b.decide t rs gs = .ok out →
      ∃ out', b.decide t' rs gs = .ok out' ∧ R' out out') :
    PartTransport2 ft R R' b := by
  intro w t t' out hr hs
  have hx := Block.step_ok.1 (blockStep_eq_some.1 hs)
  obtain ⟨out', hd', hr'⟩ := hd t t' hr _ _ out hx.2.2.1
  exact ⟨out', blockStep_eq_some.2 (Block.step_ok.2
    ⟨hx.1, hx.2.1, hd', hx.2.2.2⟩), hr'⟩

theorem partTransport2_of_one (ft : Nat) {R : K12.T12 → K12.T12 → Prop}
    {b : Block K12.T12 Unit}
    (h : Composition.PartTransport ft R b) : PartTransport2 ft R R b := h

end Transport2

/-- The record's codes are the plan's (guard of the batching; codes never change). -/
def CodesOk (p : K12.P12) (t : K12.T12) : Prop := K12.codesFit p t.st = true

/-- The fold's per-side stage tie. -/
def FoldSide (p : K12.P12) (cur : Fmt.M1.Stage) (t : K12.T12) : Prop :=
  CodesOk p t ∧ ∀ r L, t.pass = .claim r L → (cur.k ≠ 0 → L.k = cur.k) ∧ r.kept = #[]

def FoldRel (p : K12.P12) (cur : Fmt.M1.Stage) (t t' : K12.T12) : Prop :=
  LiveRel p.nums.stages t t' ∧ FoldSide p cur t ∧ FoldSide p cur t'

def CodesRel (p : K12.P12) (t t' : K12.T12) : Prop :=
  LiveRel p.nums.stages t t' ∧ CodesOk p t ∧ CodesOk p t'

theorem stageAt_inv {p : K12.P12} {j : Nat} {cur : Fmt.M1.Stage} {c : Params.IoppStage}
    (h : K12.stageAt p j cur = some c) :
    ∃ i, p.idx[j]? = some i ∧ c = { code := i.1, maskCode := i.2, k := cur.k, h := cur.h } := by
  unfold K12.stageAt at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨i, hi, rfl⟩

theorem zip_mem {p : K12.P12} {j : Nat} {s : Fmt.M1.Stage} {i : Nat × Nat}
    (hs : p.nums.stages[j]? = some s) (hi : p.idx[j]? = some i) :
    (s, i) ∈ p.nums.stages.zip p.idx := by
  have h : (p.nums.stages.zip p.idx)[j]? = some (s, i) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨hs, hi⟩
  exact List.mem_of_getElem? h

theorem codes_getD_base {p : K12.P12} {S : Statement} (hc : K12.codesFit p S = true)
    {j : Nat} {s : Fmt.M1.Stage} {i : Nat × Nat}
    (hs : p.nums.stages[j]? = some s) (hi : p.idx[j]? = some i) :
    (S.codes.base.getD i.1 default).logEll = ceilLog2 s.C.l ∧
      (S.codes.mask.getD i.2 default).logEll = ceilLog2 s.Z.l := by
  have h := codesFit_at hc (zip_mem hs hi)
  constructor
  · simp only [Array.getD_eq_getD_getElem?, h.1, Option.getD_some]; rfl
  · simp only [Array.getD_eq_getD_getElem?, h.2, Option.getD_some]; rfl

/-! ### The fold's width attachment -/

theorem fold_k_pos {S : Statement} {F : FoldShape} (h : Own.foldShapeFits S F = true) :
    1 ≤ F.layout.k := by
  obtain ⟨_, _, _, _, h1, _⟩ := (Own.foldShapeFits_iff S F).1 h
  exact h1

/-- FOLD's own successful shape guard, on an actual group layout, fixes
the layout's place bits to the fold code's. -/
theorem fold_width {S : Statement} (hi : InOrder S) {g : Nat} {L : GroupLayout}
    (hL : S.layout g = some L) {c : Params.IoppStage}
    (hf : Own.foldShapeFits S (ioppFoldShape c L) = true) :
    L.logEll = (S.codes.base.getD c.code default).logEll := by
  cases hG : S.groups[g]? with
  | none =>
    rw [← Own.layoutMade_eq, Own.layoutMade, hG] at hL
    cases hL
  | some G =>
    have hLe : L = layoutOf S G := Option.some.inj (hL.symm.trans (layout_eq _ _ _ hG))
    subst hLe
    obtain ⟨cc, zk, _, _, hfit⟩ := (Own.foldShapeFits_iff S _).1 hf
    obtain ⟨_, _, _, _, _, _, _, hall, i, hlt, x, hx, hpos, _⟩ := hfit
    obtain ⟨x', hx', hcode, _⟩ := hall i hlt
    rw [hx] at hx'
    cases hx'
    have hcode' : x.shape.code = c.code := hcode.resolve_left (by omega)
    have hlt' : i < G.members.size := hlt
    have hmem : G.members.getD i noId ∈ G.members.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt')
    have hx2 : S.oracles[G.members.getD i noId]? = some x := hx
    have hhas : S.has (G.members.getD i noId) .main = true := by
      simp only [Statement.has, hx2, OracleShape.rows]
      exact decide_eq_true hpos
    have hplace := placeBits_main (hi.groups g G hG) hmem hhas
    rw [← hplace]
    have hne : x.shape.mainRows ≠ 0 := by omega
    simp only [Statement.placeBits, hx2, OracleShape.rows, hcode', beq_iff_eq, hne, if_false]

/-! ### FOLD's PS-level maker and the new group -/

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem mapError_ok {α : Type} {x : Except String α} {f : String → String} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- The PS left by a successful fold. -/
def foldPS (s : H2K.PS) (k : Nat) (d2 : _root_.Desc.Plain.DState Unit) : H2K.PS :=
  { s with
    d := d2
    entries := s.entries.drop (1 + k)
    rounds := s.rounds.drop (1 + k)
    last := (s.entries.take (1 + k)).getLast?
    asked := false }

theorem foldE_view {s s' : H2K.PS} (hs : psObs s = psObs s') (F : FoldShape)
    {row row' : GroupRow} (hr : claimObs row = claimObs row')
    (hk : row.kept = #[]) (hk' : row'.kept = #[]) {n : Nat}
    (hsafe : K12Shape.Safe n row.c) (hsafe' : K12Shape.Safe n row'.c)
    (hn : Own.foldShapeFits s.d.st F = true →
      n = F.layout.k + ceilLog2 (s.d.st.codes.base.getD F.code default).ell)
    (mask : Option Nat) {x : SingleRows × H2K.PS} (h : H2K.foldE F row mask s = .ok x) :
    ∃ x', H2K.foldE F row' mask s' = .ok x' ∧ singleObs x.1 = singleObs x'.1 ∧
      psObs x.2 = psObs x'.2 := by
  have hd : dstateObs s.d = dstateObs s'.d := congrArg Prod.fst hs
  have hm := congrArg (fun z => z.2.1) hs
  have hc := congrArg (fun z => z.2.2) hs
  dsimp only [psObs] at hm hc
  have hent := congrArg H2K.PS.entries hm
  have hrd := congrArg H2K.PS.rounds hm
  have hp := congrArg H2K.PS.p hm
  dsimp only at hent hrd hp
  have howed : s.owed = s'.owed := psObs_owed hs
  unfold H2K.foldE at h
  dsimp only at h
  obtain ⟨a1, h1, h⟩ := bind_ok h
  obtain ⟨a2, h2, h⟩ := bind_ok h
  obtain ⟨y, h3, h⟩ := bind_ok h
  rcases y with ⟨out, d2⟩
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨out', d2', hf', hout, hd2⟩ := foldD_view hd s.p.firstTree F hr hk hk' hsafe hsafe'
    hn mask _ _ (mapError_ok h3)
  refine ⟨(out', foldPS s' F.layout.k d2'), ?_, hout, ?_⟩
  · unfold H2K.foldE
    dsimp only
    rw [← howed, ← hent, ← hrd, ← hp, h1, h2]
    change ((First.Close.foldD s.p.firstTree s'.d F row' mask
      (List.take (1 + F.layout.k) s.entries)
      (List.take (1 + F.layout.k) s.rounds)).mapError ("fold: " ++ ·) >>= _) = _
    rw [hf']
    simp only [foldPS, hent, hrd, hp]
    rfl
  · refine Prod.ext hd2 (Prod.ext ?_ hc)
    have := congrArg (fun z : H2K.PS => ({ z with
      entries := z.entries.drop (1 + F.layout.k), rounds := z.rounds.drop (1 + F.layout.k),
      last := (z.entries.take (1 + F.layout.k)).getLast?, asked := false } : H2K.PS)) hm
    simpa only [foldPS] using this

theorem foldE_effect {F : FoldShape} {row : GroupRow} {mask : Option Nat} {s : H2K.PS}
    {x : SingleRows × H2K.PS} (h : H2K.foldE F row mask s = .ok x) :
    ∃ es rs, First.Close.foldD s.p.firstTree s.d F row mask es rs = .ok (x.1, x.2.d) := by
  unfold H2K.foldE at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨y, h3, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨_, _, mapError_ok h3⟩

theorem newGroupE_inv {code maskCode : Nat} {s : H2K.PS} {y : Nat × H2K.PS}
    (h : H2K.newGroupE code maskCode s = .ok y) :
    Ground.ok (Ground.newGroupL s.d.st code maskCode) = true ∧
      y = (s.d.st.groups.size,
        { s with d := { s.d with st := Ground.withGroup s.d.st code maskCode } }) := by
  unfold H2K.newGroupE at h
  cases hng : Ground.newGroupP s.d code maskCode with
  | none => rw [hng] at h; cases h
  | some v =>
    rw [hng] at h
    simp only [H2K.opt, Except.map, Except.ok.injEq] at h
    unfold Ground.newGroupP at hng
    split at hng
    · rename_i hok
      simp only [Option.some.injEq] at hng
      subst hng
      exact ⟨hok, h.symm⟩
    · cases hng

theorem newGroupE_view {s s' : H2K.PS} (hs : psObs s = psObs s') (code maskCode : Nat)
    {y : Nat × H2K.PS} (h : H2K.newGroupE code maskCode s = .ok y) :
    ∃ y', H2K.newGroupE code maskCode s' = .ok y' ∧ y.1 = y'.1 ∧ psObs y.2 = psObs y'.2 := by
  obtain ⟨hok, rfl⟩ := newGroupE_inv h
  have hd : dstateObs s.d = dstateObs s'.d := congrArg Prod.fst hs
  obtain ⟨hst, hb, hr, ho⟩ := dstate_parts hd
  have hc : s.d.st.codes = s'.d.st.codes := congrArg Prod.fst hst
  have hsize : s.d.st.groups.size = s'.d.st.groups.size := by
    have := congrArg (fun x => x.2.2.length) hst
    simpa only [statementObs, List.length_map, Array.length_toList] using this
  have hok' : Ground.ok (Ground.newGroupL s'.d.st code maskCode) = true := by
    simpa only [Ground.newGroupL, hc] using hok
  refine ⟨(s'.d.st.groups.size,
      { s' with d := { s'.d with st := Ground.withGroup s'.d.st code maskCode } }), ?_, hsize, ?_⟩
  · unfold H2K.newGroupE Ground.newGroupP
    rw [if_pos hok']
    rfl
  · have hm := congrArg (fun z => z.2) hs
    refine Prod.ext (dstateObs_mk (statementObs_withGroup hst code maskCode) hb hr ho) ?_
    exact hm

/-! ### Per-side preservation of the whole invariant -/

theorem tableBits_none {S : Statement} {o : Nat} (h : S.oracles[o]? = none) (part : OnBytes.Part) :
    S.tableBits o part = 0 := by
  simp only [Statement.tableBits, Statement.rowBits, Statement.placeBits, h]

theorem tableBits_shape {S S' : Statement} (hc : S'.codes = S.codes) {o : Nat}
    (hs : (S'.oracles[o]?).map (·.shape) = (S.oracles[o]?).map (·.shape)) (p : OnBytes.Part) :
    S'.tableBits o p = S.tableBits o p := by
  unfold Statement.tableBits Statement.rowBits Statement.placeBits
  rw [hc]
  cases hx : S.oracles[o]? <;> cases hy : S'.oracles[o]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hs
  · rfl
  · simp only [hs]

theorem layoutOf_empty (S : Statement) (a b : Nat) :
    (layoutOf S { code := a, maskCode := b }).k = 1 ∧
      (layoutOf S { code := a, maskCode := b }).h = 0 ∧
      (layoutOf S { code := a, maskCode := b }).logEll = (S.codes.base.getD a default).logEll ∧
      (layoutOf S { code := a, maskCode := b }).logEllZk =
        (S.codes.mask.getD b default).logEll := by
  have hb : (layBlocks (sizesOf S { code := a, maskCode := b } .main)).2 = 0 ∧
      (layBlocks (sizesOf S { code := a, maskCode := b } .mask)).2 = 0 := by
    simp [sizesOf, layBlocks]
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp only [layoutOf, hb.1, hb.2]; simp [ceilLog2]
  · simp only [layoutOf, hb.2]; simp [ceilLog2]

/-- All invariant conjuncts after a successful actual FOLD, on one side. -/
theorem foldJ_invariant (p : K12.P12) (j : Nat) (cur next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (hpb : PlanBounds p.nums.stages)
    (hj : p.nums.stages[j]? = some cur) (hnx : p.nums.stages[j + 1]? = some next)
    {t u : K12.T12} (hs : StateShape t) (ho : StateOrder t) (hi : StateRows t)
    (hb : StateBounds t) (hpl : PendingLayout t) (hfs : FoldSide p cur t)
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : (K12.foldJ p j cur cut).decide t rs gs = .ok u) :
    StateShape u ∧ StateOrder u ∧ StateRows u ∧ StateBounds u ∧ PendingLayout u ∧ CodesOk p u := by
  unfold K12.foldJ at h
  dsimp only at h
  split at h
  · rename_i row L c nn hp hc hnn
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨huSt, huPass⟩ := back_fields h
    obtain ⟨_, hyeq⟩ := newGroupE_inv hy
    obtain ⟨i, hidx, rfl⟩ := stageAt_inv hc
    obtain ⟨hLk0, hkept⟩ := hfs.2 row L hp
    -- the actual fold maker
    obtain ⟨es, rs', hfd⟩ := foldE_effect hx
    obtain ⟨eE, eR, rE, rR, _, _, heR, _, _, hshape, id, d1, hmask, hfin⟩ := foldD_effect hfd
    obtain ⟨hmf, hd2, eps, gamma, claim, hglen, hout⟩ := foldFinish_effect hfin
    obtain ⟨_, _, _, hwhich⟩ := maskStep_view rfl _ _ _ hmask
    have hlay : (K12.lay p cut none t rs gs).d.st = t.st := rfl
    rw [hlay] at hshape
    have hk1 : 1 ≤ cur.k := fold_k_pos hshape
    have hLk := hLk0 (by omega)
    have hS1 : d1.st = t.st ∨ d1.st = OnBytes.Slice.stSent t.st
        #[foldMaskNotice (ioppFoldShape { code := i.1, maskCode := i.2, k := cur.k, h := cur.h } L)] := by
      rcases hwhich with ⟨_, he⟩ | he
      · left; rw [he]; rfl
      · right; exact he
    have hpl' : ∃ g, t.st.layout g = some L := by
      have h0 := hpl; simp only [PendingLayout, hp] at h0; exact h0
    obtain ⟨g0, hg0⟩ := hpl'
    have hw := fold_width hi hg0 hshape
    -- S1, S2, S3
    have hu3 : u.st = Ground.withGroup
        { d1.st with oracles := d1.st.oracles.modify id spendOracle } nn.1 nn.2 := by
      rw [huSt, hyeq]
      change (Ground.withGroup x.2.d.st nn.1 nn.2) = _
      rw [hd2]
    have hE1 : Extends t.st d1.st ∧ RowsSub t.st d1.st ∧ InOrder d1.st ∧
        d1.st.groups = t.st.groups := by
      rcases hS1 with he | he
      · rw [he]
        exact ⟨Extends.refl _, ⟨fun G hG r hr => by
            obtain ⟨g, hg⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hG)
            exact ⟨g, G, hg, hr⟩,
          fun x hx r hr => by
            obtain ⟨o, ho'⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hx)
            exact ⟨o, x, ho', hr⟩⟩, hi, rfl⟩
      · rw [he]
        exact ⟨extends_stSent _ _, rowsSub_stSent _ _, InOrder.stSent hi _, rfl⟩
    generalize hS1d : d1.st = S1 at hu3 hE1 hS1
    generalize hS2d : ({ S1 with oracles := S1.oracles.modify id spendOracle } : Statement) = S2
      at hu3
    have hE2 : Extends S1 S2 := hS2d ▸ extends_modify S1 id spendOracle (fun _ => rfl)
    have hR2 : RowsSub S1 S2 := hS2d ▸ rowsSub_modify S1 id spendOracle (fun _ => rfl)
    have hI2 : InOrder S2 :=
      hS2d ▸ InOrder.onOracle hE1.2.2.1 id spendOracle (fun _ => rfl) (fun _ => rfl)
    have hg2 : S2.groups = t.st.groups := by rw [← hS2d]; exact hE1.2.2.2
    have hsh2 : ∀ o : Nat, (S2.oracles[o]?).map (·.shape) = (S1.oracles[o]?).map (·.shape) := by
      intro o
      rw [← hS2d]
      change ((S1.oracles.modify id spendOracle)[o]?).map (·.shape) = _
      rw [Array.getElem?_modify]
      split
      · cases S1.oracles[o]? <;> rfl
      · rfl
    have hE3 : Extends S2 (Ground.withGroup S2 nn.1 nn.2) := extends_withGroup S2 nn.1 nn.2
    have hR3 : RowsSub S2 (Ground.withGroup S2 nn.1 nn.2) := rowsSub_withGroup S2 nn.1 nn.2
    have hI3 : InOrder (Ground.withGroup S2 nn.1 nn.2) := InOrder.withGroup hI2 nn.1 nn.2
    have hE : Extends t.st (Ground.withGroup S2 nn.1 nn.2) := (hE1.1.trans hE2).trans hE3
    have hR : RowsSub t.st (Ground.withGroup S2 nn.1 nn.2) := (hE1.2.1.trans hR2).trans hR3
    have hcodes : (Ground.withGroup S2 nn.1 nn.2).codes = t.st.codes := hE.codes
    have hg := stored_invariant_grow hi hE hR hs ho hb
    -- the pending claim's envelope
    have hsh : K12Shape.FormOk (L.k + L.logEll) (K12Shape.shape row.c) := by
      have h0 := hs.2.2; simp only [hp] at h0; exact h0.1
    have hord : StoreOrder row.c := by
      have h0 := ho.2.2; simp only [hp] at h0; exact h0.1
    have hsafe : K12Shape.Safe (L.k + L.logEll) row.c := ⟨hsh, hord⟩
    have hFk : (ioppFoldShape { code := i.1, maskCode := i.2, k := cur.k, h := cur.h } L).layout.k
        = cur.k := rfl
    have hsafe2 := K12Shape.safe_fixLow hsafe gamma eps (by omega)
    have hxcode : x.1.code = i.1 := by rw [hout]; rfl
    have hwid : L.k + L.logEll - gamma.length =
        ((Ground.withGroup S2 nn.1 nn.2).codes.base.getD (x.1.code) default).logEll := by
      rw [hxcode, hcodes, hw]
      change L.k + (t.st.codes.base.getD i.1 default).logEll - gamma.length =
        (t.st.codes.base.getD i.1 default).logEll
      omega
    have hxkept : x.1.kept = #[] := by rw [hout]; simp only [foldOutput, hkept, Array.map_empty]
    have hxc : x.1.c = row.c.fixLow gamma eps := by rw [hout]; rfl
    rw [← hu3] at hE hR hcodes hI3 hg hwid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hg.1.1, hg.1.2, ?_⟩
      simp only [huPass]
      refine ⟨by rw [← hwid, hxc]; exact hsafe2.1, ?_⟩
      intro k hk0; rw [hxkept] at hk0; simp at hk0
    · refine ⟨hg.2.1.1, hg.2.1.2, ?_⟩
      simp only [huPass]
      refine ⟨by rw [hxc]; exact hsafe2.2, ?_⟩
      intro k hk0; rw [hxkept] at hk0; simp at hk0
    · exact hI3
    · refine ⟨?_, ?_, hg.2.2.1, hg.2.2.2⟩
      · intro o
        by_cases hlt : o < t.st.oracles.size
        · rw [hE.tableBits hlt, hE.tableBits hlt]; exact hb.1 o
        · -- a new message: the fold's fresh mask, or nothing
          have hcf := codes_getD_base hfs.1 hj hidx
          have hst := planBounds_stage hpb (List.mem_of_getElem? hj)
          have hu1 : ∀ part, u.st.tableBits o part = S1.tableBits o part := by
            intro part
            rw [hu3]
            apply tableBits_shape
            · rw [← hS2d]; rfl
            · exact hsh2 o
          rw [hu1, hu1]
          rcases hS1 with he | he
          · have hn : S1.oracles[o]? = none := by
              rw [he]; exact Array.getElem?_eq_none (by omega)
            rw [tableBits_none hn, tableBits_none hn]
            omega
          · obtain ⟨k, rfl⟩ : ∃ k, o = t.st.oracles.size + k := ⟨o - t.st.oracles.size, by omega⟩
            have hn := OnBytes.Slice.stSent_new t.st
              #[foldMaskNotice (ioppFoldShape { code := i.1, maskCode := i.2, k := cur.k, h := cur.h } L)] k
            rw [← he] at hn
            cases k with
            | zero =>
              have hS1c : S1.codes = t.st.codes := by rw [he]; rfl
              unfold Statement.tableBits Statement.rowBits Statement.placeBits
              rw [hn]
              simp only [Option.map_some, List.getElem?_toArray, List.getElem?_cons_zero,
                Array.getElem?_toList, foldMaskNotice, ioppFoldShape, OracleShape.rows,
                OnBytes.Slice.ceilLog2_two_pow, hS1c]
              have h2 : (2 : Nat) ^ cur.h ≠ 0 := by positivity
              simp only [beq_iff_eq, h2, if_false, if_true]
              rw [hcf.2]
              exact ⟨by simp [ceilLog2], hst.2⟩
            | succ k =>
              have hx3 : S1.oracles[t.st.oracles.size + (k + 1)]? = none := by
                rw [hn]; rfl
              rw [tableBits_none hx3, tableBits_none hx3]
              omega
      · intro a L' hL'
        rw [hu3] at hL'
        have hsz : S2.groups.size = t.st.groups.size := by rw [hg2]
        cases hGa : t.st.groups[a]? with
        | some G =>
          have hlt : a < t.st.groups.size := (Array.getElem?_eq_some_iff.mp hGa).1
          have hG3 : (Ground.withGroup S2 nn.1 nn.2).groups[a]? = some G := by
            change (S2.groups.push _)[a]? = _
            rw [Array.getElem?_push, if_neg (by omega), hg2]
            exact hGa
          rw [layout_eq _ _ _ hG3, ← hu3, layoutOf_extends hE (hi.groups a G hGa) rfl rfl rfl rfl,
            ← layout_eq _ _ _ hGa] at hL'
          exact hb.2.1 a L' hL'
        | none =>
          have hge : t.st.groups.size ≤ a := by
            by_contra hlt
            rw [Array.getElem?_eq_getElem (by omega)] at hGa
            cases hGa
          by_cases hea : a = S2.groups.size
          · have hG3 : (Ground.withGroup S2 nn.1 nn.2).groups[a]? =
                some { code := nn.1, maskCode := nn.2 } := by
              change (S2.groups.push _)[a]? = _
              rw [Array.getElem?_push, if_pos hea]
            rw [layout_eq _ _ _ hG3] at hL'
            cases hL'
            obtain ⟨hk1, hh0, hl1, hl2⟩ := layoutOf_empty (Ground.withGroup S2 nn.1 nn.2) nn.1 nn.2
            rw [hk1, hh0, hl1, hl2]
            rw [← hu3] at hl1 hl2 ⊢
            rw [hcodes]
            have hcn := codes_getD_base hfs.1 hnx hnn
            rw [hcn.1, hcn.2]
            have hst := planBounds_stage hpb (List.mem_of_getElem? hnx)
            have h1 : 1 ≤ stageRowBits next := Nat.le_max_left _ _
            omega
          · have hG3 : (Ground.withGroup S2 nn.1 nn.2).groups[a]? = none := by
              change (S2.groups.push _)[a]? = _
              rw [Array.getElem?_push, if_neg hea]
              exact Array.getElem?_eq_none (by omega)
            rw [← Own.layoutMade_eq, Own.layoutMade, hG3] at hL'
            cases hL'
    · simp only [PendingLayout, huPass]
    · show K12.codesFit p u.st = true
      unfold K12.codesFit
      rw [hcodes]
      exact hfs.1
  · cases h

/-! ### The relational FOLD decision -/

theorem pending_safe {t : K12.T12} (hs : StateShape t) (ho : StateOrder t)
    {r : GroupRow} {L : GroupLayout} (hp : t.pass = .claim r L) :
    K12Shape.Safe (L.k + L.logEll) r.c := by
  have h0 := hs.2.2; simp only [hp] at h0
  have h1 := ho.2.2; simp only [hp] at h1
  exact ⟨h0.1, h1.1⟩

theorem fold_width_n {p : K12.P12} {j : Nat} {cur : Fmt.M1.Stage} {t : K12.T12}
    (hi : StateRows t) (hpl : PendingLayout t) (hfs : FoldSide p cur t)
    {r : GroupRow} {L : GroupLayout} (hp : t.pass = .claim r L) {c : Params.IoppStage}
    (hc : K12.stageAt p j cur = some c)
    (hf : Own.foldShapeFits t.st (ioppFoldShape c L) = true) :
    L.k + L.logEll = (ioppFoldShape c L).layout.k +
      ceilLog2 (t.st.codes.base.getD (ioppFoldShape c L).code default).ell := by
  obtain ⟨g, hg⟩ : ∃ g, t.st.layout g = some L := by
    have h0 := hpl; simp only [PendingLayout, hp] at h0; exact h0
  have hw := fold_width hi hg hf
  obtain ⟨i, _, rfl⟩ := stageAt_inv hc
  have hk1 : 1 ≤ cur.k := fold_k_pos hf
  rw [hw, (hfs.2 r L hp).1 (by omega)]
  rfl

/-- The actual FOLD decision under the stage relation: same refusal or
SEquiv-related outputs. -/
theorem foldJ_view (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    {t t' : K12.T12} (hr : FoldRel p cur t t') (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) {u : K12.T12}
    (h : (K12.foldJ p j cur cut).decide t rs gs = .ok u) :
    ∃ u', (K12.foldJ p j cur cut).decide t' rs gs = .ok u' ∧ SEquiv u u' := by
  have hE : SEquiv t t' := hr.1.1.2.1.1.1
  have hst := hr.1.1.2.1.1.2.1
  have hst' := hr.1.1.2.1.1.2.2
  have hmask := congrArg K12.T12.mask hE.1
  dsimp only at hmask
  unfold K12.foldJ at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i row L c nn hp hc hnn
    obtain ⟨row', hp', hrow⟩ := passObs_claim hE hp
    rw [hp', hc, hnn]
    dsimp only
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    have hsafe := pending_safe hst.1 hst.2 hp
    have hsafe' := pending_safe hst'.1 hst'.2 hp'
    have hn := fun hf => fold_width_n hr.1.1.2.1.2.1 hr.1.2.1 hr.2.1 hp hc hf
    obtain ⟨x', hx', hx1, hx2⟩ := foldE_view (lay_view hE p cut none rs gs) _ hrow
      (hr.2.1.2 row L hp).2 (hr.2.2.2 row' L hp').2 hsafe hsafe' hn t.mask hx
    obtain ⟨y', hy', hy1, hy2⟩ := newGroupE_view hx2 nn.1 nn.2 hy
    have hpass : passObs (.single x.1 y.1) = passObs (.single x'.1 y'.1) := by
      simp only [passObs, hx1, hy1]
    obtain ⟨u', hu', hview⟩ := back_view hE hy2 hpass t.mask h
    refine ⟨u', ?_, hview⟩
    rw [← hmask]
    exact (First.Close.ok_bind_iff _ _ _).2 ⟨x', hx',
      (First.Close.ok_bind_iff _ _ _).2 ⟨y', hy', hu'⟩⟩
  · cases h

theorem codesOk_back {p : K12.P12} {t : K12.T12} {s : H2K.PS} {pass : K12.Passing}
    {mask : Option Nat} {u : K12.T12} (h : K12.back t s pass mask = .ok u)
    (hc : s.d.st.codes = t.st.codes) (ht : CodesOk p t) : CodesOk p u := by
  have hf := back_fields h
  show K12.codesFit p u.st = true
  unfold K12.codesFit
  rw [hf.1, hc]
  exact ht

open FlashVerify.Contract FlashVerify.Compose in
/-- **FOLD transport**: the complete guarded fold block maps FoldRel-related
inputs to CodesRel-related outputs, or both refuse (with symmetry). -/
theorem fold_view (ft : Nat) (p : K12.P12) (j : Nat) (cur next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (laid : K12.Laid) (name : String)
    (place : Place)
    (hj : p.nums.stages[j]? = some cur) (hnx : p.nums.stages[j + 1]? = some next) :
    PartTransport2 ft (FoldRel p cur) (CodesRel p)
      ((K12.guardedProximityTestParts.fold p j cur cut).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport2_of_decide
  intro t t' hr rs gs out hd
  change (K12.ranged cut (K12.foldJ p j cur cut)).decide t rs gs = .ok out at hd
  change ∃ out', (K12.ranged cut (K12.foldJ p j cur cut)).decide t' rs gs = .ok out' ∧ _
  unfold K12.ranged at hd ⊢
  dsimp only at hd ⊢
  obtain ⟨v, hv, hd⟩ := bind_ok hd
  obtain ⟨u', hu', hview⟩ := foldJ_view p j cur cut hr rs gs hd
  have hpb := hr.1.1.1
  have hi := foldJ_invariant p j cur next cut hpb hj hnx hr.1.1.2.1.1.2.1.1
    hr.1.1.2.1.1.2.1.2 hr.1.1.2.1.2.1 hr.1.1.2.2.1 hr.1.2.1 hr.2.1 hd
  have hi' := foldJ_invariant p j cur next cut hpb hj hnx hr.1.1.2.1.1.2.2.1
    hr.1.1.2.1.1.2.2.2 hr.1.1.2.1.2.2 hr.1.1.2.2.2 hr.1.2.2 hr.2.2 hu'
  refine ⟨u', ?_, ?_⟩
  · rw [hv]; exact hu'
  · exact ⟨⟨⟨hpb, ⟨⟨hview, ⟨hi.1, hi.2.1⟩, ⟨hi'.1, hi'.2.1⟩⟩, hi.2.2.1, hi'.2.2.1⟩,
      hi.2.2.2.1, hi'.2.2.2.1⟩, hi.2.2.2.2.1, hi'.2.2.2.2.1⟩, hi.2.2.2.2.2, hi'.2.2.2.2.2⟩

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
