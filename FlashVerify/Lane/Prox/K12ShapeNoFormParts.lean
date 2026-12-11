import FlashVerify.Lane.Prox.K12ShapeNoForm
import FlashVerify.Lane.Prox.K12ShapeRunSwitch

/-! K12-6S guard erasure, part by part. Each erased part equals upstream's part
(full `Except` equality, refusals included) at any record where the removed guard's
plan facts hold. The facts asked are the ones the envelope trace carries:
the claim's fold/BASE envelope, and, at a switch, the old form's `Safe` width,
no kept form, an empty destination group and the public width bound.
No form check is assumed: the G28 proof is the maker proof of `switchDid_g28`,
applied to the erased run's own sending and joins. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Slice VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK
open H2K.FoldLaw (bind_ok got_ok)

theorem bind_congr_ok {ε α β : Type} {m : Except ε α} {f g : α → Except ε β}
    (h : ∀ a, m = .ok a → f a = g a) : m >>= f = m >>= g := by
  cases m with
  | error e => rfl
  | ok a => exact h a rfl

theorem except_throw_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (throw e >>= f : Except ε β) = throw e := rfl

/-! ## The fold -/

theorem recvP_codes {L : Type} {ft : Nat} {d d' : _root_.Desc.Plain.DState L}
    {sent : Array OracleNotice} {ids : Array Nat}
    (h : Ground.recvP ft d sent = some (ids, d')) : d'.st.codes = d.st.codes := by
  unfold Ground.recvP at h
  split at h
  · cases hl : Own.treesMade d.st.codes sent with
    | none => rw [hl] at h; cases h
    | some lay => rw [hl] at h; cases h; rfl
  · cases h

theorem spendAsMaskP_codes {L : Type} {d d' : _root_.Desc.Plain.DState L} {o : Nat}
    (h : Ground.spendAsMaskP d o = some d') : d'.st.codes = d.st.codes := by
  unfold Ground.spendAsMaskP at h
  split at h
  · cases h; rfl
  · cases h

theorem foldDNoForm_eq {L : Type} (ft : Nat) (d : _root_.Desc.Plain.DState L) (F : FoldShape)
    (row : GroupRow) (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (hfit : ∀ S : Statement, S.codes = d.st.codes → Own.foldRowFits S F row = true) :
    First.Close.foldDNoForm ft d F row mask es rs = First.Close.foldD ft d F row mask es rs := by
  unfold First.Close.foldDNoForm First.Close.foldD
  rcases es with _ | ⟨eE, eR⟩
  · rfl
  rcases rs with _ | ⟨rE, rR⟩
  · rfl
  dsimp only
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  cases mask with
  | some i =>
    refine bind_congr_ok fun y hy => ?_
    have hc1 : y.2.st.codes = d.st.codes := by
      cases Except.ok.inj hy
      rfl
    refine bind_congr_ok fun _ _ => ?_
    refine bind_congr_ok fun _ _ => ?_
    refine bind_congr_ok fun d2 h2 => ?_
    have hc2 : d2.st.codes = d.st.codes := (spendAsMaskP_codes (got_ok h2)).trans hc1
    refine bind_congr_ok fun x _ => ?_
    rcases x with ⟨_ | ⟨sum, _ | ⟨_, _⟩⟩, eps⟩
    · rfl
    · dsimp only
      rw [hfit _ hc2]
      rfl
    · rfl
  | none =>
    refine bind_congr_ok fun _ _ => ?_
    refine bind_congr_ok fun z hz => ?_
    refine bind_congr_ok fun _ _ => ?_
    refine bind_congr_ok fun y hy => ?_
    have hc1 : y.2.st.codes = d.st.codes := by
      cases Except.ok.inj hy
      exact recvP_codes (got_ok hz)
    refine bind_congr_ok fun _ _ => ?_
    refine bind_congr_ok fun _ _ => ?_
    refine bind_congr_ok fun d2 h2 => ?_
    have hc2 : d2.st.codes = d.st.codes := (spendAsMaskP_codes (got_ok h2)).trans hc1
    refine bind_congr_ok fun x _ => ?_
    rcases x with ⟨_ | ⟨sum, _ | ⟨_, _⟩⟩, eps⟩
    · rfl
    · dsimp only
      rw [hfit _ hc2]
      rfl
    · rfl

theorem foldENoForm_eq (F : FoldShape) (row : GroupRow) (mask : Option Nat) (s : H2K.PS)
    (hfit : ∀ S : Statement, S.codes = s.d.st.codes → Own.foldRowFits S F row = true) :
    H2K.foldENoForm F row mask s = H2K.foldE F row mask s := by
  unfold H2K.foldENoForm H2K.foldE
  dsimp only
  rw [foldDNoForm_eq _ s.d F row mask _ _ hfit]

theorem foldJNoForm_eq (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (t : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hfit : ∀ row L cu, t.pass = .claim row L → stageAt p j cur = some cu →
      ∀ S : Statement, S.codes = t.st.codes → Own.foldRowFits S (ioppFoldShape cu L) row = true) :
    (foldJNoForm p j cur cut).decide t rs gs = (foldJ p j cur cut).decide t rs gs := by
  unfold foldJNoForm foldJ
  dsimp only
  cases hp : t.pass
  case claim row L =>
    cases hc : stageAt p j cur with
    | none => rfl
    | some cu =>
      cases hn : p.idx[j + 1]? with
      | none => rfl
      | some n =>
        dsimp only
        rw [foldENoForm_eq _ _ _ (lay p cut none t rs gs) (hfit row L cu hp hc)]
  all_goals rfl

/-! ## BASE -/

theorem baseJ5NoForm_eq (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (t : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hguard : ∀ row L cu, t.pass = .claim row L → stageAt p j cur = some cu →
      (t.st.codes.base[cu.code]?).any (fun k =>
        Own.formFits (row.c.fixLow [zeroE]) (ceilLog2 k.ell)) = true) :
    (baseJ5NoForm p j cur cut).decide t rs gs = (baseJ5 p j cur cut).decide t rs gs := by
  unfold baseJ5NoForm baseJ5
  dsimp only
  cases hp : t.pass
  case claim row L =>
    cases hc : stageAt p j cur with
    | none => rfl
    | some cu =>
      rcases cut with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · rfl
      · rfl
      · dsimp only
        refine bind_congr_ok fun _ _ => ?_
        rw [hguard row L cu hp hc]
        rfl
      · rfl
  all_goals rfl

theorem ranged_congr (cut : List Fmt.DeclaredRound) (X X' : K12.Part T12) (t : T12)
    (rs : List Fmt.RoundView) (gs : Gs) (h : X'.decide t rs gs = X.decide t rs gs) :
    (ranged cut X').decide t rs gs = (ranged cut X).decide t rs gs := by
  unfold ranged
  dsimp only
  rw [h]

/-! ## The switch's rows -/

theorem addRowSNoForm_eq (S : Statement) (g : Nat) (G : Group) (row : Row)
    (hG : S.groups[g]? = some G) (h : g28 S G row = true) :
    Tw.L9.addRowSNoForm S g row = Tw.L9.addRowS S g row := by
  unfold Tw.L9.addRowSNoForm Tw.L9.addRowS
  rw [hG]
  dsimp only
  have h' : (row.forms.all fun f =>
      Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0 &&
        Own.formFits f.c (S.tableBits f.oracle .main)) = true := h
  rw [h']
  rfl

theorem withRow_group_push (S : Statement) (g : Nat) (G : Group) (r : Row)
    (hG : S.groups[g]? = some G) :
    (withRow S g r).groups[g]? = some { G with rows := G.rows.push r } := by
  unfold withRow
  dsimp only
  rw [Array.getElem?_modify, hG]
  simp

theorem addRowsNoForm_eq (g : Nat) : ∀ (l : List Row) (S : Statement) (G : Group),
    S.groups[g]? = some G → (∀ r ∈ l, g28 S G r = true) →
    l.foldlM (fun S r => Tw.L9.addRowSNoForm S g r) S =
      l.foldlM (fun S r => Tw.L9.addRowS S g r) S
  | [], _, _, _, _ => rfl
  | r :: l, S, G, hG, h => by
    rw [List.foldlM_cons, List.foldlM_cons, addRowSNoForm_eq S g G r hG (h r List.mem_cons_self)]
    refine bind_congr_ok fun S' hS' => ?_
    obtain ⟨_, _, rfl⟩ := H2K.Sw.addRowS_ok hS'
    exact addRowsNoForm_eq g l (withRow S g r) { G with rows := G.rows.push r }
      (withRow_group_push S g G r hG) (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- `switchDid_g28` with the three `Did` fields it reads as explicit premises. -/
theorem g28_core (D : H2K.Sw.Taken) (S : Statement) (old : SingleRows) (T : SwitchTarget)
    (gp : Nat) (others : Array OracleNotice) (pos : Positions)
    (hcheck : switchTargetCheck S old T = true)
    (hgroup : (ledgerShut (D.stA T others S) T S.oracles.size).groups[gp]? = some D.G)
    (hrows : switchRows (D.stJ T gp others S) old T S.oracles.size #[] pos D.y = some D.rows)
    (hempty : D.G.members = #[]) (hpos : 0 < T.shape.mainRows)
    (hc : Safe (S.codes.base.getD old.code default).logEll old.c)
    (hk : old.kept = #[])
    (hbound : switchRowBits T .main +
      (S.codes.base.getD T.shape.code default).logEll ≤ 63) :
    ∃ G, (D.stJ T gp others S).groups[gp]? = some G ∧
      ∀ r ∈ D.rows, g28 (D.stJ T gp others S) G r = true := by
  let G : Group := { D.G with
    members := D.G.members.insertIdxIfInBounds
      (D.G.members.filter (· < S.oracles.size)).size S.oracles.size
    kept := D.G.kept.insertIdxIfInBounds
      (D.G.members.filter (· < S.oracles.size)).size false }
  have hg : (D.stJ T gp others S).groups[gp]? = some G :=
    joined_group _ gp S.oracles.size false D.G hgroup
  obtain ⟨hcodes, hshape⟩ := D.stJ_shape T gp others S
  obtain ⟨x, hx, hxs⟩ := Option.map_eq_some_iff.mp hshape
  have htable : (D.stJ T gp others S).tableBits S.oracles.size .main =
      switchRowBits T .main + (S.codes.base.getD T.shape.code default).logEll := by
    simp only [Statement.tableBits, Statement.rowBits, Statement.placeBits, hx, hxs,
      OracleShape.rows, Nat.ne_of_gt hpos, beq_iff_eq, if_false, hcodes, switchRowBits]
  have hplace : Own.placeFits (D.stJ T gp others S) G S.oracles.size .main
      ((D.stJ T gp others S).tableBits S.oracles.size .main) 0 = true := by
    have hm : G.members = #[S.oracles.size] := by
      change D.G.members.insertIdxIfInBounds _ _ = _
      rw [hempty]
      simp [Array.insertIdxIfInBounds]
    simp [Own.placeFits, Own.tableThere, hm, hx, hxs, OracleShape.rows, hpos]
  obtain ⟨hp, hcut, hroom⟩ := switchTarget_lift_bounds hcheck
  have hm : old.masks = 2 := by
    have hh := hcheck
    simp only [switchTargetCheck, Bool.and_eq_true, beq_iff_eq] at hh
    repeat' rcases hh with ⟨hh, _⟩
    exact hh
  refine ⟨G, hg, ?_⟩
  apply switchRows_g28_of_dimensions _ G old T S.oracles.size pos D.y D.rows
    ⟨hplace, ?_, ?_, ?_, ?_, ?_⟩ _ hk hm hrows
  · simpa only [hcodes] using htable
  · simpa only [hcodes] using hcut
  · simpa only [hcodes] using hroom
  · simpa only [hcodes] using hbound
  · simpa only [hcodes] using hp
  · simpa only [hcodes] using hc

/-- upstream `H2K.Sw.tailB` (the last lines of `switchBehind`) over `addRowSNoForm`. -/
def tailBNoForm (i : Tw.L9.SwIn) (out : Switched) (B : TreeBook) (left : List Tw.L9.Col)
    (y : Array E) (S1 : Statement) : Except String Tw.L9.SwOut := do
  let S2 ← Tw.L9.joinS S1 i.grp out.g false
  let S3 ← (out.kept.zip i.T.kept).foldlM (fun S p => Tw.L9.joinS S i.grp p.1 p.2.keptAgain) S2
  let _ ← match S3.groups[i.grp]? with
    | some G => if G.inRun then throw "G32: the new group's test has begun" else pure ()
    | none => throw "G32: the new group is not there"
  let rows ← match _root_.Tw.K2.rowsMade S3 i.old i.T out.g out.kept out.positions y with
    | some l => pure l
    | none => throw "G33: the rows cannot be made"
  let S4 ← rows.foldlM (fun S r => Tw.L9.addRowSNoForm S i.grp r) S3
  pure ⟨S4, B, left, out⟩

theorem switchBehindNoForm_split (i : Tw.L9.SwIn) : Tw.L9.switchBehindNoForm i = (do
  let code ← match i.st.codes.base[i.old.code]? with
    | some c => pure c
    | none => throw "G30: the old main code is not there"
  let pos ← Tw.L9.locPositions i code.logN
  let out : Switched :=
    { g := i.ids.getD 0 noId, kept := i.ids.extract 1 (1 + i.T.kept.size),
      others := i.ids.extract (1 + i.T.kept.size) i.ids.size, positions := pos }
  let x ← Tw.L9.readOld i pos
  let S1 ← if 0 < i.T.shape.maskRows then
      (if out.g < i.st.oracles.size then
        pure { i.st with oracles := i.st.oracles.modify out.g fun x =>
          { x with ledger := x.ledger.map fun l => { l with closed := true } } }
      else throw "G31: g is not there")
    else pure i.st
  tailBNoForm i out x.1 x.2.1 x.2.2 S1) := rfl

theorem tailBNoForm_eq (i : Tw.L9.SwIn) (out : Switched) (B : TreeBook)
    (left : List Tw.L9.Col) (y : Array E) (S1 : Statement) (hk : i.T.kept = #[])
    (hg : ∀ (G : Group) (rows : List Row), S1.groups[i.grp]? = some G →
      switchRows (withMessageInGroup S1 i.grp out.g false G) i.old i.T out.g out.kept
        out.positions y = some rows →
      ∃ G3, (withMessageInGroup S1 i.grp out.g false G).groups[i.grp]? = some G3 ∧
        ∀ r ∈ rows, g28 (withMessageInGroup S1 i.grp out.g false G) G3 r = true) :
    tailBNoForm i out B left y S1 = H2K.Sw.tailB i out B left y S1 := by
  unfold tailBNoForm H2K.Sw.tailB
  refine bind_congr_ok fun S2 h2 => ?_
  obtain ⟨G, hG, _, rfl⟩ := H2K.Sw.joinS_ok h2
  have hz : out.kept.zip i.T.kept = #[] := by
    rw [hk]
    simp
  rw [hz]
  refine bind_congr_ok fun S3 h3 => ?_
  cases h3
  dsimp only
  cases hm : (withMessageInGroup S1 i.grp out.g false G).groups[i.grp]? with
  | none => (try dsimp only); rw [except_throw_bind, except_throw_bind]
  | some G3 =>
    have hr3 : G3.inRun = false := by
      rw [joined_group S1 i.grp out.g false G hG] at hm
      cases hm
      assumption
    simp only [hr3, Bool.false_eq_true, ↓reduceIte]
    refine bind_congr_ok fun _ _ => ?_
    cases hrm : Tw.K2.rowsMade (withMessageInGroup S1 i.grp out.g false G) i.old i.T out.g
      out.kept out.positions y with
    | none => (try dsimp only); rw [except_throw_bind, except_throw_bind]
    | some l =>
      obtain ⟨G4, hG4, hall⟩ := hg G l hG (Tw.K2.rowsMade_some hrm).2
      dsimp only
      refine bind_congr_ok fun z hz => ?_
      cases Except.ok.inj hz
      rw [addRowsNoForm_eq _ l _ G4 hG4 hall]

theorem switchBehindNoForm_eq (i : Tw.L9.SwIn) (hk : i.T.kept = #[])
    (hg : ∀ (pos : Positions) (y : Array E) (G : Group) (rows : List Row),
      (ledgerShut i.st i.T (i.ids.getD 0 noId)).groups[i.grp]? = some G →
      switchRows (withMessageInGroup (ledgerShut i.st i.T (i.ids.getD 0 noId)) i.grp
        (i.ids.getD 0 noId) false G) i.old i.T (i.ids.getD 0 noId) #[] pos y = some rows →
      ∃ G3, (withMessageInGroup (ledgerShut i.st i.T (i.ids.getD 0 noId)) i.grp
          (i.ids.getD 0 noId) false G).groups[i.grp]? = some G3 ∧
        ∀ r ∈ rows, g28 (withMessageInGroup (ledgerShut i.st i.T (i.ids.getD 0 noId)) i.grp
          (i.ids.getD 0 noId) false G) G3 r = true) :
    Tw.L9.switchBehindNoForm i = Tw.L9.switchBehind i := by
  rw [switchBehindNoForm_split, H2K.Sw.switchBehind_eq]
  dsimp only
  have hkept : i.ids.extract 1 (1 + i.T.kept.size) = #[] := by
    rw [hk]
    simp
  cases hcode : i.st.codes.base[i.old.code]? with
  | none => (try dsimp only); rw [except_throw_bind, except_throw_bind]
  | some code =>
    dsimp only
    refine bind_congr_ok fun c _ => ?_
    refine bind_congr_ok fun pos _ => ?_
    refine bind_congr_ok fun x _ => ?_
    have tail : ∀ (out : Switched) (S1 : Statement), out.g = i.ids.getD 0 noId →
        out.kept = #[] → S1 = ledgerShut i.st i.T (i.ids.getD 0 noId) →
        tailBNoForm i out x.1 x.2.1 x.2.2 S1 = H2K.Sw.tailB i out x.1 x.2.1 x.2.2 S1 := by
      intro out S1 hg0 hk0 e
      subst e
      apply tailBNoForm_eq _ _ _ _ _ _ hk
      intro G rows hG hrows
      rw [hk0, hg0] at hrows
      rw [hg0]
      exact hg out.positions x.2.2 G rows hG hrows
    by_cases hm : 0 < i.T.shape.maskRows
    · rw [if_pos hm]
      try rw [if_pos hm]
      by_cases hgs : i.ids.getD 0 noId < i.st.oracles.size
      · rw [if_pos hgs]
        try rw [if_pos hgs]
        refine bind_congr_ok fun S1 hS1 => ?_
        apply tail _ _ rfl hkept
        cases Except.ok.inj hS1
        unfold ledgerShut
        rw [if_pos hm]
        rfl
      · rw [if_neg hgs]
        try rw [if_neg hgs]
        rw [except_throw_bind, except_throw_bind]
    · rw [if_neg hm]
      try rw [if_neg hm]
      refine bind_congr_ok fun S1 hS1 => ?_
      apply tail _ _ rfl hkept
      cases Except.ok.inj hS1
      unfold ledgerShut
      rw [if_neg hm]

theorem switchENoForm_eq (old : SingleRows) (T : SwitchTarget) (gp : Nat)
    (others : Array OracleNotice) (s : H2K.PS) (hk : T.kept = #[])
    (h1 : T.shape.answers = 1) (ho : ∀ n ∈ others, n.shape.answers = 0)
    (hpos : 0 < T.shape.mainRows)
    (hempty : ∀ G, s.d.st.groups[gp]? = some G → G.members = #[])
    (hc : Safe (s.d.st.codes.base.getD old.code default).logEll old.c)
    (hok : old.kept = #[])
    (hbound : switchRowBits T .main +
      (s.d.st.codes.base.getD T.shape.code default).logEll ≤ 63) :
    H2K.switchENoForm old T gp others true s = H2K.switchE old T gp others true s := by
  unfold H2K.switchENoForm H2K.switchE
  cases he : s.entries with
  | nil => rfl
  | cons e₁ es1 =>
  cases es1 with
  | nil => rfl
  | cons e₂ es =>
  cases hr : s.rounds with
  | nil => rfl
  | cons r₁ rs1 =>
  cases rs1 with
  | nil => rfl
  | cons r₂ rs =>
  dsimp only
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ hG0 => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun _ _ => ?_
  refine bind_congr_ok fun q hsend => ?_
  obtain ⟨ids, sd, an, took, d₂⟩ := q
  dsimp only
  have hcheck : switchTargetCheck s.d.st old T = true :=
    (_root_.Tw.K2.targetOk_eq _ _ _).symm.trans (needK_ok hG0)
  have hsent : Tw.L9.switchNotices T others =
      #[(⟨T.shape, T.leafClass⟩ : OracleNotice)] ++ others := by
    unfold Tw.L9.switchNotices
    rw [hk]
    simp
  rw [hsent] at hsend
  obtain ⟨lay, beta, smp, alpha, places, vs, s1, s0, rfl, s6, s7, s8, s9, s10, rfl, s11, rfl⟩ :=
    H2K.Sw.sendOne_ok _ _ _ ⟨T.shape, T.leafClass⟩ others _ _ _ _ _ _ h1 ho (H2K.Sw.opt_ok hsend)
  rcases hx : r₂.drawn.elems with _ | ⟨x, _ | ⟨x', xs⟩⟩
  · (try dsimp only); rw [except_throw_bind, except_throw_bind]
  swap
  · (try dsimp only); rw [except_throw_bind, except_throw_bind]
  dsimp only
  rw [switchBehindNoForm_eq _ ?_ ?_]
  · exact hk
  intro pos y G rows hG hrows
  dsimp only at hG hrows ⊢
  have hg0 : ((Array.range (#[(⟨T.shape, T.leafClass⟩ : OracleNotice)] ++ others).size).map
      (· + s.d.st.oracles.size)).getD 0 noId = s.d.st.oracles.size := by
    have h0 : (Array.range (#[(⟨T.shape, T.leafClass⟩ : OracleNotice)] ++ others).size)[0]?
        = some 0 := by
      rw [Array.getElem?_eq_getElem (by simp)]
      simp
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, h0]
    simp
  rw [hg0] at hG hrows ⊢
  have hemp : G.members = #[] := by
    apply hempty
    rw [ledgerShut_groups] at hG
    exact hG
  exact g28_core ⟨lay, r₁, r₂, beta, alpha, smp, places, default, y, G, rows⟩ s.d.st old T gp
    others pos hcheck hG hrows hemp hpos hc hok hbound

theorem switchJNoForm_eq (p : P12) (he : p.early = true) (ha : p.answers = 1) (j : Nat)
    (cur nxt : Fmt.M1.Stage) (last : Bool) (cut : List Fmt.DeclaredRound) (t : T12)
    (rs : List Fmt.RoundView) (gs : Gs)
    (hinv : ∀ old dest nx, t.pass = .single old dest → stageAt p (j + 1) nxt = some nx →
      (∀ G, t.st.groups[dest]? = some G → G.members = #[]) ∧
      Safe (t.st.codes.base.getD old.code default).logEll old.c ∧ old.kept = #[] ∧
      switchRowBits (switchTargetStage nx.code nx.maskCode nx.k nx.h 1) .main +
        (t.st.codes.base.getD nx.code default).logEll ≤ 63) :
    (switchJNoForm p j cur nxt last cut).decide t rs gs =
      (switchJ p j cur nxt last cut).decide t rs gs := by
  unfold switchJNoForm switchJ
  dsimp only
  cases hp : t.pass
  case single old dest =>
    cases hn : stageAt p (j + 1) nxt with
    | none => rfl
    | some nx =>
      dsimp only
      obtain ⟨hemp, hc, hk, hb⟩ := hinv old dest nx hp hn
      have hoth : (if (!p.early) = true then (#[] : Array OracleNotice)
          else if last = true then #[baseMaskNotice nx.code nx.maskCode 1 0]
          else #[foldMaskNotice (ioppFoldShape nx {})]) = H2K.Sw.othersOf last nx := by
        rw [he]
        rfl
      rw [hoth, ha, switchENoForm_eq _ _ _ _ _ rfl rfl (H2K.Sw.othersOf_none last nx)
        (Nat.two_pow_pos _) hemp hc hk hb]
  all_goals rfl

end FlashVerify.Lane.Prox.K12Shape
