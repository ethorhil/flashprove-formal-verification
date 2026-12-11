import FlashVerify.Lane.Prox.K12SwitchRows
import FlashVerify.Lane.Prox.K12KindTransport
import Johnson.Desc.K12.Law.SwUnfold
import FlashVerify.Lane.Prox.K12FormInputs

/-! SWITCH congruence, first part (K12-CI): metadata reads (`targetOk`, the
ground's admission, the opened-column readers, the switch frame) agree on
statements with equal `frontStatement`; the statement effects (admission,
ledger closing, joining, row insertion) and the whole sending `sendP` transport
`statementObs`/`dstateObs`. Not yet the whole `switchE` (see K12-CI.md). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section


def oldMeta (r : SingleRows) : SingleRows := { r with c := {}, kept := #[] }

theorem old_eq_of_meta {old old' : SingleRows} (h : oldMeta old = oldMeta old') :
    old' = { old with c := old'.c, kept := old'.kept } := by
  cases old; cases old'
  simp only [oldMeta, SingleRows.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, h10, h11⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, trivial, trivial, h9.symm,
    h10.symm, h11.symm⟩

def eraseRow (r : Row) : Row := { r with forms := #[] }
def eraseO (x : OnBytes.Oracle) : OnBytes.Oracle :=
  { x with sampleRows := x.sampleRows.map eraseRow }
def eraseG (G : Group) : Group := { G with rows := G.rows.map eraseRow }

theorem front_codes (S : Statement) : (frontStatement S).codes = S.codes := rfl

theorem front_oracle (S : Statement) (o : Nat) :
    (frontStatement S).oracles[o]? = (S.oracles[o]?).map eraseO := by
  simp only [frontStatement, Array.getElem?_map]; rfl

theorem front_group (S : Statement) (g : Nat) :
    (frontStatement S).groups[g]? = (S.groups[g]?).map eraseG := by
  simp only [frontStatement, Array.getElem?_map]; rfl

theorem front_osize (S : Statement) : (frontStatement S).oracles.size = S.oracles.size := by
  simp [frontStatement]

theorem front_gsize (S : Statement) : (frontStatement S).groups.size = S.groups.size := by
  simp [frontStatement]


/-- Any read of an oracle that ignores its sample rows' forms. -/
theorem oracle_view {S S' : Statement} (h : frontStatement S = frontStatement S') {β : Type}
    (f : OnBytes.Oracle → β) (hf : ∀ x, f (eraseO x) = f x) (o : Nat) :
    (S.oracles[o]?).map f = (S'.oracles[o]?).map f := by
  have := congrArg (fun T : Statement => (T.oracles[o]?).map f) h
  simp only [front_oracle, Option.map_map] at this
  have e : f ∘ eraseO = f := funext hf
  rwa [e] at this

theorem grp_view {S S' : Statement} (h : frontStatement S = frontStatement S') {β : Type}
    (f : Group → β) (hf : ∀ x, f (eraseG x) = f x) (g : Nat) :
    (S.groups[g]?).map f = (S'.groups[g]?).map f := by
  have := congrArg (fun T : Statement => (T.groups[g]?).map f) h
  simp only [front_group, Option.map_map] at this
  have e : f ∘ eraseG = f := funext hf
  rwa [e] at this

theorem codes_view {S S' : Statement} (h : frontStatement S = frontStatement S') :
    S.codes = S'.codes := by
  have := congrArg Statement.codes h
  simpa only [front_codes] using this

theorem osize_view {S S' : Statement} (h : frontStatement S = frontStatement S') :
    S.oracles.size = S'.oracles.size := by
  have := congrArg (fun T : Statement => T.oracles.size) h
  simpa only [front_osize] using this

theorem gsize_view {S S' : Statement} (h : frontStatement S = frontStatement S') :
    S.groups.size = S'.groups.size := by
  have := congrArg (fun T : Statement => T.groups.size) h
  simpa only [front_gsize] using this

theorem getD_shape_view {S S' : Statement} (h : frontStatement S = frontStatement S') (o : Nat) :
    (S.oracles.getD o default).shape = (S'.oracles.getD o default).shape := by
  have := oracle_view h (fun x => x.shape) (fun _ => rfl) o
  simp only [Array.getD_eq_getD_getElem?]
  cases hA : S.oracles[o]? <;> cases hB : S'.oracles[o]? <;>
    simp only [hA, hB, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq,
      Option.getD_some, Option.getD_none] at this ⊢
  exact this

theorem targetOk_view {S S' : Statement} (h : frontStatement S = frontStatement S')
    (old : SingleRows) (T : SwitchTarget) :
    Tw.K2.targetOk S old T = Tw.K2.targetOk S' old T := by
  have hc := codes_view h
  have hs := getD_shape_view h
  simp only [Tw.K2.targetOk, Tw.K2.targetL, switchParts, padOf, hc, hs]
  rfl

theorem targetOk_old (S : Statement) (old : SingleRows) (T : SwitchTarget) (c : Form)
    (k : Array KeptForm) :
    Tw.K2.targetOk S { old with c := c, kept := k } T = Tw.K2.targetOk S old T := rfl

theorem admitL_view {S S' : Statement} (h : frontStatement S = frontStatement S') (o : Nat)
    (rows : Array Row) : Ground.admitL S o rows = Ground.admitL S' o rows := by
  have hx := oracle_view h (fun x : OnBytes.Oracle => (x.shape, x.sampled)) (fun _ => rfl) o
  have hc := codes_view h
  unfold Ground.admitL
  cases hA : S.oracles[o]? with
  | none =>
    cases hB : S'.oracles[o]? with
    | none => rfl
    | some y => rw [hA, hB] at hx; cases hx
  | some x =>
    cases hB : S'.oracles[o]? with
    | none => rw [hA, hB] at hx; cases hx
    | some y =>
      rw [hA, hB] at hx
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
      simp only [VerifiableInference.Desc.Ground.has, Option.map_some, Option.getD_some, hx.1,
        hx.2, hc, Option.isSome_some]

/-! ### Full-value effects on the statement -/

theorem obs_omod {S S' : Statement} (h : statementObs S = statementObs S') (o : Nat)
    (F F' : OnBytes.Oracle → OnBytes.Oracle)
    (hF : ∀ x y, oracleObs x = oracleObs y → oracleObs (F x) = oracleObs (F' y)) :
    statementObs { S with oracles := S.oracles.modify o F } =
      statementObs { S' with oracles := S'.oracles.modify o F' } := by
  have hc := congrArg (fun x => x.1) h
  have ho := congrArg (fun x => x.2.1) h
  have hg := congrArg (fun x => x.2.2) h
  dsimp only [statementObs] at hc ho hg
  simp only [statementObs, Array.toList_modify, hc, hg,
    list_modify_obs_two oracleObs F F' hF ho o]

theorem obs_gmod {S S' : Statement} (h : statementObs S = statementObs S') (g : Nat)
    (F F' : Group → Group)
    (hF : ∀ x y, groupObs x = groupObs y → groupObs (F x) = groupObs (F' y)) :
    statementObs { S with groups := S.groups.modify g F } =
      statementObs { S' with groups := S'.groups.modify g F' } := by
  have hc := congrArg (fun x => x.1) h
  have ho := congrArg (fun x => x.2.1) h
  have hg := congrArg (fun x => x.2.2) h
  dsimp only [statementObs] at hc ho hg
  simp only [statementObs, Array.toList_modify, hc, ho,
    list_modify_obs_two groupObs F F' hF hg g]

theorem obs_admitted {S S' : Statement} (h : statementObs S = statementObs S') (o : Nat)
    (s : OracleShape) (p : List PadPlace) (rows : Array Row) :
    statementObs (OnBytes.Slice.admitted S o s p rows) =
      statementObs (OnBytes.Slice.admitted S' o s p rows) := by
  have hc : S.codes = S'.codes := congrArg (fun x => x.1) h
  refine obs_omod h o _ _ ?_
  intro x y hxy
  have h1 := congrArg Prod.fst hxy
  simp only [oracleObs] at h1 ⊢
  cases x; cases y
  simp only [OnBytes.Oracle.mk.injEq] at h1
  obtain ⟨e1, -, -, e4, e5, -, e7⟩ := h1
  subst e1 e4 e5 e7
  rw [hc]

theorem obs_ledger {S S' : Statement} (h : statementObs S = statementObs S') (o : Nat) :
    statementObs { S with oracles := S.oracles.modify o fun x =>
        { x with ledger := x.ledger.map fun l => { l with closed := true } } } =
      statementObs { S' with oracles := S'.oracles.modify o fun x =>
        { x with ledger := x.ledger.map fun l => { l with closed := true } } } := by
  apply obs_omod h
  intro x y hxy
  have h1 := congrArg Prod.fst hxy
  have h2 := congrArg Prod.snd hxy
  simp only [oracleObs] at h1 h2 ⊢
  cases x; cases y
  simp only [OnBytes.Oracle.mk.injEq] at h1
  obtain ⟨e1, e2, -, e4, e5, e6, e7⟩ := h1
  subst e1 e2 e4 e5 e6 e7
  exact Prod.ext rfl h2

theorem obs_join {S S' : Statement} (h : statementObs S = statementObs S') (g o : Nat)
    (kept : Bool) {G G' : Group} (hm : G.members = G'.members) :
    statementObs (OnBytes.Slice.withMessageInGroup S g o kept G) =
      statementObs (OnBytes.Slice.withMessageInGroup S' g o kept G') := by
  unfold OnBytes.Slice.withMessageInGroup
  rw [hm]
  have h1 : statementObs { S with oracles := S.oracles.modify o fun x =>
      { x with groups := x.groups ++ [g] } } =
      statementObs { S' with oracles := S'.oracles.modify o fun x =>
      { x with groups := x.groups ++ [g] } } := by
    apply obs_omod h
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [oracleObs] at h1 h2 ⊢
    cases x; cases y
    simp only [OnBytes.Oracle.mk.injEq] at h1
    obtain ⟨e1, e2, -, e4, e5, e6, e7⟩ := h1
    subst e1 e2 e4 e5 e6 e7
    exact Prod.ext rfl h2
  have h2 := obs_gmod h1 g
    (fun G'' => { G'' with
      members := G''.members.insertIdxIfInBounds (G'.members.filter (· < o)).size o
      kept := G''.kept.insertIdxIfInBounds (G'.members.filter (· < o)).size kept })
    (fun G'' => { G'' with
      members := G''.members.insertIdxIfInBounds (G'.members.filter (· < o)).size o
      kept := G''.kept.insertIdxIfInBounds (G'.members.filter (· < o)).size kept })
    (by
      intro x y hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      simp only [groupObs] at h1 h2 ⊢
      cases x; cases y
      simp only [Group.mk.injEq] at h1
      obtain ⟨e1, e2, e3, e4, -, e6⟩ := h1
      subst e1 e2 e3 e4 e6
      exact Prod.ext rfl h2)
  exact h2

theorem obs_withRows {S S' : Statement} (h : statementObs S = statementObs S') (g : Nat) :
    ∀ (rs rs' : List Row), List.Forall₂ (fun r r' => rowObs r = rowObs r') rs rs' →
      statementObs (OnBytes.Slice.withRows S g rs) =
        statementObs (OnBytes.Slice.withRows S' g rs')
  | [], [], _ => h
  | r :: rs, r' :: rs', hr => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp hr
    exact obs_withRows (withRow_view h g h1) g rs rs' h2
  | [], _ :: _, hr => by cases hr
  | _ :: _, [], hr => by cases hr

/-! ### The sending -/

theorem dstateObs_with {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d')
    {X X' : Statement} (hX : statementObs X = statementObs X') :
    dstateObs { d with st := X } = dstateObs { d' with st := X' } := by
  obtain ⟨_, hb, hr, ho⟩ := dstate_parts h
  exact dstateObs_mk hX hb hr ho

theorem admitP_view {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d')
    (o : Nat) (rows : Array Row) :
    (Ground.admitP d o rows).map dstateObs = (Ground.admitP d' o rows).map dstateObs := by
  have hst := (dstate_parts h).1
  have hs := frontStatement_congr hst
  have hx := oracle_view hs (fun x : OnBytes.Oracle => x.shape) (fun _ => rfl) o
  have hc := codes_view hs
  unfold Ground.admitP
  rw [admitL_view hs o rows]
  split
  · cases hA : d.st.oracles[o]? with
    | none =>
      cases hB : d'.st.oracles[o]? with
      | none => rfl
      | some y => rw [hA, hB] at hx; cases hx
    | some x =>
      cases hB : d'.st.oracles[o]? with
      | none => rw [hA, hB] at hx; cases hx
      | some y =>
        rw [hA, hB] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [hx, hc]
        cases Own.padMade d'.st.codes y.shape with
        | none => rfl
        | some pl =>
          simp only [Option.bind_some, Option.map_some, Option.some.injEq]
          exact dstateObs_with h (obs_admitted hst o y.shape pl rows)
  · rfl

theorem sampleLoop_view (p : _root_.Desc.Plain.GPar) (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (Nat × OracleShape)) (ys : List E) {d d' : _root_.Desc.Plain.DState Unit},
      dstateObs d = dstateObs d' →
      (_root_.Desc.Plain.sampleLoop Ground.groundG p codes seeds l ys d).map
          (fun x => (dstateObs x.1, x.2)) =
        (_root_.Desc.Plain.sampleLoop Ground.groundG p codes seeds l ys d').map
          (fun x => (dstateObs x.1, x.2))
  | [], ys, d, d', h => by
    simp only [_root_.Desc.Plain.sampleLoop, Option.map_some, h]
  | (o, s) :: l, ys, d, d', h => by
    simp only [_root_.Desc.Plain.sampleLoop]
    cases _root_.Desc.Plain.rowsFor codes s o seeds (List.range s.answers) ys #[] with
    | none => rfl
    | some x =>
      dsimp only
      have ha : (Ground.groundG.admit p d o x.1).map dstateObs =
          (Ground.groundG.admit p d' o x.1).map dstateObs := admitP_view h o x.1
      cases hA : Ground.groundG.admit p d o x.1 <;> cases hB : Ground.groundG.admit p d' o x.1 <;>
        simp only [hA, hB, Option.map_none, Option.map_some, Option.some.injEq,
          reduceCtorEq] at ha ⊢
      exact sampleLoop_view p codes seeds l x.2 ha

theorem recvP_obs {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d')
    (ft : Nat) (sent : Array OracleNotice) :
    (Ground.recvP ft d sent).map (fun x => (x.1, dstateObs x.2)) =
      (Ground.recvP ft d' sent).map (fun x => (x.1, dstateObs x.2)) := by
  cases hA : Ground.recvP ft d sent with
  | none =>
    cases hB : Ground.recvP ft d' sent with
    | none => rfl
    | some y =>
      obtain ⟨_, hx, _⟩ := recvP_view h.symm ft sent hB
      rw [hA] at hx; cases hx
  | some x =>
    obtain ⟨_, hx, he, _⟩ := recvP_view h ft sent hA
    rw [hx]
    simp only [Option.map_some, he]

theorem bind_map_congr {α β γ : Type} (a : Option α) {f g : α → Option β} (F : β → γ)
    (h : ∀ x, (f x).map F = (g x).map F) : (a.bind f).map F = (a.bind g).map F := by
  cases a with
  | none => rfl
  | some x => exact h x

def sendObs (x : Array Nat × List E × List E × Nat × _root_.Desc.Plain.DState Unit) :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1, dstateObs x.2.2.2.2)

theorem sendP_view {d d' : _root_.Desc.Plain.DState Unit} (h : dstateObs d = dstateObs d')
    (p : _root_.Desc.Plain.GPar) (own : Bool) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) :
    (_root_.Desc.Plain.sendP Ground.groundG p own d sent r₁ r₂).map sendObs =
      (_root_.Desc.Plain.sendP Ground.groundG p own d' sent r₁ r₂).map sendObs := by
  unfold _root_.Desc.Plain.sendP
  simp only [Ground.groundG]
  apply option_bind_view (fun x => (x.1, dstateObs x.2)) (fun x => (x.1, dstateObs x.2))
    sendObs sendObs (recvP_obs h p.firstTree sent)
  rintro ⟨ids, d1⟩ ⟨ids', d1'⟩ hx
  obtain ⟨hi, hd⟩ := Prod.mk.inj hx
  dsimp only at hi hd
  subst hi
  have hf := frontStatement_congr (dstate_parts hd).1
  have k1 : ∀ o, Option.map (fun x : OnBytes.Oracle => x.shape.answers) d1.st.oracles[o]? =
      Option.map (fun x : OnBytes.Oracle => x.shape.answers) d1'.st.oracles[o]? :=
    oracle_view hf _ (fun _ => rfl)
  have k2 : ∀ o, Option.map (fun x : OnBytes.Oracle => x.shape) d1.st.oracles[o]? =
      Option.map (fun x : OnBytes.Oracle => x.shape) d1'.st.oracles[o]? :=
    oracle_view hf _ (fun _ => rfl)
  have k3 : ∀ o, Option.map (fun x : OnBytes.Oracle => !x.sampled) d1.st.oracles[o]? =
      Option.map (fun x : OnBytes.Oracle => !x.sampled) d1'.st.oracles[o]? :=
    oracle_view hf _ (fun _ => rfl)
  have hc := codes_view hf
  simp only [k1, k2, k3, hc]
  refine bind_map_congr _ _ fun shapes => ?_
  refine bind_map_congr _ _ fun seeds => ?_
  refine bind_map_congr _ _ fun an => ?_
  split
  · apply option_bind_view (fun x => (dstateObs x.1, x.2)) (fun x => (dstateObs x.1, x.2))
      sendObs sendObs (sampleLoop_view p _ seeds _ an hd)
    rintro ⟨d2, left⟩ ⟨d2', left'⟩ hy
    obtain ⟨hy1, hy2⟩ := Prod.mk.inj hy
    dsimp only at hy1 hy2 ⊢
    subst hy2
    split
    · simp only [Option.map_some, sendObs, hy1]
    · rfl
  · rfl


/-! ### The step behind the sending: pieces -/

theorem tableBits_view {S S' : Statement} (h : frontStatement S = frontStatement S') (o : Nat)
    (part : OnBytes.Part) : S.tableBits o part = S'.tableBits o part := by
  rw [← K12CoeffIndep.tableBits_frontStatement S o part, h,
    K12CoeffIndep.tableBits_frontStatement]

theorem padOf_view {S S' : Statement} (h : frontStatement S = frontStatement S') (o : Nat) :
    padOf S o = padOf S' o := by
  simp only [padOf, codes_view h, getD_shape_view h]

theorem switchParts_view {S S' : Statement} (h : frontStatement S = frontStatement S')
    (old : SingleRows) : switchParts S old = switchParts S' old := by
  simp only [switchParts, codes_view h, padOf_view h]

theorem openOne_view {S S' : Statement} (h : frontStatement S = frontStatement S') :
    Tw.L9.openOne S = Tw.L9.openOne S' := by
  have key : ∀ o : Nat, (S.oracles[o]?).bind (fun x : OnBytes.Oracle =>
      if x.shape.answers == 0 then none else some x.groups) =
      (S'.oracles[o]?).bind (fun x : OnBytes.Oracle =>
      if x.shape.answers == 0 then none else some x.groups) := by
    intro o
    have hx := oracle_view h (fun x : OnBytes.Oracle => (x.shape, x.groups)) (fun _ => rfl) o
    cases hA : S.oracles[o]? <;> cases hB : S'.oracles[o]? <;>
      simp only [hA, hB, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq,
        Prod.mk.injEq] at hx ⊢
    simp only [Option.bind_some, hx.1, hx.2]
  funext ft pos B0 t s
  simp only [Tw.L9.openOne, key]

theorem symbolsAt_view {S S' : Statement} (h : frontStatement S = frontStatement S') :
    Own.symbolsAt S = Own.symbolsAt S' := by
  funext B pos cols o p
  have hx := oracle_view h (fun x : OnBytes.Oracle => x.shape) (fun _ => rfl) o
  unfold Own.symbolsAt
  cases hA : S.oracles[o]? <;> cases hB : S'.oracles[o]? <;>
    simp only [hA, hB, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hx ⊢
  rename_i x y
  have hc : Blk.columnOf x = Blk.columnOf y := by
    funext a b c
    simp only [Blk.columnOf, hx]
  cases B.trees[p.1]? <;> cases List.find? (fun x => x.1 == p.1) cols <;> simp only [hc]

theorem rowsSymbols_old (old : SingleRows) (c : Form) (k : Array KeptForm) :
    Own.rowsSymbols { old with c := c, kept := k } = Own.rowsSymbols old := by
  have h1 : Own.rowsAt { old with c := c, kept := k } = Own.rowsAt old := rfl
  have h2 : ∀ opened l y, Own.rowsFrom { old with c := c, kept := k } opened l y =
      Own.rowsFrom old opened l y := by
    intro opened l
    induction l with
    | nil => intro y; rfl
    | cons i is ih => intro y; simp only [Own.rowsFrom, h1, ih]
  funext opened n
  simp only [Own.rowsSymbols, h2]
  rfl

theorem readOld_view (i : Tw.L9.SwIn) {S' : Statement} (h : frontStatement i.st = frontStatement S')
    (c : Form) (k : Array KeptForm) (pos : Positions) :
    Tw.L9.readOld { i with st := S', old := { i.old with c := c, kept := k } } pos =
      Tw.L9.readOld i pos := by
  have e : singleRowsOracles { i.old with c := c, kept := k } = singleRowsOracles i.old := rfl
  simp only [Tw.L9.readOld, e, rowsSymbols_old, ← openOne_view h, ← symbolsAt_view h]

theorem swFrame_view {S S' : Statement} (h : frontStatement S = frontStatement S')
    (old : SingleRows) (T : SwitchTarget) (g : Nat) (anew : Array Nat) (c : Form)
    (k : Array KeptForm) :
    Own.swFrame S' { old with c := c, kept := k } T g anew = Own.swFrame S old T g anew := by
  have e : Own.swFrame S' { old with c := c, kept := k } T g anew = Own.swFrame S' old T g anew :=
    rfl
  rw [e]
  simp only [Own.swFrame, codes_view h, switchParts_view h, tableBits_view h, rowBits_view h,
    getD_shape_view h, padOf_view h]

theorem restE_erase (r : Row) (g : Nat) (part : OnBytes.Part) (ps : List SwitchPiece)
    (d : Array E) : eraseRow (switchAddRestE r g part ps d) =
      switchAddRestE (eraseRow r) g part ps d := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [switchAddRestE, List.foldl_cons] at ih ⊢
    rw [ih]
    rfl

theorem gens_old (W : SwitchFrame) (old : SingleRows) (c : Form) (k : Array KeptForm)
    (x : Nat) (sy : Nat → E) :
    switchGenerators W { old with c := c, kept := k } x sy = switchGenerators W old x sy := rfl

theorem swOldSamples_nil (S : Statement) (W : SwitchFrame) (hW : W.kept = []) :
    Own.swOldSamples S W = some [] := by
  simp [Own.swOldSamples, hW]

theorem swFrame_kept {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {W : SwitchFrame} (hW : Own.swFrame S old T g #[] = some W) :
    W.kept = [] :=
  K12Shape.switchFrame_noKept (by exact hW)

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
