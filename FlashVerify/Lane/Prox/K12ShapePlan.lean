import FlashVerify.Lane.Prox.K12ShapeFoldPlan
import FlashVerify.Lane.Prox.K12ShapeClosing

/-! A public interpreter that retains carried form shapes, unlike testThin
and testMk alone. All numerical row makers are the upstream shape makers.
Failure stays explicit. No challenge, coefficient, seed or position is an
input; switch counts come from the declared CS cut.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12
open VerifiableInference.Desc.First.Shape
open VerifiableInference.Desc.Ground.Sh (CoreSh StSh stSh)
open ProofFile.Honest.Sh
open H2K.JointK

structure ClaimState where
  thin : ThinSh
  forms : FormsSh
  row : GroupMk

def claimStateOf (t : T12) (row : GroupRow) : ClaimState :=
  ⟨thinSh t, formsOf t.st, groupMk row⟩

structure FoldState where
  thin : ThinSh
  forms : FormsSh
  old : First.Shape.SingleSh
  dest : Nat

/-- The first batch is resolved before its open rows are consumed. -/
def batchPlan (p : P12) (a : ThinSh) (fs : FormsSh) : Option ClaimState := do
  let cp ← storeClosing a.core.st fs a.g 0
  let row ← cp.batch
  let next ← batThin p a
  pure ⟨next, batMk a.g fs, row⟩

/-- The metadata of the carried form is computed from the planned fold,
including the mask's number and all kept-form shapes. -/
def foldPlan (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (a : ClaimState) : Option FoldState := do
  let .claim L := a.thin.pass | none
  let cu ← stageAt p j cur
  let next ← foldThin p j cur a.thin
  let .single _ dest := next.pass | none
  let F := ioppFoldShape cu L
  let old := foldOutS (fun o => (next.core.st.oracles[o]?).map (·.shape.mainRows))
    (next.core.st.codes.mask.getD F.maskCode default).ell F a.row
    (a.thin.mask.getD a.thin.core.st.oracles.length) F.layout.k
  pure ⟨next, foldMk a.thin.mask a.forms, old, dest⟩

/-- Every G28 form guard, in the same row order as the switch maker. -/
def switchGuards (a : StSh) (fs : FormsSh) (old : First.Shape.SingleSh)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (draws : Nat) :
    Option (List Bool) := do
  let joined ← switchJoined a fs T gp others
  let G ← joined.st.groups[gp]?
  let rows ← swRowsS joined.st joined.forms old T a.oracles.length #[] draws
  pure (rows.map (g28S joined.st G))

structure StageResult where
  next : ClaimState
  closed : FormShape
  foldCheck : Bool
  g28Checks : List Bool

def switchPlan (p : P12) (j : Nat) (nxt : Fmt.M1.Stage) (last : Bool)
    (cut : List Fmt.DeclaredRound) (f : FoldState) : Option (ClaimState × List Bool) := do
  let nx ← stageAt p (j + 1) nxt
  let dc ← cut[1]?
  let T := switchTargetStage nx.code nx.maskCode nx.k nx.h 1
  let others := H2K.Sw.othersOf last nx
  let cp ← switchClosing f.thin.core.st f.forms f.old T f.dest others dc.entry.poss nxt.k
  let row ← cp.batch
  let guards ← switchGuards f.thin.core.st f.forms f.old T f.dest others dc.entry.poss
  let next ← switchThin p j nxt last f.thin
  let fs ← switchMk p j nxt f.thin f.forms
  pure (⟨next, fs, row⟩, guards)

/-- The declared cut, not a witness-supplied draw count, controls the
switch rows and the following theta batch. -/
def nextPlan (p : P12) (j : Nat) (cur nxt : Fmt.M1.Stage) (last : Bool)
    (cut : List Fmt.DeclaredRound) (a : ClaimState) : Option StageResult := do
  let .claim L := a.thin.pass | none
  let cu ← stageAt p j cur
  let f ← foldPlan p j cur a
  let next ← switchPlan p j nxt last cut f
  let F := ioppFoldShape cu L
  pure ⟨next.1, f.old.c,
    foldRowFitsS (a.thin.core.st.codes.base.getD F.code default).ell
      (a.thin.core.st.codes.mask.getD F.maskCode default).ell
      (Ground.Sh.tableBitsS a.thin.core.st · .main) F a.row, next.2⟩

structure PlanTrace where
  stages : List StageResult
  terminal : ClaimState
  baseCheck : Bool

/-- Includes the final theta batch: it is the next state at the last
nonterminal switch and the input to the BASE check here. -/
def stagesPlan (p : P12) : List Fmt.M1.Stage → Nat → Fmt.M1.Stage → Laid → ClaimState →
    Option PlanTrace
  | [], j, cur, _, a => do
    let cu ← stageAt p j cur
    pure ⟨[], a, formFitsS (a.row.c.fixLow 1)
      (ceilLog2 (a.thin.core.st.codes.base.getD cu.code default).ell)⟩
  | nxt :: rest, j, cur, la, a => do
    let s ← nextPlan p j cur nxt rest.isEmpty (cutS la cur.k) a
    let tail ← stagesPlan p rest (j + 1) nxt (la.drop (1 + cur.k + 2)) s.next
    pure { tail with stages := s :: tail.stages }

def publicPlan (p : P12) (a : ThinSh) (fs : FormsSh) : Option PlanTrace := do
  let first :: rest := p.nums.stages | none
  let rs ← H2U.roundsOfNums p.nums
  let la := rs.zip p.oracles
  let b ← batchPlan p a fs
  stagesPlan p rest 0 first (la.drop 1) b

theorem batchPlan_of (p : P12) (cut : List Fmt.DeclaredRound) (t t1 : T12)
    (rs : List Fmt.RoundView) (gs : Gs) (ho : StoreOrder t.st)
    (h : (batJ p cut).decide t rs gs = .ok t1) :
    ∃ row L, t1.pass = .claim row L ∧
      batchPlan p (thinSh t) (formsOf t.st) = some (claimStateOf t1 row) := by
  have ht := bat_thin p cut t t1 rs gs h
  have hm := bat_mk p cut t t1 rs gs h
  unfold batJ at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := H2K.FoldLaw.bind_ok h
    obtain ⟨pair, hb, h⟩ := H2K.FoldLaw.bind_ok h
    rcases pair with ⟨⟨row, L⟩, s⟩
    obtain ⟨_, _, h⟩ := H2K.FoldLaw.bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    unfold H2K.batE at hb
    split at hb
    · obtain ⟨_, _, hb⟩ := H2K.FoldLaw.bind_ok hb
      obtain ⟨value, hr, hb⟩ := H2K.FoldLaw.bind_ok hb
      rcases value with ⟨row', L', S'⟩
      cases hb
      obtain ⟨_, _, cp, hcp, hrow⟩ := bat_order t.st _ t.g _ _ row' L' ho (mapError_ok hr)
      refine ⟨row', L', rfl, ?_⟩
      unfold batchPlan claimStateOf
      change (storeClosing (stSh t.st) (formsOf t.st) t.g 0).bind _ = _
      rw [hcp]
      dsimp only [bind, Option.bind]
      rw [hrow]
      dsimp only [bind, Option.bind]
      rw [ht]
      dsimp only [bind, Option.bind, pure]
      rw [hm]
      rfl
    · cases hb
  · cases h

/-- The fold interpreter is attached to an actual call, including its
full carried SingleSh; no replay or output-shape premise is needed. -/
theorem foldPlan_of (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t1 : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (row : GroupRow) (L : GroupLayout) (hp : t.pass = .claim row L)
    (h : (foldJ p j cur cut).decide t rs gs = .ok t1) :
    ∃ old dest, t1.pass = .single old dest ∧
      foldPlan p j cur (claimStateOf t row) =
        some ⟨thinSh t1, formsOf t1.st, First.Shape.singleSh old, dest⟩ := by
  have hthin := fold_thin p j cur cut t t1 rs gs h
  have hforms := fold_mk p j cur cut t t1 rs gs h
  have hx := h
  unfold foldJ at hx
  dsimp only at hx
  split at hx
  · rename_i row' L' cu n hp' hc hn
    obtain ⟨er, eL⟩ := Passing.claim.inj (hp'.symm.trans hp)
    subst er
    subst eL
    obtain ⟨pair, hf, hx⟩ := H2K.FoldLaw.bind_ok hx
    rcases pair with ⟨old, s1⟩
    obtain ⟨pair, hg, hx⟩ := H2K.FoldLaw.bind_ok hx
    obtain ⟨rfl, _⟩ := back_ok hx
    unfold H2K.foldE at hf
    obtain ⟨_, _, hf⟩ := H2K.FoldLaw.bind_ok hf
    obtain ⟨_, _, hf⟩ := H2K.FoldLaw.bind_ok hf
    obtain ⟨pair, hfd, hf⟩ := H2K.FoldLaw.bind_ok hf
    rcases pair with ⟨out, d⟩
    cases hf
    have hs := foldD_full_shape _ _ _ _ _ _ _ _ _ (mapError_ok hfd)
    unfold H2K.newGroupE at hg
    cases hnew : Ground.newGroupP d n.1 n.2 with
    | none => simp only [hnew, H2K.opt, Except.map] at hg; cases hg
    | some v =>
      simp only [hnew, H2K.opt, Except.map] at hg
      cases hg
      unfold Ground.newGroupP at hnew
      split at hnew
      · cases hnew
        refine ⟨out, d.st.groups.size, rfl, ?_⟩
        rw [hforms]
        unfold foldPlan claimStateOf
        change (match thinPass t.pass with
          | .claim LL => _
          | _ => none) = _
        rw [hp]
        dsimp only [thinPass]
        rw [hc]
        dsimp only [bind, Option.bind]
        rw [hthin]
        dsimp only [bind, Option.bind, thinSh, thinPass, pure]
        congr 1
        congr 1
        simpa only [Ground.Sh.coreSh, Ground.Sh.orc_size] using hs.symm
      · cases hnew
  · cases hx

/-- The evaluator's entire ordered G28 list is the real switch's list.
The group here is the actual joined group before insertion of its rows. -/
theorem switchGuards_did (ft : Nat) (cols : List Tw.L9.Col) (old : SingleRows)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (S S' : Statement)
    (B B' : TreeBook) (roots : Nat) (out : Switched) (row : GroupRow) (L : GroupLayout)
    (theta : E) (D : H2K.Sw.Taken) (ho : StoreOrder S) (hc : SingleOrder old)
    (h : H2K.Sw.Did ft cols old T gp others S B roots S' B' out row L theta D) :
    ∃ G, (D.stJ T gp others S).groups[gp]? = some G ∧
      switchGuards (stSh S) (formsOf S) (First.Shape.singleSh old) T gp others
        out.positions.draws.size = some (D.rows.map (g28 (D.stJ T gp others S) G)) := by
  let G : Group := { D.G with
    members := D.G.members.insertIdxIfInBounds
      (D.G.members.filter (· < S.oracles.size)).size S.oracles.size
    kept := D.G.kept.insertIdxIfInBounds (D.G.members.filter (· < S.oracles.size)).size false }
  have hg : (D.stJ T gp others S).groups[gp]? = some G :=
    OnBytes.Slice.joined_group _ gp S.oracles.size false D.G h.group
  have hsmp : OnBytes.Slice.ProxRun.OrderRow D.sample := send_order S.codes T.shape S.oracles.size
    ⟨D.z T S, D.beta⟩ 0 D.smp h.form
  have ha : StoreOrder (D.stA T others S) :=
    storeOrder_admitted _ (storeOrder_stSent S ho _) _ _ _ _ (by
      intro r hr; rw [List.mem_singleton.mp hr]; exact hsmp)
  have hj : StoreOrder (D.stJ T gp others S) :=
    storeOrder_joined _ (storeOrder_ledgerShut _ ha T _) gp _ false D.G
  have hm := swRows_mk (show Own.swRows (D.stJ T gp others S) old T S.oracles.size
    #[] out.positions D.y = some D.rows from h.rows)
  refine ⟨G, hg, ?_⟩
  unfold switchGuards
  rw [switchJoined_did ft cols old T gp others S S' B B' roots out row L theta D h]
  dsimp only [bind, Option.bind]
  rw [Ground.Sh.grp_get, hg]
  dsimp only [Option.map, bind, Option.bind]
  rw [Ground.Sh.orc_size, hm]
  dsimp only [bind, Option.bind, pure]
  exact congrArg some (switch_g28 _ old T S.oracles.size #[] out.positions D.y D.rows G
    hc.1 hc.2 hj.2 h.rows).symm

/-- The public switch step includes its actual theta batch, and all G28
checks. The switch's own LOC guard discharges the public draw count. -/
theorem switchPlan_of (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (j : Nat) (cur nxt : Fmt.M1.Stage) (last : Bool) (cut : List Fmt.DeclaredRound)
    (t1 t2 t3 : T12) (rS rC : Fmt.RoundView) (gs : Gs)
    (old : SingleRows) (gp : Nat) (nx : Params.IoppStage)
    (hp : t1.pass = .single old gp) (hn : stageAt p (j + 1) nxt = some nx)
    (ho : TestOrder t1)
    (h1 : (switchJ p j cur nxt last cut).decide t1 [rS, rC] gs = .ok t2)
    (h2 : (behindJ p (j + 1) nxt cut).decide t2 [] [] = .ok t3) :
    ∃ row L guards, t3.pass = .claim row L ∧
      switchPlan p j nxt last cut
        ⟨thinSh t1, formsOf t1.st, First.Shape.singleSh old, gp⟩ =
          some (claimStateOf t3 row, guards) := by
  obtain ⟨out, row, L, theta, D, hrS, hrC, hd, hp3, _⟩ :=
    H2K.Sw.switchUnfolds p j cur nxt last cut t1 t2 t3 rS rC gs old gp nx
      he ha hp hn h1 h2
  obtain ⟨dC, hdc, hcount⟩ := Option.map_eq_some_iff.mp
    (switchJ_poss_count p j cur nxt last cut t1 t2 rS rC gs h1)
  have hnpos : out.positions.draws.size = dC.entry.poss := by
    rw [did_draw_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd, hrC]
    exact hcount.symm
  obtain ⟨cp, hcp, hrow⟩ := switchClosing_did p.nums.firstTree (keyed p cut gs)
    old (switchTargetStage nx.code nx.maskCode nx.k nx.h 1) gp (H2K.Sw.othersOf last nx)
    t1.st t3.st t1.book t3.book t1.roots out row L theta D nxt.k hd
  rw [hnpos] at hcp
  have hc : SingleOrder old := by have hh := ho.2; rw [hp] at hh; exact hh
  obtain ⟨G, _, hguards⟩ := switchGuards_did p.nums.firstTree (keyed p cut gs)
    old (switchTargetStage nx.code nx.maskCode nx.k nx.h 1) gp (H2K.Sw.othersOf last nx)
    t1.st t3.st t1.book t3.book t1.roots out row L theta D ho.1 hc hd
  rw [hnpos] at hguards
  have ht := switch_thin p he ha j cur nxt last cut t1 t2 t3 [rS, rC] gs
    (by simp) h1 h2
  have hm := switch_mk p he ha j cur nxt last cut t1 t2 t3 [rS, rC] gs
    (by simp) h1 h2
  refine ⟨row, L, D.rows.map (g28 (D.stJ
    (switchTargetStage nx.code nx.maskCode nx.k nx.h 1) gp
    (H2K.Sw.othersOf last nx) t1.st) G), hp3, ?_⟩
  unfold switchPlan
  rw [hn]
  dsimp only [bind, Option.bind]
  rw [hdc]
  dsimp only [bind, Option.bind]
  change (switchClosing (stSh t1.st) (formsOf t1.st) (First.Shape.singleSh old) _ _ _ _ _).bind _ = _
  rw [hcp]
  dsimp only [bind, Option.bind]
  rw [hrow]
  dsimp only [bind, Option.bind]
  change switchGuards (thinSh t1).core.st (formsOf t1.st) (First.Shape.singleSh old)
    (switchTargetStage nx.code nx.maskCode nx.k nx.h 1) gp (H2K.Sw.othersOf last nx)
    dC.entry.poss = _ at hguards
  rw [hguards]
  dsimp only [bind, Option.bind]
  rw [ht]
  dsimp only [bind, Option.bind]
  rw [hm]
  rfl

theorem switchPlan_of_short (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (j : Nat) (cur nxt : Fmt.M1.Stage) (last : Bool) (cut : List Fmt.DeclaredRound)
    (t1 t2 t3 : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (old : SingleRows) (gp : Nat) (hp : t1.pass = .single old gp)
    (ho : TestOrder t1) (hlen : rs.length ≤ 2)
    (h1 : (switchJ p j cur nxt last cut).decide t1 rs gs = .ok t2)
    (h2 : (behindJ p (j + 1) nxt cut).decide t2 [] [] = .ok t3) :
    ∃ row L guards, t3.pass = .claim row L ∧
      switchPlan p j nxt last cut
        ⟨thinSh t1, formsOf t1.st, First.Shape.singleSh old, gp⟩ =
          some (claimStateOf t3 row, guards) := by
  have hx := h1
  unfold switchJ at hx
  dsimp only at hx
  split at hx
  · rename_i old' gp' nx hp' hn
    obtain ⟨er, eg⟩ := Passing.single.inj (hp'.symm.trans hp)
    subst er
    subst eg
    obtain ⟨pair, hs, _⟩ := H2K.FoldLaw.bind_ok hx
    obtain ⟨rS, rC, rest, hr⟩ := H2K.Out.switchE_two hs
    have hr' : rs = rS :: rC :: rest := hr
    have hnrest : rest = [] := by
      rw [hr'] at hlen
      exact List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst hnrest
    subst rs
    exact switchPlan_of p he ha j cur nxt last cut t1 t2 t3 rS rC gs old' gp' nx hp' hn ho h1 h2
  · cases hx

/-- One complete public fold/switch/theta transition, from the actual
claim in front to the actual claim behind. -/
theorem nextPlan_of (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (j : Nat) (cur nxt : Fmt.M1.Stage) (last : Bool)
    (fc sc : List Fmt.DeclaredRound) (t t1 t2 t3 : T12)
    (fr sr : List Fmt.RoundView) (fg sg : Gs) (row : GroupRow) (L : GroupLayout)
    (hp : t.pass = .claim row L) (ho : TestOrder t) (hlen : sr.length ≤ 2)
    (hf : (foldJ p j cur fc).decide t fr fg = .ok t1)
    (hs : (switchJ p j cur nxt last sc).decide t1 sr sg = .ok t2)
    (hb : (behindJ p (j + 1) nxt sc).decide t2 [] [] = .ok t3) :
    ∃ row3 L3 out, t3.pass = .claim row3 L3 ∧
      nextPlan p j cur nxt last sc (claimStateOf t row) = some out ∧
      out.next = claimStateOf t3 row3 := by
  obtain ⟨old, gp, hp1, hfold⟩ := foldPlan_of p j cur fc t t1 fr fg row L hp hf
  have ho1 := (foldJ_order p j cur fc t t1 fr fg ho hf).1
  obtain ⟨row3, L3, guards, hp3, hswitch⟩ :=
    switchPlan_of_short p he ha j cur nxt last sc t1 t2 t3 sr sg old gp hp1 ho1 hlen hs hb
  cases hcu : stageAt p j cur with
  | none => simp only [foldJ, hp, hcu] at hf; cases hf
  | some cu =>
    let F := ioppFoldShape cu L
    let result : StageResult := ⟨claimStateOf t3 row3, (First.Shape.singleSh old).c,
      foldRowFitsS (t.st.codes.base.getD F.code default).ell
        (t.st.codes.mask.getD F.maskCode default).ell
        (Ground.Sh.tableBitsS (stSh t.st) · .main) F (groupMk row), guards⟩
    refine ⟨row3, L3, result, hp3, ?_, rfl⟩
    unfold nextPlan
    change (match thinPass t.pass with | .claim LL => _ | _ => none) = _
    rw [hp]
    dsimp only [thinPass]
    rw [hcu]
    dsimp only [bind, Option.bind]
    rw [hfold]
    dsimp only [bind, Option.bind]
    rw [hswitch]
    rfl

/-- Compose the public shape interpreter over every actual stage. There
are no intermediate shape, draw-count or order premises. -/
theorem stagesPlan_of (p : P12) (he : p.early = true) (ha : p.answers = 1) :
    ∀ (rest : List Fmt.M1.Stage) (j : Nat) (cur : Fmt.M1.Stage) (la : Laid)
      (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs) (row : GroupRow) (L : GroupLayout),
      t.pass = .claim row L → TestOrder t →
      (stagesFrom guardedProximityTestParts p j cur rest la : Blk').decide t rs gs = .ok t' →
      ∃ out, stagesPlan p rest j cur la (claimStateOf t row) = some out
  | [], j, cur, la, t, t', rs, gs, row, L, hp, ho, h => by
    rw [stagesFrom_last] at h
    have hb := (ranged_ok _ _ _ _ _ _ h).1
    unfold baseJ5 at hb
    dsimp only at hb
    split at hb
    · rename_i row' L' cu dc1 dc2 hp' hcu hcut
      refine ⟨⟨[], claimStateOf t row, formFitsS ((groupMk row).c.fixLow 1)
        (ceilLog2 (t.st.codes.base.getD cu.code default).ell)⟩, ?_⟩
      unfold stagesPlan
      rw [hcu]
      rfl
    · cases hb
  | nxt :: rest, j, cur, la, t, t', rs, gs, row, L, hp, ho, h => by
    obtain ⟨t1, t2, t3, hf, hs, hb, _, hr⟩ :=
      (stagesFrom_ok guardedProximityTestParts p j cur nxt rest la t t' rs gs).1 h
    have hf' := (H2K.Out.like_P5 p).fold _ _ _ _ _ _ _ hf
    have hs' := (H2K.Out.like_P5 p).switch _ _ _ _ _ _ _ _ _ hs
    have hb' := (H2K.Out.like_P5 p).behind _ _ _ _ _ hb
    have hlen : ((rs.drop (foldAt guardedProximityTestParts p j cur la : Blk').rounds.length).take
        (switchAt guardedProximityTestParts p j cur nxt rest.isEmpty la : Blk').rounds.length).length ≤ 2 := by
      refine (List.length_take_le _ _).trans ?_
      show (((la.drop (1 + cur.k)).take 2).map (·.1)).length ≤ 2
      rw [List.length_map]
      exact List.length_take_le _ _
    obtain ⟨row3, L3, s, hp3, hn, hnext⟩ := nextPlan_of p he ha j cur nxt rest.isEmpty
      _ _ t t1 t2 t3 _ _ _ _ row L hp ho hlen hf' hs' hb'
    have ho1 := (foldJ_order p j cur _ t t1 _ _ ho hf').1
    have ho3 := switchBehindJ_order p he ha j cur nxt rest.isEmpty _ t1 t2 t3 _ _ hlen ho1 hs' hb'
    obtain ⟨tail, htail⟩ := stagesPlan_of p he ha rest (j + 1) nxt _ t3 t' _ _ row3 L3 hp3 ho3 hr
    refine ⟨{ tail with stages := s :: tail.stages }, ?_⟩
    unfold stagesPlan
    change (nextPlan p j cur nxt rest.isEmpty _ (claimStateOf t row)).bind _ = _
    unfold cutS
    rw [hn]
    dsimp only [bind, Option.bind]
    rw [hnext]
    have hdrop : 1 + cur.k + 2 = cur.k + 3 := by omega
    rw [hdrop, htail]
    rfl

/-- A successful guarded K12 execution supplies every attachment needed
by the public interpreter. Its only order premise is at entry. -/
theorem publicPlan_of (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs) (ho : StoreOrder t.st)
    (h : (proximityTestKind guardedProximityTestParts p : Blk').decide t rs gs = .ok t') :
    ∃ out, publicPlan p (thinSh t) (formsOf t.st) = some out := by
  obtain ⟨first, rest, ds, tF, t1, hstages, hrounds, hfront, hbat, _, hst⟩ :=
    k12_ok guardedProximityTestParts p t t' rs gs h
  have ht : tF = t := by
    have hf := (H2K.Out.like_P5 p).front _ _ hfront
    unfold frontJ at hf
    dsimp only at hf
    split at hf
    · obtain ⟨_, _, hf⟩ := H2K.FoldLaw.bind_ok hf
      cases hf
      rfl
    · cases hf
  subst ht
  have hbat' := (H2K.Out.like_P5 p).bat _ _ _ _ _ hbat
  obtain ⟨row, L, hp, hbatch⟩ := batchPlan_of p _ tF t1 _ _ ho hbat'
  have ho1 := batJ_order p _ tF t1 _ _ ho hbat'
  obtain ⟨out, hout⟩ := stagesPlan_of p he ha rest 0 first _ t1 t' _ _ row L hp ho1 hst
  refine ⟨out, ?_⟩
  unfold publicPlan
  rw [hstages]
  dsimp only [bind, Option.bind]
  rw [hrounds]
  dsimp only [bind, Option.bind]
  rw [hbatch]
  exact hout

/-- An evaluator result has one record per nonterminal stage. -/
theorem stagesPlan_length (p : P12) :
    ∀ (rest : List Fmt.M1.Stage) (j : Nat) (cur : Fmt.M1.Stage) (la : Laid)
      (a : ClaimState) (out : PlanTrace),
      stagesPlan p rest j cur la a = some out → out.stages.length = rest.length
  | [], j, cur, la, a, out, h => by
    unfold stagesPlan at h
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    rfl
  | nxt :: rest, j, cur, la, a, out, h => by
    unfold stagesPlan at h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    simp only [List.length_cons, stagesPlan_length p rest (j + 1) nxt _ s.next tail ht]

end FlashVerify.Lane.Prox.K12Shape
