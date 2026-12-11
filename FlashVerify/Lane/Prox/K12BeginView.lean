import FlashVerify.Lane.Prox.K12BatchView

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

theorem rowBits_frontStatement (S : Statement) (o : Nat) (p : OnBytes.Part) :
    (frontStatement S).rowBits o p = S.rowBits o p := by
  simp only [Statement.rowBits, frontStatement, Array.getElem?_map]
  cases S.oracles[o]? <;> rfl

theorem layoutOf_frontStatement (S : Statement) (G : Group) :
    Own.layoutOf (frontStatement S) { G with rows := #[] } = Own.layoutOf S G := by
  simp only [Own.layoutOf, Own.blockBits, tableThere_frontStatement,
    rowBits_frontStatement]
  rfl

theorem layoutOf_view {S S' : Statement} (h : statementObs S = statementObs S')
    {G G' : Group} (hg : groupObs G = groupObs G') :
    Own.layoutOf S G = Own.layoutOf S' G' := by
  have hm := congrArg Prod.fst hg
  change { G with rows := #[] } = { G' with rows := #[] } at hm
  rw [← layoutOf_frontStatement S G, frontStatement_congr h,
    hm,
    layoutOf_frontStatement]

theorem beginRunL_view {S S' : Statement} (h : statementObs S = statementObs S') (g : Nat) :
    Ground.beginRunL S g = Ground.beginRunL S' g := by
  have hg := array_obs_get groupObs (congrArg (fun x => x.2.2) h) g
  have hf := congrArg (fun s => s.oracles.size) (frontStatement_congr h)
  simp only [frontStatement, Array.size_map] at hf
  unfold Ground.beginRunL
  rw [hf]
  cases hx : S.groups[g]? with
  | none =>
    cases hy : S'.groups[g]? with
    | none => rfl
    | some G' => simp [hx, hy] at hg
  | some G =>
    cases hy : S'.groups[g]? with
    | none => simp [hx, hy] at hg
    | some G' =>
      have he : groupObs G = groupObs G' := by simpa only [hx, hy, Option.map_some,
        Option.some.injEq] using hg
      have hm := congrArg Prod.fst he
      have hi := congrArg Group.inRun hm
      have hmem := congrArg Group.members hm
      dsimp only [groupObs] at hi hmem
      simp only [Ground.has, Option.map_some, hi, hmem]
      rfl

theorem samples_view {S S' : Statement} (h : statementObs S = statementObs S') (o : Nat) :
    (((S.oracles[o]?).map (·.sampleRows)).getD #[]).toList.map rowObs =
      (((S'.oracles[o]?).map (·.sampleRows)).getD #[]).toList.map rowObs := by
  have ho := array_obs_get oracleObs (congrArg (fun x => x.2.1) h) o
  cases hx : S.oracles[o]? with
  | none =>
    cases hy : S'.oracles[o]? with
    | none => rfl
    | some y => simp [hx, hy] at ho
  | some x =>
    cases hy : S'.oracles[o]? with
    | none => simp [hx, hy] at ho
    | some y =>
      have he : oracleObs x = oracleObs y := by simpa only [hx, hy,
        Option.map_some, Option.some.injEq] using ho
      have hh := congrArg Prod.snd he
      exact hh

theorem runRows_view {S S' : Statement} (h : statementObs S = statementObs S')
    {G G' : Group} (hg : groupObs G = groupObs G') :
    (OnBytes.Slice.runRows S G).toList.map rowObs =
      (OnBytes.Slice.runRows S' G').toList.map rowObs := by
  have hgm := congrArg Prod.fst hg
  have hm := congrArg Group.members hgm
  change G.members = G'.members at hm
  have rows := congrArg Prod.snd hg
  have kind {a b : Row} (he : rowObs a = rowObs b) : a.kind = b.kind := by
    have hm := congrArg Prod.fst he
    have hk := congrArg Row.kind hm
    exact hk
  have hp := list_filter_obs rowObs (fun r => r.kind == .plain)
    (fun _ _ he => congrArg (· == RowKind.plain) (kind he)) rows
  have hgen := list_filter_obs rowObs (fun r => r.kind == .generator)
    (fun _ _ he => congrArg (· == RowKind.generator) (kind he)) rows
  have fold : ∀ (os : List Nat) (a b : Array Row),
      a.toList.map rowObs = b.toList.map rowObs →
      (os.foldl (fun a o => a ++ ((S.oracles[o]?).map (·.sampleRows)).getD #[]) a).toList.map rowObs =
      (os.foldl (fun a o => a ++ ((S'.oracles[o]?).map (·.sampleRows)).getD #[]) b).toList.map rowObs := by
    intro os
    induction os with
    | nil => intro a b hab; exact hab
    | cons o os ih =>
      intro a b hab
      apply ih
      simp only [Array.toList_append, List.map_append, hab, samples_view h o]
  unfold OnBytes.Slice.runRows
  simp only [Array.toList_append, List.map_append, Array.toList_filter, hp, hgen]
  rw [hm, ← Array.foldl_toList, ← Array.foldl_toList, fold _ #[] #[] rfl]

theorem onOracle_view {S S' : Statement} (h : statementObs S = statementObs S')
    (o : Nat) (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ x y, oracleObs x = oracleObs y → oracleObs (f x) = oracleObs (f y)) :
    statementObs { S with oracles := S.oracles.modify o f } =
      statementObs { S' with oracles := S'.oracles.modify o f } := by
  have hc := congrArg Prod.fst h
  have hg := congrArg (fun x => x.2.2) h
  refine Prod.ext hc (Prod.ext ?_ hg)
  simp only [statementObs, Array.toList_modify]
  exact list_modify_obs oracleObs f hf (congrArg (fun x => x.2.1) h) o

theorem closeLedgers_view {S S' : Statement} (h : statementObs S = statementObs S')
    (os : List Nat) :
    statementObs (OnBytes.Slice.closeLedgers S os) =
      statementObs (OnBytes.Slice.closeLedgers S' os) := by
  unfold OnBytes.Slice.closeLedgers
  induction os generalizing S S' with
  | nil => exact h
  | cons o os ih =>
    apply ih
    apply onOracle_view h o
    intro x y he
    have hm := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    have hl := congrArg (fun z : OnBytes.Oracle =>
      { z with ledger := z.ledger.map fun l : OnBytes.Ledger => { l with closed := true } }) hm
    exact Prod.ext hl hr

theorem begun_view {S S' : Statement} (h : statementObs S = statementObs S')
    (g : Nat) {G G' : Group} (hg : groupObs G = groupObs G') :
    statementObs (OnBytes.Slice.begun S g G) =
      statementObs (OnBytes.Slice.begun S' g G') := by
  have hgm := congrArg Prod.fst hg
  have hm := congrArg Group.members hgm
  change G.members = G'.members at hm
  have hc := closeLedgers_view h G.members.toList
  rw [hm] at hc
  unfold OnBytes.Slice.begun
  rw [hm]
  have hcodes := congrArg Prod.fst hc
  have horacles := congrArg (fun x => x.2.1) hc
  refine Prod.ext hcodes (Prod.ext horacles ?_)
  simp only [statementObs, Array.toList_modify]
  apply list_modify_obs groupObs (fun G => { G with inRun := true, rows := #[] })
    ?_ (congrArg (fun x => x.2.2) hc) g
  intro x y he
  have hm := congrArg Prod.fst he
  have hi := congrArg (fun z : Group => { z with inRun := true }) hm
  exact Prod.ext hi rfl

/-- Every source of the real beginRun input has the normalized observation,
including sample rows and both filters of the group's open rows. -/
def runInputObs (r : RunInput) := (r.layout, r.rows.toList.map rowObs)

def dstateObs (d : _root_.Desc.Plain.DState Unit) :=
  (statementObs d.st, { d with st := {} })

theorem beginRun_view {d d' : _root_.Desc.Plain.DState Unit}
    (h : dstateObs d = dstateObs d') (g : Nat) :
    (Ground.beginRunP d g).map (fun x => (runInputObs x.1, dstateObs x.2)) =
      (Ground.beginRunP d' g).map (fun x => (runInputObs x.1, dstateObs x.2)) := by
  have hs : statementObs d.st = statementObs d'.st := congrArg Prod.fst h
  have hd : { d with st := {} } = { d' with st := {} } := congrArg Prod.snd h
  have hg := array_obs_get groupObs (congrArg (fun x => x.2.2) hs) g
  unfold Ground.beginRunP
  rw [beginRunL_view hs]
  split
  · cases hx : d.st.groups[g]? with
    | none =>
      cases hy : d'.st.groups[g]? with
      | none => rfl
      | some G' => simp [hx, hy] at hg
    | some G =>
      cases hy : d'.st.groups[g]? with
      | none => simp [hx, hy] at hg
      | some G' =>
        have he : groupObs G = groupObs G' := by simpa only [hx, hy,
          Option.map_some, Option.some.injEq] using hg
        apply congrArg some
        refine Prod.ext (Prod.ext (layoutOf_view hs he) (runRows_view hs he)) ?_
        exact Prod.ext (begun_view hs g he) hd
  · rfl

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
