import Johnson.Desc.K12.JoinGuarded

/-! K12-6S guard erasure: the proximity test with its four form guards removed.

This is the program a shape-only circuit can run: it never reads a form `c`
through `Own.formFits`. Exactly four guards are removed, and nothing else changes:

* the fold's "K10.rowfits" (`Own.foldRowFits`, in `First.Close.foldD`);
* G28 of every row the switch adds (`Tw.L9.addRowS`), the whole clause
  (`placeFits && formFits` of each form);
* BASE's "the claim's form does not fit" (`Own.formFits (row.c.fixLow [zeroE])`, in `baseJ5`).

Every other line is copied from upstream (FlashProve at the pinned revision) in the
same namespace and under the same `open`s, so names resolve as upstream's do.
`K12ShapeNoFormParts` proves each copy equal to the upstream function wherever the
removed guard is true, and `K12ShapeNoFormKind` that the two tests accept the same
records at every stored K12 entry. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace VerifiableInference.Desc.First.Close
open OnBytes

/-- `foldD` without "K10.rowfits". -/
def foldDNoForm {L : Type} (firstTree : Nat) (d : _root_.Desc.Plain.DState L) (F : FoldShape)
    (row : GroupRow) (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView) :
    Except String (SingleRows × _root_.Desc.Plain.DState L) :=
  match es, rs with
  | eE :: eR, rE :: rR => do
    need "K10.stretch" (eR.length == F.layout.k && rR.length == F.layout.k)
    need "K10.norows" (es.all (·.rows == 0))
    need "K10.shape" (Own.foldShapeFits d.st F)
    let (id, d1) ← match mask with
      | some id => pure (id, d)
      | none => do
        named (Ground.recvL d.st d.book #[foldMaskNotice F])
        let (ids, d') ← got "K10.entered" (Ground.recvP firstTree d #[foldMaskNotice F])
        pure (← got "K10.entered" ids[0]?, d')
    need "K10.maskfits" (Own.foldMaskFits d1.st F id)
    named (Ground.spendAsMaskL d1.st id)
    let d2 ← got "K10.maskfits" (Ground.spendAsMaskP d1 id)
    match ← heard "FOLD epsilon" 1 eE rE (d1.roots - d.roots) with
    | ([sum], eps) =>
      let (gamma, claim) ← rounds eR rR (maddE sum eps row.target)
      pure (foldOutput d2.st F row id eps gamma claim, d2)
    | _ => .error "K10.items"
  | _, _ => .error "K10.stretch"

end VerifiableInference.Desc.First.Close

namespace Tw.L9
open OnBytes
open VerifiableInference.Desc

/-- `addRowS` without G28. -/
def addRowSNoForm (S : Statement) (g : Nat) (row : Row) : Except String Statement :=
  match S.groups[g]? with
  | none => .error "G23: the group is not there"
  | some G =>
    if !(!G.inRun && row.kind != .sample) then .error "G24: the test has begun, or a sample row"
    else if !(row.terms.all fun t =>
        Own.tensorInOrder t.v && Own.placeFits S G t.oracle t.part t.v.vars 0) then
      .error "G25: a term"
    else if !(row.units.all fun u =>
        Own.placeFits S G u.oracle u.part (S.tableBits u.oracle u.part) u.index) then
      .error "G26: a single entry"
    else if !(row.runs.all fun w =>
        Own.coeffsInside w.coeffs && decide (0 < w.coeffs.size) && decide (1 ≤ w.step) &&
          Own.placeFits S G w.oracle w.part (S.tableBits w.oracle w.part)
            (w.first + w.step * (w.coeffs.size - 1))) then .error "G27: a run"
    else if !(G.members.all fun o =>
        ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
          Own.allZero (row.coefficient o p.1 p.2)) then
      .error "G29: a row reads a pad"
    else .ok { S with groups := S.groups.modify g fun G => { G with rows := G.rows.push row } }

/-- `switchBehind` with `addRowSNoForm`. -/
def switchBehindNoForm (i : SwIn) : Except String SwOut := do
  let code ← match i.st.codes.base[i.old.code]? with
    | some c => pure c
    | none => throw "G30: the old main code is not there"
  let pos ← locPositions i code.logN
  let out : Switched :=
    { g := i.ids.getD 0 noId, kept := i.ids.extract 1 (1 + i.T.kept.size),
      others := i.ids.extract (1 + i.T.kept.size) i.ids.size, positions := pos }
  let (B, left, y) ← readOld i pos
  -- switchAdmit
  let S1 ← if 0 < i.T.shape.maskRows then
      (if out.g < i.st.oracles.size then
        pure { i.st with oracles := i.st.oracles.modify out.g fun x =>
          { x with ledger := x.ledger.map fun l => { l with closed := true } } }
      else throw "G31: g is not there")
    else pure i.st
  let S2 ← joinS S1 i.grp out.g false
  let S3 ← (out.kept.zip i.T.kept).foldlM (fun S p => joinS S i.grp p.1 p.2.keptAgain) S2
  let _ ← match S3.groups[i.grp]? with
    | some G => if G.inRun then throw "G32: the new group's test has begun" else pure ()
    | none => throw "G32: the new group is not there"
  let rows ← match _root_.Tw.K2.rowsMade S3 i.old i.T out.g out.kept out.positions y with
    | some l => pure l
    | none => throw "G33: the rows cannot be made"
  let S4 ← rows.foldlM (fun S r => addRowSNoForm S i.grp r) S3
  pure ⟨S4, B, left, out⟩

end Tw.L9

namespace H2K
open OnBytes OnBytes.Params Desc.Plain
open VerifiableInference.Desc VerifiableInference.Desc.Test

/-- `foldE` over `foldDNoForm`. -/
def foldENoForm (F : FoldShape) (row : GroupRow) (mask : Option Nat) (s : PS) :
    Except String (SingleRows × PS) := do
  let n := 1 + F.layout.k
  need "fold (o2): a count of rows is owed" s.owed.isNone
  need "fold (t2): the stretch is short"
    (decide (n ≤ s.entries.length) && decide (n ≤ s.rounds.length))
  let x ← (First.Close.foldDNoForm s.p.firstTree s.d F row mask (s.entries.take n)
    (s.rounds.take n)).mapError ("fold: " ++ ·)
  pure (x.1, { s with d := x.2, entries := s.entries.drop n, rounds := s.rounds.drop n,
                      last := (s.entries.take n).getLast?, asked := false })

/-- `switchE` over `switchBehindNoForm`. -/
def switchENoForm (old : SingleRows) (T : SwitchTarget) (to : Nat) (others : Array OracleNotice)
    (withTheta : Bool) (s : PS) : Except String ((Switched × E) × PS) :=
  match s.entries, s.rounds with
  | e₁ :: e₂ :: es, r₁ :: r₂ :: rs => do
    let notices := Tw.L9.switchNotices T others
    let nz := notices.foldl (fun a n => max a n.shape.answers) 0
    need "switch (f1): the form without theta is not served" withTheta
    need "switch G0: the old rows, the target and the statement do not fit a switch"
      (Tw.L9.switchGuard s.d.st old T)
    need "switch (o3): a count of rows is owed" s.owed.isNone
    need "switch (c1): the entry is not SEND seed" (e₁.name == "SEND seed")
    need "switch (c2): SEND seed does not draw as many elements other than 0 as the notices ask"
      (e₁.drawNZ == nz)
    need "switch (c3): SEND seed's numbers of draws are not its entry's" (fitsE e₁ r₁)
    need "switch (o4): SEND seed counts rows" (e₁.rows == 0)
    need "switch (c4): the entry is not CS" (e₂.name == "CS")
    need "switch (c5): CS's entry does not draw one element" (e₂.drawE == 1)
    let (ids, _, _, took, d₂) ← opt "switch: the ground refuses the sending"
      (sendP Ground.groundG s.p false s.d notices r₁ r₂)
    let x ← match r₂.drawn.elems with
      | [x] => pure x
      | _ => throw "switch (c6): CS does not draw just one element"
    let i : Tw.L9.SwIn :=
      { st := d₂.st, book := d₂.book, firstTree := s.p.firstTree, opened := d₂.opened, old := old,
        T := T, grp := to, ids := ids, entry := { e₂ with name := "LOC", drawE := 0 },
        settled := true,
        drawn := { r₂.drawn with elems := [] }, itemsLeft := r₂.vals.length - took }
    let o ← (Tw.L9.switchBehindNoForm i).mapError ("switch " ++ ·)
    pure ((o.out, E.ofTriple x),
      { s with d := { d₂ with st := o.st, book := o.book, opened := o.opened }, entries := es,
               rounds := rs, last := some e₂, asked := false })
  | _, _ => .error "switch (t3): the stretch is short"

end H2K

namespace VerifiableInference.Desc.K12
open OnBytes OnBytes.Params
open VerifiableInference.Desc.Test (CsParts csTest)
open VerifiableInference.Desc.Prox (BasePar BaseClaim baseCase baseRounds baseDecide elems four)

/-- `foldJ` over `foldENoForm`. -/
def foldJNoForm (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) :
    Part T12 where
  planOk := noStored cut
  decide := fun t rs gs =>
    match t.pass, stageAt p j cur, p.idx[j + 1]? with
    | .claim row L, some c, some n => do
      let x ← H2K.foldENoForm (ioppFoldShape c L) row t.mask (lay p cut none t rs gs)
      let y ← H2K.newGroupE n.1 n.2 x.2
      back t y.2 (.single x.1 y.1) t.mask
    | _, _, _ => wrongForm "the fold"

/-- `switchJ` over `switchENoForm`. -/
def switchJNoForm (p : P12) (j : Nat) (_cur next : Fmt.M1.Stage) (last : Bool)
    (cut : List Fmt.DeclaredRound) : Part T12 where
  planOk := noStored cut
  decide := fun t rs gs =>
    match t.pass, stageAt p (j + 1) next with
    | .single rows to, some n => do
      let others : Array OracleNotice :=
        if !p.early then #[]
        else if last then #[baseMaskNotice n.code n.maskCode 1 0]
        else #[foldMaskNotice (ioppFoldShape n {})]
      let x ← H2K.switchENoForm rows (switchTargetStage n.code n.maskCode n.k n.h p.answers) to
        others true (lay p cut none t rs gs)
      back t x.2 (.switched x.1.1 x.1.2 to) t.mask
    | _, _ => wrongForm "the switch"

/-- `baseJ5` without its claim-form guard. -/
def baseJ5NoForm (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) :
    Part T12 where
  planOk := noStored cut && decide (1 ≤ p.nums.sent.length) &&
    (baseCase (Cl := Unit) (basePar p cur)).planOk && baseRounds (basePar p cur) == cut
  decide := fun t rs gs =>
    match t.pass, stageAt p j cur, cut with
    | .claim row L, some c, [_, _] => do
      let cl ← named "the base case: the claim cannot be written out" (claimAt t.st.codes c row)
      let _ ← baseDecide (basePar p cur) cl rs gs
      need "the base case: the columns do not stand at the list of the drawn positions"
        (match rs, gs with
          | [_, rB], [g] => g.map (·.1) == Fmt.listOf rB.drawn.poss
          | _, _ => false)
      let m ← named "the base case: the last group is not of one row" (lastMember L)
      let star ← named "the base case: the masking message has not come" t.mask
      need
        "the base case: the codes, the last message or the masking message are not the place's, \
          or it is spent"
        (lastPairOk (basePar p cur) t.st c m star)
      let a ← named
        "the base case: the two messages do not stand alone in the declared tree, unopened"
        (lastTree (basePar p cur) t.book m star)
      pure { t with
        st :=
          { t.st with oracles := t.st.oracles.modify star fun x => { x with spentAsMask := true } }
        book :=
          { t.book with trees := t.book.trees.modify a fun x => { x with lists := x.lists + 1 } }
        pass := .nothing, mask := none }
    | _, _, _ => wrongForm "the base case"

/-- **The guarded proximity test with its four form guards erased.** Front, batching,
batching behind the switch, group and mask are `guardedProximityTestParts`' own. -/
def noFormProximityTestParts : Parts T12 :=
  { guardedProximityTestParts with
    fold := fun p j cur cut => ranged cut (foldJNoForm p j cur cut)
    switch := fun p j cur next last cut => ranged cut (switchJNoForm p j cur next last cut)
    base := fun p j cur cut => ranged cut (baseJ5NoForm p j cur cut) }

end VerifiableInference.Desc.K12
