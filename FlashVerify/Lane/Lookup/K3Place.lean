import FlashVerify.Lane.Lookup.K3Bridge
import FlashVerify.Lane.Lookup.K3Keys
import FlashVerify.Lane.Lookup.K3Parts
import FlashVerify.Lane.Lookup.K3Open
import FlashVerify.Lane.Lookup.K3Bits
import Johnson.AtFull.Desc.Lots.K3Written
import Johnson.Desc.First.Look.Via.Via
import Johnson.Top.H.KeyRangesFull
import Johnson.HB.LLHARD.KB8.AtFull

/- `Cb.instNonemptyPGD` (pulled in by KeyRangesFull) is tried for every `Nonempty` goal and loops
through Mathlib's completions (`Nonempty Unit` times out in `simp`); this file needs none of `Cb`. -/
attribute [-instance] Cb.instNonemptyPGD

namespace FlashVerify.Lane.Lookup.K3Place
open OnBytes (E zeroE)
open OnBytes.Model (Aff Fork eqTab orderDefault)
open VerifiableInference.Desc.K3
open VerifiableInference.Desc.K3.Law (hearVia)

theorem andThen_some {α β : Type} (x : Hr α) (k : α → Hr β) (F : Fork) (rs : List Fmt.RoundView)
    (y : β × Fork × List Fmt.RoundView) :
    Hr.andThen x k F rs = some y ↔ ∃ a G r, x F rs = some (a, G, r) ∧ k a G r = some y := by
  unfold Hr.andThen
  constructor
  · intro h; split at h
    · rename_i a G r hx; exact ⟨a, G, r, hx, h⟩
    · cases h
  · rintro ⟨a, G, r, hx, h⟩; rw [hx]; exact h

theorem bind_eq {α β : Type} (x : Hr α) (k : α → Hr β) : (bind x k : Hr β) = Hr.andThen x k := rfl
theorem pure_eq {α : Type} (a : α) : (pure a : Hr α) = Hr.ret a := rfl

theorem must_some (b : Bool) (F : Fork) (rs : List Fmt.RoundView) (u : Unit) (G : Fork)
    (r : List Fmt.RoundView) : Hr.must b F rs = some (u, G, r) ↔ b = true ∧ G = F ∧ r = rs := by
  unfold Hr.must; cases b <;> simp [eq_comm]

/-- The planes' claim's start form `cT` (R:247). -/
def cTOf (f : Face) (sG : Array ℕ) (rhoT : Array E) : Aff :=
  List.foldl (fun c j => if j < f.planes then c.addMul (Aff.slot (sG.getD j 0)) ((eqTab rhoT).getD j zeroE)
    else c + Aff.ofConst ((eqTab rhoT).getD j zeroE)) (Aff.ofConst zeroE) (List.range (2 ^ f.mu))

/-- The ledger after the three `owe`s, and the three numbers. -/
def F3 (F : Fork) : Fork :=
  (((F.owe "look-up-mask-claims").2.owe "look-up-plane-claims").2.owe "look-up-join").2

/-- **The course of one K3 place**, piece by piece (R:230-270): each piece's own text returns its
value on the ledger and rounds the one before left. -/
def Course (f : Face) (F : Fork) (rs : List Fmt.RoundView) (g : HeardV) (G : Fork)
    (rest : List Fmt.RoundView) : Prop :=
  let o1 := (F.owe "look-up-mask-claims").1
  let o2 := ((F.owe "look-up-mask-claims").2.owe "look-up-plane-claims").1
  let o3 := (((F.owe "look-up-mask-claims").2.owe "look-up-plane-claims").2.owe "look-up-join").1
  ∃ (theta : E) (F4 : Fork) (rs4 : List Fmt.RoundView),
    (if f.shifted then drawV (F3 F) rs else some (zeroE, F3 F, rs)) = some (theta, F4, rs4) ∧
  ∃ (alpha : E) (F5 : Fork) (rs5 : List Fmt.RoundView), drawV F4 rs4 = some (alpha, F5, rs5) ∧
  ∃ (tie : Array Aff × ℕ × Array ℕ) (F6 : Fork) (rs6 : List Fmt.RoundView),
    tieV f.planes (f.factor theta alpha) F5 rs5 = some (tie, F6, rs6) ∧
  ∃ (pr : Array Aff × List Aff) (F7 : Fork) (rs7 : List Fmt.RoundView),
    partsV (f.parts.length - 1) tie.1 (Aff.slot tie.2.1) F6 rs6 = some (pr, F7, rs7) ∧
  ∃ (rho : Array E) (F8 : Fork) (rs8 : List Fmt.RoundView), drawsV f.mu F7 rs7 = some (rho, F8, rs8) ∧
  ∃ (ks : Array Aff × List (Array E × Aff)) (F9 : Fork) (rs9 : List Fmt.RoundView),
    keysV f f.parts.zipIdx pr.2 pr.1 F8 rs8 = some (ks, F9, rs9) ∧ ks.2.length = f.parts.length ∧
  ∃ (table : VerifiableInference.Desc.First.ProdV.Carried) (F10 : Fork) (rs10 : List Fmt.RoundView),
    VerifiableInference.Desc.First.ProdV.run f.mu f.d orderDefault
      { rows := ks.1, point := rho.reverse, form := cTOf f tie.2.2 rho.reverse } F9 rs9 =
        some (table, F10, rs10) ∧ table.point.size = f.mu + f.d ∧
  ∃ (leaves : VerifiableInference.Desc.Part.MaskedSum.Heard) (F11 : Fork) (rs11 : List Fmt.RoundView),
    openV table.form (leafVars f table.point) F10 rs10 = some (leaves, F11, rs11) ∧
  ∃ (r5 : Array E) (F12 : Fork) (rs12 : List Fmt.RoundView),
    drawsV (f.mu + f.d) F11 rs11 = some (r5, F12, rs12) ∧
  ∃ (bits : VerifiableInference.Desc.Part.MaskedSum.Heard × Aff) (F13 : Fork) (rs13 : List Fmt.RoundView),
    sumV (Aff.ofConst zeroE) (bitsCall r5.reverse.toList) K3Bits.bitsEnd F12 rs12 = some (bits, F13, rs13) ∧
    F13.next = F.next + f.slots ∧ (table.rows.push bits.2).size = f.lins ∧
    { theta := theta, alpha := alpha, a := f.factor theta alpha, rows := table.rows.push bits.2,
          leaves := leaves, sBit := bits.1.sEnd, keys := ks.2, zb0 := leaves.r.toArray,
          zb1 := (List.take (f.mu + f.d) bits.1.r).toArray,
          owedObjects := o1, owedPlanes := o2, owedJoin := o3 } = g ∧ F13 = G ∧ rs13 = rest

theorem messagesV_iff (f : Face) (F : Fork) (rs : List Fmt.RoundView) (g : HeardV) (G : Fork)
    (rest : List Fmt.RoundView) :
    messagesV f F rs = some (g, G, rest) ↔ Course f F rs g G rest := by
  unfold messagesV Course F3 cTOf
  simp only [bind_eq, pure_eq, andThen_some, Hr.slot, Hr.owe, Hr.ret, Hr.of, must_some,
    Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left, exists_eq_left', and_assoc]
  cases hs : f.shifted <;>
  · simp only [andThen_some, Hr.ret, Hr.slot, must_some, K3Bits.bitsEnd, beq_iff_eq, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left, exists_eq_left',
      exists_eq_right, and_assoc, exists_const, true_and, if_true, if_false, Bool.false_eq_true]
    exact Iff.rfl

/-- **`hearV` at a place**: the face passes its tests and the course uses up every round. -/
theorem hearV_iff (f : Face) (F : Fork) (rs : List Fmt.RoundView) (g : HeardV) (G : Fork) :
    hearV f F rs = some (g, G) ↔ f.ok = true ∧ messagesV f F rs = some (g, G, []) := by
  unfold hearV
  split
  · rename_i hok
    constructor
    · intro e
      split at e
      · rename_i g' G' he; cases e; exact ⟨hok, he⟩
      · cases e
    · rintro ⟨-, he⟩; rw [he]
  · rename_i hok; simp [hok]

/-- **The whole proof-file K3 place** (`hearVia`, Via.lean:45): the shape, more than one call, the
face's tests, the course to the end of the rounds, then the `toHeard` record (K3Bridge). -/
theorem hearVia_iff (p : VerifiableInference.Desc.First.Look.P) (F : Fork) (rs : List Fmt.RoundView)
    (H : OnBytes.Model.Forest.Heard) (G : Fork) :
    hearVia p F rs = some (H, G) ↔ ∃ h, p.shape = some h ∧ 1 < h.NC ∧ (faceOf h).ok = true ∧
      ∃ g, Course (faceOf h) F rs g G [] ∧ ∃ point form, (toHeardG g).keys = [(point, form)] ∧
        K3Bridge.callsOk h point = true ∧ H = K3Bridge.mkHeard h (toHeardG g) point form := by
  unfold hearVia
  split
  · rename_i h hs
    by_cases hn : 1 < h.NC
    · rw [if_pos hn]
      constructor
      · intro e
        obtain ⟨⟨g, G'⟩, hv, e2⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨H', ht, he⟩ := Option.map_eq_some_iff.1 e2
        cases he
        obtain ⟨hok, hm⟩ := (hearV_iff _ _ _ _ _).1 hv
        exact ⟨h, hs, hn, hok, g, (messagesV_iff _ _ _ _ _ _).1 hm, (K3Bridge.toHeard_iff _ _ _).1 ht⟩
      · rintro ⟨h', hh, -, hok, g, hc, ht⟩
        rw [hs] at hh; cases hh
        rw [Option.bind_eq_some_iff]
        refine ⟨(g, G), (hearV_iff _ _ _ _ _).2 ⟨hok, (messagesV_iff _ _ _ _ _ _).2 hc⟩, ?_⟩
        rw [Option.map_eq_some_iff]
        exact ⟨H, (K3Bridge.toHeard_iff _ _ _).2 ht, rfl⟩
    · rw [if_neg hn]
      constructor
      · intro e; cases e
      · rintro ⟨h', hh, hn', -⟩; rw [hs] at hh; cases hh; exact absurd hn' hn
  · rename_i hs
    constructor
    · intro e; cases e
    · rintro ⟨h', hh, -⟩; rw [hs] at hh; cases hh

/-! ## The fifty proof-file places of the census

The written lot (`Johnson.AtFull.Lots.K3`, K3Written.lean): place `⟨1, some i, pieceW i d, .K3⟩`
reads `coreW (sortOf i) d`; only 8 parameter records occur. -/

open Johnson.AtFull.Lots.K3 (coreW sortOf)

/-- The place's public tests: a shape, more than one call, the face's tests. -/
def placeOk (s : ℕ) (d : Bool) : Bool :=
  match (coreW s d).shape with
  | some h => decide (1 < h.NC) && (faceOf h).ok
  | none => false

theorem placeOk_8 : ∀ s, s < 4 → ∀ d, placeOk s d = true := by decide +kernel

theorem sortOf_lt (i : ℕ) : sortOf i < 4 := by
  unfold sortOf; split_ifs <;> omega

/-- **Each of the 50 census K3 places**: its shape exists, has more than one call and passes the
face's tests, and its hearing is the generic course (`hearVia_iff`). -/
theorem place_census (i : ℕ) (d : Bool) (F : Fork) (rs : List Fmt.RoundView)
    (H : OnBytes.Model.Forest.Heard) (G : Fork) :
    ∃ h, (coreW (sortOf i) d).shape = some h ∧ 1 < h.NC ∧ (faceOf h).ok = true ∧
      (hearVia (coreW (sortOf i) d) F rs = some (H, G) ↔
        ∃ g, Course (faceOf h) F rs g G [] ∧ ∃ point form, (toHeardG g).keys = [(point, form)] ∧
          K3Bridge.callsOk h point = true ∧ H = K3Bridge.mkHeard h (toHeardG g) point form) := by
  have hk := placeOk_8 (sortOf i) (sortOf_lt i) d
  unfold placeOk at hk
  split at hk
  · rename_i h hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨h, hs, hk.1, hk.2, ?_⟩
    rw [hearVia_iff]
    constructor
    · rintro ⟨h', hh, -, -, rest⟩; rw [hs] at hh; cases hh; exact rest
    · intro rest; exact ⟨h, hs, hk.1, hk.2, rest⟩
  · cases hk

/-- The written lot has these 50 places (upstream `rows_ok`, `k3RowsW` = 25 segments × 2). -/
theorem census_count : Johnson.AtFull.Lots.K3.k3RowsW.length = 50 := by decide +kernel

/-! ## The two key-file places

The key file's first chain has one K3 place per lookup (`Key.lookupPlace set i x`, Key/Link.lean:79,
read by `hearG`). At full size the lookups are upstream's written `lk0Full`, `lk1Full`
(Top/H/KeyRangesFull.lean) at 18 column variables, and the setting is `recordSet` (`keyFull`,
Goal/PlanValues/KeySizedReturns.lean:172). The route: the plan's entries are the plain list
(upstream `entriesG_eq`, HB/LLHARD/KB8/Laws.lean:138, under `fit_full` and `lookOk`); that list
passes `entriesFit` and `staticT` (one `decide +kernel` at the two lookups, never unrolled); then
`K3Bridge.key_hear` takes `hearV`'s yes to `hearG`'s, and `hearV_iff` + `messagesV_iff` say what
`hearV`'s yes is. -/

open OnBytes.Params (Setting WfLookup recordSet lookupList)
open VerifiableInference.Desc.Key (lookupPlace)

/-- The key's two lookups at full size. -/
def keyLk : List WfLookup := [Johnson.Pack.lk0Full, Johnson.Pack.lk1Full]

/-- **The typed key of full size has these two lookups, at 18 column variables.** -/
theorem keyFull_lookups : Lk6.AtPlan.keyFull.ranges.x.lookups = keyLk ∧
    (OnBytes.Wf.matrixOf Lk6.AtPlan.keyFull.once.shape).kCol = 18 := by
  decide +kernel

/-- The face reads the matrix's column count only, not the message number or the row count. -/
theorem face_lookupOf (id : ℕ) (m : OnBytes.Wf.Matrix) (l : WfLookup) :
    faceOfLkp (OnBytes.Wf.lookupOf id m l) = faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨m.kCol, 0⟩ l) := rfl

/-- The plan's entries of a lookup's rounds as the plain list makes them (`entriesG_eq`). -/
def plainEs (s : Setting) (f : Face) : List Fmt.Entry :=
  (lookupList s f.size).map fun y => (y.round s .once).entry

/-- The public tests at a key place: the face's, the planner's two (`lookOk`), and that the plain
list's entries fit the hearing (`entriesFit`) and pass the entry-alone tests (`staticT`). -/
def keyOk (l : WfLookup) : Bool :=
  (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l)).ok &&
    Johnson.KB8.lookOk recordSet (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l) &&
    entriesFit (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l))
      (plainEs recordSet (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l))) &&
    (plainEs recordSet (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l))).all staticT

set_option maxRecDepth 1000000 in
/-- **Both key lookups pass** (one kernel evaluation over the two written lookups). -/
theorem keyOk_2 : keyLk.all keyOk = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The two faces' numbers: hidden values and rounds (upstream's `#guard`s, KeyAt.lean:107). -/
theorem key_counts : keyLk.map (fun l =>
    ((faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l)).slots,
      (entriesV (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l))).length)) =
    [(17817, 9581), (17116, 9220)] := by decide +kernel

/-- **A key-file K3 place, whole.** At either lookup of full size, any message number, any link
number and any matrix of 18 column variables: the face passes its tests; the plan's entries exist,
fit the hearing and pass the entry-alone tests; `hearV` says yes exactly on the generic course to
the end of the rounds; and then the key file's own hearing `hearG` says yes with `toHeardG`. -/
theorem key_place (l : WfLookup) (hl : l ∈ keyLk) (id i : ℕ) (m : OnBytes.Wf.Matrix)
    (hm : m.kCol = 18) (F : Fork) (rs : List Fmt.RoundView) (g : HeardV) (G : Fork) :
    (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).face.ok = true ∧
    (∃ es, (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).entries = some es ∧
      entriesFit (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).face es = true ∧
      es.all staticT = true) ∧
    (hearV (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).face F rs = some (g, G) ↔
      Course (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).face F rs g G []) ∧
    (Course (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).face F rs g G [] →
      hearG (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)) F rs = some (toHeardG g, G)) := by
  have hface : (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).face =
      faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l) := by
    show faceOfLkp (OnBytes.Wf.lookupOf id m l) = _
    rw [face_lookupOf, hm]
  have hk : keyOk l = true := List.all_eq_true.1 keyOk_2 l hl
  unfold keyOk at hk
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨hok, hlo⟩, hfit⟩, hst⟩ := hk
  have hlo' := Bool.and_eq_true_iff.1 hlo
  have hes : (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).entries =
      some (plainEs recordSet (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l))) := by
    show entriesG recordSet .once (lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)).face = _
    rw [hface]
    exact Johnson.KB8.entriesG_eq Johnson.KB8.fit_full hlo'.1 hlo'.2
  rw [hface]
  have hv : hearV (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l)) F rs = some (g, G) ↔
      Course (faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l)) F rs g G [] := by
    rw [hearV_iff, messagesV_iff]
    exact ⟨fun h => h.2, fun h => ⟨hok, h⟩⟩
  refine ⟨hok, ⟨_, hes, hfit, hst⟩, hv, fun hc => ?_⟩
  refine K3Bridge.key_hear (p := lookupPlace recordSet i (OnBytes.Wf.lookupOf id m l)) hes ?_ hst ?_
  · rw [hface]; exact hfit
  · rw [hface]; exact hv.2 hc

/-- **The two key places of the typed key of full size** (`keyFull`, the chain's own list
`Wf.lookupsOf`): each is `key_place`'s, at the chain's message number and matrix. -/
theorem key_census (x : OnBytes.Lkp.Public)
    (hx : x ∈ OnBytes.Wf.lookupsOf Lk6.AtPlan.keyFull.ranges.x
      (OnBytes.Wf.matrixOf Lk6.AtPlan.keyFull.once.shape)) (i : ℕ) (F : Fork)
    (rs : List Fmt.RoundView) (g : HeardV) (G : Fork) :
    (lookupPlace recordSet i x).face.ok = true ∧
    (∃ es, (lookupPlace recordSet i x).entries = some es ∧
      entriesFit (lookupPlace recordSet i x).face es = true ∧ es.all staticT = true) ∧
    (hearV (lookupPlace recordSet i x).face F rs = some (g, G) ↔
      Course (lookupPlace recordSet i x).face F rs g G []) ∧
    (Course (lookupPlace recordSet i x).face F rs g G [] →
      hearG (lookupPlace recordSet i x) F rs = some (toHeardG g, G)) := by
  unfold OnBytes.Wf.lookupsOf at hx
  rw [keyFull_lookups.1] at hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  exact key_place l hl _ i _ keyFull_lookups.2 F rs g G

/-- The typed key has just these two places. -/
theorem key_census_count : (OnBytes.Wf.lookupsOf Lk6.AtPlan.keyFull.ranges.x
    (OnBytes.Wf.matrixOf Lk6.AtPlan.keyFull.once.shape)).length = 2 := by
  unfold OnBytes.Wf.lookupsOf; rw [keyFull_lookups.1]; rfl

end FlashVerify.Lane.Lookup.K3Place
