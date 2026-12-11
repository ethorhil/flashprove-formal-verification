import FlashVerify.Lane.Batch.K13Quiet

/-!
# K13-4: the blocks `rowsB` and `oneRowB` of kind K13

## `rowsB` (behind W's commitment)

Upstream `Johnson/Desc/K13/Kind.lean:149` `rowsB X p` has no round; it reads the part, asks that
the claim is laid ("K13.claim-laid"), then `rows p.lin l.claim s.ids s.d` (`K13/Text.lean:157`):
W's number `ids[0]`, the own group (`newGroupP`), the claim's mask messages, W and (where the shape
asks it) the split join it (`joinP`), the mask's number `ids.back` (where masks go ahead), the row
(Eval) (`Own.evalRow`: the claim's point has `kCol` coordinates) is laid (`addRowsP`).

Its tests split in two:
* **local tests**, on the K13 part (`localOk`): the ids hold the numbers that are read
  (`ids[0]`, `ids[1]` where a split is needed, `ids.back`), and the claim's point has `kCol`
  coordinates;
* **the statement's effects** (`newGroupP`, `joinP`, `addRowsP`: the ground's functions of
  `First/Base/Ground.lean`), which belong to the common base and are not tested here.
`groundRows` is `rows` with the local tests taken out. **`rows_eq_ground`**: under `localOk`,
`rows = groundRows`. So the gadget checks the local tests, and the block's answer IS upstream's
`rows` (`rowsB_sound`), which under `localOk` is the statement effects' answer, whatever they do.

* `rowsB_ok_iff`: the block's yes, written out (any lens).
* `circuit p`: cells `atEnd`, `linSet`, `idsEnough` (flag: the ids hold `need p` numbers) and
  `psiLen` (the claim point's length); constraints `= 1`, `= 1`, `= 1`, `psiLen = kCol`, and the
  plan-only constant. Cost: 4 cells, 5 constraints.
* **`rowsB_sound`**: spec and `Rep` give `localOk p.lin l.claim s.ids` and `(rowsB X p).decide t rs
  cl = (rows p.lin l.claim s.ids s.d).map fun o => X.set t {s with lin := some o.1, d := o.2}`
  (upstream's `rows`; `rows_eq_ground` turns it into `groundRows`).
* **`rowsB_complete`**: `Rep` and upstream's yes give the spec.

## `oneRowB` (a pile of one row: no batching)

`Kind.lean:157`: the front, then the pile is one row `r` ("K13.one-row"), `lin := memberClaim r`,
then the quiet part; `planOk := rows == 1`. Upstream: "it has run at a made-up state alone".

* `oneRowB_ok_iff`: its yes is the front's yes, `pile = [r]`, and the quiet part's yes at the
  state with the claim laid.
* `oneCircuit codes p`: the front's gadget (`K13Front.main`) plus one constant for the plan-only
  tests of the quiet part and `rows = 1`. The quiet part's flags are 1 by the lens law
  (`LensGetSet`, proved for `atS`: `atS_getSet`).
* **`oneRowB_sound`**, **`oneRowB_complete`**.
-/

namespace FlashVerify.Lane.Batch.K13Rows
open FlashVerify.E3 (P)
open OnBytes OnBytes.Params
open VerifiableInference.Desc
open VerifiableInference.Desc.K13
open VerifiableInference.Desc.Ground (takeMasksP newGroupP joinP addRowsP)
open FlashVerify.Lane.Batch.K13Front (need_bind_iff there_bind_iff flag flag_one natCast_val_eq)

/-! ## 1. `rows` without its local tests -/

/-- How many numbers `rows` reads off the ids. -/
def need (S : LinShape) : Nat := if Own.splitNeeded S then 2 else 1

/-- The tests of `rows` on the K13 part. -/
def localOk (S : LinShape) (claim : LinClaim) (ids : Array Nat) : Prop :=
  need S ≤ ids.size ∧ claim.psi.length = S.kCol

/-- **`rows` with the local tests taken out**: the statement's effects alone. -/
def groundRows (S : LinShape) (claim : LinClaim) (ids : Array Nat) (d : St) :
    Ans (LinFirst × St) := do
  let w := ids.getD 0 0
  let b ← K13.there "K13.own-group" (newGroupP d S.w.code S.ownMaskCode)
  let d₁ ← joinAll b.1 (listOfT (claim.masks.toList.map (·.oracle))) b.2
  let d₂ ← K13.there "K13.join-W" (joinP d₁ b.1 w false)
  let split := if Own.splitNeeded S then ids.getD 1 0 else noId
  let d₃ ← K13.there "K13.join-split"
    (if Own.splitNeeded S then joinP d₂ b.1 split false else some d₂)
  let mask := if S.masksAhead then some (ids.back?.getD 0) else none
  let row := addLaid { units := claim.masks, target := claim.target } w (linLayW d₃.st.codes S)
    [Tensor.eq claim.psi]
  let d₄ ← K13.there "K13.eval-laid" (addRowsP d₃ b.1 [row])
  pure ({ w := w, split := split, own := b.1, mask := mask, claim := claim }, d₄)

theorem getElem?_eq_getD {ids : Array Nat} {i : Nat} (h : i < ids.size) :
    ids[i]? = some (ids.getD i 0) := by
  rw [Array.getElem?_eq_getElem h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

theorem back?_eq {ids : Array Nat} (h : 0 < ids.size) : ids.back? = some (ids.back?.getD 0) := by
  cases hb : ids.back? with
  | none =>
    rw [Array.back?_eq_none_iff] at hb
    rw [hb] at h; exact absurd h (by simp)
  | some b => rfl

theorem evalRow_ok (S : LinShape) (claim : LinClaim) (w : Nat) (lay : VectorLay)
    (h : claim.psi.length = S.kCol) :
    (Own.evalRow S claim w lay).toOption =
      some (addLaid { units := claim.masks, target := claim.target } w lay [Tensor.eq claim.psi]) := by
  unfold Own.evalRow
  rw [show (claim.psi.length == S.kCol) = true from beq_iff_eq.2 h]
  rfl

theorem bind_ok_iff {α β : Type} (x : Ans α) (k : α → Ans β) (y : β) :
    (x >>= k) = .ok y ↔ ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x <;> simp [bind, Except.bind]

theorem split_eq (S : LinShape) (ids : Array Nat) (h : need S ≤ ids.size) :
    (if Own.splitNeeded S then ids[1]? else some noId) =
      some (if Own.splitNeeded S then ids.getD 1 0 else noId) := by
  unfold need at h
  cases hs : Own.splitNeeded S
  · rfl
  · rw [hs] at h; simp only [↓reduceIte] at h ⊢; exact getElem?_eq_getD (by omega)

theorem mask_eq (S : LinShape) (ids : Array Nat) (h : 0 < ids.size) :
    (if S.masksAhead then ids.back?.map some else some none) =
      some (if S.masksAhead then some (ids.back?.getD 0) else none) := by
  cases S.masksAhead
  · rfl
  · simp only [↓reduceIte]; rw [back?_eq h]; rfl

theorem there_some {α β : Type} (n : String) (x : α) (k : α → Ans β) :
    (K13.there n (some x) >>= k) = k x := rfl

/-- **Under the local tests, `rows` is the statement's effects alone.** -/
theorem rows_eq_ground (S : LinShape) (claim : LinClaim) (ids : Array Nat) (d : St)
    (h : localOk S claim ids) : rows S claim ids d = groundRows S claim ids d := by
  obtain ⟨hn, hpsi⟩ := h
  have h0 : 0 < ids.size := by unfold need at hn; split at hn <;> omega
  have hev : ∀ w lay, (Own.evalRow S claim w lay).toOption =
      some (addLaid { units := claim.masks, target := claim.target } w lay
        [Tensor.eq claim.psi]) := fun w lay => evalRow_ok S claim w lay hpsi
  unfold rows groundRows
  simp only [getElem?_eq_getD h0, split_eq S ids hn, mask_eq S ids h0, hev, there_some]

/-- A yes of `rows` gives the local tests. -/
theorem localOk_of_rows (S : LinShape) (claim : LinClaim) (ids : Array Nat) (d : St)
    (o : LinFirst × St) (h : rows S claim ids d = .ok o) : localOk S claim ids := by
  unfold rows at h
  obtain ⟨w, h0, h⟩ := (there_bind_iff _ _ _ _).1 h
  obtain ⟨b, -, h⟩ := (there_bind_iff _ _ _ _).1 h
  obtain ⟨d₁, -, h⟩ := (bind_ok_iff _ _ _).1 h
  obtain ⟨d₂, -, h⟩ := (there_bind_iff _ _ _ _).1 h
  obtain ⟨sp, hsp, h⟩ := (there_bind_iff _ _ _ _).1 h
  obtain ⟨d₃, -, h⟩ := (there_bind_iff _ _ _ _).1 h
  obtain ⟨mk, -, h⟩ := (there_bind_iff _ _ _ _).1 h
  obtain ⟨row, hrow, -⟩ := (there_bind_iff _ _ _ _).1 h
  have hz : 0 < ids.size := by
    rcases Nat.eq_zero_or_pos ids.size with e | e
    · rw [Array.getElem?_eq_none (by omega)] at h0; cases h0
    · exact e
  refine ⟨?_, ?_⟩
  · unfold need
    cases hs : Own.splitNeeded S
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hs] at hsp
      simp only [↓reduceIte] at hsp ⊢
      rcases Nat.lt_or_ge 1 ids.size with e | e
      · omega
      · rw [Array.getElem?_eq_none e] at hsp; cases hsp
  · unfold Own.evalRow at hrow
    cases hc : (claim.psi.length == S.kCol)
    · rw [hc] at hrow; cases hrow
    · exact beq_iff_eq.1 hc

/-! ## 2. `rowsB`, written out -/

section Upstream
variable {T Cl : Type}

/-- **The block's yes, written out.** -/
theorem rowsB_decide (X : Lens T) (p : Where) (t : T) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    (rowsB (Cl := Cl) X p).decide t rs cl = (do
      let s ← X.part t
      let l ← K13.there "K13.claim-laid" s.lin
      let o ← rows p.lin l.claim s.ids s.d
      pure (X.set t { s with lin := some o.1, d := o.2 })) := rfl

theorem rowsB_ok_iff (X : Lens T) (p : Where) (t t' : T) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    (rowsB (Cl := Cl) X p).decide t rs cl = .ok t' ↔
      ∃ s l o, X.get? t = some s ∧ s.lin = some l ∧ rows p.lin l.claim s.ids s.d = .ok o ∧
        t' = X.set t { s with lin := some o.1, d := o.2 } := by
  rw [rowsB_decide]
  unfold Lens.part
  rw [there_bind_iff]
  refine exists_congr fun s => ?_
  constructor
  · rintro ⟨hs, h⟩
    rw [there_bind_iff] at h
    obtain ⟨l, hl, h⟩ := h
    cases hr : rows p.lin l.claim s.ids s.d with
    | error e => rw [hr] at h; cases h
    | ok o => rw [hr] at h; exact ⟨l, o, hs, hl, hr, (Except.ok.inj h).symm⟩
  · rintro ⟨l, o, hs, hl, hr, rfl⟩
    refine ⟨hs, ?_⟩
    rw [there_bind_iff]
    exact ⟨l, hl, by rw [hr]; rfl⟩

end Upstream

/-! ## 3. The gadget of `rowsB` -/

/-- The cells of `rowsB`. -/
structure RowsIn (F : Type) where
  /-- 1: the state stands at the chain's end -/
  atEnd : F
  /-- 1: the claim is laid -/
  linSet : F
  /-- 1: the ids hold the numbers that are read -/
  idsEnough : F
  /-- the number of coordinates of the claim's point -/
  psiLen : F
deriving ProvableStruct

/-- The plan-only test: kCol fits the field. -/
def staticOk (p : Where) : Bool := decide (p.lin.kCol < 2 ^ 63)

def main (p : Where) (x : Var RowsIn (F P)) : Circuit (F P) Unit := do
  assertZero (Expression.const (if staticOk p then (0 : F P) else 1))
  assertZero (x.atEnd - 1)
  assertZero (x.linSet - 1)
  assertZero (x.idsEnough - 1)
  assertZero (x.psiLen - Expression.const ((p.lin.kCol : ℕ) : F P))

instance elaborated (p : Where) : ElaboratedCircuit (F P) RowsIn unit (main p) := by
  elaborate_circuit

/-- What the constraints say. -/
def Spec (p : Where) (x : RowsIn (F P)) : Prop :=
  staticOk p = true ∧ x.atEnd = 1 ∧ x.linSet = 1 ∧ x.idsEnough = 1 ∧
    x.psiLen = ((p.lin.kCol : ℕ) : F P)

theorem soundness (p : Where) :
    GeneralFormalCircuit.Soundness (Input := RowsIn) (Output := unit) (F P) (main p)
      (fun _ _ => True) (fun x _ _ => Spec p x) := by
  circuit_proof_start [main]
  obtain ⟨hs, h1, h2, h3, h4⟩ := h_holds
  refine ⟨?_, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩
  by_contra hc
  rw [if_neg hc] at hs
  exact one_ne_zero hs

theorem completeness (p : Where) :
    GeneralFormalCircuit.Completeness (Input := RowsIn) (Output := unit) (F P) (main p)
      (fun x _ _ => Spec p x) (fun x _ _ => Spec p x) := by
  circuit_proof_start [main]
  have hS := h_assumptions
  obtain ⟨hs, h1, h2, h3, h4⟩ := h_assumptions
  exact ⟨⟨by rw [if_pos hs], by rw [h1, sub_self], by rw [h2, sub_self], by rw [h3, sub_self],
    by rw [h4, sub_self]⟩, hS⟩

/-- **`rowsB` of kind K13** as a gadget (its local tests). -/
def circuit (p : Where) : GeneralFormalCircuit (F P) RowsIn unit where
  main := main p
  elaborated := elaborated p
  Assumptions _ _ := True
  Spec x _ _ := Spec p x
  ProverAssumptions x _ _ := Spec p x
  ProverSpec x _ _ := Spec p x
  soundness := soundness p
  completeness := completeness p

/-! ## 4. `rowsB` against upstream -/

section Against
variable {T Cl : Type}

/-- The cells are the data of the state `t`. -/
structure Rep (X : Lens T) (p : Where) (x : RowsIn (F P)) (t : T) : Prop where
  atEnd : x.atEnd = flag (X.get? t).isSome
  ofPart : ∀ s, X.get? t = some s →
    x.linSet = flag s.lin.isSome ∧ x.idsEnough = flag (decide (need p.lin ≤ s.ids.size)) ∧
      ∀ l, s.lin = some l → x.psiLen.val = l.claim.psi.length

/-- **Soundness against upstream**: spec and `Rep` give the local tests (`localOk`) and the block's
answer as upstream's `rows` mapped; by `rows_eq_ground` (under `localOk`) that is the statement
effects' answer `groundRows`. -/
theorem rowsB_sound (X : Lens T) (p : Where) {x : RowsIn (F P)} {t : T}
    (h : Spec p x) (hr : Rep X p x t) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    ∃ s l, X.get? t = some s ∧ s.lin = some l ∧ localOk p.lin l.claim s.ids ∧
      (rowsB (Cl := Cl) X p).decide t rs cl =
        (rows p.lin l.claim s.ids s.d).map fun o =>
          X.set t { s with lin := some o.1, d := o.2 } := by
  obtain ⟨hs, h1, h2, h3, h4⟩ := h
  have hk : p.lin.kCol < 2 ^ 63 := by simpa [staticOk] using hs
  obtain ⟨s, hsp⟩ := Option.isSome_iff_exists.1 (flag_one (hr.atEnd.symm.trans h1))
  obtain ⟨hl, hi, hpsi⟩ := hr.ofPart s hsp
  obtain ⟨l, hll⟩ := Option.isSome_iff_exists.1 (flag_one (hl.symm.trans h2))
  have hloc : localOk p.lin l.claim s.ids :=
    ⟨of_decide_eq_true (flag_one (hi.symm.trans h3)), by
      rw [← hpsi l hll]; exact natCast_val_eq hk h4⟩
  refine ⟨s, l, hsp, hll, hloc, ?_⟩
  rw [rowsB_decide]
  unfold Lens.part
  rw [hsp]
  simp only [K13.there, hll, bind, Except.bind]
  cases rows p.lin l.claim s.ids s.d <;> rfl

/-- **Completeness against upstream**: `Rep` and upstream's yes give the spec. -/
theorem rowsB_complete (X : Lens T) (p : Where) {x : RowsIn (F P)} {t t' : T}
    {rs : List Fmt.RoundView} {cl : List (List (Nat × List UInt64))}
    (hr : Rep X p x t) (hs : staticOk p = true)
    (hok : (rowsB (Cl := Cl) X p).decide t rs cl = .ok t') : Spec p x := by
  obtain ⟨s, l, o, hsp, hll, hro, -⟩ := (rowsB_ok_iff X p t t' rs cl).1 hok
  obtain ⟨hn, hpsi⟩ := localOk_of_rows _ _ _ _ _ hro
  obtain ⟨hl, hi, hp⟩ := hr.ofPart s hsp
  refine ⟨hs, by rw [hr.atEnd, hsp]; rfl, by rw [hl, hll]; rfl, by rw [hi, decide_eq_true hn]; rfl,
    ?_⟩
  rw [← ZMod.natCast_zmod_val x.psiLen, hp l hll, hpsi]

end Against

/-! ## 5. `oneRowB` -/

section OneRow
variable {T Cl : Type}

theorem oneRowB_decide (X : Lens T) (p : Where) (t : T) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    (oneRowB (Cl := Cl) X p).decide t rs cl = (do
      let t₁ ← (frontB (Cl := Cl) X p).decide t [] []
      let s ← X.part t₁
      let one ← K13.there "K13.one-row" (match s.pile with | [r] => some r | _ => none)
      (quietB (Cl := Cl) X p).decide (X.set t₁ { s with lin := some { claim := memberClaim one } })
        [] []) := rfl

/-- **`oneRowB`'s yes, written out.** -/
theorem oneRowB_ok_iff (X : Lens T) (p : Where) (t t' : T) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    (oneRowB (Cl := Cl) X p).decide t rs cl = .ok t' ↔
      ∃ t₁ s r, (frontB (Cl := Cl) X p).decide t [] [] = .ok t₁ ∧ X.get? t₁ = some s ∧
        s.pile = [r] ∧
        (quietB (Cl := Cl) X p).decide (X.set t₁ { s with lin := some { claim := memberClaim r } })
          [] [] = .ok t' := by
  rw [oneRowB_decide]
  constructor
  · intro h
    cases hf : (frontB (Cl := Cl) X p).decide t [] [] with
    | error e => rw [hf] at h; cases h
    | ok t₁ =>
      rw [hf] at h
      change (X.part t₁ >>= _) = _ at h
      unfold Lens.part at h
      rw [there_bind_iff] at h
      obtain ⟨s, hs, h⟩ := h
      rw [there_bind_iff] at h
      obtain ⟨r, hr, h⟩ := h
      have hp : s.pile = [r] := by
        revert hr; cases s.pile with
        | nil => intro hr; cases hr
        | cons a l => cases l with
          | nil => intro hr; cases hr; rfl
          | cons b l => intro hr; cases hr
      exact ⟨t₁, s, r, rfl, hs, hp, h⟩
  · rintro ⟨t₁, s, r, hf, hs, hp, hq⟩
    rw [hf]
    change (X.part t₁ >>= _) = _
    unfold Lens.part
    rw [there_bind_iff]
    refine ⟨s, hs, ?_⟩
    rw [there_bind_iff]
    exact ⟨r, by rw [hp], hq⟩

/-- The lens law `oneRowB` needs: laying a claim into the part is read back. -/
def LensGetSet (X : Lens T) : Prop :=
  ∀ t s l, X.get? t = some s → X.get? (X.set t { s with lin := l }) = some { s with lin := l }

/-- The plan-only tests of `oneRowB`: the front's, the quiet part's, and one row. -/
def oneStatic (codes : Codes) (p : Where) : Bool := K13Quiet.staticOk codes p && p.rows == 1

def oneMain (codes : Codes) (p : Where) (x : Var K13Front.FrontIn (F P)) : Circuit (F P) Unit := do
  K13Front.main p x
  assertZero (Expression.const (if oneStatic codes p then (0 : F P) else 1))

instance oneElaborated (codes : Codes) (p : Where) :
    ElaboratedCircuit (F P) K13Front.FrontIn unit (oneMain codes p) := by
  elaborate_circuit

/-- What the constraints say. -/
def OneSpec (codes : Codes) (p : Where) (x : K13Front.FrontIn (F P)) : Prop :=
  K13Front.Spec p x ∧ oneStatic codes p = true

theorem oneSoundness (codes : Codes) (p : Where) :
    GeneralFormalCircuit.Soundness (Input := K13Front.FrontIn) (Output := unit) (F P)
      (oneMain codes p) (fun _ _ => True) (fun x _ _ => OneSpec codes p x) := by
  circuit_proof_start [oneMain, K13Front.main]
  obtain ⟨hs, h1, hr, hn, ht, hm, hmi, hai, hc, ho, hq⟩ := h_holds
  refine ⟨⟨?_, sub_eq_zero.mp h1, ?_, sub_eq_zero.mp hn, sub_eq_zero.mp ht, hm, sub_eq_zero.mp hmi,
    sub_eq_zero.mp hai, sub_eq_zero.mp hc, sub_eq_zero.mp ho⟩, ?_⟩
  · by_contra hc'
    rw [if_neg hc'] at hs
    exact one_ne_zero hs
  · intro hp
    rw [if_pos hp, one_mul] at hr
    exact sub_eq_zero.mp hr
  · by_contra hc'
    rw [if_neg hc'] at hq
    exact one_ne_zero hq

theorem oneCompleteness (codes : Codes) (p : Where) :
    GeneralFormalCircuit.Completeness (Input := K13Front.FrontIn) (Output := unit) (F P)
      (oneMain codes p) (fun x _ _ => OneSpec codes p x) (fun x _ _ => OneSpec codes p x) := by
  circuit_proof_start [oneMain, K13Front.main]
  have hS := h_assumptions
  simp only [OneSpec, K13Front.Spec] at h_assumptions
  obtain ⟨⟨hs, h1, hr, hn, ht, hm, hmi, hai, hc, ho⟩, hq⟩ := h_assumptions
  refine ⟨⟨by rw [if_pos hs], by rw [h1, sub_self], ?_, by rw [hn, sub_self], by rw [ht, sub_self],
    hm, by rw [hmi, sub_self], by rw [hai, sub_self], by rw [hc, sub_self], by rw [ho, sub_self],
    by rw [if_pos hq]⟩, hS⟩
  cases hp : p.reply
  · simp
  · rw [hr hp, sub_self, mul_zero]

/-- **`oneRowB` of kind K13** as a gadget. -/
def oneCircuit (codes : Codes) (p : Where) :
    GeneralFormalCircuit (F P) K13Front.FrontIn unit where
  main := oneMain codes p
  elaborated := oneElaborated codes p
  Assumptions _ _ := True
  Spec x _ _ := OneSpec codes p x
  ProverAssumptions x _ _ := OneSpec codes p x
  ProverSpec x _ _ := OneSpec codes p x
  soundness := oneSoundness codes p
  completeness := oneCompleteness codes p

/-- `oneRowB`'s cells: the front's, and the statement's codes are the public `codes`. -/
structure OneRep (X : Lens T) (codes : Codes) (p : Where) (x : K13Front.FrontIn (F P)) (t : T) :
    Prop where
  front : K13Front.Rep X p x t
  codes : ∀ t₁ s, X.enter t = some t₁ → X.get? t₁ = some s → s.d.st.codes = codes

/-- **Soundness against upstream**: spec, `OneRep` and the lens law give `oneRowB`'s yes, at the
state with the one row as the claim and W's message `msgW p`. -/
theorem oneRowB_sound (X : Lens T) (hX : LensGetSet X) (codes : Codes) (p : Where)
    {x : K13Front.FrontIn (F P)} {t : T} (h : OneSpec codes p x) (hr : OneRep X codes p x t)
    (rs : List Fmt.RoundView) (cl : List (List (Nat × List UInt64))) :
    ∃ t₁ s r, X.enter t = some t₁ ∧ X.get? t₁ = some s ∧ s.pile = [r] ∧
      (oneRowB (Cl := Cl) X p).decide t rs cl =
        .ok (X.set (X.set t₁ { s with lin := some { claim := memberClaim r } })
          { s with lin := some { claim := memberClaim r }, msg := K13Quiet.msgW p }) := by
  obtain ⟨hf, hq⟩ := h
  simp only [oneStatic, Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨hqs, hrows⟩ := hq
  obtain ⟨t₁, hft⟩ := K13Front.frontB_sound (Cl := Cl) X p hf hr.front [] []
  obtain ⟨he, s, hsp, -, hlen, -⟩ := (K13Front.frontB_ok_iff X p t t₁ [] []).1 hft
  rw [hrows] at hlen
  obtain ⟨r, hr1⟩ : ∃ r, s.pile = [r] := by
    cases hp : s.pile with
    | nil => rw [hp] at hlen; cases hlen
    | cons a l => cases l with
      | nil => exact ⟨a, rfl⟩
      | cons b l => rw [hp] at hlen; simp at hlen
  refine ⟨t₁, s, r, he, hsp, hr1, ?_⟩
  simp only [K13Quiet.staticOk, Bool.and_eq_true] at hqs
  obtain ⟨hfit, hmok⟩ := hqs
  obtain ⟨m, hm⟩ := (K13.Own.isOk_iff _).1 hmok
  refine (oneRowB_ok_iff X p t _ rs cl).2 ⟨t₁, s, r, hft, hsp, hr1, ?_⟩
  refine (K13Quiet.quietB_ok_iff X p _ _ [] []).2
    ⟨{ s with lin := some { claim := memberClaim r } }, m, hX t₁ s _ hsp, rfl, ?_, hm, ?_⟩
  · show Own.linFits s.d.st.codes p.lin = true
    rw [hr.codes t₁ s he hsp]; exact hfit
  · rw [K13Quiet.msgW_eq hm]

/-- **Completeness against upstream**: `OneRep`, the plan's front tests, the inverse cells and
upstream's yes give the spec. -/
theorem oneRowB_complete (X : Lens T) (hX : LensGetSet X) (codes : Codes) (p : Where)
    {x : K13Front.FrontIn (F P)} {t t' : T} {rs : List Fmt.RoundView}
    {cl : List (List (Nat × List UInt64))} (hr : OneRep X codes p x t)
    (hs : K13Front.staticOk p = true) (hinv : K13Front.Inverses x)
    (hok : (oneRowB (Cl := Cl) X p).decide t rs cl = .ok t') : OneSpec codes p x := by
  obtain ⟨t₁, s, r, hft, hsp, hr1, hq⟩ := (oneRowB_ok_iff X p t t' rs cl).1 hok
  have hfs := K13Front.frontB_complete X p hr.front hs hinv hft
  obtain ⟨he, s', hsp', -, hlen, -⟩ := (K13Front.frontB_ok_iff X p t t₁ [] []).1 hft
  rw [hsp] at hsp'; cases hsp'
  obtain ⟨q, m, hqp, -, hfit, hm, -⟩ := (K13Quiet.quietB_ok_iff X p _ t' [] []).1 hq
  refine ⟨hfs, ?_⟩
  simp only [oneStatic, K13Quiet.staticOk, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨?_, by rw [hm]; rfl⟩, by rw [← hlen, hr1]; rfl⟩
  have hc := hr.codes t₁ s he hsp
  have hqd : q.d.st.codes = s.d.st.codes := by
    rw [hX t₁ s _ hsp] at hqp; cases hqp; rfl
  rw [← hc, ← hqd]; exact hfit

theorem owed_norm (x : Option Nat) :
    (if (match (if (match x with | none => true | some r => r == 0) = true then none else x) with
          | none => true | some r => r == 0) = true then none
      else if (match x with | none => true | some r => r == 0) = true then none else x) =
    (if (match x with | none => true | some r => r == 0) = true then none else x) := by
  cases x with
  | none => rfl
  | some r => by_cases hr : r = 0 <;> simp [hr]

/-- The lens law at the first chain's state. -/
theorem atS_getSet : LensGetSet atS := by
  intro t s l h
  simp only [atS] at h ⊢
  rcases hs : t.here with _ | _ | _ | _ | a | a <;> rw [hs] at h <;> simp at h
  subst h
  simp only [Option.some.injEq]
  congr 1
  simp only [First.S.noneWaits]
  exact owed_norm t.rowsOwed

end OneRow

end FlashVerify.Lane.Batch.K13Rows
