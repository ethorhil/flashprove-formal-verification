import FlashVerify.Transcript.Positions
import Johnson.Top.H0.Tw.K2.RowsMadeAgree
import Johnson.Top.H0.Tw.K2.RowsCanMeans
import Johnson.Desc.First.Base.Ground
import OnBytes.Chain.Draws
import Johnson.Top.H0.K2Caller.ClosedAt25

/-!
# SW-5: the switch's guards [G32] and [G33], and `rowsMade`

Upstream (read-only): `Johnson/Desc/First/Base/Ground.lean` `rowsL` [G32] (two clauses: the group
is there, its test has not begun), `Johnson/Top/H0/Tw/K2/RowsCan.lean` `rowsCan` [G33] (eight
clauses), `K2/RowsMade.lean` `rowsMade` (= `swRows` where `rowsCan` holds, else `none`). Both
guards are asked in `Tw.K2.switchBehind` (`K2/Switch.lean:247–250`); `K2C/Closed.lean`'s
`BehindIs` has them as the fields `hGroup` and `hCan`.

**The gadget** `circuit nK nC nPr nPt`: one row of cells `Cells` (the numbers the clauses read)
and these checks:

| clause | what the circuit checks |
|---|---|
| G32 the group is there / no test has begun | `there = 1`, `inRun = 0` |
| G33.1 one symbol a row a position | `ySize = allSize · rows` (`allSize < 2^32`, `rows < 2^16`: no wrap) |
| G33.2–4 the three codes are in the lists | `Lt`: `a < 2^32`, `b = a + 1 + d`, `d < 2^32` |
| G33.5 a new message a kept member | `anewSize = nK` |
| G33.6 the claim reads kept members alone | each claim oracle `c`: `∏_j (c − kept_j) = 0` (degree `nK`) |
| G33.7 the old sample rows read their member's main table | the pairs (member, named oracle) are equal; each part tag is `0` (main) |
| G33.8 each draw is among the positions | **nothing**: free for `Positions.ofDraws` (`draws_mem_all`) |

Clause 7 is read through two flat lists (`samplePairs`, `sampleParts`): `samples_of_lists` proves
they say what upstream's field `RowsCan.samples` says.

**Soundness against upstream** (`rowsCan_of_spec`, `rowsL_of_spec`): where the cells are the record's
numbers (`Tie`: list and number equations, every number below `P`), the circuit's spec gives
`rowsCan … = true` and `ok (rowsL S g) = true`; at the switch's positions (`ofDraws`), `guards` gives
both and that `rowsMade` is `some` of what `swRows` makes (upstream `rowsCan_someOwn`), which is the
program's `switchRows` (`rowsMade_eq`). Complete for honest cells (`completeness`).

The widths `nK` (kept members), `nC` (the claim's kept forms), `nPr` (sample-row oracle fields of
kept members), `nPt` (their part tags) are parameters; `Tie` ties them to the record by the list
equations. At the stored files `nK = nC = nPr = nPt = 0` is expected for the last switch
(`SwitchSizes.keptW_eq`: no kept tenants).

**Clause 6's degree at the stored plan (SW-5b, section 6).** The membership check is one constraint
of degree `nK` per claim oracle. `keptLens_eq` decides the kept tenants' number (`N0Full.keptOf m`,
the old group of the switch to group `m + 1`) for all 25 switches: `2` at `m = 0` and at even
`m ≤ 22`, `1` at odd `m ≤ 23`, `0` at `m = 24` (sum 36, as upstream's `P5T.fence_kept`). So
`nK ≤ 2` at every switch (`keptLen_le_two`): the constraint has degree at most 2 and no running
product is needed. Caller-owed (K2-2): `nK = (switchKept old).size` is the `keptOf` length at that
switch (upstream `Tw.K2C.DebtsJoin`'s `hlen` has this form).
-/

namespace FlashVerify.Lane.Enc.Rows
open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)
open OnBytes

/-! ## 1. [G33] clause 8 comes free from the positions' construction -/

/-- **Each draw is among the positions** of `Positions.ofDraws` (its `all` is `listOfT` of the draws:
the same members). So the circuit needs no constraint for clause 8. -/
theorem draws_mem_all (logN : ℕ) (draws : List ℕ) :
    ∀ x ∈ (Positions.ofDraws logN draws).draws, x ∈ (Positions.ofDraws logN draws).all := by
  intro x hx
  simp only [Positions.ofDraws, List.mem_toArray] at hx ⊢
  rw [listOfT_eq, Fmt.listOf_mem]
  exact hx

/-! ## 2. [G33] clause 7 as two flat lists -/

/-- The oracle numbers a row names (terms, single entries, runs, forms). -/
def rowOracles (row : Row) : List ℕ :=
  row.terms.toList.map (·.oracle) ++ row.units.toList.map (·.oracle) ++
    row.runs.toList.map (·.oracle) ++ row.forms.toList.map (·.oracle)

/-- The parts a row names (terms, single entries, runs; a form is on the main table). -/
def rowParts (row : Row) : List Part :=
  row.terms.toList.map (·.part) ++ row.units.toList.map (·.part) ++ row.runs.toList.map (·.part)

theorem readsMainOf_of_lists {o : ℕ} {row : Row} (h1 : ∀ x ∈ rowOracles row, x = o)
    (h2 : ∀ q ∈ rowParts row, q = .main) : Tw.K2.ReadsMainOf o row := by
  simp only [rowOracles, rowParts, List.mem_append, List.mem_map, Array.mem_toList_iff] at h1 h2
  refine ⟨fun t ht => ⟨h1 _ (Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))), h2 _ (Or.inl (Or.inl ⟨t, ht, rfl⟩))⟩,
    fun u hu => ⟨h1 _ (Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩))), h2 _ (Or.inl (Or.inr ⟨u, hu, rfl⟩))⟩,
    fun r hr => ⟨h1 _ (Or.inl (Or.inr ⟨r, hr, rfl⟩)), h2 _ (Or.inr ⟨r, hr, rfl⟩)⟩,
    fun f hf => h1 _ (Or.inr ⟨f, hf, rfl⟩)⟩

/-- The sample rows of a kept member, as the maker reads them. -/
def samplesOf (S : Statement) (o : ℕ) : List Row := (S.oracles.getD o default).sampleRows.toList

/-- Each kept member `o` with each oracle number its old sample rows name. -/
def samplePairs (S : Statement) (old : SingleRows) : List (ℕ × ℕ) :=
  (switchKept old).toList.flatMap fun o => ((samplesOf S o).flatMap rowOracles).map fun x => (o, x)

/-- The parts the kept members' old sample rows name. -/
def sampleParts (S : Statement) (old : SingleRows) : List Part :=
  (switchKept old).toList.flatMap fun o => (samplesOf S o).flatMap rowParts

/-- **The two lists say what [G33]'s clause 7 says.** -/
theorem samples_of_lists {S : Statement} {old : SingleRows}
    (h1 : ∀ p ∈ samplePairs S old, p.2 = p.1) (h2 : ∀ q ∈ sampleParts S old, q = .main) :
    ∀ o ∈ switchKept old, ∀ row ∈ (S.oracles.getD o default).sampleRows, Tw.K2.ReadsMainOf o row := by
  intro o ho row hr
  have ho' : o ∈ (switchKept old).toList := Array.mem_toList_iff.2 ho
  have hr' : row ∈ samplesOf S o := Array.mem_toList_iff.2 hr
  refine readsMainOf_of_lists (fun x hx => ?_) (fun q hq => ?_)
  · exact h1 (o, x) (List.mem_flatMap.2 ⟨o, ho', List.mem_map.2 ⟨x, List.mem_flatMap.2 ⟨row, hr', hx⟩, rfl⟩⟩)
  · exact h2 q (List.mem_flatMap.2 ⟨o, ho', List.mem_flatMap.2 ⟨row, hr', hq⟩⟩)

/-! ## 3. The less-than gadget -/

structure LtIn (F : Type) where
  a : F
  b : F
deriving ProvableStruct

/-- `a < b`: range-check `a` (32 bits), witness `d = b − a − 1`, range-check `d` (32 bits), assert
`b − a − 1 − d = 0`. -/
def ltMain (x : Var LtIn (F P)) : Circuit (F P) Unit := do
  let d : Expression (F P) ← witness (Witgen.FExpr.expr (x.b - x.a - 1) : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.a
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) d
  assertZero (x.b - x.a - 1 - d)

instance ltElaborated : ElaboratedCircuit (F P) LtIn unit ltMain := by
  elaborate_circuit

/-- The spec: `a` is a 32-bit number below `b`. -/
def LtSpec (x : LtIn (F P)) : Prop := x.a.val < 2 ^ 32 ∧ x.a.val < x.b.val

theorem lt_math {a b d : F P} (ha : a.val < 2 ^ 32) (hd : d.val < 2 ^ 32) (h : b - a - 1 - d = 0) :
    a.val < b.val := by
  have e : b = ((a.val + 1 + d.val : ℕ) : F P) := by
    have : b = a + 1 + d := by linear_combination h
    rw [this]; push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem lt_soundness :
    GeneralFormalCircuit.Soundness (Input := LtIn) (Output := unit) (F P) ltMain (fun _ _ => True)
      (fun x _ _ => LtSpec x) := by
  circuit_proof_start [ltMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨ha, hd, h⟩ := h_holds
  exact ⟨ha, lt_math ha hd h⟩

theorem lt_complete_math {a b : F P} (hab : a.val < b.val) (hb : b.val ≤ 2 ^ 32) :
    (b - a - 1).val < 2 ^ 32 := by
  have e : b - a - 1 = ((b.val - a.val - 1 : ℕ) : F P) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [ZMod.natCast_val, ZMod.cast_id']
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem lt_completeness :
    GeneralFormalCircuit.Completeness (Input := LtIn) (Output := unit) (F P) ltMain
      (fun x _ _ => LtSpec x ∧ x.b.val ≤ 2 ^ 32) (fun x _ _ => LtSpec x) := by
  circuit_proof_start [ltMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨⟨ha, hab⟩, hb⟩ := h_assumptions
  rw [h_env]
  exact ⟨⟨ha, lt_complete_math hab hb, by ring⟩, ha, hab⟩

/-- **`a < b` on cells** (`a` below `2^32`); complete where also `b ≤ 2^32`. -/
def Lt : GeneralFormalCircuit (F P) LtIn unit where
  main := ltMain
  elaborated := ltElaborated
  Assumptions _ _ := True
  Spec x _ _ := LtSpec x
  ProverAssumptions x _ _ := LtSpec x ∧ x.b.val ≤ 2 ^ 32
  ProverSpec x _ _ := LtSpec x
  soundness := lt_soundness
  completeness := lt_completeness

/-! ## 4. The guard row -/

/-- `∏ (x − s)` over a list, as one expression. -/
def prodExpr (x : Expression (F P)) : List (Expression (F P)) → Expression (F P)
  | [] => 1
  | s :: l => (x - s) * prodExpr x l

theorem eval_prodExpr (env : Environment (F P)) (x : Expression (F P)) :
    ∀ l : List (Expression (F P)), Expression.eval env (prodExpr x l) =
      (l.map fun s => Expression.eval env x - Expression.eval env s).prod
  | [] => by simp [prodExpr, circuit_norm]
  | s :: l => by simp [prodExpr, circuit_norm, eval_prodExpr env x l]

/-- The cells of the guard row. -/
structure Cells (nK nC nPr nPt : ℕ) (F : Type) where
  /-- 1 if the group is in the statement -/
  there : F
  /-- 1 unless the group is there and its test has not begun -/
  inRun : F
  /-- the number of symbols read -/
  ySize : F
  /-- the number of positions (each once) -/
  allSize : F
  /-- the old complex's number of rows -/
  rows : F
  oldCode : F
  /-- the number of main codes in the statement -/
  baseSize : F
  oldMask : F
  /-- the number of mask codes -/
  maskSize : F
  /-- g's main code -/
  newCode : F
  /-- the number of new messages -/
  anewSize : F
  /-- the kept members of the old group -/
  kept : Vector F nK
  /-- the oracles of the old claim's kept forms -/
  claim : Vector F nC
  /-- clause 7's pairs: the member … -/
  member : Vector F nPr
  /-- … and the oracle one of its old sample rows names -/
  named : Vector F nPr
  /-- clause 7's part tags (main = 0) -/
  parts : Vector F nPt
deriving ProvableStruct

def main (nK nC nPr nPt : ℕ) (x : Var (Cells nK nC nPr nPt) (F P)) : Circuit (F P) Unit := do
  assertZero (x.there - 1)
  assertZero x.inRun
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.allSize
  Gadgets.ToBits.rangeCheck 16 (pow_lt_P (by norm_num)) x.rows
  assertZero (x.ySize - x.allSize * x.rows)
  Lt ⟨x.oldCode, x.baseSize⟩
  Lt ⟨x.oldMask, x.maskSize⟩
  Lt ⟨x.newCode, x.baseSize⟩
  assertZero (x.anewSize - Expression.const ((nK : ℕ) : F P))
  Circuit.forEach x.claim fun c => assertZero (prodExpr c x.kept.toList)
  Circuit.forEach (x.member.zip x.named) fun p => assertZero (p.1 - p.2)
  Circuit.forEach x.parts fun q => assertZero q

instance elaborated (nK nC nPr nPt : ℕ) :
    ElaboratedCircuit (F P) (Cells nK nC nPr nPt) unit (main nK nC nPr nPt) := by
  elaborate_circuit

/-- **The spec on the cells.** -/
def Spec {nK nC nPr nPt : ℕ} (x : Cells nK nC nPr nPt (F P)) : Prop :=
  x.there = 1 ∧ x.inRun = 0 ∧
    (x.allSize.val < 2 ^ 32 ∧ x.rows.val < 2 ^ 16 ∧ x.ySize = x.allSize * x.rows) ∧
    LtSpec ⟨x.oldCode, x.baseSize⟩ ∧ LtSpec ⟨x.oldMask, x.maskSize⟩ ∧
    LtSpec ⟨x.newCode, x.baseSize⟩ ∧ x.anewSize = ((nK : ℕ) : F P) ∧
    (∀ i : Fin nC, ∃ j : Fin nK, x.claim[i] = x.kept[j]) ∧
    (∀ i : Fin nPr, x.member[i] = x.named[i]) ∧ ∀ i : Fin nPt, x.parts[i] = 0

theorem mem_of_prod {n m : ℕ} (env : Environment (F P)) {cv : Vector (Expression (F P)) m}
    {kv : Vector (Expression (F P)) n} {c : Vector (F P) m} {k : Vector (F P) n}
    (hc : cv.map (Expression.eval env) = c) (hk : kv.map (Expression.eval env) = k)
    (h : ∀ i : Fin m, Expression.eval env (prodExpr cv[i.1] kv.toList) = 0) :
    ∀ i : Fin m, ∃ j : Fin n, c[i] = k[j] := by
  intro i
  have := h i
  rw [eval_prodExpr, List.prod_eq_zero_iff] at this
  obtain ⟨d, hs, e⟩ := List.mem_map.1 this
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hj' : j < n := by simpa using hj
  refine ⟨⟨j, hj'⟩, ?_⟩
  rw [← hc, ← hk]
  simp only [Fin.getElem_fin, Vector.getElem_map]
  rw [Vector.getElem_toList] at e
  exact sub_eq_zero.1 e

theorem eq_of_zip {n : ℕ} (env : Environment (F P)) {u w : Vector (Expression (F P)) n}
    {a b : Vector (F P) n} (hu : u.map (Expression.eval env) = a) (hw : w.map (Expression.eval env) = b)
    (h : ∀ i : Fin n, Expression.eval env (u.zip w)[i.1].1 - Expression.eval env (u.zip w)[i.1].2 = 0) :
    ∀ i : Fin n, a[i] = b[i] := by
  intro i
  have := h i
  rw [Vector.getElem_zip] at this
  rw [← hu, ← hw]
  simp only [Fin.getElem_fin, Vector.getElem_map]
  exact sub_eq_zero.1 this

theorem zero_of_all {n : ℕ} (env : Environment (F P)) {u : Vector (Expression (F P)) n}
    {a : Vector (F P) n} (hu : u.map (Expression.eval env) = a)
    (h : ∀ i : Fin n, Expression.eval env u[i.1] = 0) : ∀ i : Fin n, a[i] = 0 := by
  intro i
  rw [← hu]
  simp only [Fin.getElem_fin, Vector.getElem_map]
  exact h i

theorem prod_of_mem {n m : ℕ} (env : Environment (F P)) {cv : Vector (Expression (F P)) m}
    {kv : Vector (Expression (F P)) n} {c : Vector (F P) m} {k : Vector (F P) n}
    (hc : cv.map (Expression.eval env) = c) (hk : kv.map (Expression.eval env) = k)
    (h : ∀ i : Fin m, ∃ j : Fin n, c[i] = k[j]) :
    ∀ i : Fin m, Expression.eval env (prodExpr cv[i.1] kv.toList) = 0 := by
  intro i
  obtain ⟨j, hj⟩ := h i
  rw [eval_prodExpr, List.prod_eq_zero_iff]
  refine List.mem_map.2 ⟨kv[j.1], by simp, ?_⟩
  rw [← hc, ← hk] at hj
  simp only [Fin.getElem_fin, Vector.getElem_map] at hj
  rw [hj, sub_self]

theorem zip_of_eq {n : ℕ} (env : Environment (F P)) {u w : Vector (Expression (F P)) n}
    {a b : Vector (F P) n} (hu : u.map (Expression.eval env) = a) (hw : w.map (Expression.eval env) = b)
    (h : ∀ i : Fin n, a[i] = b[i]) :
    ∀ i : Fin n, Expression.eval env (u.zip w)[i.1].1 - Expression.eval env (u.zip w)[i.1].2 = 0 := by
  intro i
  have := h i
  rw [← hu, ← hw] at this
  simp only [Fin.getElem_fin, Vector.getElem_map] at this
  rw [Vector.getElem_zip, this, sub_self]

theorem all_of_zero {n : ℕ} (env : Environment (F P)) {u : Vector (Expression (F P)) n}
    {a : Vector (F P) n} (hu : u.map (Expression.eval env) = a) (h : ∀ i : Fin n, a[i] = 0) :
    ∀ i : Fin n, Expression.eval env u[i.1] = 0 := by
  intro i
  have := h i
  rw [← hu] at this
  simpa only [Fin.getElem_fin, Vector.getElem_map] using this

theorem soundness (nK nC nPr nPt : ℕ) :
    GeneralFormalCircuit.Soundness (Input := Cells nK nC nPr nPt) (Output := unit) (F P)
      (main nK nC nPr nPt) (fun _ _ => True) (fun x _ _ => Spec x) := by
  circuit_proof_start [main, Lt, Gadgets.ToBits.rangeCheck]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, eK, eC, eM, eN, eP⟩ := h_input
  obtain ⟨h1, h2, hA, hR, hY, hc, hm, hn, hN, h6, h7, h8⟩ := h_holds
  exact ⟨sub_eq_zero.1 h1, h2, ⟨hA, hR, sub_eq_zero.1 hY⟩, hc, hm, hn, sub_eq_zero.1 hN,
    mem_of_prod env eC eK h6, eq_of_zip env eM eN h7, zero_of_all env eP h8⟩

theorem completeness (nK nC nPr nPt : ℕ) :
    GeneralFormalCircuit.Completeness (Input := Cells nK nC nPr nPt) (Output := unit) (F P)
      (main nK nC nPr nPt)
      (fun x _ _ => Spec x ∧ x.baseSize.val ≤ 2 ^ 32 ∧ x.maskSize.val ≤ 2 ^ 32)
      (fun x _ _ => Spec x) := by
  circuit_proof_start [main, Lt, Gadgets.ToBits.rangeCheck]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, eK, eC, eM, eN, eP⟩ := h_input
  obtain ⟨hS, hbB, hbM⟩ := h_assumptions
  obtain ⟨h1, h2, ⟨hA, hR, hY⟩, hc, hm, hn, hN, h6, h7, h8⟩ := hS
  exact ⟨⟨sub_eq_zero.2 h1, h2, hA, hR, sub_eq_zero.2 hY, ⟨hc, hbB⟩, ⟨hm, hbM⟩, ⟨hn, hbB⟩,
    sub_eq_zero.2 hN, prod_of_mem _ eC eK h6, zip_of_eq _ eM eN h7, all_of_zero _ eP h8⟩,
    h1, h2, ⟨hA, hR, hY⟩, hc, hm, hn, hN, h6, h7, h8⟩

/-- **The guard row** of [G32] and [G33] (sound for any cells; complete for cells meeting the spec
whose two list sizes are at most `2^32`). -/
def circuit (nK nC nPr nPt : ℕ) : GeneralFormalCircuit (F P) (Cells nK nC nPr nPt) unit where
  main := main nK nC nPr nPt
  elaborated := elaborated nK nC nPr nPt
  Assumptions _ _ := True
  Spec x _ _ := Spec x
  ProverAssumptions x _ _ := Spec x ∧ x.baseSize.val ≤ 2 ^ 32 ∧ x.maskSize.val ≤ 2 ^ 32
  ProverSpec x _ _ := Spec x
  soundness := soundness nK nC nPr nPt
  completeness := completeness nK nC nPr nPt

/-! ## 5. The tie to the record, and soundness against upstream -/

/-- A number as a cell (a named function: `l.map fun n => (n : F P)` elaborates through the list
monad). -/
def cellOf (n : ℕ) : F P := n

/-- A Bool as a cell. -/
def bit (b : Bool) : F P := if b then 1 else 0

/-- A part as a number (main = 0). -/
def partCell : Part → ℕ
  | .main => 0
  | .mask => 1

/-- **The cells hold the numbers that [G32] and [G33] read** of the record (statement `S`, old
complex `old`, target `T`, group `g`, new messages `anew`, positions `pos`, symbols `y`), each below
`P`. -/
structure Tie {nK nC nPr nPt : ℕ} (x : Cells nK nC nPr nPt (F P)) (S : Statement) (old : SingleRows)
    (T : SwitchTarget) (g : ℕ) (anew : Array ℕ) (pos : Positions) (y : Array E) : Prop where
  there : x.there = bit (S.groups[g]?).isSome
  inRun : x.inRun = bit (!VerifiableInference.Desc.Ground.has S.groups[g]? (!·.inRun))
  ySize : x.ySize = (y.size : F P)
  allSize : x.allSize = (pos.all.size : F P)
  rows : x.rows = (old.rows : F P)
  oldCode : x.oldCode = (old.code : F P)
  baseSize : x.baseSize = (S.codes.base.size : F P)
  oldMask : x.oldMask = (old.maskCode : F P)
  maskSize : x.maskSize = (S.codes.mask.size : F P)
  newCode : x.newCode = (T.shape.code : F P)
  anewSize : x.anewSize = (anew.size : F P)
  kept : x.kept.toList = (switchKept old).toList.map cellOf
  claim : x.claim.toList = old.kept.toList.map fun f => cellOf f.oracle
  member : x.member.toList = (samplePairs S old).map fun p => cellOf p.1
  named : x.named.toList = (samplePairs S old).map fun p => cellOf p.2
  parts : x.parts.toList = (sampleParts S old).map fun q => cellOf (partCell q)
  ltSizes : y.size < P ∧ pos.all.size < P ∧ old.rows < P ∧ anew.size < P ∧ (switchKept old).size < P
  ltCodes : old.code < P ∧ S.codes.base.size < P ∧ old.maskCode < P ∧ S.codes.mask.size < P ∧
    T.shape.code < P
  ltKept : ∀ o ∈ switchKept old, o < P
  ltClaim : ∀ f ∈ old.kept, f.oracle < P
  ltPairs : ∀ p ∈ samplePairs S old, p.1 < P ∧ p.2 < P

theorem val_cast {a : ℕ} (h : a < P) : ((a : ℕ) : F P).val = a := ZMod.val_natCast_of_lt h

theorem cast_inj {a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ℕ) : F P) = (b : F P)) : a = b := by
  rw [← val_cast ha, ← val_cast hb, h]

theorem one_ne_zero' : (1 : F P) ≠ 0 := by
  haveI : Fact (1 < P) := ⟨by rw [P_eq]; norm_num⟩
  exact one_ne_zero

theorem bit_one {b : Bool} (h : bit b = 1) : b = true := by
  cases b
  · exact absurd h.symm one_ne_zero'
  · rfl

theorem bit_zero {b : Bool} (h : bit b = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h one_ne_zero'

/-- A member of a list whose casts are a vector's entries is some entry. -/
theorem mem_entry {α : Type} {n : ℕ} {v : Vector (F P) n} {l : List α} {f : α → F P}
    (hv : v.toList = l.map f) {a : α} (ha : a ∈ l) : ∃ i : Fin n, v[i] = f a := by
  have hm : f a ∈ v.toList := by rw [hv]; exact List.mem_map_of_mem ha
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  have hi' : i < n := by simpa using hi
  exact ⟨⟨i, hi'⟩, by simpa [Vector.getElem_toList] using e⟩

/-- An entry of such a vector is the cell of a member. -/
theorem entry_mem {α : Type} {n : ℕ} {v : Vector (F P) n} {l : List α} {f : α → F P}
    (hv : v.toList = l.map f) (i : Fin n) : ∃ a ∈ l, f a = v[i] := by
  have hm : v[i] ∈ v.toList := by simp
  rw [hv] at hm
  exact List.mem_map.1 hm

/-- Two vectors of casts of a list's pairs, entry by entry equal: each pair is equal. -/
theorem pairs_eq {n : ℕ} {u w : Vector (F P) n} {l : List (ℕ × ℕ)}
    (hu : u.toList = l.map fun p => cellOf p.1) (hw : w.toList = l.map fun p => cellOf p.2)
    (hlt : ∀ p ∈ l, p.1 < P ∧ p.2 < P) (h : ∀ i : Fin n, u[i] = w[i]) : ∀ p ∈ l, p.2 = p.1 := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hn : n = l.length := by
    have := congrArg List.length hu; simpa using this
  have e1 : u[k]'(hn ▸ hk) = cellOf l[k].1 := by
    have := congrArg (fun L => L[k]?) hu
    simpa [hk, hn] using this
  have e2 : w[k]'(hn ▸ hk) = cellOf l[k].2 := by
    have := congrArg (fun L => L[k]?) hw
    simpa [hk, hn] using this
  have := h ⟨k, hn ▸ hk⟩
  simp only [Fin.getElem_fin] at this
  rw [e1, e2] at this
  exact (cast_inj (hlt _ (List.getElem_mem hk)).1 (hlt _ (List.getElem_mem hk)).2 this).symm

/-- **[G32] from the circuit's spec**: the group is there and its test has not begun. -/
theorem rowsL_of_spec {nK nC nPr nPt : ℕ} {x : Cells nK nC nPr nPt (F P)} {S : Statement}
    {old : SingleRows} {T : SwitchTarget} {g : ℕ} {anew : Array ℕ} {pos : Positions} {y : Array E}
    (h : Spec x) (t : Tie x S old T g anew pos y) :
    VerifiableInference.Desc.Ground.ok (VerifiableInference.Desc.Ground.rowsL S g) = true := by
  have h1 := bit_one (t.there ▸ h.1)
  have h2 := bit_zero (t.inRun ▸ h.2.1)
  simp only [VerifiableInference.Desc.Ground.ok, VerifiableInference.Desc.Ground.rowsL, List.all_cons,
    List.all_nil, Bool.and_true, h1, Bool.true_and]
  simpa using h2

/-- **[G33] from the circuit's spec**: where the cells are the record's numbers and each draw is among
the positions (free at `Positions.ofDraws`, `draws_mem_all`), the rows can be made. -/
theorem rowsCan_of_spec {nK nC nPr nPt : ℕ} {x : Cells nK nC nPr nPt (F P)} {S : Statement}
    {old : SingleRows} {T : SwitchTarget} {g : ℕ} {anew : Array ℕ} {pos : Positions} {y : Array E}
    (h : Spec x) (t : Tie x S old T g anew pos y) (h8 : ∀ z ∈ pos.draws, z ∈ pos.all) :
    Tw.K2.rowsCan S old T anew pos y = true := by
  obtain ⟨-, -, ⟨hA, hR, hY⟩, ⟨-, hc⟩, ⟨-, hm⟩, ⟨-, hn⟩, hN, h6, h7, h7p⟩ := h
  obtain ⟨lY, lA, lR, lN, lK⟩ := t.ltSizes
  obtain ⟨lc, lb, lm, lms, lnc⟩ := t.ltCodes
  simp only at hc hm hn
  rw [t.oldCode, t.baseSize, val_cast lc, val_cast lb] at hc
  rw [t.oldMask, t.maskSize, val_cast lm, val_cast lms] at hm
  rw [t.newCode, t.baseSize, val_cast lnc, val_cast lb] at hn
  have hnK : nK = (switchKept old).size := by
    have := congrArg List.length t.kept; simpa using this
  refine Tw.K2.rowsCan_iff_facts.2 ⟨?_, hc, hm, hn, ?_, ?_, ?_, h8⟩
  · -- one symbol for each row at each position
    rw [t.allSize, val_cast lA] at hA
    rw [t.rows, val_cast lR] at hR
    rw [t.ySize, t.allSize, t.rows, ← Nat.cast_mul] at hY
    have hP := P_eq
    have hlt : pos.all.size * old.rows < P := by
      have : pos.all.size * old.rows < 2 ^ 32 * 2 ^ 16 :=
        Nat.mul_lt_mul_of_lt_of_lt hA hR
      omega
    exact cast_inj lY hlt hY
  · -- a new message for each kept member
    rw [t.anewSize, hnK] at hN
    exact cast_inj lN lK hN
  · -- the old claim reads kept members alone
    intro f hf
    obtain ⟨i, hi⟩ := mem_entry t.claim (Array.mem_toList_iff.2 hf)
    obtain ⟨j, hj⟩ := h6 i
    obtain ⟨o, ho, he⟩ : ∃ o ∈ (switchKept old).toList, cellOf o = x.kept[j] :=
      entry_mem t.kept j
    have ho' : o ∈ switchKept old := Array.mem_toList_iff.1 ho
    rw [hi, ← he] at hj
    rw [cast_inj (t.ltClaim f hf) (t.ltKept o ho') hj]
    exact ho'
  · -- each kept member's old sample rows read its main table alone
    refine samples_of_lists (pairs_eq t.member t.named t.ltPairs h7) (fun q hq => ?_)
    obtain ⟨i, hi⟩ := mem_entry t.parts hq
    rw [h7p i] at hi
    have h0 : partCell q = 0 := by
      have hq1 : partCell q < P := by
        have hP := P_eq
        cases q <;> simp [partCell] <;> omega
      exact cast_inj hq1 (by rw [P_eq]; norm_num) (by rw [Nat.cast_zero]; exact hi.symm)
    cases q
    · rfl
    · simp [partCell] at h0

/-- **The switch's guards from the circuit's spec** (at the positions `Positions.ofDraws`, as
`BehindIs` has them): [G32] holds (`hGroup`), [G33] holds (`hCan`), and `rowsMade` returns what the
maker `swRows` makes (`hRows`); `rowsMade` is the program's `switchRows` (`Tw.K2.rowsMade_eq`). -/
theorem guards {nK nC nPr nPt : ℕ} {x : Cells nK nC nPr nPt (F P)} {S : Statement}
    {old : SingleRows} {T : SwitchTarget} {grp g : ℕ} {anew : Array ℕ} {logN : ℕ} {draws : List ℕ}
    {y : Array E} (h : Spec x) (t : Tie x S old T grp anew (Positions.ofDraws logN draws) y) :
    VerifiableInference.Desc.Ground.ok (VerifiableInference.Desc.Ground.rowsL S grp) = true ∧
      Tw.K2.rowsCan S old T anew (Positions.ofDraws logN draws) y = true ∧
      ∃ rows, VerifiableInference.Desc.Own.swRows S old T g anew (Positions.ofDraws logN draws) y =
          some rows ∧
        Tw.K2.rowsMade S old T g anew (Positions.ofDraws logN draws) y = some rows ∧
        switchRows S old T g anew (Positions.ofDraws logN draws) y = some rows := by
  have hc := rowsCan_of_spec h t (draws_mem_all logN draws)
  obtain ⟨rows, hr⟩ := Option.isSome_iff_exists.1 (Tw.K2.rowsCan_someOwn (g := g) hc)
  have hm : Tw.K2.rowsMade S old T g anew (Positions.ofDraws logN draws) y = some rows := by
    unfold Tw.K2.rowsMade; rw [if_pos hc, hr]; rfl
  exact ⟨rowsL_of_spec h t, hc, rows, hr, hm, (Tw.K2.rowsMade_eq _ _ _ _ _ _ _).symm.trans hm⟩

/-! ## 6. Clause 6's degree at the stored plan (SW-5b) -/

/-- The kept tenants' number of the old group of each of the 25 switches, in the order of the chain
(switch to group `m + 1` reads `keptOf m`). -/
def keptLens : List ℕ :=
  [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0]

/-- **The kept tenants' numbers at the stored plan**, tied to upstream: upstream's `lens25_full`
(by the kernel, `K2Caller/ClosedAt25.lean`) gives each length as the written row's `kept` length
(`keptLen_at25`); the written rows' `kept` lists (`tableFullLit`) are literals. -/
theorem keptLens_eq :
    (List.range 25).map (fun m => (P5T.N0Full.keptOf m).length) = keptLens := by
  have e : (List.range 25).map (fun m => (P5T.N0Full.keptOf m).length) =
      VerifiableInference.Desc.First.K2Caller.tableFullLit.map (·.kept.length) := by
    apply List.ext_getElem (by simp [VerifiableInference.Desc.First.K2Caller.tableFullLit])
    intro m h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map] at h2
    exact (VerifiableInference.Desc.First.K2Caller.keptLen_at25 (List.getElem?_eq_getElem h2)).symm
  rw [e]
  rfl

/-- **At every switch of the stored plan, at most two kept tenants**: clause 6's constraint
`∏_j (c − kept_j)` has degree at most 2. -/
theorem keptLen_le_two : ∀ m < 25, (P5T.N0Full.keptOf m).length ≤ 2 := by
  have h : ∀ n ∈ (List.range 25).map (fun m => (P5T.N0Full.keptOf m).length), n ≤ 2 := by
    rw [keptLens_eq]; decide
  intro m hm
  exact h _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)

end FlashVerify.Lane.Enc.Rows
