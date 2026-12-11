import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Pilot.ChunkVmPub
import Clean.Air.Lookup

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MS-1: multi-shape chunk kinds (a shape-indexed family of step tables plus a plan)

Built from the reviewed spec (docs/ms-1-spec.md r2, `Lane/Layers/MS1Spec.lean`, and the Fable
review's changes, docs/step4-status.md "MS-1 r2"). `ChunkVm.lean`, `ChunkVmStd.lean` and
`ChunkVmEx.lean` are unchanged; a one-shape `ChunkVm.Kind` embeds as `ofKind`.

A multi-shape kind (`MKind`):
* **the ends** (`Ends`): the chain guarantee `G` (`Reach` at the state messages, `hstate`; nothing
  past `n + 2`, `hle`), the entry and exit tables and the verifier. Variants: `Ends.plain` /
  `Ends.ofKind` / `Ends.std` (plain `ChunkVm`), `Ends.ofPubKind` (a `ChunkVmPub.Kind`, on
  `ChunkVmPub.Guar`), and `Ends.mkPub` over `PubGuar` (`ChunkVmPub.Guar` for any progress `ρ`;
  `pubGuar_lin`: at `ρ = linP cuts i w` it is `ChunkVmPub.Guar`);
* `m` shapes (`Fin m`), each with its own hint cells `H s`, step circuit `step s` on the whole row
  `StepA C (H s) q = (en, k, x, h, aux)` and its own table `name ++ ":step:" ++ tag s`. All shapes
  share the carried cells `C` (the union state);
* the **plan check** `PlanCheck m q`, a sub-circuit of every step row on `(en, pos, aux)`:
  `PlanCheck.free` (no table) or `PlanCheck.table` (a gated pull of `(pos - lo, s + 1, aux)` from
  the chunk's plan slice `planL tname slice`, with `lo := off`);
* **progress** `ρ` (rows done → sequence position; K12: a row covers 0, 1 or 2 rounds): the chain
  counter counts rows, the plan is keyed by global row index `off + (k - 1)`, and row `k` covers
  `Segment (ρ (k - 1)) (ρ k)` (`ReachR`, `GuarR`, `progOf`). One-shape kinds use
  `ρ = linP cuts i w`, where `ReachR` is `ChunkVm.Reach` (`rfl`);
* the lane's duty per shape is **`PosDuty`**; the layer proves the rest once: the read-back
  (`planReadBack`, `planL_readback`, `slice_get`, `tableAt_slice`), the row (`rowSoundness`,
  `rowCompleteness`), the VM over `[entry] ++ List.ofFn steps ++ [exit]` (`vmL`, `MKind.vm`,
  `vmStmt`), and `MKind.soundness`.

Inside a chunk a ledger is **write-only** (review change 1): a writing step absorbs its cells into a
running log handle in `C` through `LogTable.Pull` (10-cell blocks, review change 2); a value read
later in the same chunk rides in `C`. No table here is filled by the prover.
-/

namespace FlashVerify.Pilot.ChunkVmM

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## 1. The plan table: rows `(p, s + 1, aux)` -/

/-- A plan entry: the shape at a position and its `q` plan constants (HA-1's slot offset, form id,
weight kind, sum index; the log tail length). -/
abbrev PlanE (m q : ℕ) := Fin m × Vector ℕ q

/-- A plan row: a position, its code (shape index + 1; 0 past the end) and its constants. -/
structure PlanRow (q : ℕ) (F : Type) where
  p : F
  c : F
  aux : Vector F q
deriving ProvableStruct

/-- An entry's code: its shape index plus one. -/
def codeOf {m q : ℕ} (e : PlanE m q) : F P := ((e.1.val + 1 : ℕ) : F P)

/-- An entry's constants as field elements. -/
def auxOf {m q : ℕ} (e : PlanE m q) : Vector (F P) q := e.2.map fun a => ((a : ℕ) : F P)

/-- The plan table's height: the plan's length, rounded up to a power of two. -/
def planHeight (len : ℕ) : UInt64 := (WitnessGeneration.nextPowerOfTwo len).toUInt64

def planRow {m q : ℕ} (plan : List (PlanE m q)) (i : Witgen.U64Expr (F P)) :
    PlanRow q (Witgen.FExpr (F P)) where
  p := i.toField
  c := .listGet ((plan.map codeOf).map Witgen.FExpr.const) i
  aux := Vector.ofFn fun j => .listGet ((plan.map fun e => (auxOf e)[j]).map Witgen.FExpr.const) i

/-- What it means to be a row of the plan table. -/
def PlanContains {m q : ℕ} (plan : List (PlanE m q)) (r : PlanRow q (F P)) : Prop :=
  ∃ i < planHeight plan.length, r.p = ((i.toNat : ℕ) : F P) ∧
    match plan[i.toNat]? with
    | some e => r.c = codeOf e ∧ r.aux = auxOf e
    | none => r.c = 0 ∧ r.aux = Vector.replicate q 0

/-- **The plan (or a chunk's slice of it)** as a fixed lookup table named `tname`: row `p` is
`(p, plan[p].1 + 1, plan[p].2)`, rows past the end `(p, 0, 0)`. -/
def planL {m q : ℕ} (tname : String) (plan : List (PlanE m q)) : Lookup (F P) (PlanRow q) where
  name := tname
  height := planHeight plan.length
  row i := pure (planRow plan i)
  rowOf r := r.p.val
  Contains := PlanContains plan
  contains_iff value := by
    obtain ⟨p, c, aux⟩ := value
    simp only [PlanContains, circuit_norm, planRow, PlanRow.mk.injEq,
      Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
    cases hq : plan[i.toNat]? with
    | none =>
      simp [Vector.ext_iff, Witgen.eval_fields', Witgen.FExpr.eval, Witgen.U64Expr.eval,
        List.getElem?_map, hq, circuit_norm]
    | some e =>
      simp [Vector.ext_iff, Witgen.eval_fields', Witgen.FExpr.eval, Witgen.U64Expr.eval,
        List.getElem?_map, hq, circuit_norm]

theorem code_lt {m q : ℕ} (hm : m < P) (e : PlanE m q) : e.1.val + 1 < P := by
  have := e.1.isLt; omega

/-- **Read-back of the plan table**: a row with code `s + 1` is an entry `(s, a)` at an index `j`
inside the list; its constants are `a`'s. Needs only `m < P` (the code test bounds the index). -/
theorem planL_readback {m q : ℕ} (tname : String) (plan : List (PlanE m q)) (hm : m < P)
    (key : F P) (s : Fin m) (aux : Vector (F P) q)
    (h : (planL tname plan).Contains ⟨key, ((s.val + 1 : ℕ) : F P), aux⟩) :
    ∃ j < plan.length, key = ((j : ℕ) : F P) ∧ ∃ a, plan[j]? = some (s, a) ∧ aux = auxOf (s, a) := by
  obtain ⟨i, -, hk, hc⟩ := h
  dsimp only at hk
  have hs1 : s.val + 1 < P := code_lt hm (s, Vector.replicate q 0)
  revert hc
  cases hq : plan[i.toNat]? with
  | none =>
    rintro ⟨hc, -⟩
    dsimp only at hc
    have := congrArg ZMod.val hc
    rw [ZMod.val_cast_of_lt hs1, ZMod.val_zero] at this
    omega
  | some e =>
    rintro ⟨hc, ha⟩
    dsimp only at hc ha
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hq
    have hv := congrArg ZMod.val hc
    rw [codeOf, ZMod.val_cast_of_lt hs1, ZMod.val_cast_of_lt (code_lt hm e)] at hv
    have hs : e.1 = s := Fin.ext (by omega)
    refine ⟨i.toNat, hi, hk, e.2, ?_, ?_⟩
    · rw [hq, ← hs]
    · rw [ha, ← hs]

/-- **Plan read-back (spec `PlanReadBackStmt`, `q` constants)**: a row `(p, s + 1, aux)` with `p < P`
in the table means `plan[p] = (s, a)` with `aux` the constants of `a`, when the plan is shorter than
`P` and `m < P`. -/
def PlanReadBackStmt (m q : ℕ) : Prop :=
  ∀ (tname : String) (plan : List (PlanE m q)), plan.length < P → m < P →
    ∀ (p : ℕ) (s : Fin m) (aux : Vector (F P) q), p < P →
      (planL tname plan).Contains ⟨((p : ℕ) : F P), ((s.val + 1 : ℕ) : F P), aux⟩ →
        ∃ a, plan[p]? = some (s, a) ∧ aux = auxOf (s, a)

theorem planReadBack (m q : ℕ) : PlanReadBackStmt m q := by
  intro tname plan hlen hm p s aux hp h
  obtain ⟨j, hj, hk, a, hget, ha⟩ := planL_readback tname plan hm _ s aux h
  have := congrArg ZMod.val hk
  rw [ZMod.val_cast_of_lt hp, ZMod.val_cast_of_lt (by omega)] at this
  subst this
  exact ⟨a, hget, ha⟩

/-- **The chunk's slice of the place's plan**: positions `[lo, hi)`. -/
def planSlice {α : Type} (plan : List α) (lo hi : ℕ) : List α := (plan.drop lo).take (hi - lo)

/-- **Slice read-back (spec `SliceStmt`)**: inside the slice, the slice gives the place's plan. -/
def SliceStmt (m q : ℕ) : Prop :=
  ∀ (plan : List (PlanE m q)) (lo hi p : ℕ), lo ≤ p → p < hi →
    (planSlice plan lo hi)[p - lo]? = plan[p]?

theorem slice_get (m q : ℕ) : SliceStmt m q := by
  intro plan lo hi p h1 h2
  simp only [planSlice, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), Nat.add_sub_cancel' h1]

theorem slice_length {α : Type} (plan : List α) (lo hi : ℕ) : (planSlice plan lo hi).length ≤ hi - lo := by
  simp [planSlice]

/-! ## 2. The plan check: a sub-circuit of every step row -/

/-- The plan check's input: the row's enable bit, the step's position and the row's `q` plan
constant cells (row cells, so the step reads them from its own input). -/
structure PosA (q : ℕ) (F : Type) where
  en : F
  pos : F
  aux : Vector F q
deriving ProvableStruct

/-- **A plan check for `m` shapes with `q` plan constants per position.** `circ s` runs on every
row of shape `s`'s table; on an enabled row its spec certifies `At s pos aux` ("the plan puts shape
`s` at `pos`, with constants `aux`"). `route s pos` and `auxCells pos` are the witness generator's
(which table answers the chain message at `pos`; the constant cells there), prover side only. A
check that gates a pull by `en` asserts `en (en - 1) = 0` itself (see `tableMain`). -/
structure PlanCheck (m q : ℕ) where
  At : Fin m → ℕ → Vector (F P) q → Prop
  circ : Fin m → GeneralFormalCircuit (F P) (PosA q) unit
  assume : ∀ s a d, (circ s).Assumptions a d
  sound : ∀ s a o d, (circ s).Spec a o d → a.en = 1 → At s a.pos.val a.aux
  route : Fin m → Expression (F P) → Witgen.BExpr (F P)
  auxCells : Expression (F P) → Vector (Cell (F P)) q

def noMain {q : ℕ} (_ : Var (PosA q) (F P)) : Circuit (F P) Unit := pure ()

instance noElaborated {q : ℕ} : ElaboratedCircuit (F P) (PosA q) unit (noMain (q := q)) := by
  elaborate_circuit

/-- The empty check: no constraints, no interactions. -/
def noCheck {q : ℕ} : GeneralFormalCircuit (F P) (PosA q) unit where
  main := noMain
  elaborated := noElaborated
  Spec _ _ _ := True
  soundness := by
    circuit_proof_start [noMain]
  completeness := by
    circuit_proof_start [noMain]

/-- **The free check** (one-shape kinds, or shapes legal at every position): `At` is `True`. -/
def PlanCheck.free (m : ℕ) : PlanCheck m 0 where
  At _ _ _ := True
  circ _ := noCheck
  assume _ _ _ := trivial
  sound _ _ _ _ _ _ := trivial
  route _ _ := .true
  auxCells _ := #v[]

section Table

variable {m q : ℕ} (tname : String) (lo : ℕ) (slice : List (PlanE m q))

/-- **The planned check's circuit** for shape `s`: `en` boolean (the pull's own requirement; the
plan channel is finished, so it cannot be a requirement channel), then a pull of
`(pos - lo, s + 1, aux)` from the chunk's plan slice, gated by `en`. The key is a linear expression
(no cells); with `lo := off` it is `(k - 1) · w`. -/
def tableMain (s : Fin m) (a : Var (PosA q) (F P)) : Circuit (F P) Unit := do
  assertZero (a.en * (a.en - 1))
  (planL tname slice).channel.pullIf a.en
    ⟨a.pos - Expression.const ((lo : ℕ) : F P), Expression.const ((s.val + 1 : ℕ) : F P), a.aux⟩

instance tableElaborated (s : Fin m) : ElaboratedCircuit (F P) (PosA q) unit
    (tableMain tname lo slice s) := by
  elaborate_circuit

/-- The planned check's `At`, globally keyed: position `p` is in the slice, the slice gives `s`, and
the constants are the entry's. -/
def tableAt (s : Fin m) (p : ℕ) (aux : Vector (F P) q) : Prop :=
  lo ≤ p ∧ ∃ a, slice[p - lo]? = some (s, a) ∧ aux = auxOf (s, a)

/-- The honest row's table fact. -/
def TableHonest (s : Fin m) (a : PosA q (F P)) : Prop :=
  a.en = 1 → (planL tname slice).Contains ⟨a.pos - ((lo : ℕ) : F P), ((s.val + 1 : ℕ) : F P), a.aux⟩

def tableCirc (s : Fin m) : GeneralFormalCircuit (F P) (PosA q) unit where
  main := tableMain tname lo slice s
  elaborated := tableElaborated tname lo slice s
  Spec a _ _ := TableHonest tname lo slice s a
  ProverAssumptions a _ _ := (a.en = 0 ∨ a.en = 1) ∧ TableHonest tname lo slice s a
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, tableMain]
    intro _ _ h
    exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp
  soundness := by
    circuit_proof_start [tableMain, TableHonest]
    obtain ⟨hb, hg⟩ := h_holds
    have hen : input_en = 0 ∨ input_en = 1 := by
      rcases mul_eq_zero.mp hb with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    exact ⟨hg, hen⟩
  completeness := by
    circuit_proof_start [tableMain, TableHonest]
    obtain ⟨hen, hc⟩ := h_assumptions
    refine ⟨?_, hc⟩
    rcases hen with h | h <;> simp [h]

/-- The check's soundness gives `tableAt`, when `lo + slice.length < P` and `m < P`. -/
theorem tableCirc_sound (hlo : lo + slice.length < P) (hm : m < P) (s : Fin m) (a : PosA q (F P))
    (h : TableHonest tname lo slice s a) (hen : a.en = 1) : tableAt lo slice s a.pos.val a.aux := by
  obtain ⟨j, hj, hk, b, hget, hb⟩ := planL_readback tname slice hm _ s a.aux (h hen)
  have hpos : a.pos = ((lo + j : ℕ) : F P) := by
    rw [Nat.cast_add, ← hk]; ring
  have hv : a.pos.val = lo + j := by rw [hpos, ZMod.val_cast_of_lt (by omega)]
  refine ⟨by omega, b, ?_, hb⟩
  rw [hv, Nat.add_sub_cancel_left]
  exact hget

/-- The witness generator's code at position `pos` (row `pos - lo` of the slice). -/
def codeE (pos : Expression (F P)) : Witgen.FExpr (F P) :=
  .listGet (slice.map fun e => .const (codeOf e)) (.val (.expr (pos - Expression.const ((lo : ℕ) : F P))))

/-- **The planned check** (spec `TableCheckStmt`): `At := tableAt lo slice`, circuits
`tableMain`. -/
def PlanCheck.table (hlo : lo + slice.length < P) (hm : m < P) : PlanCheck m q where
  At := tableAt lo slice
  circ := tableCirc tname lo slice
  assume _ _ _ := trivial
  sound s a _ _ h hen := tableCirc_sound tname lo slice hlo hm s a h hen
  route s pos := codeE lo slice pos =? Witgen.FExpr.const ((s.val + 1 : ℕ) : F P)
  auxCells pos := Vector.ofFn fun j => .witness (.listGet (slice.map fun e => .const ((auxOf e)[j]))
    (.val (.expr (pos - Expression.const ((lo : ℕ) : F P)))))

end Table

/-- **The planned check exists (spec `TableCheckStmt`)**, with `lo + slice.length < P`. -/
def TableCheckStmt (m q : ℕ) : Prop :=
  ∀ (tname : String) (lo : ℕ) (slice : List (PlanE m q)), lo + slice.length < P → m < P →
    ∃ pc : PlanCheck m q, pc.At = tableAt lo slice ∧ ∀ s, (pc.circ s).main = tableMain tname lo slice s

theorem tableCheck (m q : ℕ) : TableCheckStmt m q :=
  fun tname lo slice hlo hm => ⟨PlanCheck.table tname lo slice hlo hm, rfl, fun _ => rfl⟩

/-- `tableAt` on a chunk's slice is the place's plan, inside the chunk. -/
theorem tableAt_slice {m q : ℕ} {plan : List (PlanE m q)} {lo hi : ℕ} {s : Fin m} {p : ℕ}
    {aux : Vector (F P) q} (h : tableAt lo (planSlice plan lo hi) s p aux) :
    lo ≤ p ∧ p < hi ∧ ∃ a, plan[p]? = some (s, a) ∧ aux = auxOf (s, a) := by
  obtain ⟨hlo, a, hget, ha⟩ := h
  have hlt : p - lo < (planSlice plan lo hi).length := (List.getElem?_eq_some_iff.mp hget).1
  have hhi : p < hi := by have := slice_length plan lo hi; omega
  refine ⟨hlo, hhi, a, ?_, ha⟩
  rw [← slice_get m q plan lo hi p hlo hhi]
  exact hget

/-- The honest table fact from the place's plan (completeness side): an entry at `j` of the slice
is in the table, when the table is high enough. -/
theorem planL_contains {m q : ℕ} (tname : String) (plan : List (PlanE m q)) (j : ℕ) (e : PlanE m q)
    (hget : plan[j]? = some e) (hj : j < (planHeight plan.length).toNat) :
    (planL tname plan).Contains ⟨((j : ℕ) : F P), codeOf e, auxOf e⟩ := by
  have hj64 : j < 2 ^ 64 := lt_of_lt_of_le hj (UInt64.toNat_lt _).le
  have hu : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64]
  refine ⟨UInt64.ofNat j, ?_, ?_, ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, hu]; exact hj
  · show ((j : ℕ) : F P) = (((UInt64.ofNat j).toNat : ℕ) : F P)
    rw [hu]
  · show (match plan[(UInt64.ofNat j).toNat]? with
      | some e' => codeOf e = codeOf e' ∧ auxOf e = auxOf e'
      | none => codeOf e = 0 ∧ auxOf e = Vector.replicate q 0)
    rw [hu, hget]
    exact ⟨rfl, rfl⟩

/-! ## 3. Progress: rows done → sequence position (`ρ`)

A row may cover 0, 1, 2, … sequence positions (K12: transcript rounds per macro row). The chain
counter `k` counts rows; `ρ j` is the sequence position after `j` rows of the chunk. One-shape
kinds have `ρ = linP cuts i w` (`ρ j = cuts.pos i + j · w`), and then `ReachR` *is* `ChunkVm.Reach`
(`reachR_lin`, `rfl`). -/

section Prog

variable {nP nO : ℕ} {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
  {C : TypeMap} (RC : C (F P) → Q.σ → Prop) (ρ : ℕ → ℕ) (n : ℕ)

/-- Linear progress: `w` positions per row from the chunk's first cut. -/
def linP (w : ℕ) : ℕ → ℕ := fun j => cuts.pos i.val + j * w

/-- **The carried cells `x` after `j` rows**: every state behind the input digest reaches, by the
segment from the chunk's first cut to `ρ j`, a state `x` represents, or a collision. -/
def ReachR (c : ChunkPub nP nO (F P)) (j : ℕ) (x : C (F P)) : Prop :=
  StartOK R sb Start i c.pub c.digIn ∧
  ∀ (x0 : R.Cells (F P)) (s0 : Q.σ), digestOf c.digIn = stateHash (sb.enc x0) → R.Rel x0 s0 →
    (∃ s, RC x s ∧ Q.Segment (cuts.pos i.val) (ρ j) s0 s) ∨ HashCollision

theorem reachR_lin (w : ℕ) (c : ChunkPub nP nO (F P)) (j : ℕ) (x : C (F P)) :
    ReachR R cuts sb Start i RC (linP cuts i w) c j x ↔ Reach R cuts sb Start i RC w c j x := Iff.rfl

/-- **One row's duty** in progress form: row `k` (`1 ≤ k ≤ n`) carries every state `x` represents
by the segment `ρ (k - 1) → ρ k`. At `ρ = linP cuts i w` this is `ChunkVm.StepOK` (`rfl`). -/
def StepOKR (k : ℕ) (x x' : C (F P)) : Prop :=
  1 ≤ k → k ≤ n → ∀ s, RC x s →
    (∃ s', RC x' s' ∧ Q.Segment (ρ (k - 1)) (ρ k) s s') ∨ HashCollision

/-- `ρ` is monotone on the chunk and starts at or after its first cut. -/
def ProgMono : Prop := ∀ j, j < n → cuts.pos i.val ≤ ρ j ∧ ρ j ≤ ρ (j + 1)

theorem linP_mono (w : ℕ) : ProgMono cuts i (linP cuts i w) n := fun j _ =>
  ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _⟩

/-- **The chain guarantee** in progress form (as `ChunkVm.Guar`, with `ReachR ρ`). -/
def GuarR (c : ChunkPub nP nO (F P)) (m : Msg C (F P)) : Prop :=
  if m.k.val = 0 then m.d = c.digIn
  else if m.k.val ≤ n + 1 then ReachR R cuts sb Start i RC ρ c (m.k.val - 1) m.x
  else if m.k.val = n + 2 then ChunkSpecR R cuts sb Start Finish i ⟨c.pub, c.digIn, m.d⟩
  else False

theorem reachR_entry (h0 : ρ 0 = cuts.pos i.val) (c : ChunkPub nP nO (F P)) (x0 : C (F P))
    (h : EntryOK R sb Start i RC c.pub c.digIn x0) : ReachR R cuts sb Start i RC ρ c 0 x0 := by
  refine ⟨h.2, fun y s hy hs => ?_⟩
  rcases h.1 y s hy hs with hr | hc
  · exact Or.inl ⟨s, hr, by rw [h0]; exact Q.segment_refl _ _⟩
  · exact Or.inr hc

theorem reachR_step (c : ChunkPub nP nO (F P)) (k : ℕ) (x x' : C (F P)) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hm : cuts.pos i.val ≤ ρ (k - 1) ∧ ρ (k - 1) ≤ ρ k)
    (hr : ReachR R cuts sb Start i RC ρ c (k - 1) x) (hs : StepOKR RC ρ n k x x') :
    ReachR R cuts sb Start i RC ρ c k x' := by
  refine ⟨hr.1, fun y s0 hy hs0 => ?_⟩
  rcases hr.2 y s0 hy hs0 with ⟨s, hxs, hseg⟩ | hc
  · rcases hs hk1 hkn s hxs with ⟨s', hxs', hseg'⟩ | hc
    · exact Or.inl ⟨s', hxs', Q.segment_trans hm.1 hm.2 hseg hseg'⟩
    · exact Or.inr hc
  · exact Or.inr hc

theorem specR_exit (hn : ρ n = cuts.pos (i.val + 1)) (c : ChunkPub nP nO (F P)) (x : C (F P))
    (dout : Digest32 (F P)) (hr : ReachR R cuts sb Start i RC ρ c n x)
    (he : ExitOK R sb Finish i RC c.pub x dout) :
    ChunkSpecR R cuts sb Start Finish i ⟨c.pub, c.digIn, dout⟩ := by
  refine ⟨hr.1, fun y s0 hy hs0 => ?_⟩
  rcases hr.2 y s0 hy hs0 with ⟨s, hxs, hseg⟩ | hc
  · rcases he s hxs with ⟨y', hd, hrel, hfin⟩ | hc
    · exact Or.inl ⟨y', s, hd, hrel, by rw [← hn]; exact hseg, hfin⟩
    · exact Or.inr hc
  · exact Or.inr hc

variable {R cuts sb Start Finish i RC ρ n}

theorem guarR_begin (c : ChunkPub nP nO (F P)) (d : Digest32 (F P)) (x : C (F P)) :
    GuarR R cuts sb Start Finish i RC ρ n c ⟨0, d, x⟩ ↔ d = c.digIn := by
  simp [GuarR]

theorem guarR_state (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P))
    (x : C (F P)) (hj : j ≤ n) :
    GuarR R cuts sb Start Finish i RC ρ n c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔
      ReachR R cuts sb Start i RC ρ c j x := by
  have hv : (((j + 1 : ℕ) : F P)).val = j + 1 := ZMod.val_cast_of_lt (by omega)
  simp only [GuarR, hv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
    show j + 1 ≤ n + 1 by omega, if_true]

theorem guarR_end (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (d : Digest32 (F P)) (x : C (F P)) :
    GuarR R cuts sb Start Finish i RC ρ n c ⟨((n + 2 : ℕ) : F P), d, x⟩ ↔
      ChunkSpecR R cuts sb Start Finish i ⟨c.pub, c.digIn, d⟩ := by
  have hv : (((n + 2 : ℕ) : F P)).val = n + 2 := ZMod.val_cast_of_lt hP
  simp only [GuarR, hv, show n + 2 ≠ 0 by omega, show ¬ n + 2 ≤ n + 1 by omega, if_false, if_true]

theorem le_of_guarR {c : ChunkPub nP nO (F P)} {m : Msg C (F P)}
    (h : GuarR R cuts sb Start Finish i RC ρ n c m) : m.k.val ≤ n + 2 := by
  unfold GuarR at h
  split_ifs at h with h0 h1 h2 <;> omega

end Prog

/-- **Progress from the plan** (K12's variable progress): the plan row at global index `lo + r`
covers `wid` positions, so `ρ j = base + Σ_{r < j} wid plan[lo + r]`. A lane puts the width (and
the cumulative position, if a step reads it) into the row's `aux` constants, so they come from the
authenticated plan. -/
def progOf {α : Type} (wid : α → ℕ) (plan : List α) (base lo : ℕ) (j : ℕ) : ℕ :=
  base + (((plan.drop lo).take j).map wid).sum

theorem progOf_zero {α : Type} (wid : α → ℕ) (plan : List α) (base lo : ℕ) :
    progOf wid plan base lo 0 = base := by
  simp [progOf]

theorem progOf_succ {α : Type} (wid : α → ℕ) (plan : List α) (base lo j : ℕ) (e : α)
    (h : plan[lo + j]? = some e) :
    progOf wid plan base lo (j + 1) = progOf wid plan base lo j + wid e := by
  unfold progOf
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_drop, h]
  simp [Nat.add_assoc]

theorem progOf_le {α : Type} (wid : α → ℕ) (plan : List α) (base lo j : ℕ) :
    base ≤ progOf wid plan base lo j ∧ progOf wid plan base lo j ≤ progOf wid plan base lo (j + 1) := by
  unfold progOf
  rw [List.take_add_one, List.map_append, List.sum_append]
  omega

theorem progOf_mono {Q : SeqSpec} {N : ℕ} (cuts : Cuts Q N) (i : Fin N) {α : Type} (wid : α → ℕ)
    (plan : List α) (lo n : ℕ) :
    ProgMono cuts i (progOf wid plan (cuts.pos i.val) lo) n :=
  fun j _ => progOf_le wid plan _ lo j

/-! ## 4. The step's input and the per-shape duty -/

/-- **A shape's row, and its step's input**: enable bit, counter, carried cells, the shape's hint
cells, and the row's `q` plan constants (row cells; the plan check pins them). -/
structure StepA (C H : TypeMap) (q : ℕ) (F : Type) where
  en : F
  k : F
  x : C F
  h : H F
  aux : Vector F q
deriving ProvableStruct

section Duty

variable (Q : SeqSpec) {C : TypeMap} [ProvableType C] (RC : C (F P) → Q.σ → Prop) {q : ℕ}
  (At : ℕ → Vector (F P) q → Prop) (off : ℕ) (ρ : ℕ → ℕ) (n : ℕ) {H : TypeMap} [ProvableType H]

/-- **What a lane proves for each shape**: on an enabled row `k` (`1 ≤ k ≤ n`), whose global plan
index is `off + (k - 1)`, where `At (off + (k - 1)) aux` holds (the plan puts this shape there, with
these constants), the step carries every state `x` represents by `Q.Segment (ρ (k - 1)) (ρ k)` to
one the output represents, or a collision. -/
def PosDuty (step : GeneralFormalCircuit (F P) (StepA C H q) C) : Prop :=
  ∀ a o d, step.Spec a o d → a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ n →
    At (off + (a.k.val - 1)) a.aux → ∀ s, RC a.x s →
      (∃ s', RC o s' ∧ Q.Segment (ρ (a.k.val - 1)) (ρ a.k.val) s s') ∨ HashCollision

variable {Q RC At off ρ n}

/-- The position duty gives the row duty `StepOKR`, on an enabled row whose index the check
certified. -/
theorem stepOK_of_posDuty {step : GeneralFormalCircuit (F P) (StepA C H q) C}
    (hd : PosDuty Q RC At off ρ n step) (a : StepA C H q (F P)) (o : C (F P)) (d : ProverData (F P))
    (hs : step.Spec a o d) (hen : a.en = 1) (hat : At (off + (a.k.val - 1)) a.aux) :
    StepOKR RC ρ n a.k.val a.x o :=
  fun hk1 hkn s hx => hd a o d hs hen hk1 hkn hat s hx

/-- Conversely a `ChunkVm.StepOK` duty for every row (a one-shape `Kind`'s) is a position duty for
any `At` and `off`, at `ρ = linP cuts i w`. -/
theorem posDuty_of_stepOK {N : ℕ} (cuts : Cuts Q N) (i : Fin N) (w : ℕ)
    {step : GeneralFormalCircuit (F P) (StepA C H q) C}
    (h : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o) :
    PosDuty Q RC At off (linP cuts i w) n step :=
  fun a o d hs _ hk1 hkn _ s hx => h a o d hs hk1 hkn s hx

end Duty

/-! ## 5. The ends: chain guarantee, entry, exit, verifier -/

section EndsSec

variable {nP nO : ℕ} {C : TypeMap} [ProvableType C]

/-- The chain channel of a chain guarantee `G` (as `ChunkVm.chain`). -/
def chainOf (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop) (name : String) : Channel (F P) (Msg C) where
  name := name
  Guarantees m data := G (data.getPublicInput (ChunkPub nP nO)) m

/-- What `VmTables.tables_channel` asks of one table on channel `ch`. -/
def ChainOK (ch : Channel (F P) (Msg C)) (t : Component (F P)) : Prop :=
  ∃ enabled : Expression (F P), ∃ pull push : Var (Msg C) (F P),
    ⟨ch, [(ch.pulledIf enabled pull).toRaw, (ch.pushedIf enabled push).toRaw]⟩ ∈
      t.circuit.exposedChannels t.rowInputVar t.rowOffset ∧
    ∀ env, ConstraintsHold.Shallow env t.rowOperations →
      Expression.eval env enabled = 0 ∨ Expression.eval env enabled = 1

end EndsSec

/-- **The ends of a chunk kind** (an interface): the chain guarantee `G`, which is `ReachR ρ` at
every state message (`hstate`) and rejects counters past `n + 2` (`hle`), the entry and exit tables
on its chain (assumption-free), and the verifier, whose spec is `ChunkSpecR … Finish`. -/
structure Ends (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (C : TypeMap) [ProvableType C] (RC : C (F P) → Q.σ → Prop) (ρ : ℕ → ℕ) (n : ℕ) (name : String) where
  G : ChunkPub nP nO (F P) → Msg C (F P) → Prop
  hstate : ∀ (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P)) (x : C (F P)), j ≤ n →
    (G c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔ ReachR R cuts sb Start i RC ρ c j x)
  hle : ∀ (c : ChunkPub nP nO (F P)) (m : Msg C (F P)), G c m → m.k.val ≤ n + 2
  entryC : Component (F P)
  exitC : Component (F P)
  entryOK : ChainOK (chainOf G name) entryC
  exitOK : ChainOK (chainOf G name) exitC
  entryA : ∀ input data, entryC.Assumptions input data
  exitA : ∀ input data, exitC.Assumptions input data
  verifier : Verifier.Program (F P) (ChunkPub nP nO)
  verSpec : ∀ c d, verifier.Spec c d → ChunkSpecR R cuts sb Start Finish i c
  verChan : ∃ m1 m2, verifier.circuitOperations.interactionsWith (chainOf G name).toRaw =
    [((chainOf G name).pulled m1).toRaw, ((chainOf G name).pushed m2).toRaw]
  verReq : ∀ data : ProverData (F P),
    _root_.Operations.ChannelRequirements (chainOf G name).toRaw data.publicEnvironment
      verifier.circuitOperations

section Plain

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {w n : ℕ} {name : String}

/-- **Plain `ChunkVm` ends** (linear progress) from an entry and an exit circuit with their duties:
`ChunkVm`'s own entry and exit tables and verifier. -/
def Ends.plain (hP : n + 2 < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    {HE HX : TypeMap} [ProvableType HE] [ProvableType HX]
    (entry : GeneralFormalCircuit (F P) HE (EOut C)) (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32)
    (entryA : ∀ a d, entry.Assumptions a d)
    (entryS : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x)
    (entryN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name)
    (exitA : ∀ a d, exit.Assumptions a d)
    (exitS : ∀ a o d, exit.Spec a o d →
      ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o)
    (exitN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name)
    (entryHint : Var (Msg C) (F P) → HE (Cell (F P))) (exitHint : Var (Msg C) (F P) → HX (Cell (F P)))
    (entryPad : EnIn HE (F P)) (exitPad : ExIn C HX (F P)) :
    Ends nP nO R cuts sb Start Finish i C RC (linP cuts i w) n name where
  G := Guar R cuts sb Start Finish i RC w n
  hstate c j d x hj := guar_state hP c j hj d x
  hle _ _ h := le_of_guar h
  entryC := entryComp nP nO R cuts sb Start Finish i RC w n name
    (entryRow nP nO R cuts sb Start Finish i RC w n name entry hP entryA entryS entryN)
    (fun _ _ => trivial) entryHint entryPad
  exitC := exitComp nP nO R cuts sb Start Finish i RC w n name
    (exitRow nP nO R cuts sb Start Finish i RC w n name exit hP hlen exitA exitS exitN)
    (fun _ _ => trivial) exitHint exitPad
  entryOK := by
    show ChainOK (chain nP nO R cuts sb Start Finish i RC w n name) _
    simp [ChainOK, circuit_norm, entryComp, entryRow, entryMain, sub_eq_zero]
  exitOK := by
    show ChainOK (chain nP nO R cuts sb Start Finish i RC w n name) _
    simp [ChainOK, circuit_norm, exitComp, exitRow, exitMain, sub_eq_zero]
  entryA _ _ := trivial
  exitA _ _ := trivial
  verifier := ChunkVm.verifier nP nO R cuts sb Start Finish i RC w n name hP
  verSpec _ _ h := h
  verChan := by
    simp [circuit_norm, ChunkVm.verifier, chainOf, chain]
  verReq data := by
    simp only [circuit_norm, ChunkVm.verifier, chain, chainOf]
    rw [guar_begin, ProverData.getPublicInput_eq_eval]
    simp only [circuit_norm]

/-- **The plain one-shape `ChunkVm.Kind`'s ends**: its entry and exit tables, its verifier. -/
def Ends.ofKind (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    Ends nP nO R cuts sb Start Finish i C RC (linP cuts i w) n name :=
  Ends.plain K.hP K.hlen K.entry K.exit K.entryA K.entryS K.entryN K.exitA K.exitS K.exitN
    K.entryHint K.exitHint K.entryPad K.exitPad

theorem Ends.ofKind_entryC (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    (Ends.ofKind K).entryC = K.entryC := rfl

theorem Ends.ofKind_exitC (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    (Ends.ofKind K).exitC = K.exitC := rfl

theorem Ends.ofKind_verifier (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    (Ends.ofKind K).verifier = K.vm.verifier := rfl

theorem Ends.ofKind_chain (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    chainOf (Ends.ofKind K).G name = chain nP nO R cuts sb Start Finish i RC w n name := rfl

end Plain

/-! ### Entry, exit and verifier for any progress `ρ` (the `GuarR` chain) -/

section ProgRows

open Air.Flat

variable (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
  {C : TypeMap} [ProvableType C] (RC : C (F P) → Q.σ → Prop) (ρ : ℕ → ℕ) (n : ℕ) (name : String)

/-- The chain channel of the progress-form guarantee. -/
abbrev chainR : Channel (F P) (Msg C) :=
  chainOf (nP := nP) (nO := nO) (GuarR R cuts sb Start Finish i RC ρ n) name

variable {HE : TypeMap} [ProvableType HE] (entry : GeneralFormalCircuit (F P) HE (EOut C))

def entryMainR (r : Var (EnIn HE) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  let o ← entry r.h
  (chainR nP nO R cuts sb Start Finish i RC ρ n name).pullIf r.en ⟨0, o.d, zeroC⟩
  (chainR nP nO R cuts sb Start Finish i RC ρ n name).pushIf r.en ⟨1, zeroD, o.x⟩

instance entryElaboratedR : ElaboratedCircuit (F P) (EnIn HE) unit
    (entryMainR nP nO R cuts sb Start Finish i RC ρ n name entry) := by
  elaborate_circuit

theorem entrySoundnessR (hP : n + 2 < P) (h0 : ρ 0 = cuts.pos i.val) (hA : ∀ a d, entry.Assumptions a d)
    (hE : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x) :
    GeneralFormalCircuit.Soundness (Input := EnIn HE) (Output := unit) (F P)
      (entryMainR nP nO R cuts sb Start Finish i RC ρ n name entry)
      (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [entryMainR, chainR, chainOf]
  obtain ⟨hb, hsp, hg⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨Or.inr (hA _ _), hen, fun hne => ?_⟩
  have G := hg (hen.resolve_left hne)
  rw [guarR_begin] at G
  generalize entry.output input_var_h i₀ = ov at *
  obtain ⟨od, ox⟩ := ov
  simp only [eval_eout] at hsp G ⊢
  have hEo := hE _ _ _ (hsp (hA _ _))
  rw [G] at hEo
  rw [show (1 : F P) = ((0 + 1 : ℕ) : F P) by simp, guarR_state hP _ 0 _ _ (Nat.zero_le _)]
  exact reachR_entry R cuts sb Start i RC ρ h0 _ _ hEo

theorem entryCompletenessR :
    GeneralFormalCircuit.Completeness (Input := EnIn HE) (Output := unit) (F P)
      (entryMainR nP nO R cuts sb Start Finish i RC ρ n name entry)
      (EntryHonest nP nO entry) (fun _ _ _ => True) := by
  circuit_proof_start [entryMainR, chainR, chainOf, EntryHonest]
  obtain ⟨hpa, hcase⟩ := h_assumptions
  have hps := (h_env hpa).2
  generalize entry.output input_var_h i₀ = ov at *
  obtain ⟨od, ox⟩ := ov
  simp only [eval_eout] at hps ⊢
  rcases hcase with h0 | ⟨h1, hd⟩
  · subst h0
    simp [hpa]
  · subst h1
    refine ⟨by ring, hpa, fun _ => ?_⟩
    rw [guarR_begin]
    exact hd _ hps

/-- **The entry row** of the progress-form chain. -/
def entryRowR (hP : n + 2 < P) (h0 : ρ 0 = cuts.pos i.val) (hA : ∀ a d, entry.Assumptions a d)
    (hE : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (EnIn HE) unit where
  name := name ++ ":entry"
  main := entryMainR nP nO R cuts sb Start Finish i RC ρ n name entry
  elaborated := entryElaboratedR nP nO R cuts sb Start Finish i RC ρ n name entry
  exposedChannels r i₀ :=
    expose (chainR nP nO R cuts sb Start Finish i RC ρ n name)
      [pulledIf r.en ⟨0, (entry.output r.h i₀).d, zeroC⟩, pushedIf r.en ⟨1, zeroD, (entry.output r.h i₀).x⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, entryMainR, chainR, chainOf]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hname _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions := EntryHonest nP nO entry
  channelsWithRequirements := (chainR nP nO R cuts sb Start Finish i RC ρ n name).toRaw ::
    entry.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, entryMainR, chainR, chainOf]
  soundness := entrySoundnessR nP nO R cuts sb Start Finish i RC ρ n name entry hP h0 hA hE
  completeness := entryCompletenessR nP nO R cuts sb Start Finish i RC ρ n name entry

variable {HX : TypeMap} [ProvableType HX] (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32)

def exitMainR (r : Var (ExIn C HX) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (chainR nP nO R cuts sb Start Finish i RC ρ n name).pullIf r.en ⟨((n + 1 : ℕ) : F P), zeroD, r.x⟩
  let d ← exit ⟨r.x, r.h⟩
  (chainR nP nO R cuts sb Start Finish i RC ρ n name).pushIf r.en ⟨((n + 2 : ℕ) : F P), d, zeroC⟩

instance exitElaboratedR : ElaboratedCircuit (F P) (ExIn C HX) unit
    (exitMainR nP nO R cuts sb Start Finish i RC ρ n name exit) := by
  elaborate_circuit

theorem exitSoundnessR (hP : n + 2 < P) (hn : ρ n = cuts.pos (i.val + 1))
    (hA : ∀ a d, exit.Assumptions a d)
    (hX : ∀ a o d, exit.Spec a o d → ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o) :
    GeneralFormalCircuit.Soundness (Input := ExIn C HX) (Output := unit) (F P)
      (exitMainR nP nO R cuts sb Start Finish i RC ρ n name exit)
      (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [exitMainR, chainR, chainOf]
  obtain ⟨hb, hg, hsp⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨hen, Or.inr (hA _ _), fun hne => ?_⟩
  have G := hg (hen.resolve_left hne)
  rw [guarR_state hP _ n _ _ le_rfl] at G
  rw [guarR_end hP]
  exact specR_exit R cuts sb Start Finish i RC ρ n hn _ _ _ G (hX _ _ _ (hsp (hA _ _)))

theorem exitCompletenessR :
    GeneralFormalCircuit.Completeness (Input := ExIn C HX) (Output := unit) (F P)
      (exitMainR nP nO R cuts sb Start Finish i RC ρ n name exit)
      (fun r data hint => exit.ProverAssumptions ⟨r.x, r.h⟩ data hint ∧
        (r.en = 0 ∨ (r.en = 1 ∧ GuarR R cuts sb Start Finish i RC ρ n
          (data.getPublicInput (ChunkPub nP nO)) ⟨((n + 1 : ℕ) : F P), Vector.replicate 32 0, r.x⟩)))
      (fun _ _ _ => True) := by
  circuit_proof_start [exitMainR, chainR, chainOf]
  obtain ⟨hpa, hcase⟩ := h_assumptions
  rw [eval_zeroD]
  rcases hcase with h0 | ⟨h1, hG⟩
  · subst h0
    simp [hpa]
  · subst h1
    exact ⟨by ring, fun _ => hG, hpa⟩

/-- **The exit row** of the progress-form chain. -/
def exitRowR (hP : n + 2 < P) (hn : ρ n = cuts.pos (i.val + 1))
    (hA : ∀ a d, exit.Assumptions a d)
    (hX : ∀ a o d, exit.Spec a o d → ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o)
    (hname : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (ExIn C HX) unit where
  name := name ++ ":exit"
  main := exitMainR nP nO R cuts sb Start Finish i RC ρ n name exit
  elaborated := exitElaboratedR nP nO R cuts sb Start Finish i RC ρ n name exit
  exposedChannels r i₀ :=
    expose (chainR nP nO R cuts sb Start Finish i RC ρ n name)
      [pulledIf r.en ⟨((n + 1 : ℕ) : F P), zeroD, r.x⟩,
        pushedIf r.en ⟨((n + 2 : ℕ) : F P), exit.output ⟨r.x, r.h⟩ i₀, zeroC⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, exitMainR, chainR, chainOf]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hname _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions r data hint := exit.ProverAssumptions ⟨r.x, r.h⟩ data hint ∧
    (r.en = 0 ∨ (r.en = 1 ∧ GuarR R cuts sb Start Finish i RC ρ n
      (data.getPublicInput (ChunkPub nP nO)) ⟨((n + 1 : ℕ) : F P), Vector.replicate 32 0, r.x⟩))
  channelsWithRequirements := (chainR nP nO R cuts sb Start Finish i RC ρ n name).toRaw ::
    exit.channelsWithRequirements
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, exitMainR, chainR, chainOf]
  soundness := exitSoundnessR nP nO R cuts sb Start Finish i RC ρ n name exit hP hn hA hX
  completeness := exitCompletenessR nP nO R cuts sb Start Finish i RC ρ n name exit

/-- **The verifier** of the progress-form chain: push `(0, digIn, 0)`, pull `(n + 2, digOut, 0)`. -/
def verifierR (hP : n + 2 < P) : Verifier.Program (F P) (ChunkPub nP nO) where
  main c := do
    Verifier.pull (chainR nP nO R cuts sb Start Finish i RC ρ n name) ⟨((n + 2 : ℕ) : F P), c.digOut, zeroC⟩
    Verifier.push (chainR nP nO R cuts sb Start Finish i RC ρ n name) ⟨0, c.digIn, zeroC⟩
  Spec c _ := ChunkSpecR R cuts sb Start Finish i c
  soundness data h := by
    simp only [circuit_norm, chainR, chainOf] at h
    rw [guarR_end hP] at h
    rw [← ProverData.getPublicInput_eq_eval]
    convert h using 2
    rw [ProverData.getPublicInput_eq_eval]
    simp only [circuit_norm]

/-- The entry component of a chain `chainOf G name`. -/
def entryCompG (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop)
    (row : GeneralFormalCircuit (F P) (EnIn HE) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → HE (Cell (F P))) (pad : EnIn HE (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chainOf G name
    guard m := m.k =? 0
    input m := pure ⟨1, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

/-- The exit component of a chain `chainOf G name`. -/
def exitCompG (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop)
    (row : GeneralFormalCircuit (F P) (ExIn C HX) unit) (hrow : ∀ a d, row.Assumptions a d)
    (hint : Var (Msg C) (F P) → HX (Cell (F P))) (pad : ExIn C HX (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chainOf G name
    guard m := m.k =? ((n + 1 : ℕ) : F P)
    input m := pure ⟨1, cellsOf m.x, hint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

end ProgRows

section ProgEnds

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}

/-- **Ends for any progress `ρ`** (K12's variable progress): the `GuarR ρ` chain, its entry and exit
tables (`entryRowR`, `exitRowR`) and verifier (`verifierR`). Needs `ρ 0 = cuts.pos i` and
`ρ n = cuts.pos (i + 1)` (the chunk's rows cover exactly its segment). -/
def Ends.prog (hP : n + 2 < P) (h0 : ρ 0 = cuts.pos i.val) (hn : ρ n = cuts.pos (i.val + 1))
    {HE HX : TypeMap} [ProvableType HE] [ProvableType HX]
    (entry : GeneralFormalCircuit (F P) HE (EOut C)) (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32)
    (entryA : ∀ a d, entry.Assumptions a d)
    (entryS : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x)
    (entryN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name)
    (exitA : ∀ a d, exit.Assumptions a d)
    (exitS : ∀ a o d, exit.Spec a o d →
      ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o)
    (exitN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name)
    (entryHint : Var (Msg C) (F P) → HE (Cell (F P))) (exitHint : Var (Msg C) (F P) → HX (Cell (F P)))
    (entryPad : EnIn HE (F P)) (exitPad : ExIn C HX (F P)) :
    Ends nP nO R cuts sb Start Finish i C RC ρ n name where
  G := GuarR R cuts sb Start Finish i RC ρ n
  hstate c j d x hj := guarR_state hP c j d x hj
  hle _ _ h := le_of_guarR h
  entryC := entryCompG nP nO name (GuarR R cuts sb Start Finish i RC ρ n)
    (entryRowR nP nO R cuts sb Start Finish i RC ρ n name entry hP h0 entryA entryS entryN)
    (fun _ _ => trivial) entryHint entryPad
  exitC := exitCompG nP nO n name (GuarR R cuts sb Start Finish i RC ρ n)
    (exitRowR nP nO R cuts sb Start Finish i RC ρ n name exit hP hn exitA exitS exitN)
    (fun _ _ => trivial) exitHint exitPad
  entryOK := by
    simp [ChainOK, circuit_norm, entryCompG, entryRowR, entryMainR, sub_eq_zero]
  exitOK := by
    simp [ChainOK, circuit_norm, exitCompG, exitRowR, exitMainR, sub_eq_zero]
  entryA _ _ := trivial
  exitA _ _ := trivial
  verifier := verifierR nP nO R cuts sb Start Finish i RC ρ n name hP
  verSpec _ _ h := h
  verChan := by
    simp [circuit_norm, verifierR, chainR, chainOf]
  verReq data := by
    simp only [circuit_norm, verifierR, chainR, chainOf]
    rw [guarR_begin, ProverData.getPublicInput_eq_eval]
    simp only [circuit_norm]

variable (R) {H : CutHashI} (G : CutDigest.Gadget H R.Cells)

/-- **The standard progress-form ends**: carried cells are the cut cells, entry and exit are the
cut-digest gadget `G` (`ChunkVm.Std.entry`/`exit`; the hash a parameter, PLAN decision 12). -/
def Ends.progStd (hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (CutDigest.rel R.Cells) y)
    (hH : H.hash = stateHash)
    (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R.Rel x s)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x)
    (ρ : ℕ → ℕ) (n : ℕ) (name : String) (hP : n + 2 < P) (h0 : ρ 0 = cuts.pos i.val)
    (hn : ρ n = cuts.pos (i.val + 1))
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ name)
    (entryHint : Var (Msg R.Cells) (F P) → R.Cells (Cell (F P)))
    (entryPad : EnIn R.Cells (F P)) (exitPad : ExIn R.Cells unit (F P)) :
    Ends nP nO R cuts sb Start Finish i R.Cells R.Rel ρ n name :=
  Ends.prog hP h0 hn (Std.entry R G) (Std.exit R G) (fun _ _ => trivial)
    (Std.entryOK R G sb hsb hH Start i hstart)
    (name_ok (Std.entry R G) name (by simpa [Std.entry, Std.entryMain, circuit_norm] using hG))
    (fun _ _ => trivial) (Std.exitOK R G sb hsb hH Finish i hfin)
    (name_ok (Std.exit R G) name (by simpa [Std.exit, Std.exitMain, circuit_norm] using hG))
    entryHint (fun _ => ()) entryPad exitPad

end ProgEnds

/-! ### The public-view variant (mirror of `ChunkVmPub`) -/

section PubSec

variable {nP nO : ℕ} {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L) (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop) {C : TypeMap}
  (FinZ : C (F P) → R.Cells (F P) → Prop) (i : Fin N) (RC : C (F P) → Q.σ → Prop) (ρ : ℕ → ℕ) (n : ℕ)

/-- **The public-view chain guarantee for any progress `ρ`**: `ChunkVmPub.Guar` with `ReachR ρ` at
the states (at `ρ = linP cuts i w` it is `ChunkVmPub.Guar`, `pubGuar_lin`). As `GuarR`, except that
the end message's finish is `FinZ m.x` (the verifier pulls `(n + 2, digOut, pv c)`). Kept for
multi-shape public-view kinds with variable progress (`Ends.mkPub`); one-shape kinds use
`ChunkVmPub.Guar` itself (`Ends.ofPubKind`). -/
def PubGuar (c : ChunkPub nP nO (F P)) (m : Msg C (F P)) : Prop :=
  if m.k.val = 0 then m.d = c.digIn
  else if m.k.val ≤ n + 1 then ReachR R cuts sb Start i RC ρ c (m.k.val - 1) m.x
  else if m.k.val = n + 2 then
    ChunkSpecR R cuts sb Start (fun _ y => FinZ m.x y) i ⟨c.pub, c.digIn, m.d⟩
  else False

variable {R cuts sb Start FinZ i RC ρ n}

/-- The public-view guarantee is `ReachR` at the state messages, so it carries the shape rows. -/
theorem pubGuar_state (hP : n + 2 < P) (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P))
    (x : C (F P)) (hj : j ≤ n) :
    PubGuar R cuts sb Start FinZ i RC ρ n c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔
      ReachR R cuts sb Start i RC ρ c j x := by
  have hv : (((j + 1 : ℕ) : F P)).val = j + 1 := ZMod.val_cast_of_lt (by omega)
  simp only [PubGuar, hv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
    show j + 1 ≤ n + 1 by omega, if_true]

theorem pubGuar_le {c : ChunkPub nP nO (F P)} {m : Msg C (F P)}
    (h : PubGuar R cuts sb Start FinZ i RC ρ n c m) : m.k.val ≤ n + 2 := by
  unfold PubGuar at h
  split_ifs at h with h0 h1 h2 <;> omega

/-- **Public-view ends** from tables and a verifier on the `PubGuar` chain (any progress `ρ`; for a
one-shape `ChunkVmPub.Kind` use `Ends.ofPubKind`). -/
def Ends.mkPub [ProvableType C] {Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {name : String}
    (hP : n + 2 < P) (entryC exitC : Component (F P))
    (entryOK : ChainOK (chainOf (PubGuar R cuts sb Start FinZ i RC ρ n) name) entryC)
    (exitOK : ChainOK (chainOf (PubGuar R cuts sb Start FinZ i RC ρ n) name) exitC)
    (entryA : ∀ input data, entryC.Assumptions input data)
    (exitA : ∀ input data, exitC.Assumptions input data)
    (verifier : Verifier.Program (F P) (ChunkPub nP nO))
    (verSpec : ∀ c d, verifier.Spec c d → ChunkSpecR R cuts sb Start Finish i c)
    (verChan : ∃ m1 m2, verifier.circuitOperations.interactionsWith
      (chainOf (PubGuar R cuts sb Start FinZ i RC ρ n) name).toRaw =
      [((chainOf (PubGuar R cuts sb Start FinZ i RC ρ n) name).pulled m1).toRaw,
        ((chainOf (PubGuar R cuts sb Start FinZ i RC ρ n) name).pushed m2).toRaw])
    (verReq : ∀ data : ProverData (F P), _root_.Operations.ChannelRequirements
      (chainOf (PubGuar R cuts sb Start FinZ i RC ρ n) name).toRaw data.publicEnvironment
        verifier.circuitOperations) :
    Ends nP nO R cuts sb Start Finish i C RC ρ n name where
  G := PubGuar R cuts sb Start FinZ i RC ρ n
  hstate c j d x hj := pubGuar_state hP c j d x hj
  hle _ _ h := pubGuar_le h
  entryC := entryC
  exitC := exitC
  entryOK := entryOK
  exitOK := exitOK
  entryA := entryA
  exitA := exitA
  verifier := verifier
  verSpec := verSpec
  verChan := verChan
  verReq := verReq

end PubSec

section OfPub

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {FinZ : C (F P) → R.Cells (F P) → Prop}
  {w n : ℕ} {name : String}

omit [ProvableType C] in
/-- At linear progress the mirror is `ChunkVmPub.Guar` itself. -/
theorem pubGuar_lin :
    PubGuar (nP := nP) (nO := nO) R cuts sb Start FinZ i RC (linP cuts i w) n =
      ChunkVmPub.Guar R cuts sb Start FinZ i RC w n := rfl

/-- **A one-shape `ChunkVmPub.Kind`'s ends**: the chain guarantee `ChunkVmPub.Guar`, its tables,
its verifier (the channel facts are `K.vm`'s). -/
def Ends.ofPubKind (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    Ends nP nO R cuts sb Start Finish i C RC (linP cuts i w) n name where
  G := ChunkVmPub.Guar R cuts sb Start FinZ i RC w n
  hstate c j d x hj := ChunkVmPub.guar_state K.hP c j hj d x
  hle _ _ h := ChunkVmPub.le_of_guar h
  entryC := K.entryC
  exitC := K.exitC
  entryOK := K.vm.tables_channel.1
  exitOK := K.vm.tables_channel.2.2
  entryA _ _ := trivial
  exitA _ _ := trivial
  verifier := K.vm.verifier
  verSpec _ _ h := h
  verChan := K.vm.verifier_channel
  verReq := K.vm.verifier_requirements

theorem Ends.ofPubKind_entryC (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    (Ends.ofPubKind K).entryC = K.entryC := rfl

theorem Ends.ofPubKind_exitC (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    (Ends.ofPubKind K).exitC = K.exitC := rfl

theorem Ends.ofPubKind_verifier (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    (Ends.ofPubKind K).verifier = K.vm.verifier := rfl

theorem Ends.ofPubKind_chain (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    chainOf (Ends.ofPubKind K).G name = ChunkVmPub.chain nP nO R cuts sb Start FinZ i RC w n name := rfl

/-- `Ends.ofPubKind` is `Ends.mkPub` on the mirror (its guarantee is `PubGuar` at `linP`). -/
theorem Ends.ofPubKind_G (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    (Ends.ofPubKind K).G = PubGuar R cuts sb Start FinZ i RC (linP cuts i w) n := rfl

end OfPub

/-- **Mid-chain chunks ignore `Finish`** (review change 4: a public-view kind runs `ChunkVmPub` in
every chunk, with `pv := 0` mid-chain; only the last chunk binds the view). -/
theorem chunkSpecR_mid {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start F1 F2 : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    (hi : i.val + 1 ≠ N) (c : ChunkPub nP nO (F P)) (h : ChunkSpecR R cuts sb Start F1 i c) :
    ChunkSpecR R cuts sb Start F2 i c := by
  refine ⟨h.1, fun x s hx hs => ?_⟩
  rcases h.2 x s hx hs with ⟨x', s', h1, h2, h3, -⟩ | hc
  · exact Or.inl ⟨x', s', h1, h2, h3, fun hl => absurd hl hi⟩
  · exact Or.inr hc

/-- **Mid-chain ends for any `Finish`** (`chunkSpecR_mid`): the same tables and verifier. So a
public-view kind's mid-chain chunk is `ChunkVmPub` with `pv := zeroC` and a trivial `hpv`
(`Finish := fun _ _ => True`, or `FinZ := fun _ _ => False`), and `Ends.mid` gives it the chain's
`Finish`. -/
def Ends.mid {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start F1 F2 : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}
    (hi : i.val + 1 ≠ N) (E : Ends nP nO R cuts sb Start F1 i C RC ρ n name) :
    Ends nP nO R cuts sb Start F2 i C RC ρ n name :=
  { E with verSpec := fun c d h => chunkSpecR_mid hi c (E.verSpec c d h) }

theorem Ends.mid_verifier {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start F1 F2 : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}
    (hi : i.val + 1 ≠ N) (E : Ends nP nO R cuts sb Start F1 i C RC ρ n name) :
    (Ends.mid (F2 := F2) hi E).verifier = E.verifier := rfl

/-! ## 6. The generic step row -/

section Rows

variable {nP nO : ℕ} {C : TypeMap} [ProvableType C] (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop)
  (n : ℕ) (name : String) (off : ℕ) {H : TypeMap} [ProvableType H] {q : ℕ}
  (check : GeneralFormalCircuit (F P) (PosA q) unit) (step : GeneralFormalCircuit (F P) (StepA C H q) C)

/-- The global plan index of row `k`: `off + (k - 1)` (a linear expression, no cells). -/
def keyOf (k : Expression (F P)) : Expression (F P) :=
  Expression.const ((off : ℕ) : F P) + (k - 1)

/-- **The step row of one shape**, on the ends' chain `chainOf G name`: `ChunkVm.stepMain` plus the
plan check at the row's global index, and the step sees the whole row (`en` and the constants). -/
def stepMainM (r : Var (StepA C H q) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (chainOf G name).pullIf r.en ⟨r.k, zeroD, r.x⟩
  let a ← witness (.ite (r.k =? 0) 0 r.k⁻¹)
  assertZero (r.en * (r.k * a - 1))
  let b ← witness (.ite ((r.k - ((n + 1 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 1 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 1 : ℕ) : F P)) * b - 1))
  let c ← witness (.ite ((r.k - ((n + 2 : ℕ) : F P)) =? 0) 0 (r.k - ((n + 2 : ℕ) : F P))⁻¹)
  assertZero (r.en * ((r.k - ((n + 2 : ℕ) : F P)) * c - 1))
  let _u ← check ⟨r.en, keyOf off r.k, r.aux⟩
  let x' ← step r
  (chainOf G name).pushIf r.en ⟨r.k + 1, zeroD, x'⟩

instance stepElaboratedM : ElaboratedCircuit (F P) (StepA C H q) unit
    (stepMainM G n name off check step) := by
  elaborate_circuit

/-- The index's value: `off + (k - 1)` evaluated, for `1 ≤ k` and no wrap. -/
theorem key_val (k : F P) (hk : 1 ≤ k.val) (hlt : off + (k.val - 1) < P) :
    (((off : ℕ) : F P) + (k - 1)).val = off + (k.val - 1) := by
  have hk' : k - 1 = (((k.val - 1 : ℕ) : ℕ) : F P) := by
    rw [Nat.cast_sub hk, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [hk', ← Nat.cast_add, ZMod.val_cast_of_lt hlt]

section Stmt

variable {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
  (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N) (RC : C (F P) → Q.σ → Prop)
  (ρ : ℕ → ℕ)

/-- **Row soundness**: for any chain guarantee that is `ReachR ρ` at the state messages and rejects
counters past `n + 2`, with `ρ` monotone, given the check's and the step's soundness facts, the row
is sound with trivial spec (its pushed state meets `G`). -/
theorem rowSoundness (hP : n + 2 < P) (hpos : off + n < P)
    (hstate : ∀ (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P)) (x : C (F P)), j ≤ n →
      (G c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔ ReachR R cuts sb Start i RC ρ c j x))
    (hle : ∀ (c : ChunkPub nP nO (F P)) (m : Msg C (F P)), G c m → m.k.val ≤ n + 2)
    (hmono : ProgMono cuts i ρ n)
    (At : ℕ → Vector (F P) q → Prop)
    (hcA : ∀ a d, check.Assumptions a d) (hcS : ∀ a o d, check.Spec a o d → a.en = 1 → At a.pos.val a.aux)
    (hsA : ∀ a d, step.Assumptions a d) (hsS : PosDuty Q RC At off ρ n step) :
    GeneralFormalCircuit.Soundness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G n name off check step) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [stepMainM, chainOf, keyOf]
  obtain ⟨hb, hg, h0, h1, h2, hck, hst⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨hen, Or.inr (hcA _ _), Or.inr (hsA _ _), fun hne => ?_⟩
  have he1 : input_en = 1 := hen.resolve_left hne
  rw [he1, one_mul] at h0 h1 h2
  have GG := hg he1
  have hle' := hle _ _ GG
  simp only at hle'
  have hv0 : input_k.val ≠ 0 := fun h => by
    rw [(ZMod.val_eq_zero _).mp h, zero_mul, zero_sub] at h0; simp at h0
  have hcast : ∀ m : ℕ, input_k.val = m → input_k = ((m : ℕ) : F P) := fun m h => by
    rw [← h, ZMod.natCast_zmod_val]
  have hv1 : input_k.val ≠ n + 1 := fun h => by
    rw [hcast _ h, sub_self, zero_mul, zero_sub] at h1; simp at h1
  have hv2 : input_k.val ≠ n + 2 := fun h => by
    rw [hcast _ h, sub_self, zero_mul, zero_sub] at h2; simp at h2
  obtain ⟨j, hj⟩ : ∃ j, input_k.val = j + 1 := ⟨input_k.val - 1, by omega⟩
  have hjn : j < n := by omega
  have hat := hcS _ _ _ (hck (hcA _ _)) he1
  simp only at hat
  rw [key_val off input_k (by omega) (by omega)] at hat
  have hs := stepOK_of_posDuty hsS _ _ _ (hst (hsA _ _)) he1 hat
  simp only [hj] at hs
  rw [hcast _ hj] at GG ⊢
  rw [hstate _ j _ _ (by omega)] at GG
  rw [show ((j + 1 : ℕ) : F P) + 1 = ((j + 1 + 1 : ℕ) : F P) by push_cast; ring,
    hstate _ (j + 1) _ _ (by omega)]
  exact reachR_step R cuts sb Start i RC ρ n _ (j + 1) _ _ (by omega) (by omega)
    (by rw [Nat.add_sub_cancel]; exact hmono j hjn) (by rw [Nat.add_sub_cancel]; exact GG) hs

/-- **Row soundness (spec `RowSoundStmt`)**, in progress form and with `hle` (the guarantee rejects
counters past `n + 2`; `le_of_guar`, `le_of_guarR`, `pubGuar_le`): without it the step row cannot
rule out `k > n + 2`. -/
def RowSoundStmt : Prop :=
  ∀ (_ : n + 2 < P) (_ : off + n < P)
    (_ : ∀ (c : ChunkPub nP nO (F P)) (j : ℕ) (d : Digest32 (F P)) (x : C (F P)), j ≤ n →
      (G c ⟨((j + 1 : ℕ) : F P), d, x⟩ ↔ ReachR R cuts sb Start i RC ρ c j x))
    (_ : ∀ (c : ChunkPub nP nO (F P)) (m : Msg C (F P)), G c m → m.k.val ≤ n + 2)
    (_ : ProgMono cuts i ρ n)
    (At : ℕ → Vector (F P) q → Prop)
    (_ : ∀ a d, check.Assumptions a d) (_ : ∀ a o d, check.Spec a o d → a.en = 1 → At a.pos.val a.aux)
    (_ : ∀ a d, step.Assumptions a d) (_ : PosDuty Q RC At off ρ n step),
    GeneralFormalCircuit.Soundness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G n name off check step) (fun _ _ => True) (fun _ _ _ => True)

theorem rowSound : RowSoundStmt G n name off check step R cuts sb Start i RC ρ :=
  fun hP hpos hstate hle hmono At hcA hcS hsA hsS =>
    rowSoundness G n name off check step R cuts sb Start i RC ρ hP hpos hstate hle hmono At hcA hcS hsA hsS

end Stmt

/-- What an honest row of one shape needs: the check's and the step's prover assumptions, and
padding (`en = 0`; anything that meets the step's own ungated constraints) or a real state
(`1 ≤ k ≤ n`, its guarantee). -/
def StepHonestM (r : StepA C H q (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  check.ProverAssumptions ⟨r.en, ((off : ℕ) : F P) + (r.k - 1), r.aux⟩ data hint ∧
  step.ProverAssumptions r data hint ∧
  (r.en = 0 ∨ (r.en = 1 ∧ 1 ≤ r.k.val ∧ r.k.val ≤ n ∧
    G (data.getPublicInput (ChunkPub nP nO)) ⟨r.k, Vector.replicate 32 0, r.x⟩))

/-- **Row completeness** (as `ChunkVm.stepCompleteness`). -/
theorem rowCompleteness (hP : n + 2 < P) :
    GeneralFormalCircuit.Completeness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G n name off check step)
      (StepHonestM G n off check step) (fun _ _ _ => True) := by
  circuit_proof_start [stepMainM, chainOf, keyOf, StepHonestM]
  obtain ⟨hca, hpa, hcase⟩ := h_assumptions
  obtain ⟨e0, e1, e2, -⟩ := h_env
  rw [eval_zeroD]
  rcases hcase with h0 | ⟨h1, hk1, hkn, hG⟩
  · subst h0
    simp [hpa, hca]
  · subst h1
    have hk0 : input_k ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hk1; omega
    have hne : ∀ m : ℕ, n < m → m < P → input_k - ((m : ℕ) : F P) ≠ 0 := fun m hm hmP h => by
      rw [sub_eq_zero] at h
      rw [h, ZMod.val_cast_of_lt hmP] at hkn
      omega
    have hk1' := hne (n + 1) (by omega) (by omega)
    have hk2' := hne (n + 2) (by omega) hP
    refine ⟨by ring, fun _ => hG, ?_, ?_, ?_, hca, hpa⟩
    · rw [e0, if_neg hk0, mul_inv_cancel₀ hk0]; ring
    · rw [e1, if_neg hk1', mul_inv_cancel₀ hk1']; ring
    · rw [e2, if_neg hk2', mul_inv_cancel₀ hk2']; ring

/-- **Row completeness (spec `RowCompleteStmt`).** -/
def RowCompleteStmt : Prop :=
  n + 2 < P →
    GeneralFormalCircuit.Completeness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G n name off check step)
      (StepHonestM G n off check step) (fun _ _ _ => True)

theorem rowComplete : RowCompleteStmt G n name off check step :=
  rowCompleteness G n name off check step

end Rows

/-! ## 7. The step tables and the VM -/

section Tables

variable {nP nO : ℕ} {C : TypeMap} [ProvableType C] (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop)
  (n : ℕ) (name : String) (off : ℕ) {H : TypeMap} [ProvableType H] {q : ℕ}
  (check : GeneralFormalCircuit (F P) (PosA q) unit) (step : GeneralFormalCircuit (F P) (StepA C H q) C)

/-- **The step row of one shape as a VM table circuit**, named `name ++ ":step:" ++ tag`: its only
interactions on the chain are its pull and its push (`hcN`, `hsN`: the check and the step use no
channel named `name`). -/
def stepRowM (tag : String)
    (hsound : GeneralFormalCircuit.Soundness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G n name off check step) (fun _ _ => True) (fun _ _ _ => True))
    (hP : n + 2 < P)
    (hcN : ∀ off' a, ∀ ia ∈ FlatOperation.interactions (check.toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name)
    (hsN : ∀ off' a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (StepA C H q) unit where
  name := name ++ ":step:" ++ tag
  main := stepMainM G n name off check step
  elaborated := stepElaboratedM G n name off check step
  exposedChannels r i₀ :=
    expose (chainOf G name)
      [pulledIf r.en ⟨r.k, zeroD, r.x⟩,
        pushedIf r.en ⟨r.k + 1, zeroD,
          step.output r (i₀ + 1 + 1 + 1 + check.localLength ⟨r.en, keyOf off r.k, r.aux⟩)⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, stepMainM, chainOf]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hcN _ _ ia h (by rw [he]; rfl)]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hsN _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions := StepHonestM G n off check step
  channelsWithRequirements := (chainOf G name).toRaw ::
    (check.channelsWithRequirements ++ step.channelsWithRequirements)
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, stepMainM, chainOf]
    try simp [List.subset_def]
  soundness := hsound
  completeness := rowCompleteness G n name off check step hP

/-- **The step table of one shape**: one row per state message whose position the plan gives this
shape (`route`, prover side), its constant cells from the plan (`auxCells`). -/
def stepCompM (row : GeneralFormalCircuit (F P) (StepA C H q) unit) (hrow : ∀ a d, row.Assumptions a d)
    (route : Expression (F P) → Witgen.BExpr (F P)) (auxCells : Expression (F P) → Vector (Cell (F P)) q)
    (hint : Var (Msg C) (F P) → H (Cell (F P))) (pad : StepA C H q (F P)) : Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := chainOf G name
    guard m := .and (.and (.not (m.k =? 0)) (.and (.not (m.k =? ((n + 1 : ℕ) : F P)))
      (.not (m.k =? ((n + 2 : ℕ) : F P))))) (route (keyOf off m.k))
    input m := pure ⟨1, m.k, cellsOf m.x, hint m, auxCells (keyOf off m.k)⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

/-- Every step table meets `VmTables.tables_channel` (one lemma for all shapes). -/
theorem stepCompM_ok (tag : String)
    (hsound : GeneralFormalCircuit.Soundness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G n name off check step) (fun _ _ => True) (fun _ _ _ => True))
    (hP : n + 2 < P)
    (hcN : ∀ off' a, ∀ ia ∈ FlatOperation.interactions (check.toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name)
    (hsN : ∀ off' a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name)
    (route : Expression (F P) → Witgen.BExpr (F P)) (auxCells : Expression (F P) → Vector (Cell (F P)) q)
    (hint : Var (Msg C) (F P) → H (Cell (F P))) (pad : StepA C H q (F P)) :
    ChainOK (chainOf G name) (stepCompM G n name off
      (stepRowM G n name off check step tag hsound hP hcN hsN) (fun _ _ => trivial) route auxCells hint pad) := by
  simp [ChainOK, circuit_norm, stepCompM, stepRowM, stepMainM, sub_eq_zero]
  try exact fun _ h _ _ _ => h

/-- The step row's guarantees: the chain, or its check's, or its step's. -/
theorem stepRowM_guar (tag : String)
    (hsound : GeneralFormalCircuit.Soundness (Input := StepA C H q) (Output := unit) (F P)
      (stepMainM G n name off check step) (fun _ _ => True) (fun _ _ _ => True))
    (hP : n + 2 < P)
    (hcN : ∀ off' a, ∀ ia ∈ FlatOperation.interactions (check.toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name)
    (hsN : ∀ off' a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name) (ch : RawChannel (F P))
    (h : ch ∈ (stepRowM G n name off check step tag hsound hP hcN hsN).channelsWithGuarantees) :
    ch = (chainOf G name).toRaw ∨ ch ∈ check.channelsWithGuarantees ∨ ch ∈ step.channelsWithGuarantees := by
  simp only [stepRowM, stepElaboratedM, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  try tauto

end Tables

section VM

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}

/-- **The list-generic VM builder**: chain `chainOf E.G name`, tables `[entry] ++ steps ++ [exit]`
(any list of step tables, each `ChainOK`), the ends' verifier. -/
def vmL (E : Ends nP nO R cuts sb Start Finish i C RC ρ n name) (steps : List (Component (F P)))
    (hsteps : ∀ t ∈ steps, ChainOK (chainOf E.G name) t)
    (hnames : (([E.entryC] ++ steps ++ [E.exitC]).map (·.circuit.name)).Nodup) :
    VmTables (F P) (ChunkPub nP nO) where
  channel := chainOf E.G name
  tables := [E.entryC] ++ steps ++ [E.exitC]
  unique_names := hnames
  verifier := E.verifier
  tables_channel := by
    rw [List.forall_iff_forall_mem]
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | ht) | rfl
    · exact E.entryOK
    · exact hsteps t ht
    · exact E.exitOK
  verifier_channel := E.verChan
  verifier_requirements := E.verReq

/-- **Ensemble soundness from the ends**: any sound VM ensemble whose verifier is the ends'
verifier, with assumption-free components, gives `ChunkSpecR` for chunk `i`. All the shapes'
soundness is in building the VM (`rowSoundness`). -/
theorem soundness_of_ends (E : Ends nP nO R cuts sb Start Finish i C RC ρ n name)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = E.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i) :=
  (ens.toFormal (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i)
    (fun _ _ _ => hA) (fun witness _ hs => by
      simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hs
      rw [show ens.ensemble.verifier = E.verifier from hv] at hs
      exact E.verSpec _ _ hs)).soundness

end VM

/-! ## 8. The multi-shape kind: what a lane fills in -/

/-- **A multi-shape chunk kind** with `m` shapes and `q` plan constants per row; `ρ` is the
progress (rows done → sequence position). -/
structure MKind (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (C : TypeMap) [ProvableType C] (RC : C (F P) → Q.σ → Prop) (ρ : ℕ → ℕ) (n : ℕ) (name : String)
    (m q : ℕ) where
  /-- the chain guarantee, entry, exit, verifier (plain, progress-form or public-view) -/
  ends : Ends nP nO R cuts sb Start Finish i C RC ρ n name
  mono : ProgMono cuts i ρ n
  /-- the plan check (`PlanCheck.free`, or `PlanCheck.table` on the chunk's slice, `lo := off`) -/
  check : PlanCheck m q
  /-- the chunk's first global plan index (a circuit constant) -/
  off : ℕ
  hP : n + 2 < P
  hpos : off + n < P
  /-- per shape: hint cells, table-name tag, step circuit, duty, channel freshness, hints, padding -/
  H : Fin m → TypeMap
  [iH : ∀ s, ProvableType (H s)]
  tag : Fin m → String
  hnames : (ends.entryC.circuit.name :: (List.ofFn fun s => name ++ ":step:" ++ tag s) ++
    [ends.exitC.circuit.name]).Nodup
  step : (s : Fin m) → GeneralFormalCircuit (F P) (StepA C (H s) q) C
  stepA : ∀ s a d, (step s).Assumptions a d
  stepS : ∀ s, PosDuty Q RC (check.At s) off ρ n (step s)
  stepN : ∀ s off' a, ∀ ia ∈ FlatOperation.interactions ((step s).toSubcircuit off' a).ops.toFlat,
    ia.channel.name ≠ name
  checkN : ∀ s off' a,
    ∀ ia ∈ FlatOperation.interactions ((check.circ s).toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name
  stepHint : (s : Fin m) → Var (Msg C) (F P) → H s (Cell (F P))
  stepPad : (s : Fin m) → StepA C (H s) q (F P)

attribute [instance] MKind.iH

namespace MKind

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}
  {m q : ℕ} (K : MKind nP nO R cuts sb Start Finish i C RC ρ n name m q)

/-- Shape `s`'s row soundness (`rowSoundness` at the kind). -/
theorem rowSound (s : Fin m) :
    GeneralFormalCircuit.Soundness (Input := StepA C (K.H s) q) (Output := unit) (F P)
      (stepMainM K.ends.G n name K.off (K.check.circ s) (K.step s)) (fun _ _ => True) (fun _ _ _ => True) :=
  rowSoundness K.ends.G n name K.off (K.check.circ s) (K.step s) R cuts sb Start i RC ρ K.hP K.hpos
    K.ends.hstate K.ends.hle K.mono (K.check.At s) (K.check.assume s) (K.check.sound s) (K.stepA s)
    (K.stepS s)

/-- Shape `s`'s row. -/
def row (s : Fin m) : GeneralFormalCircuit (F P) (StepA C (K.H s) q) unit :=
  stepRowM K.ends.G n name K.off (K.check.circ s) (K.step s) (K.tag s) (K.rowSound s) K.hP
    (K.checkN s) (K.stepN s)

/-- Shape `s`'s table. -/
def stepC (s : Fin m) : Component (F P) :=
  stepCompM K.ends.G n name K.off (K.row s) (fun _ _ => trivial) (K.check.route s) K.check.auxCells
    (K.stepHint s) (K.stepPad s)

theorem stepC_ok (s : Fin m) : ChainOK (chainOf K.ends.G name) (K.stepC s) :=
  stepCompM_ok K.ends.G n name K.off (K.check.circ s) (K.step s) (K.tag s) (K.rowSound s) K.hP
    (K.checkN s) (K.stepN s) _ _ _ _

theorem names_eq : ([K.ends.entryC] ++ List.ofFn K.stepC ++ [K.ends.exitC]).map (·.circuit.name) =
    K.ends.entryC.circuit.name :: (List.ofFn fun s => name ++ ":step:" ++ K.tag s) ++
      [K.ends.exitC.circuit.name] := by
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, List.singleton_append]
  rfl

/-- **The multi-shape kind's VM**: `[entry] ++ List.ofFn (shape tables) ++ [exit]`. -/
def vm : VmTables (F P) (ChunkPub nP nO) :=
  vmL K.ends (List.ofFn K.stepC)
    (fun t ht => by
      rw [List.mem_ofFn] at ht
      obtain ⟨s, rfl⟩ := ht
      exact K.stepC_ok s)
    (by rw [K.names_eq]; exact K.hnames)

theorem vm_tables : K.vm.tables = [K.ends.entryC] ++ List.ofFn K.stepC ++ [K.ends.exitC] := rfl

theorem vm_verifier : K.vm.verifier = K.ends.verifier := rfl

/-- The VM's tables need no assumptions (review change 3: the trivial `hA` facts). -/
theorem vm_assumptions : ∀ t ∈ K.vm.tables, ∀ input data, t.Assumptions input data := by
  intro t ht
  rw [vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · exact K.ends.entryA
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    exact fun _ _ => trivial
  · exact K.ends.exitA

/-- Shape `s`'s table's guarantees: the chain, its check's, its step's. -/
theorem stepC_guar (s : Fin m) (ch : RawChannel (F P))
    (h : ch ∈ (K.stepC s).circuit.channelsWithGuarantees) :
    ch = (chainOf K.ends.G name).toRaw ∨ ch ∈ (K.check.circ s).channelsWithGuarantees ∨
      ch ∈ (K.step s).channelsWithGuarantees :=
  stepRowM_guar K.ends.G n name K.off (K.check.circ s) (K.step s) (K.tag s) (K.rowSound s) K.hP
    (K.checkN s) (K.stepN s) ch h

/-- Shape `s`'s table's requirements: the chain, its check's, its step's. -/
theorem stepC_req (s : Fin m) (ch : RawChannel (F P))
    (h : ch ∈ (K.stepC s).circuit.channelsWithRequirements) :
    ch = (chainOf K.ends.G name).toRaw ∨ ch ∈ (K.check.circ s).channelsWithRequirements ∨
      ch ∈ (K.step s).channelsWithRequirements := by
  have h' : ch ∈ (chainOf K.ends.G name).toRaw ::
      ((K.check.circ s).channelsWithRequirements ++ (K.step s).channelsWithRequirements) := h
  rcases List.mem_cons.mp h' with h' | h'
  · exact Or.inl h'
  · exact Or.inr (List.mem_append.mp h')

/-- **Ensemble soundness** of a multi-shape kind (either variant of the ends). -/
theorem soundness {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = K.vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i) :=
  soundness_of_ends K.ends ens hv hA

end MKind

/-- **The VM (spec `VmStmt`, with review change 3's assumption facts).** -/
def VmStmt {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}
    {m q : ℕ} (K : MKind nP nO R cuts sb Start Finish i C RC ρ n name m q) : Prop :=
  ∃ vm : VmTables (F P) (ChunkPub nP nO),
    vm.channel.name = name ∧
    vm.tables.map (·.circuit.name) = K.ends.entryC.circuit.name ::
      (List.ofFn fun s => name ++ ":step:" ++ K.tag s) ++ [K.ends.exitC.circuit.name] ∧
    vm.verifier = K.ends.verifier ∧
    ∀ t ∈ vm.tables, ∀ input data, t.Assumptions input data

theorem vmStmt {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}
    {m q : ℕ} (K : MKind nP nO R cuts sb Start Finish i C RC ρ n name m q) : VmStmt K :=
  ⟨K.vm, rfl, K.names_eq, rfl, K.vm_assumptions⟩

/-! ## 9. The one-shape embedding -/

section Embed

variable {C H : TypeMap} [ProvableType C] [ProvableType H] {q : ℕ}

def liftMain (step : GeneralFormalCircuit (F P) (KX C H) C) (r : Var (StepA C H q) (F P)) :
    Circuit (F P) (Var C (F P)) :=
  step ⟨r.k, r.x, r.h⟩

instance liftElaborated (step : GeneralFormalCircuit (F P) (KX C H) C) :
    ElaboratedCircuit (F P) (StepA C H q) C (liftMain (q := q) step) := by
  elaborate_circuit

/-- **A one-shape step, lifted**: the `Kind`'s step on `(k, x, h)`, ignoring `en` and `aux`. -/
def liftKX (step : GeneralFormalCircuit (F P) (KX C H) C) : GeneralFormalCircuit (F P) (StepA C H q) C where
  main := liftMain step
  elaborated := liftElaborated step
  Assumptions r d := step.Assumptions ⟨r.k, r.x, r.h⟩ d
  Spec r o d := step.Spec ⟨r.k, r.x, r.h⟩ o d
  ProverAssumptions r d hint := step.ProverAssumptions ⟨r.k, r.x, r.h⟩ d hint
  ProverSpec r o hint := step.ProverSpec ⟨r.k, r.x, r.h⟩ o hint
  channelsWithRequirements := step.channelsWithRequirements
  soundness := by
    circuit_proof_start [liftMain]
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩
  completeness := by
    circuit_proof_start [liftMain]
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

/-- The lifted step's interactions are the step's. -/
theorem liftKX_N (step : GeneralFormalCircuit (F P) (KX C H) C) (name : String)
    (h : ∀ off a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    ∀ off a, ∀ ia ∈ FlatOperation.interactions ((liftKX (q := q) step).toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name := by
  intro off a ia hia
  apply h off ⟨a.k, a.x, a.h⟩ ia
  simpa [liftKX, liftMain, GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat, circuit_norm,
    Operations.toFlat] using hia

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {RC : C (F P) → Q.σ → Prop} {w n : ℕ} {name : String}

/-- **A one-shape kind on any linear-progress ends** (`m = 1`, the free check, `off = 0`): the ends
(plain or public-view), the old `KX` step lifted, its `StepOK` duty. -/
def oneShape (E : Ends nP nO R cuts sb Start Finish i C RC (linP cuts i w) n name)
    (step : GeneralFormalCircuit (F P) (KX C H) C) (hP : n + 2 < P)
    (stepA : ∀ a d, step.Assumptions a d)
    (stepS : ∀ a o d, step.Spec a o d → StepOK cuts i RC w n a.k.val a.x o)
    (hN : ∀ off' a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name)
    (hnames : (E.entryC.circuit.name :: (List.ofFn fun _ : Fin 1 => name ++ ":step:" ++ "") ++
      [E.exitC.circuit.name]).Nodup)
    (stepHint : Var (Msg C) (F P) → H (Cell (F P))) (stepPad : StepIn C H (F P)) :
    MKind nP nO R cuts sb Start Finish i C RC (linP cuts i w) n name 1 0 where
  ends := E
  mono := linP_mono cuts i n w
  check := PlanCheck.free 1
  off := 0
  hP := hP
  hpos := by omega
  H _ := H
  tag _ := ""
  hnames := hnames
  step _ := liftKX step
  stepA _ a d := stepA ⟨a.k, a.x, a.h⟩ d
  stepS _ := posDuty_of_stepOK cuts i w fun a o d hs => stepS ⟨a.k, a.x, a.h⟩ o d hs
  stepN _ := liftKX_N step name hN
  checkN _ := name_ok noCheck name (by
    intro ch hch
    simp only [noCheck, noElaborated, circuit_norm] at hch
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hch
    try unfold ElaboratedCircuit.channelsWithGuarantees at hch
    try dsimp only at hch
    try simp [circuit_norm] at hch)
  stepHint _ := stepHint
  stepPad _ := ⟨stepPad.en, stepPad.k, stepPad.x, stepPad.h, #v[]⟩

theorem ofKind_names (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    ((Ends.ofKind K).entryC.circuit.name :: (List.ofFn fun _ : Fin 1 => name ++ ":step:" ++ "") ++
      [(Ends.ofKind K).exitC.circuit.name]).Nodup := by
  show [name ++ ":entry", name ++ ":step:" ++ "", name ++ ":exit"].Nodup
  simp

/-- **The plain one-shape `Kind` as an `MKind`** (no new hypotheses). -/
def ofKind (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    MKind nP nO R cuts sb Start Finish i C RC (linP cuts i w) n name 1 0 :=
  oneShape (Ends.ofKind K) K.step K.hP K.stepA K.stepS K.stepN (ofKind_names K) K.stepHint K.stepPad

/-- The embedding keeps the step: shape 0's step is the `Kind`'s, on `(k, x, h)`. -/
theorem ofKind_step (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    ((ofKind K).step 0).Spec = fun r o d => K.step.Spec ⟨r.k, r.x, r.h⟩ o d := rfl

/-- The embedding keeps the verifier, so `MKind.soundness` at `ofKind K` is `Kind.soundness`. -/
theorem ofKind_verifier (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    (ofKind K).vm.verifier = K.vm.verifier := rfl

/-- The embedding's chain is the `Kind`'s chain. -/
theorem ofKind_chain (K : Kind nP nO R cuts sb Start Finish i C RC w n name) :
    chainOf (ofKind K).ends.G name = chain nP nO R cuts sb Start Finish i RC w n name := rfl

theorem ofPubKind_names {FinZ : C (F P) → R.Cells (F P) → Prop}
    (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    ((Ends.ofPubKind K).entryC.circuit.name :: (List.ofFn fun _ : Fin 1 => name ++ ":step:" ++ "") ++
      [(Ends.ofPubKind K).exitC.circuit.name]).Nodup := by
  show [name ++ ":entry", name ++ ":step:" ++ "", name ++ ":exit"].Nodup
  simp

/-- **The one-shape public-view `ChunkVmPub.Kind` as an `MKind`** (no new hypotheses). -/
def ofPubKind {FinZ : C (F P) → R.Cells (F P) → Prop}
    (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    MKind nP nO R cuts sb Start Finish i C RC (linP cuts i w) n name 1 0 :=
  oneShape (Ends.ofPubKind K) K.step K.hP K.stepA K.stepS K.stepN (ofPubKind_names K) K.stepHint
    K.stepPad

theorem ofPubKind_step {FinZ : C (F P) → R.Cells (F P) → Prop}
    (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    ((ofPubKind K).step 0).Spec = fun r o d => K.step.Spec ⟨r.k, r.x, r.h⟩ o d := rfl

/-- The embedding keeps the verifier, so `MKind.soundness` at `ofPubKind K` is
`ChunkVmPub.Kind.soundness`. -/
theorem ofPubKind_verifier {FinZ : C (F P) → R.Cells (F P) → Prop}
    (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    (ofPubKind K).vm.verifier = K.vm.verifier := rfl

/-- The embedding's chain is the `ChunkVmPub.Kind`'s chain. -/
theorem ofPubKind_chain {FinZ : C (F P) → R.Cells (F P) → Prop}
    (K : ChunkVmPub.Kind nP nO R cuts sb Start Finish i C RC FinZ w n name) :
    chainOf (ofPubKind K).ends.G name = ChunkVmPub.chain nP nO R cuts sb Start FinZ i RC w n name := rfl

end Embed

/-! ## 10. Schedule facts, decidable on the stored plan -/

/-- The cost (compressions) of plan rows `[a, b)`, an entry `(s, aux)` costing `cost s aux`. -/
def planCost {m q : ℕ} (cost : Fin m → Vector ℕ q → ℕ) (plan : List (PlanE m q)) (a b : ℕ) : ℕ :=
  (((plan.drop a).take (b - a)).map fun e => cost e.1 e.2).sum

/-- Rows of shape `s` in `[a, b)`: the height of shape `s`'s table before padding. -/
def planCount {m q : ℕ} (plan : List (PlanE m q)) (s : Fin m) (a b : ℕ) : ℕ :=
  ((plan.drop a).take (b - a)).countP fun e => decide (e.1 = s)

/-- **A chunk fits the cap** (`cap` a parameter, never a literal in a theorem): the cost of its plan
rows `[lo, hi)` plus its two cut digests and blobs (`ends`) is at most `cap`. -/
def ChunkFitsR {m q : ℕ} (cost : Fin m → Vector ℕ q → ℕ) (plan : List (PlanE m q))
    (lo hi ends cap : ℕ) : Prop :=
  planCost cost plan lo hi + ends ≤ cap

instance {m q : ℕ} (cost : Fin m → Vector ℕ q → ℕ) (plan : List (PlanE m q)) (lo hi ends cap : ℕ) :
    Decidable (ChunkFitsR cost plan lo hi ends cap) := by
  unfold ChunkFitsR
  infer_instance

/-- The position-keyed form (each row one position): the chunk's rows are its cut range. -/
def ChunkFits {m q : ℕ} {Q : SeqSpec} {N : ℕ} (cuts : Cuts Q N) (i : Fin N)
    (cost : Fin m → Vector ℕ q → ℕ) (plan : List (PlanE m q)) (ends cap : ℕ) : Prop :=
  ChunkFitsR cost plan (cuts.pos i.val) (cuts.pos (i.val + 1)) ends cap

instance {m q : ℕ} {Q : SeqSpec} {N : ℕ} (cuts : Cuts Q N) (i : Fin N)
    (cost : Fin m → Vector ℕ q → ℕ) (plan : List (PlanE m q)) (ends cap : ℕ) :
    Decidable (ChunkFits cuts i cost plan ends cap) := by
  unfold ChunkFits
  infer_instance

/-- `planCost` by `decide` on a stored plan with per-shape costs (a toy: shapes cost 3 and 5). -/
example : planCost (fun (s : Fin 2) (_ : Vector ℕ 0) => [3, 5].getD s.val 0)
    [(0, #v[]), (1, #v[]), (1, #v[]), (0, #v[])] 1 4 = 13 := by decide

/-- **No cut inside a run** (K12's BAT / behind-batch runs of `BX` rows, accumulator in `C`): no
chunk boundary (global row index `rowCut j`, `j ≤ N`) falls on a row the lane flags as inside a
run (`inner`). A schedule fact on the stored plan, by `decide`; soundness does not need it (a cut
inside a run would only need the accumulator in the cut cells). -/
def RunSafe {α : Type} (inner : α → Bool) (plan : List α) (rowCut : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ j : Fin (N + 1), (plan[rowCut j.val]?).all (fun e => !inner e) = true

instance {α : Type} (inner : α → Bool) (plan : List α) (rowCut : ℕ → ℕ) (N : ℕ) :
    Decidable (RunSafe inner plan rowCut N) := by
  unfold RunSafe
  infer_instance

example : RunSafe (fun b : Bool => b) [false, true, true, false] (fun j => if j = 0 then 0 else 3) 1 := by
  decide

end FlashVerify.Pilot.ChunkVmM
