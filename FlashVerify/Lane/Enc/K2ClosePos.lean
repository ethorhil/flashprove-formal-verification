import FlashVerify.Lane.Enc.K2ChunkCloseCirc

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT3: the close's positions and columns (`PosSet` and the column ties)

The close row (`K2ChunkCloseCirc`) reads `cnt` opened positions (the logged rows, then the fused
ones: `h.lg.cols.append h.rest`), each with one position cell per opened group (`Slot.off`), and the
LOC round's `np` drawn positions (`h.q.poss`). `Block.step`'s column test (`ColsOk`) and the ties
`hc`, `ho`, `hw`, `hx` (`K2ChunkCloseCirc.Ties`) need: the position cells of every group, read down
the rows, are `Fmt.listOf` of the drawn positions.

**Q5 (channel or quadratic).** A chunk kind's tables enter the ensemble by CLean's `addVm`
(`vendor/clean/Clean/Air/Vm.lean`, `SoundEnsemble.addVm`): a VM table's guarantee channels must be
the chain or *finished* base channels, its requirement channels the chain or *unfinished* ones. So
the close cannot both push and pull one channel: no channel balanced inside one chunk.
`slotChannelOf` works in MerkleGrid because the grid is a separate base table, ordered before its
readers. So `PosSet` is the quadratic form, as a product chain (no selector bits):

* `MemOK` (one chain per column cell, inlined in `posMain`): hint cells `t` with `t₀ = c − p₀`, `t_{j+1} = t_j·(c − p_{j+1})`,
  `t_n = 0`; sound: `c` is one of the `p` (`mem_of_memOK`; a field has no zero divisors).
* `Inc.circuit` (`GeneralFormalCircuit`): witness `d = b − a − 1`, `rangeCheck 32 d`; sound:
  `a < 2^32 → a < b` (as `Rows.Lt` less its range check on `a`; the bound on `a` comes from
  membership and the drawn positions' bound, `hfit`).
* `PosSet.circuit n m`: `n + 1` column cells `col`, `n + 1` drawn cells `poss`, hint products `t`,
  and `m` copies `cp` (the other groups' position cells), each copy equal to `col`.
  Value law `cols_eq_listOf`: where the drawn positions are below `2^32`, the column (as numbers) is
  `Fmt.listOf` of them (increasing, the same set; `n + 1` cells on both sides).
* Cells (K2: 219 positions, 3 groups): products `219·219 = 47,961` hint cells, steps
  `218·(1 + 32) = 7,194` cells; copies add no cells (`2·219` equalities).

**Q6 (`Loc.Rep`'s row).** The rounds cells (`K2ChunkRounds.RoundsC`) hold only the drawn positions
`poss` (one cell each), no LOC row words. So `row := rowOf poss` (`UInt64.ofNat` of each position),
and the LOC word cells are wired to `⟨poss j, 0⟩`; `rowOf_poss` gives `Rep.poss` from
`poss < 2^logN` (`hfit`), `word_rowOf` gives `Rep.words`.

**Column ties** (§3–§5): `colsOk_of` (`hcols`), `hc_of` (`hc`), `flat_eq` / `ho_of` (`ho`, with
`left = []`), `hw_of` (`hw`), `hx_of` (`hx`). Their premises, by class:
(a) the `PosSet` spec (circuit); (b) the drawn positions below `2^logN` (`hfit`, carried by the
rounds row's guard, K2-CT2) and the logged limbs below `2^32` (`LogBound`, K2-Cf); (b/c) the read
trees and their keys/widths/offsets equal the plan's (`treesOf … = ts`, `hkey`, `hW`, `hidx`: plan
constants or π cells, K2-CT1/CT4). No honest-run lemma is used.
-/

namespace FlashVerify.Lane.Enc.K2ClosePos

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Lane.Enc.K2ChunkSeq
open OnBytes
open FlashVerify.Transcript.Positions (pow_lt_P)
open FlashVerify.Lane.Enc.Rows (LtIn lt_math lt_complete_math)
open VerifiableInference.Desc.First.K2 (P2 rounds flat)

theorem P_big : (2 : ℕ) ^ 64 - 2 ^ 32 + 1 = P := by
  have := FlashVerify.Draw.P_eq
  exact this.symm

/-! ## 1. Membership by a product chain -/

/-- One cell `c`, the drawn cells `poss`, the chain's hint cells `t`. -/
structure MemIn (n : ℕ) (F : Type) where
  c : F
  poss : Vector F (n + 1)
  t : Vector F (n + 1)

/-- A column cell's product chain: `t₀ = c − p₀`, `t_{j+1} = t_j·(c − p_{j+1})`, `t_n = 0`. -/
def MemOK {n : ℕ} (x : MemIn n (F P)) : Prop :=
  x.t[0] = x.c - x.poss[0] ∧ (∀ j : Fin n, x.t[j.val + 1] = x.t[j.val] * (x.c - x.poss[j.val + 1])) ∧
    x.t[n] = 0

/-- **Sound**: the chain ends in 0 only if `c` is one of the drawn cells. -/
theorem mem_of_memOK {n : ℕ} {x : MemIn n (F P)} (h : MemOK x) : ∃ j : Fin (n + 1), x.c = x.poss[j] := by
  obtain ⟨h0, hs, hn⟩ := h
  by_contra hne
  push Not at hne
  have key : ∀ j (hj : j < n + 1), x.t[j] ≠ 0 := by
    intro j
    induction j with
    | zero => intro _; rw [h0]; exact sub_ne_zero.2 (hne 0)
    | succ j ih =>
      intro hj
      rw [hs ⟨j, by omega⟩]
      exact mul_ne_zero (ih (by omega)) (sub_ne_zero.2 (hne ⟨j + 1, hj⟩))
  exact key n (by omega) hn

/-- The honest chain: the products of `c − p_i`. -/
def memT {n : ℕ} (c : F P) (poss : Vector (F P) (n + 1)) : Vector (F P) (n + 1) :=
  Vector.ofFn fun j => ∏ i ∈ Finset.range (j.val + 1), (if h : i < n + 1 then c - poss[i] else 1)

/-- **Complete**: where `c` is one of the drawn cells, the honest chain meets the spec. -/
theorem memOK_of_mem {n : ℕ} {c : F P} {poss : Vector (F P) (n + 1)} (h : ∃ j : Fin (n + 1), c = poss[j]) :
    MemOK ⟨c, poss, memT c poss⟩ := by
  obtain ⟨j, hj⟩ := h
  refine ⟨?_, fun k => ?_, ?_⟩
  · simp [memT]
  · simp only [memT, Vector.getElem_ofFn]
    rw [Finset.prod_range_succ (n := k.val + 1), dif_pos (by omega)]
  · simp only [memT, Vector.getElem_ofFn]
    refine Finset.prod_eq_zero (i := j.val) (Finset.mem_range.2 (by omega)) ?_
    rw [dif_pos j.isLt, hj]
    simp

/-! ## 2. A step up and the `PosSet` row -/

/-- `a < b` where `a < 2^32`: witness `d = b − a − 1`, range-check `d` (32 bits). -/
def incMain (x : Var LtIn (F P)) : Circuit (F P) Unit := do
  let d : Expression (F P) ← witness (Witgen.FExpr.expr (x.b - x.a - 1) : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) d
  assertZero (x.b - x.a - 1 - d)

instance incElaborated : ElaboratedCircuit (F P) LtIn unit incMain := by
  elaborate_circuit

/-- The spec: a 32-bit `a` is below `b`. -/
def IncSpec (x : LtIn (F P)) : Prop := x.a.val < 2 ^ 32 → x.a.val < x.b.val

/-- What the honest prover owes: `a < b ≤ 2^32`. -/
def IncReq (x : LtIn (F P)) : Prop := x.a.val < x.b.val ∧ x.b.val ≤ 2 ^ 32

theorem inc_soundness :
    GeneralFormalCircuit.Soundness (Input := LtIn) (Output := unit) (F P) incMain (fun _ _ => True)
      (fun x _ _ => IncSpec x) := by
  circuit_proof_start [incMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨hd, h⟩ := h_holds
  exact fun ha => lt_math ha hd h

theorem inc_completeness :
    GeneralFormalCircuit.Completeness (Input := LtIn) (Output := unit) (F P) incMain
      (fun x _ _ => IncReq x) (fun x _ _ => IncSpec x) := by
  circuit_proof_start [incMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨hab, hb⟩ := h_assumptions
  rw [h_env]
  exact ⟨⟨lt_complete_math hab hb, by ring⟩, fun _ => hab⟩

/-- **A step up** (33 cells). -/
def Inc.circuit : GeneralFormalCircuit (F P) LtIn unit where
  main := incMain
  elaborated := incElaborated
  Assumptions _ _ := True
  Spec x _ _ := IncSpec x
  ProverAssumptions x _ _ := IncReq x
  ProverSpec x _ _ := IncSpec x
  soundness := inc_soundness
  completeness := inc_completeness

/-- The `PosSet` cells, sized by `N` (`deriving ProvableStruct` cannot take a field size `n + 1`,
see `docs/lean-pitfalls.md`; `PosIn n m` is `PosInN (n + 1) m`): the column `col` (one group's
position cells, down the rows), the drawn cells `poss`, each column cell's product chain `t`
(`t[k]` is cell `k`'s chain), and `m` copies `cp` (the other groups' position cells, down the
rows). -/
structure PosInN (N m : ℕ) (F : Type) where
  col : Vector F N
  poss : Vector F N
  t : ProvableVector (fields N) N F
  cp : ProvableVector (fields N) m F
deriving ProvableStruct

/-- The `PosSet` cells with `n + 1` column cells. -/
abbrev PosIn (n m : ℕ) := PosInN (n + 1) m

/-- Row-major pairs: `y ↦ (y / k, y % k)` (flattens a double loop into one `forEach`). -/
def ij {N : ℕ} (k : ℕ) (y : Fin (N * k)) : Fin N × Fin k := finProdFinEquiv.symm y

/-- The step check's input: column cells `k` and `k + 1`. -/
def incIn {n m : ℕ} {F : Type} (x : PosIn n m F) (k : Fin n) : LtIn F :=
  ⟨x.col[k.val], x.col[k.val + 1]⟩

/-- Each column cell's product chain (start, steps, end `= 0`), the column steps up
(`Inc.circuit`), each copy is the column. All loops are flat (`ij`), as in
`RoundChannel.Tree.permMain`. -/
def posMain (n m : ℕ) (x : Var (PosIn n m) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.ofFn fun k : Fin (n + 1) => x.t[k][0] - (x.col[k] - x.poss[0])) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin ((n + 1) * n) =>
    x.t[(ij n y).1][(ij n y).2.val + 1] -
      x.t[(ij n y).1][(ij n y).2.val] * (x.col[(ij n y).1] - x.poss[(ij n y).2.val + 1])) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin (n + 1) => x.t[k][n]) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin n => (incIn x k : Var LtIn (F P))) fun s => Inc.circuit s
  Circuit.forEach (Vector.ofFn fun y : Fin (m * (n + 1)) =>
    x.cp[(ij (n + 1) y).1][(ij (n + 1) y).2] - x.col[(ij (n + 1) y).2]) assertZero

instance posElaborated (n m : ℕ) : ElaboratedCircuit (F P) (PosIn n m) unit (posMain n m) := by
  elaborate_circuit

/-- The spec of the row. -/
def PosSpec {n m : ℕ} (x : PosIn n m (F P)) : Prop :=
  (∀ k : Fin (n + 1), MemOK (⟨x.col[k.val], x.poss, x.t[k.val]⟩ : MemIn n (F P))) ∧
    (∀ k : Fin n, IncSpec ⟨x.col[k.val], x.col[k.val + 1]⟩) ∧
    (∀ (q : Fin m) (k : Fin (n + 1)), x.cp[q.val][k.val] = x.col[k.val])

/-- What the prover owes (completeness side): the chains, the column strictly increasing up to
`2^32`, the copies. -/
def PosReq {n m : ℕ} (x : PosIn n m (F P)) : Prop :=
  (∀ k : Fin (n + 1), MemOK (⟨x.col[k.val], x.poss, x.t[k.val]⟩ : MemIn n (F P))) ∧
    (∀ k : Fin n, IncReq ⟨x.col[k.val], x.col[k.val + 1]⟩) ∧
    (∀ (q : Fin m) (k : Fin (n + 1)), x.cp[q.val][k.val] = x.col[k.val])

theorem posSpec_of_req {n m : ℕ} {x : PosIn n m (F P)} (h : PosReq x) : PosSpec x := by
  obtain ⟨hM, hI, hC⟩ := h
  refine ⟨hM, fun k hk => ?_, hC⟩
  obtain ⟨hab, -⟩ := hI k
  exact hab

theorem eval_incIn {n m : ℕ} (env : Environment (F P)) (x : Var (PosIn n m) (F P)) (k : Fin n) :
    ProvableStruct.eval env (incIn x k) = incIn (ProvableStruct.eval env x) k := by
  obtain ⟨col, poss, t, cp⟩ := x
  simp [incIn, circuit_norm, eval_vector]

theorem pos_soundness (n m : ℕ) :
    GeneralFormalCircuit.Soundness (Input := PosIn n m) (Output := unit) (F P) (posMain n m)
      (fun _ _ => True) (fun x _ _ => PosSpec x) := by
  circuit_proof_start [posMain, Inc.circuit]
  obtain ⟨hcol, hposs, ht, hcp⟩ := h_input
  subst hcol hposs ht hcp
  obtain ⟨h0, h1, h2, h3, h4⟩ := h_holds
  have eT : ∀ (j : ℕ) (hj : j < n + 1),
      (eval env input_var_t)[j] = input_var_t[j].map (Expression.eval env) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  have eC : ∀ (j : ℕ) (hj : j < m),
      (eval env input_var_cp)[j] = input_var_cp[j].map (Expression.eval env) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  unfold PosSpec MemOK
  refine ⟨fun k => ⟨?_, fun j => ?_, ?_⟩, fun k => ?_, fun q k => ?_⟩
  · simpa [eT, circuit_norm, sub_eq_zero] using h0 k
  · have hy : ij n (finProdFinEquiv (k, j)) = (k, j) := finProdFinEquiv.symm_apply_apply (k, j)
    have h := h1 (finProdFinEquiv (k, j))
    try simp only [Vector.getElem_ofFn, Fin.eta, hy] at h
    simpa [eT, circuit_norm, sub_eq_zero] using h
  · simpa [eT, circuit_norm] using h2 k
  · have h := h3 k
    try simp only [Vector.getElem_ofFn, ProvableStruct.eval_eq_eval, eval_incIn] at h
    simpa [incIn, IncSpec, circuit_norm] using h
  · have hy : ij (n + 1) (finProdFinEquiv (q, k)) = (q, k) :=
      finProdFinEquiv.symm_apply_apply (q, k)
    have h := h4 (finProdFinEquiv (q, k))
    try simp only [Vector.getElem_ofFn, Fin.eta, hy] at h
    simpa [eC, circuit_norm, sub_eq_zero] using h

theorem pos_completeness (n m : ℕ) :
    GeneralFormalCircuit.Completeness (Input := PosIn n m) (Output := unit) (F P) (posMain n m)
      (fun x _ _ => PosReq x) (fun x _ _ => PosSpec x) := by
  circuit_proof_start [posMain, Inc.circuit]
  obtain ⟨hcol, hposs, ht, hcp⟩ := h_input
  subst hcol hposs ht hcp
  have hS := posSpec_of_req h_assumptions
  obtain ⟨hM, hI, hC⟩ := h_assumptions
  have eT : ∀ (j : ℕ) (hj : j < n + 1),
      (eval env.toEnvironment input_var_t)[j] =
        input_var_t[j].map (Expression.eval env.toEnvironment) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  have eC : ∀ (j : ℕ) (hj : j < m),
      (eval env.toEnvironment input_var_cp)[j] =
        input_var_cp[j].map (Expression.eval env.toEnvironment) :=
    fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
  simp only [hS, and_true]
  refine ⟨fun k => ?_, fun y => ?_, fun k => ?_, fun k => ?_, fun y => ?_⟩
  · obtain ⟨hm0, -, -⟩ := hM k
    simpa [eT, circuit_norm, sub_eq_zero] using hm0
  · obtain ⟨-, hms, -⟩ := hM (ij n y).1
    simpa [eT, circuit_norm, sub_eq_zero] using hms (ij n y).2
  · obtain ⟨-, -, hmn⟩ := hM k
    simpa [eT, circuit_norm] using hmn
  · try simp only [Vector.getElem_ofFn, ProvableStruct.eval_eq_eval, ProvableStruct.eval_eq_eval_prover,
      eval_incIn]
    simpa [incIn, IncReq, circuit_norm] using hI k
  · simpa [eC, circuit_norm, sub_eq_zero] using hC (ij (n + 1) y).1 (ij (n + 1) y).2

/-- **`PosSet`** (`n + 1` column cells, `n + 1` drawn cells, `m` copies): every column cell is a
drawn cell (product chain, `mem_of_memOK`), the column steps up (`Inc.circuit`), every copy is the
column. Sound for any cells (`PosSpec`; value law `cols_eq_listOf`); complete for cells meeting
`PosReq` (chains `memT`, `memOK_of_mem`; a strictly increasing column up to `2^32`).
Cells: `(n + 1)²` chain cells, `33 n` step cells, no copy cells; K2 (`n + 1 = 219`): 55,155. -/
def PosSet.circuit (n m : ℕ) : GeneralFormalCircuit (F P) (PosIn n m) unit where
  main := posMain n m
  elaborated := posElaborated n m
  Assumptions _ _ := True
  Spec x _ _ := PosSpec x
  ProverAssumptions x _ _ := PosReq x
  ProverSpec x _ _ := PosSpec x
  soundness := pos_soundness n m
  completeness := pos_completeness n m

/-! ## 3. The column is `listOf` of the draws -/

/-- The numbers of a vector's cells. -/
def vals {k : ℕ} (v : Vector (F P) k) : List ℕ := v.toList.map ZMod.val

theorem vals_ofFn {k : ℕ} (v : Vector (F P) k) :
    vals v = List.ofFn (fun i : Fin k => (v[i.val]).val) := by
  apply List.ext_getElem <;> simp [vals]

/-- **The `PosSet` value law**: where the drawn cells are below `2^32` (`hfit`, class b), the column
read as numbers is `Fmt.listOf` of the draws. -/
theorem cols_eq_listOf {n m : ℕ} {x : PosIn n m (F P)} (h : PosSpec x)
    (hb : ∀ j : Fin (n + 1), (x.poss[j.val]).val < 2 ^ 32) :
    vals x.col = Fmt.listOf (vals x.poss) := by
  obtain ⟨hm, hi, -⟩ := h
  have hmem : ∀ k : Fin (n + 1), ∃ j : Fin (n + 1), x.col[k.val] = x.poss[j.val] :=
    fun k => mem_of_memOK (hm k)
  have hlt : ∀ k : Fin n, (x.col[k.val]).val < (x.col[k.val + 1]).val := fun k => by
    obtain ⟨j, hj⟩ := hmem ⟨k.val, by omega⟩
    refine hi k ?_
    have := hb j
    simp only at hj
    show (x.col[k.val]).val < 2 ^ 32
    rw [hj]; exact this
  have hmono : StrictMono (fun k : Fin (n + 1) => (x.col[k.val]).val) :=
    Fin.strictMono_iff_lt_succ.2 (fun k => by simpa using hlt k)
  have hpw : (vals x.col).Pairwise (· < ·) := by
    rw [vals_ofFn, List.pairwise_ofFn]
    intro i j hij
    exact hmono hij
  have hsub : vals x.col ⊆ vals x.poss := by
    intro a ha
    rw [vals_ofFn, List.mem_ofFn] at ha
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨j, hj⟩ := hmem k
    rw [vals_ofFn, List.mem_ofFn]
    exact ⟨j, by simp only [hj]⟩
  have hperm : (vals x.col).Perm (vals x.poss) :=
    (List.subperm_of_subset hpw.nodup hsub).perm_of_length_le (by simp [vals])
  refine List.Pairwise.eq_of_mem_iff hpw (Fmt.listOf_incr _) fun a => ?_
  rw [Fmt.listOf_mem, hperm.mem_iff]

/-- The copies are the column. -/
theorem cp_eq {n m : ℕ} {x : PosIn n m (F P)} (h : PosSpec x) (q : Fin m) :
    vals x.cp[q.val] = vals x.col := by
  apply List.ext_getElem
  · simp [vals]
  · intro i h1 _
    simp only [vals, List.getElem_map, Vector.getElem_toList]
    have := h.2.2 q ⟨i, by simpa [vals] using h1⟩
    simp only at this
    rw [this]

/-- **Every group's position cells, down the rows, are the column**, where the row wires each
group's cells to the column or to a copy (class a: wiring + the spec). -/
theorem pos_of_wire {n m : ℕ} {x : PosIn n m (F P)} (h : PosSpec x) {lay : List K2ChunkSeq.Slot}
    {acc : List (List (F P))}
    (hw : ∀ g ∈ lay, acc.map (fun c => c.getD g.off 0) = x.col.toList ∨
      ∃ q : Fin m, acc.map (fun c => c.getD g.off 0) = (x.cp[q.val]).toList) :
    ∀ g ∈ lay, acc.map (fun c => (c.getD g.off 0).val) = vals x.col := by
  intro g hg
  have e : acc.map (fun c => (c.getD g.off 0).val) = (acc.map (fun c => c.getD g.off 0)).map ZMod.val := by
    rw [List.map_map]; rfl
  rw [e]
  rcases hw g hg with hc | ⟨q, hc⟩
  · rw [hc]; rfl
  · rw [hc, ← cp_eq h q]; rfl

/-! ## 4. `hcols`: `Block.step`'s column test -/

/-- What K2's rounds read: one group per read tree (round 1 reads none). -/
theorem groupsOf_rounds (ft : ℕ) (p : P2) (r₁ r₂ : Fmt.RoundView) :
    groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn)) = p.read.map (fun r =>
      (Fmt.listOf (r₂.drawn.poss.map (· % 2 ^ r.2.1))).map fun x => (p.firstTree + r.1 - ft, x, r.2.2)) := by
  simp [VerifiableInference.Desc.groupsOf, VerifiableInference.Desc.First.K2.rounds]

/-- **`hcols`**: the plan's groups (keys and widths: class c), every group's position cells equal
to `L` (§3), `L = listOf` of the drawn positions (§3, `hfit` for the bound) and the drawn positions
below each tree's `2^a` (`hfit` + plan, class b/c) give `ColsOk`. -/
theorem colsOk_of {ft : ℕ} {p : P2} {r₁ r₂ : Fmt.RoundView} {lay : List K2ChunkSeq.Slot} {acc : List (List (F P))}
    {L : List ℕ}
    (hlay : lay.map (fun g => (g.key, g.W)) = p.read.map (fun r => (p.firstTree + r.1 - ft, r.2.2)))
    (hpos : ∀ g ∈ lay, acc.map (fun c => (c.getD g.off 0).val) = L)
    (hL : L = Fmt.listOf r₂.drawn.poss)
    (hmod : ∀ r ∈ p.read, r₂.drawn.poss.map (· % 2 ^ r.2.1) = r₂.drawn.poss) :
    K2ChunkClose.ColsOk ft p [r₁, r₂] lay acc := by
  unfold K2ChunkClose.ColsOk
  have e1 : (colsOf lay acc).map (fun c => (c.1, c.2.1, c.2.2.length)) =
      lay.flatMap (fun g => L.map fun x => (g.key, x, g.W)) := by
    unfold K2ChunkSeq.colsOf
    rw [List.map_flatMap]
    refine List.flatMap_congr fun g hg => ?_
    rw [← hpos g hg, List.map_map, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp [K2ChunkSeq.colOf]
  have e2 : lay.flatMap (fun g => L.map fun x => (g.key, x, g.W)) =
      (lay.map fun g => (g.key, g.W)).flatMap (fun kw => L.map fun x => (kw.1, x, kw.2)) := by
    rw [List.flatMap_map]
  rw [e1, e2, hlay, groupsOf_rounds, List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun r hr => ?_
  simp only [Function.comp, id, hmod r hr, hL]

/-! ## 5. `hc`, `ho` (`left = []`), `hw` -/

/-- **`hc`** with `av k := L.getD k 0` (`L` the column, §3). -/
theorem hc_of {cnt : ℕ} {L ps : List ℕ} (hL : L = Fmt.listOf ps) (hlen : L.length = cnt) :
    (List.range cnt).map (fun k => L.getD k 0) = listOfT ps := by
  rw [listOfT_eq, ← hL, ← hlen]
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have h : i < L.length := by simpa using h1
    simp [List.getElem?_eq_getElem h]

/-- A list read by index. -/
theorem map_eq_range {α β : Type} (f : α → β) (d : α) (l : List α) :
    l.map f = (List.range l.length).map (fun k => f (l.getD k d)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have h : i < l.length := by simpa using h1
    simp [List.getElem?_eq_getElem h]

/-- The words of tree `t`'s column at position `k` (its slot `sl t`). -/
def wOf (sl : ℕ → K2ChunkSeq.Slot) (acc : List (List (F P))) (t k : ℕ) : List UInt64 :=
  (colOf (sl t) (acc.getD k [])).2.2

/-- The regrouped columns, one group per slot. -/
theorem regroup_cols (lay : List K2ChunkSeq.Slot) (acc : List (List (F P))) :
    regroup (lay.map fun _ => acc.length) (colsOf lay acc) =
      lay.map (fun g => acc.map fun c => ((colOf g c).2.1, (colOf g c).2.2)) := by
  induction lay with
  | nil => rfl
  | cons g lay ih =>
    have hc : colsOf (g :: lay) acc = acc.map (colOf g) ++ colsOf lay acc := by
      simp [K2ChunkSeq.colsOf]
    simp only [List.map_cons, VerifiableInference.Desc.regroup, hc]
    rw [List.take_left' (by simp), List.drop_left' (by simp), ih, List.map_map]
    rfl

/-- The flat columns, tree by tree. -/
theorem flat_zip {rd : List (ℕ × ℕ × ℕ)} {lay : List K2ChunkSeq.Slot} {acc : List (List (F P))} {ts : List ℕ}
    {kf : ℕ → ℕ} {sl : ℕ → K2ChunkSeq.Slot} {L : List ℕ}
    (hsl : ts.map sl = lay) (hkey : ts.map kf = rd.map (·.1))
    (hpos : ∀ g ∈ lay, acc.map (fun c => (c.getD g.off 0).val) = L) :
    (rd.zip (lay.map fun g => acc.map fun c => ((colOf g c).2.1, (colOf g c).2.2))).flatMap
        (fun x => x.2.map fun c => (x.1.1, c.1, c.2)) =
      ts.flatMap (fun t => (List.range acc.length).map fun k => (kf t, L.getD k 0, wOf sl acc t k)) := by
  induction ts generalizing rd lay with
  | nil =>
    subst hsl
    simp
  | cons t ts ih =>
    subst hsl
    cases rd with
    | nil => simp at hkey
    | cons r rd =>
      simp only [List.map_cons, List.cons.injEq] at hkey
      obtain ⟨hk, hks⟩ := hkey
      simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
      rw [ih rfl hks (fun g hg => hpos g (List.mem_cons_of_mem _ hg))]
      congr 1
      have hp := hpos (sl t) List.mem_cons_self
      rw [List.map_map, map_eq_range _ [] acc, ← hp]
      apply List.map_congr_left
      intro k hk'
      have hk2 : k < acc.length := List.mem_range.1 hk'
      simp only [Function.comp, hk, wOf, List.getD_eq_getElem _ _ hk2,
        List.getD_eq_getElem _ _ (show k < (acc.map _).length by simpa using hk2), List.getElem_map]
      rfl

/-- **`ho`** (`left = []`): the switch's opened columns are the read trees' columns, slot by slot.
Premises: `regroup` of the column test's groups (`hgs`), the trees' slots and keys (`hsl`,
`hkey`: plan / π, class b/c), the position cells (§3), the drawn positions below each tree's
`2^a` (`hmod`) and `|listOf poss| = |acc|` (the column's length). -/
theorem ho_of {ft : ℕ} {p : P2} {r₁ r₂ : Fmt.RoundView} {lay : List K2ChunkSeq.Slot} {acc : List (List (F P))}
    {gs : List (List (ℕ × List UInt64))} {ts : List ℕ} {kf : ℕ → ℕ} {sl : ℕ → K2ChunkSeq.Slot} {L : List ℕ}
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (hsl : ts.map sl = lay) (hkey : ts.map kf = p.read.map (·.1))
    (hpos : ∀ g ∈ lay, acc.map (fun c => (c.getD g.off 0).val) = L)
    (hmod : ∀ r ∈ p.read, r₂.drawn.poss.map (· % 2 ^ r.2.1) = r₂.drawn.poss)
    (hlen : (Fmt.listOf r₂.drawn.poss).length = acc.length) :
    flat p gs = ts.flatMap (fun t =>
      (List.range acc.length).map fun k => (kf t, L.getD k 0, wOf sl acc t k)) ++ [] := by
  rw [List.append_nil, ← flat_zip hsl hkey hpos, ← regroup_cols, ← hgs]
  have hl1 : lay.length = p.read.length := by
    rw [← hsl, List.length_map, ← List.length_map (f := kf), hkey, List.length_map]
  congr 2
  rw [groupsOf_rounds, List.map_map]
  apply List.ext_getElem
  · simp [hl1]
  · intro i _ _
    simp only [List.getElem_map, Function.comp, List.length_map]
    rw [hmod _ (List.getElem_mem _), hlen]

/-- **`hw`**: each word list has its slot's width, the tree's width (`hW`: plan / π, class b/c). -/
theorem hw_of {sl : ℕ → K2ChunkSeq.Slot} {acc : List (List (F P))} {ts : List ℕ} {wd : ℕ → ℕ}
    (hW : ∀ t ∈ ts, (sl t).W = wd t) :
    ∀ t ∈ ts, ∀ k, (wOf sl acc t k).length = wd t := by
  intro t ht k
  simp [wOf, K2ChunkSeq.colOf, hW t ht]

/-- The trees' slots by place in the list (where the trees are distinct). -/
def slotOf (ts : List ℕ) (lay : List K2ChunkSeq.Slot) (t : ℕ) : K2ChunkSeq.Slot := lay.getD (ts.idxOf t) ⟨0, 0, 0⟩

theorem map_slotOf {ts : List ℕ} {lay : List K2ChunkSeq.Slot} (hn : ts.Nodup) (hl : ts.length = lay.length) :
    ts.map (slotOf ts lay) = lay := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_map, slotOf]
    rw [List.idxOf_getElem hn, List.getD_eq_getElem]

/-! ## 6. `hx`: G16's word cells are the opened words -/

theorem colsL_append {n₁ n₂ Lc : ℕ} (a : Vector (Vector (F P) Lc) n₁) (b : Vector (Vector (F P) Lc) n₂) :
    K2ChunkCloseCirc.colsL a ++ K2ChunkCloseCirc.colsL b = K2ChunkCloseCirc.colsL (a.append b) := by
  rw [show a.append b = a ++ b from rfl]
  simp [K2ChunkCloseCirc.colsL, Vector.toList_append]

/-- Two 32-bit limbs read as one word, back in the field. -/
theorem toF_word {lo hi : F P} (hl : lo.val < 2 ^ 32) (hh : hi.val < 2 ^ 32) :
    OnBytes.Slice.toF (UInt64.ofNat (lo.val + 2 ^ 32 * hi.val)) = lo + 2 ^ 32 * hi := by
  have hlt : lo.val + 2 ^ 32 * hi.val < 2 ^ 64 := by
    have : 2 ^ 32 * hi.val ≤ 2 ^ 32 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  show ((UInt64.ofNat (lo.val + 2 ^ 32 * hi.val)).toNat : F P) = lo + 2 ^ 32 * hi
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  rfl

/-- **`hx`**: on the row's positions (`cs`, the logged then fused ones), `idx t q` is the G16 word
whose limbs are slot `sl t`'s word `q` (`hidx`: layout, class c); with those limbs below `2^32`
(`hbd`: `LogBound`, class b) the wired word cell is the opened word. -/
theorem hx_of {z : K2ChunkCloseCirc.Sz} (Ly : K2ChunkCloseCirc.Lay z) (h : K2ChunkCloseCirc.CHz z (F P))
    {sl : ℕ → K2ChunkSeq.Slot} {ts : List ℕ} {wd : ℕ → ℕ} (idx : ℕ → ℕ → ℕ) (hW : ∀ t ∈ ts, (sl t).W = wd t)
    (hidx : ∀ t ∈ ts, ∀ q, q < (sl t).W → ∃ hq : idx t q < z.NW,
      (Ly.wl ⟨idx t q, hq⟩).val = (sl t).off + 1 + 2 * q ∧
      (Ly.wh ⟨idx t q, hq⟩).val = (sl t).off + 1 + 2 * q + 1)
    (hbd : ∀ slot (hs : slot < z.cnt) (j : Fin z.NW),
      ((h.lg.cols.append h.rest)[slot][(Ly.wl j).val]).val < 2 ^ 32 ∧
      ((h.lg.cols.append h.rest)[slot][(Ly.wh j).val]).val < 2 ^ 32) :
    ∀ slot, slot < z.cnt → ∀ t ∈ ts, ∀ q, q < wd t → ∃ hq : idx t q < z.NW,
      (K2ChunkCloseCirc.xwOf Ly h slot)[idx t q] = OnBytes.Slice.toF
        ((wOf sl (K2ChunkCloseCirc.colsL h.lg.cols ++ K2ChunkCloseCirc.colsL h.rest) t slot).getD q 0) := by
  intro slot hs t ht q hq
  rw [← hW t ht] at hq
  obtain ⟨hj, hlo, hhi⟩ := hidx t ht q hq
  refine ⟨hj, ?_⟩
  set cs := h.lg.cols.append h.rest with hcs
  obtain ⟨b1, b2⟩ := hbd slot hs ⟨idx t q, hj⟩
  have hx : (K2ChunkCloseCirc.xwOf Ly h slot)[idx t q] =
      cs[slot][(Ly.wl ⟨idx t q, hj⟩).val] + 2 ^ 32 * cs[slot][(Ly.wh ⟨idx t q, hj⟩).val] := by
    simp [K2ChunkCloseCirc.xwOf, hs, K2ChunkCloseCirc.g16C, K2ChunkCloseCirc.g16Of, hcs]
  rw [hx, ← toF_word b1 b2, colsL_append, ← hcs]
  have hcl : (K2ChunkCloseCirc.colsL cs).getD slot [] = cs[slot].toList := by
    rw [List.getD_eq_getElem _ _ (by simp [K2ChunkCloseCirc.colsL]; exact hs)]
    simp [K2ChunkCloseCirc.colsL]
  have hlo' : (sl t).off + 1 + 2 * q < z.Lc := hlo ▸ (Ly.wl ⟨idx t q, hj⟩).isLt
  have hhi' : (sl t).off + 1 + 2 * q + 1 < z.Lc := hhi ▸ (Ly.wh ⟨idx t q, hj⟩).isLt
  simp only [wOf, K2ChunkSeq.colOf, hcl, List.getD_eq_getElem _ _ (show q < ((List.range (sl t).W).map _).length by simpa using hq),
    List.getElem_map, List.getElem_range, K2ChunkSeq.word]
  rw [List.getD_eq_getElem _ _ (by simpa using hlo'), List.getD_eq_getElem _ _ (by simpa using hhi')]
  simp only [Vector.getElem_toList]
  congr 3 <;> simp only [hlo, hhi]

/-! ## 7. Q6: `Loc.Rep`'s row from the drawn cells -/

/-- The LOC row the drawn cells spell (each position as a word). -/
def rowOf {np : ℕ} (poss : Vector (F P) np) : Fmt.Row :=
  fun j => if h : j < np then UInt64.ofNat (poss[j]).val else 0

/-- A LOC word cell wired to `⟨poss j, 0⟩` is the row's word (`Rep.words`). -/
theorem word_rowOf {np : ℕ} (poss : Vector (F P) np) (j : Fin np) :
    (⟨poss[j.val], 0⟩ : FlashVerify.Narrow.Word (F P)).toU = rowOf poss j := by
  simp [FlashVerify.Narrow.Word.toU, FlashVerify.Narrow.Word.value, rowOf]

/-- **`Rep.poss`**: where the drawn cells are below `2^logN` (`hfit`, class b; `logN ≤ 32`), the row's
positions are the drawn ones. -/
theorem rowOf_poss {np logN : ℕ} (poss : Vector (F P) np) (hk : logN ≤ 32)
    (hb : ∀ j : Fin np, (poss[j.val]).val < 2 ^ logN) :
    (poss.toList.map ZMod.val) = List.ofFn fun j : Fin np => (rowOf poss j).toNat % 2 ^ logN := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < np := by simpa using h1
    have hb' : (poss[i]).val < 2 ^ logN := hb ⟨i, hi⟩
    have h32 : (2 : ℕ) ^ logN ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hk
    simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn, rowOf, dif_pos hi]
    have h64 : (poss[i]).val < 2 ^ 64 := by omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hb']
    all_goals rfl

end FlashVerify.Lane.Enc.K2ClosePos
