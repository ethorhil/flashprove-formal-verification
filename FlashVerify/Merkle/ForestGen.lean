/-
FlashVerify/Merkle/ForestGen.lean: the forest grid of GridRowT.lean with real witness generation
(docs/merkle-design.md, section 9).

Two changes against GridRowT's rows:
- **An enable bit `on` per row** (constraint `on (on - 1) = 0`): the walk channels are pulled and
  pushed with multiplicity `on`, the vertex hash with `on (1 - e)`. Why: the generator pads every
  demand table to a power of two of at least the prover's minimum height (4 in the harnesses) with
  one constant row, and a padding row must satisfy the constraints and have no interactions. With
  `on = 0` a padding row exists (`padL`, `padS`, `padR`). Soundness is unchanged in substance: a
  push owes its guarantee only where `on ≠ 0`, i.e. `on = 1`, and there the row is GridRowT's
  (`stepOK_of_G`, then `rowSoundT`, `slotSound`, `frootSoundT`).
- **Witness programs.** Rows are demanded top-down, by the pull of the level above (the verifier
  pulls the public opening; the root row pulls `walk d`; …), so a row's message is its parents'
  level. A level row's own level (each slot's value and its sibling's value) is read from the
  prover's hint table `walk`, row `t * N + k`: 32 value bytes, then 32 sibling bytes. Everything else
  is computed from the message: flags and inverses from the places, `sel` as the FIRST slot at the
  sibling's place, the inverses `n`, the children `l`, `r` by the low bit. The slot row's difference
  bits come from the positions; the root row's selector and top values from the public roots.
  (Section 7 planned bottom-up generation; top-down is what the verifier's pull starts, and the
  hint table supplies the level below instead of the level above.)

The guarantees (`WalkGNT`, `ForestGT`) and channels are GridRowT's, so the ensemble's spec is
GridRowT's and `GridRowT.runForest_of_nodeLaw` applies to it as it is.
-/
import FlashVerify.Merkle.GridRowT

namespace FlashVerify.Merkle.ForestGen
open FlashVerify.Merkle FlashVerify.Merkle.GridRow FlashVerify.Merkle.GridRowT FlashVerify.Bytes
open FlashVerify.Merkle.Proto hiding eval_lowE eval_placeE lowE lowV placeE
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] {N a T : ℕ}

/-! ### The gated level row -/

set_option maxHeartbeats 2000000 in
/-- A level row's cells and its enable bit. -/
structure LRowG (N a : ℕ) (F : Type) where
  base : LRowN N a F
  on : F
deriving ProvableStruct

/-- Slot k's step input: GridRow's, but the first slot is marked as first only in an enabled row
(a disabled row's first slot is then a copy, `e = 1`, and pulls no vertex hash). -/
def stepInG {F : Type} [Zero F] [One F] (r : LRowG N a F) (k : Fin N) : SIn N a F :=
  ⟨r.base.w.cfg, if k.val = 0 then r.on else 0, r.base.w.b[k], r.base.w.b[prev k], r.base.w.b,
    r.base.w.v, r.base.w.v[k], r.base.P[k], r.base.P[prev k], r.base.s[k], r.base.l[k], r.base.r[k],
    r.base.e[k], r.base.i[k], r.base.sel[k], r.base.n[k]⟩

omit p_large_enough in
theorem eval_stepInG (env : Environment (F p)) (r : Var (LRowG N a) (F p)) (k : Fin N) :
    ProvableStruct.eval env (stepInG r k) = stepInG (ProvableStruct.eval env r) k := by
  obtain ⟨⟨⟨cfg, b, lf, v⟩, P, s, l, r, e, i, sel, n⟩, on⟩ := r
  by_cases hk : k.val = 0
  · simp [stepInG, hk, circuit_norm, eval_vector]
  · simp [stepInG, hk, circuit_norm, eval_vector]

omit p_large_enough in
theorem stepInG_on {r : LRowG N a (F p)} (hon : r.on = 1) (k : Fin N) :
    stepInG r k = stepIn r.base k := by
  unfold stepInG stepIn; rw [hon]

variable [NeZero N]

def rowMainG (t : ℕ) (r : Var (LRowG N a) (F p)) : Circuit (F p) Unit := do
  (walkChannelNT N a t).pullIf r.on r.base.w
  assertZero (r.on * (r.on - 1))
  Circuit.forEach (Vector.finRange N) fun k => step t (stepInG r k)
  (walkChannelNT N a (t + 1)).emit r.on ⟨r.base.w.cfg, r.base.w.b, r.base.w.lf, r.base.P⟩

instance rowElaboratedG (t : ℕ) : ElaboratedCircuit (F p) (LRowG N a) unit (rowMainG t) := by
  elaborate_circuit

/-- **The gated level row.** Sound for any witness: an enabled row pushes `walk (t + 1)` with its
guarantee (`rowSoundT`). -/
def rowG (t : ℕ) (ht : t < a) (hp : 2 ^ a < p) : GeneralFormalCircuit (F p) (LRowG N a) unit where
  name := "levelG" ++ toString t
  main := rowMainG t
  elaborated := rowElaboratedG t
  ProverAssumptions x _ _ := (x.on = 0 ∨ x.on = 1) ∧ (x.on = 1 → WalkGNT t x.base.w) ∧
    ∀ k, StepOK t (stepInG x k)
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannelNT N a (t + 1)).toRaw]
  requirementsChannelsLawful := by
    intro input offset
    simp only [rowMainG, circuit_norm, seval]
    refine ⟨fun c hc => ?_, fun env h => Or.inr (bool_of h)⟩
    simp [step] at hc
  soundness := by
    circuit_proof_start [rowMainG, step, walkChannelNT]
    obtain ⟨⟨⟨hc, hb, hlf, hv⟩, hP, hs, hl, hr, he, hi, hsel, hn⟩, hon⟩ := h_input
    subst hc hb hlf hv hP hs hl hr he hi hsel hn hon
    obtain ⟨hW, hB, hS⟩ := h_holds
    refine ⟨bool_of hB, fun hne => ?_⟩
    have h1 := (bool_of hB).resolve_left hne
    have h2 := rowSoundT ht hp (x := (ProvableStruct.eval env
      (⟨⟨⟨input_var_base_w_cfg, input_var_base_w_b, input_var_base_w_lf, input_var_base_w_v⟩,
        input_var_base_P, input_var_base_s, input_var_base_l, input_var_base_r, input_var_base_e,
        input_var_base_i, input_var_base_sel, input_var_base_n⟩, input_var_on⟩ :
        Var (LRowG N a) (F p))).base) (by simpa [circuit_norm] using hW h1)
      (fun k => by
        have h := hS k
        rw [Fin.eta, eval_stepInG, stepInG_on (by simpa [circuit_norm] using h1)] at h
        exact h)
    simpa [circuit_norm] using h2
  completeness := by
    circuit_proof_start [rowMainG, step, walkChannelNT]
    obtain ⟨⟨⟨hc, hb, hlf, hv⟩, hP, hs, hl, hr, he, hi, hsel, hn⟩, hon⟩ := h_input
    subst hc hb hlf hv hP hs hl hr he hi hsel hn hon
    obtain ⟨hB, hW, hS⟩ := h_assumptions
    refine ⟨hW, ?_, fun k => ?_⟩
    · rcases hB with h | h <;> rw [h] <;> ring
    · rw [Fin.eta, eval_stepInG]
      simpa [circuit_norm] using hS k

/-! ### The gated slot row -/

set_option maxHeartbeats 2000000 in
/-- A slot row's cells and its enable bit. -/
structure SRowG (N a : ℕ) (F : Type) where
  base : SRowN N a F
  on : F
deriving ProvableStruct

def slotMainG (r : Var (SRowG N a) (F p)) : Circuit (F p) Unit := do
  assertZero (r.on * (r.on - 1))
  Circuit.forEach (Vector.ofFn fun y : Fin (N * a) =>
    r.base.b[(jqm a y).1][(jqm a y).2] * (r.base.b[(jqm a y).1][(jqm a y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * a) =>
    r.base.c[(jqm a y).1][(jqm a y).2] * (r.base.c[(jqm a y).1][(jqm a y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N => if k.val = 0 then 0 else
    placeE 0 r.base.b[k] - placeE 0 r.base.b[prev k] - placeE 0 r.base.c[k]) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N => if k.val = 0 then 0 else
    (placeE 0 r.base.b[k] - placeE 0 r.base.b[prev k]) * r.base.i[k] - (1 - r.base.e[k])) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * 32) => if (jqm 32 y).1.val = 0 then 0 else
    r.base.e[(jqm 32 y).1] * (r.base.lf[(jqm 32 y).1][(jqm 32 y).2] - r.base.lf[prev (jqm 32 y).1][(jqm 32 y).2]))
    assertZero
  (walkChannelNT N a 0).emit r.on ⟨r.base.cfg, r.base.b, r.base.lf, r.base.lf⟩

instance slotElaboratedG : ElaboratedCircuit (F p) (SRowG N a) unit slotMainG := by
  elaborate_circuit

/-- **The gated slot row.** Sound for any witness: an enabled row pushes `walk 0` with its
guarantee. -/
def slotG (hp : 2 ^ (a + 1) < p) : GeneralFormalCircuit (F p) (SRowG N a) unit where
  name := "slotG"
  main := slotMainG
  elaborated := slotElaboratedG
  ProverAssumptions r _ _ := (r.on = 0 ∨ r.on = 1) ∧ SlotOKN r.base
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannelNT N a 0).toRaw]
  soundness := by
    circuit_proof_start [slotMainG, walkChannelNT]
    obtain ⟨⟨hcfg, hb, hlf, hc, he, hi⟩, hon⟩ := h_input
    subst hcfg hb hlf hc he hi hon
    obtain ⟨hB, h1, h2, h3, h4, h5⟩ := h_holds
    have eV : ∀ {m : ℕ} (x : ProvableVector (fields m) N (Expression (F p))) (j : ℕ) (hj : j < N),
        (eval env x)[j] = x[j].map (Expression.eval env) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine fun _ => walkGT_zero (slotSound hp ⟨input_var_base_cfg.map (Expression.eval env), eval env input_var_base_b,
      eval env input_var_base_lf, eval env input_var_base_c, input_var_base_e.map (Expression.eval env),
      input_var_base_i.map (Expression.eval env)⟩ ⟨fun y => by simpa [eV] using h1 y, fun y => by simpa [eV] using h2 y,
      fun k hk => ?_, fun k hk => ?_, fun k hk q => ?_⟩)
    · have := h3 k
      simp only [show ¬ k.val = 0 by omega, circuit_norm, eval_placeE] at this
      simpa [eV] using this
    · have := h4 k
      simp only [show ¬ k.val = 0 by omega, circuit_norm, eval_placeE] at this
      simpa [eV] using this
    · have := h5 (finProdFinEquiv (k, q))
      simp only [jqm, Equiv.symm_apply_apply, Fin.eta, show ¬ k.val = 0 by omega, 
        circuit_norm] at this
      simpa [eV] using this
  completeness := by
    circuit_proof_start [slotMainG, walkChannelNT]
    obtain ⟨⟨hcfg, hb, hlf, hc, he, hi⟩, hon⟩ := h_input
    subst hcfg hb hlf hc he hi hon
    obtain ⟨hB, h1, h2, h3, h4, h5⟩ := h_assumptions
    have eV : ∀ {m : ℕ} (x : ProvableVector (fields m) N (Expression (F p))) (j : ℕ) (hj : j < N),
        (eval env.toEnvironment x)[j] = x[j].map (Expression.eval env.toEnvironment) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine ⟨by rcases hB with h | h <;> rw [h] <;> ring, fun y => by simpa [eV] using h1 y,
      fun y => by simpa [eV] using h2 y, fun k => ?_, fun k => ?_, fun y => ?_⟩
    · by_cases hk : k.val = 0
      · simp [hk, circuit_norm]
      · have := h3 k (by omega)
        simp only [hk, circuit_norm, eval_placeE]
        simpa [eV] using this
    · by_cases hk : k.val = 0
      · simp [hk, circuit_norm]
      · have := h4 k (by omega)
        simp only [hk, circuit_norm, eval_placeE]
        simpa [eV] using this
    · by_cases hk : (jqm 32 y).1.val = 0
      · simp [Fin.eta, hk, circuit_norm]
      · have := h5 (jqm 32 y).1 (by omega) (jqm 32 y).2
        simp only [Fin.eta, hk, circuit_norm]
        simpa [eV] using this



/-! ### The gated forest root row -/

set_option maxHeartbeats 2000000 in
/-- A forest root row's cells and its enable bit. -/
structure FRowG (N a T : ℕ) (F : Type) where
  base : FRowT N a T F
  on : F
deriving ProvableStruct

def frootMainG (d : ℕ) (r : Var (FRowG N a T) (F p)) : Circuit (F p) Unit := do
  (walkChannelNT N a d).pullIf r.on ⟨r.base.m.cfg, r.base.m.b, r.base.m.lf, r.base.v⟩
  assertZero (r.on * (r.on - 1))
  Circuit.forEach (Vector.ofFn fun k : Fin N =>
    exprSumL (List.ofFn fun t : Fin T => r.base.sel[k][t]) - 1) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * T) =>
    r.base.sel[(jqm T y).1][(jqm T y).2] * (r.base.sel[(jqm T y).1][(jqm T y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * T) =>
    r.base.sel[(jqm T y).1][(jqm T y).2] *
      (placeE d r.base.m.b[(jqm T y).1] - Expression.const (((jqm T y).2.val : ℕ) : F p))) assertZero
  Circuit.forEach (Vector.ofFn fun z : Fin (N * T * 32) =>
    r.base.sel[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm T (jqm (N := N * T) 32 z).1).2] *
      (r.base.v[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm (N := N * T) 32 z).2] -
        r.base.m.R[(jqm T (jqm (N := N * T) 32 z).1).2][(jqm (N := N * T) 32 z).2])) assertZero
  (openChannelFT N a T d).emit r.on r.base.m

instance frootElaboratedG (d : ℕ) : ElaboratedCircuit (F p) (FRowG N a T) unit (frootMainG d) := by
  elaborate_circuit

/-- **The gated forest root row.** Sound for any witness: an enabled row pushes `openT` with its
guarantee (`frootSoundT`). -/
def frootG (d : ℕ) (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) :
    GeneralFormalCircuit (F p) (FRowG N a T) unit where
  name := "rootG"
  main := frootMainG d
  elaborated := frootElaboratedG d
  ProverAssumptions x _ _ := (x.on = 0 ∨ x.on = 1) ∧
    (x.on = 1 → WalkGNT d (⟨x.base.m.cfg, x.base.m.b, x.base.m.lf, x.base.v⟩ : WMsgN N a (F p))) ∧
    FRootOKT d x.base
  Spec _ _ _ := True
  channelsWithRequirements := [(openChannelFT N a T d).toRaw]
  requirementsChannelsLawful := by
    intro input offset
    simp only [frootMainG, circuit_norm, seval]
    intro env h
    exact Or.inr (bool_of h.1)
  soundness := by
    circuit_proof_start [frootMainG, walkChannelNT, openChannelFT]
    obtain ⟨⟨⟨hc, hb, hl, hR⟩, hv, hs⟩, hon⟩ := h_input
    subst hc hb hl hR hv hs hon
    obtain ⟨hW, hB, h1, h2, h3, h4⟩ := h_holds
    have eV : ∀ {m n : ℕ} (x : ProvableVector (fields m) n (Expression (F p))) (j : ℕ) (hj : j < n),
        (eval env x)[j] = x[j].map (Expression.eval env) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine ⟨bool_of hB, fun hne => ?_⟩
    refine frootSoundT hd hp hT ⟨⟨input_var_base_m_cfg.map (Expression.eval env), eval env input_var_base_m_b,
      eval env input_var_base_m_lf, eval env input_var_base_m_R⟩, eval env input_var_base_v,
      eval env input_var_base_sel⟩ (hW ((bool_of hB).resolve_left hne)) ⟨fun k => ?_, fun y => ?_, fun y => ?_,
      fun z => ?_⟩
    · have := h1 k
      simp only [eval_exprSumL, List.map_ofFn, List.sum_ofFn] at this
      simpa [eV] using this
    · simpa [eV] using h2 y
    · have := h3 y
      simp only [eval_placeE] at this
      simpa [eV, circuit_norm] using this
    · simpa [eV] using h4 z
  completeness := by
    circuit_proof_start [frootMainG, walkChannelNT, openChannelFT]
    obtain ⟨⟨⟨hc, hb, hl, hR⟩, hv, hs⟩, hon⟩ := h_input
    subst hc hb hl hR hv hs hon
    obtain ⟨hB, hW, h1, h2, h3, h4⟩ := h_assumptions
    have eV : ∀ {m n : ℕ} (x : ProvableVector (fields m) n (Expression (F p))) (j : ℕ) (hj : j < n),
        (eval env.toEnvironment x)[j] = x[j].map (Expression.eval env.toEnvironment) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine ⟨hW, by rcases hB with h | h <;> rw [h] <;> ring, fun k => ?_, fun y => ?_, fun y => ?_,
      fun z => ?_⟩
    · simp only [eval_exprSumL, List.map_ofFn, List.sum_ofFn]
      simpa [eV] using h1 k
    · simpa [eV] using h2 y
    · simp only [eval_placeE]
      simpa [eV, circuit_norm] using h3 y
    · simpa [eV] using h4 z

/-! ### Witness programs -/

section Programs
open Witgen

/-- The prover's hint table: row `t * N + k` holds slot k's value at level t (32 bytes), then its
sibling's value at level t (32 bytes). -/
def walkKey : String := "walk"

/-- A message's cells. -/
def cs {m : ℕ} (v : Vector (Expression (F p)) m) : Vector (Cell (F p)) m := v.map Slice.cell
def csV {m n : ℕ} (v : ProvableVector (fields m) n (Expression (F p))) :
    ProvableVector (fields m) n (Cell (F p)) := v.map cs

/-- The hint at level t, slot k, column c. -/
def hintAt (t : ℕ) (k : Fin N) (c : ℕ) (hc : c < 64) : FExpr (F p) :=
  .hintGet walkKey 64 (.const (UInt64.ofNat (t * N + k.val))) ⟨c, hc⟩

/-- 1 where the condition holds, else 0. -/
def ind (b : BExpr (F p)) : FExpr (F p) := .ite b (.const 1) (.const 0)

/-- The first slot j whose place is the sibling place `sb`. -/
def firstAt (pl : Fin N → FExpr (F p)) (sb : FExpr (F p)) (j : Fin N) : BExpr (F p) :=
  (List.finRange N).foldl (fun acc j' => if j'.val < j.val then .and acc (.not (.feq (pl j') sb))
    else acc) (.feq (pl j) sb)

/-- **A level row's input**, from the message of the level above (`walk (t + 1)`) and the hints. -/
def levelInput (t : ℕ) (msg : Var (WMsgN N a) (F p)) : LRowG N a (Cell (F p)) :=
  let vv : Fin N → Fin 32 → FExpr (F p) := fun k c => hintAt t k c.val (by omega)
  let ss : Fin N → Fin 32 → FExpr (F p) := fun k c => hintAt t k (32 + c.val) (by omega)
  let low : Fin N → FExpr (F p) := fun k => .expr (lowE t msg.b[k])
  let pl : Fin N → FExpr (F p) := fun k => .expr (placeE t msg.b[k])
  let sb : Fin N → FExpr (F p) := fun k => .expr (sibE t msg.b[k])
  let sel : Fin N → Fin N → FExpr (F p) := fun k j => ind (firstAt pl (sb k) j)
  let tot : Fin N → FExpr (F p) := fun k =>
    (List.finRange N).foldl (fun acc j => .add acc (sel k j)) (.const 0)
  ⟨⟨⟨cs msg.cfg, csV msg.b, csV msg.lf, Vector.ofFn fun k => Vector.ofFn fun c => .witness (vv k c)⟩,
    csV msg.v,
    Vector.ofFn fun k => Vector.ofFn fun c => .witness (ss k c),
    Vector.ofFn fun k => Vector.ofFn fun c =>
      .witness (.add (vv k c) (.mul (low k) (FExpr.sub (ss k c) (vv k c)))),
    Vector.ofFn fun k => Vector.ofFn fun c =>
      .witness (.add (ss k c) (.mul (low k) (FExpr.sub (vv k c) (ss k c)))),
    Vector.ofFn fun k => .witness (if k.val = 0 then .const 0 else ind (.feq (pl k) (pl (prev k)))),
    Vector.ofFn fun k => .witness (if k.val = 0 then .const 0 else .inv (FExpr.sub (pl k) (pl (prev k)))),
    Vector.ofFn fun k => Vector.ofFn fun j => .witness (sel k j),
    Vector.ofFn fun k => Vector.ofFn fun j =>
      .witness (.mul (FExpr.sub (.const 1) (tot k)) (.inv (FExpr.sub (pl j) (sb k))))⟩,
    .witness (.const 1)⟩

/-- A level row's padding: disabled; every slot a copy (`e = 1`: a disabled row's first slot is not
marked first, so its place equals itself as a previous one); the inverses `n = -1`. -/
def padL : LRowG N a (F p) :=
  ⟨⟨⟨Vector.replicate 32 0, Vector.replicate N (Vector.replicate a 0),
      Vector.replicate N (Vector.replicate 32 0), Vector.replicate N (Vector.replicate 32 0)⟩,
    Vector.replicate N (Vector.replicate 32 0), Vector.replicate N (Vector.replicate 32 0),
    Vector.replicate N (Vector.replicate 32 0), Vector.replicate N (Vector.replicate 32 0),
    Vector.replicate N 1, Vector.replicate N 0,
    Vector.replicate N (Vector.replicate N 0), Vector.replicate N (Vector.replicate N (-1))⟩, 0⟩

/-- **The slot row's input**, from the message `walk 0`: the difference bits of the positions, the
equality flags and inverses. -/
def slotInput (msg : Var (WMsgN N a) (F p)) : SRowG N a (Cell (F p)) :=
  let pl : Fin N → FExpr (F p) := fun k => .expr (placeE 0 msg.b[k])
  let df : Fin N → FExpr (F p) := fun k => FExpr.sub (pl k) (pl (prev k))
  ⟨⟨cs msg.cfg, csV msg.b, csV msg.lf,
    Vector.ofFn fun k => Vector.ofFn fun i : Fin a =>
      .witness (if k.val = 0 then .const 0 else
        .ofU64 (U64Expr.testBit (.val (df k)) (.const (UInt64.ofNat i.val)))),
    Vector.ofFn fun k => .witness (if k.val = 0 then .const 0 else ind (.feq (pl k) (pl (prev k)))),
    Vector.ofFn fun k => .witness (if k.val = 0 then .const 0 else .inv (df k))⟩,
    .witness (.const 1)⟩

/-- The slot row's padding: disabled, every slot but the first a copy. -/
def padS : SRowG N a (F p) :=
  ⟨⟨Vector.replicate 32 0, Vector.replicate N (Vector.replicate a 0),
    Vector.replicate N (Vector.replicate 32 0), Vector.replicate N (Vector.replicate a 0),
    Vector.ofFn fun k => if k.val = 0 then 0 else 1, Vector.replicate N 0⟩, 0⟩

/-- **The root row's input**, from the public opening: each slot's tree, and its root as the top
value. -/
def rootInput (d : ℕ) (msg : Var (OMsgFT N a T) (F p)) : FRowG N a T (Cell (F p)) :=
  let pd : Fin N → FExpr (F p) := fun k => .expr (placeE d msg.b[k])
  ⟨⟨⟨cs msg.cfg, csV msg.b, csV msg.lf, csV msg.R⟩,
    Vector.ofFn fun k => Vector.ofFn fun c : Fin 32 =>
      .witness (.listGet (List.ofFn fun t : Fin T => .expr msg.R[t][c]) (.val (pd k))),
    Vector.ofFn fun k => Vector.ofFn fun t : Fin T =>
      .witness (ind (.feq (pd k) (.const ((t.val : ℕ) : F p))))⟩,
    .witness (.const 1)⟩

/-- The root row's padding: disabled, every slot in tree 0. -/
def padR : FRowG N a T (F p) :=
  ⟨⟨⟨Vector.replicate 32 0, Vector.replicate N (Vector.replicate a 0),
      Vector.replicate N (Vector.replicate 32 0), Vector.replicate T (Vector.replicate 32 0)⟩,
    Vector.replicate N (Vector.replicate 32 0),
    Vector.replicate N (Vector.ofFn fun t : Fin T => if t.val = 0 then 1 else 0)⟩, 0⟩

end Programs

/-! ### Components -/

/-- The root row, one per pulled forest opening; generated from the public opening. -/
def frootCompTG (d : ℕ) (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) : Component (F p) where
  circuit := frootG (N := N) d hd hp hT
  generation := .demand {
    trigger := .pull
    channel := openChannelFT N a T d
    input msg := pure (rootInput d msg)
    padding := padR
  }


/-- A level row; generated from the level above and the hint table. -/
def levelCompNTG (t : ℕ) (ht : t < a) (hp : 2 ^ a < p) : Component (F p) where
  circuit := rowG (N := N) t ht hp
  generation := .demand {
    trigger := .pull
    channel := walkChannelNT N a (t + 1)
    input msg := pure (levelInput t msg)
    padding := padL
  }

/-- The slot row; generated from the positions. -/
def slotCompNTG (hp : 2 ^ (a + 1) < p) : Component (F p) where
  circuit := slotG (N := N) (a := a) hp
  generation := .demand {
    trigger := .pull
    channel := walkChannelNT N a 0
    input msg := pure (slotInput msg)
    padding := padS
  }

/-! ### The verifier and the ensemble -/

def verifierFTG (d : ℕ) : Verifier.Program (F p) (OMsgFT N a T) where
  main input := Verifier.pull (openChannelFT N a T d) input
  Spec input _ := ForestGT d input
  soundness data h := by
    simp only [circuit_norm, openChannelFT] at h ⊢
    exact h

omit [Fact p.Prime] p_large_enough in
theorem pow_lt_ofTG {a : ℕ} (hp : 2 ^ (a + 1) < p) : 2 ^ a < p :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hp

/-- The tables, pullers before pushers. -/
def tablesFTG (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) : List (Component (F p)) :=
  frootCompTG (N := N) d hd (pow_lt_ofTG hp) hT ::
    (List.ofFn fun i : Fin d => levelCompNTG (N := N) (d - 1 - i) (by omega) (pow_lt_ofTG hp)) ++
    [slotCompNTG (N := N) hp, Slice.vertexComponent, bytes.component, byteXor.component]

/-- The channels, in rank order. -/
def channelsFTG (d : ℕ) : List (RawChannel (F p)) :=
  (openChannelFT N a T d).toRaw ::
    (List.ofFn fun i : Fin (d + 1) => (walkChannelNT (p := p) N a (d - i)).toRaw) ++
    [Slice.vertexChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw]

/-! ### The tables' channels and names -/

section
variable {d : ℕ} {hd : d ≤ a} {hp : 2 ^ (a + 1) < p} {hT : T < p}

omit [NeZero N] p_large_enough in
theorem froot_guarTG (hp' : 2 ^ a < p) :
    (frootCompTG (p := p) (N := N) (T := T) d hd hp' hT).circuit.channelsWithGuarantees =
      [(walkChannelNT N a d).toRaw] := by
  simp [frootCompTG, frootG, frootElaboratedG, circuit_norm]
  rfl

omit [NeZero N] p_large_enough in
theorem froot_reqTG (hp' : 2 ^ a < p) :
    (frootCompTG (p := p) (N := N) (T := T) d hd hp' hT).circuit.channelsWithRequirements =
      [(openChannelFT N a T d).toRaw] := rfl

omit p_large_enough in
theorem level_guarTG (t : ℕ) (ht : t < a) (hp' : 2 ^ a < p) :
    (levelCompNTG (p := p) (N := N) t ht hp').circuit.channelsWithGuarantees =
      (walkChannelNT N a t).toRaw :: List.ofFn fun _ : Fin N => Slice.vertexChannel.toRaw := by
  simp only [levelCompNTG, rowG, rowElaboratedG, circuit_norm]
  rfl

omit p_large_enough in
theorem level_reqTG (t : ℕ) (ht : t < a) (hp' : 2 ^ a < p) :
    (levelCompNTG (p := p) (N := N) t ht hp').circuit.channelsWithRequirements =
      [(walkChannelNT N a (t + 1)).toRaw] := rfl

omit p_large_enough [NeZero N] in
theorem slot_guarNTG : (slotCompNTG (p := p) (N := N) (a := a) hp).circuit.channelsWithGuarantees = [] := by
  simp [slotCompNTG, slotG, slotElaboratedG, circuit_norm]
  rfl

omit p_large_enough [NeZero N] in
theorem slot_reqNTG : (slotCompNTG (p := p) (N := N) (a := a) hp).circuit.channelsWithRequirements =
    [(walkChannelNT N a 0).toRaw] := rfl

theorem length_tablesFTG : (tablesFTG (p := p) (N := N) (T := T) d hd hp hT).length = d + 5 := by
  simp [tablesFTG]

theorem get_frootTG (h : 0 < (tablesFTG (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesFTG (p := p) (N := N) (T := T) d hd hp hT)[0] = frootCompTG (N := N) d hd (pow_lt_ofTG hp) hT := rfl

theorem get_levelTG (j : ℕ) (hj : j < d)
    (h : j + 1 < (tablesFTG (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesFTG (p := p) (N := N) (T := T) d hd hp hT)[j + 1] =
      levelCompNTG (N := N) (d - 1 - j) (by omega) (pow_lt_ofTG hp) := by
  simp only [tablesFTG]
  rw [List.getElem_append_left (by simpa using hj), List.getElem_cons_succ, List.getElem_ofFn]

theorem get_restTG (k : ℕ) (hk : k < 4)
    (h : d + 1 + k < (tablesFTG (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesFTG (p := p) (N := N) (T := T) d hd hp hT)[d + 1 + k] =
      [slotCompNTG (N := N) hp, Slice.vertexComponent, bytes.component, byteXor.component][k] := by
  simp only [tablesFTG]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_ofFn]
  congr 1
  omega

end

section
variable {d : ℕ}

omit [NeZero N] in
theorem walk_memTG {t : ℕ} (ht : t ≤ d) :
    (walkChannelNT (p := p) N a t).toRaw ∈ channelsFTG (p := p) (N := N) (T := T) (a := a) d := by
  simp only [channelsFTG, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨⟨d - t, by omega⟩, by simp only; rw [show d - (d - t) = t by omega]⟩)

omit [NeZero N] in
theorem rest_memTG : Slice.vertexChannel.toRaw ∈ channelsFTG (p := p) (N := N) (T := T) (a := a) d ∧
    bytes.channel.toRaw ∈ channelsFTG (p := p) (N := N) (T := T) (a := a) d ∧
    byteXor.channel.toRaw ∈ channelsFTG (p := p) (N := N) (T := T) (a := a) d ∧
    (openChannelFT N a T d).toRaw ∈ channelsFTG (p := p) (N := N) (T := T) (a := a) d := by
  simp [channelsFTG]

omit p_large_enough [NeZero N] in
theorem verifierF_guarTG : (verifierFTG (p := p) (N := N) (a := a) (T := T) d).channelsWithGuarantees =
    [(openChannelFT N a T d).toRaw] := by
  simp [verifierFTG, circuit_norm]

omit p_large_enough [NeZero N] in
theorem verifierF_reqTG : (verifierFTG (p := p) (N := N) (a := a) (T := T) d).channelsWithRequirements =
    [] := by
  simp [verifierFTG, circuit_norm]

end

omit [NeZero N] in
theorem lookup_namesTG : (bytes (p := p)).component.circuit.name = "bytes" ∧
    (byteXor (p := p)).component.circuit.name = "byte_xor" ∧
    (bytes (p := p)).channel.toRaw.name = "bytes" ∧ (byteXor (p := p)).channel.toRaw.name = "byte_xor" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The forest ensemble** (any N ≥ 1 slots, a bits, depth d ≤ a, T trees). -/
def ensembleFTG (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) : Ensemble (F p) (OMsgFT N a T) where
  tables := tablesFTG d hd hp hT
  unique_names := by
    have e : (tablesFTG (p := p) (N := N) (T := T) d hd hp hT).map (fun t : Component (F p) => t.circuit.name) =
        ("rootG" :: List.ofFn fun i : Fin d => "levelG" ++ toString (d - 1 - i)) ++
          ["slotG", "vertex", "bytes", "byte_xor"] := by
      simp [tablesFTG, List.map_ofFn, Function.comp_def, frootCompTG, frootG, levelCompNTG, rowG,
        slotCompNTG, slotG, Slice.vertexComponent, Slice.row, lookup_namesTG]
    rw [e]
    refine nodup_names (c := 'l') "levelG" "rootG" _ (fun i : Fin d => d - 1 - i)
      (fun i j h => Fin.ext (by simp only at h; omega)) (by decide) (by decide) ?_ ?_ ?_
    all_goals decide
  channels := channelsFTG d
  unique_channel_names := by
    have e : (channelsFTG (p := p) (N := N) (T := T) (a := a) d).map (fun c : RawChannel (F p) => c.name) =
        ("openT" :: List.ofFn fun i : Fin (d + 1) => "walkT" ++ toString (d - i)) ++
          ["vertex", "bytes", "byte_xor"] := by
      simp [channelsFTG, List.map_ofFn, Function.comp_def, walkChannelNT, openChannelFT, Channel.toRaw,
        Slice.vertexChannel]
      exact ⟨rfl, rfl⟩
    rw [e]
    refine nodup_names (c := 'w') "walkT" "openT" _ (fun i : Fin (d + 1) => d - i)
      (fun i j h => Fin.ext (by simp only at h; omega)) (by decide) (by decide) ?_ ?_ ?_
    all_goals decide
  verifier := verifierFTG d
  ProverInput := fields (d * N * 64)
  hintTables := [⟨walkKey, 64, 0, d * N⟩]
  tables_channels := by
    intro t ht c hc
    have hp' := pow_lt_ofTG hp
    obtain ⟨rv, rb, rx, ro⟩ := rest_memTG (p := p) (N := N) (T := T) (a := a) (d := d)
    simp only [tablesFTG, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil,
      or_false] at ht
    rw [GeneralFormalCircuit.channels, List.mem_append] at hc
    rcases ht with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl | rfl
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq (froot_guarTG hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_memTG le_rfl
      · have h := Proto.mem_of_eq (froot_reqTG hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact ro
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq (level_guarTG _ _ hp') hc
        simp only [List.mem_cons, List.mem_ofFn] at h
        rcases h with h | ⟨_, h⟩
        · rw [h]; exact walk_memTG (by omega)
        · rw [← h]; exact rv
      · have h := Proto.mem_of_eq (level_reqTG _ _ hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_memTG (by omega)
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq slot_guarNTG hc
        simp at h
      · have h := Proto.mem_of_eq slot_reqNTG hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_memTG (by omega)
    · obtain ⟨g4, r4⟩ := (Proto.comp_channels (p := p)).2.2.2.2.2.2
      rcases hc with hc | hc
      · have h := Proto.mem_of_eq g4 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact rb
        · exact rx
      · have h := Proto.mem_of_eq r4 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact rv
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq Proto.bytes_guar hc
        simp at h
      · have h := Proto.mem_of_eq Proto.bytes_req hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact rb
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq Proto.byteXor_guar hc
        simp at h
      · have h := Proto.mem_of_eq Proto.byteXor_req hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact rx
  verifier_channels := by
    intro c hc
    simp only [Verifier.Program.channels, verifierF_guarTG, verifierF_reqTG, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; exact (rest_memTG (p := p) (N := N) (T := T) (a := a) (d := d)).2.2.2

/-! ### Soundness -/

open Classical in
/-- The channels' rank: `openF` first, then the walk from level d down to level 0, then the vertex
hash and the lookups. Table i pushes only rank-i channels and pulls only channels of higher rank. -/
noncomputable def rankFTG (d : ℕ) (c : RawChannel (F p)) : ℕ :=
  if c.name = "openT" then 0 else if c.name = "vertex" then d + 2 else if c.name = "bytes" then d + 3
  else if c.name = "byte_xor" then d + 4
  else if h : ∃ t, c.name = "walkT" ++ toString t then d - Nat.find h + 1 else 0

section
variable {d : ℕ}

omit p_large_enough [NeZero N] in
theorem rankF_openTG : rankFTG (p := p) d (openChannelFT N a T d).toRaw = 0 := by
  rw [rankFTG, if_pos (show (openChannelFT (p := p) N a T d).toRaw.name = "openT" from rfl)]

omit p_large_enough in
theorem rankF_vertexTG : rankFTG (p := p) d Slice.vertexChannel.toRaw = d + 2 := by
  rw [rankFTG, show Slice.vertexChannel.toRaw.name = "vertex" from rfl, if_neg (by decide), if_pos rfl]

theorem rankF_bytesTG : rankFTG (p := p) d bytes.channel.toRaw = d + 3 := by
  rw [rankFTG, (lookup_namesTG (p := p)).2.2.1, if_neg (by decide), if_neg (by decide),
    if_pos rfl]

theorem rankF_byteXorTG : rankFTG (p := p) d byteXor.channel.toRaw = d + 4 := by
  rw [rankFTG, (lookup_namesTG (p := p)).2.2.2, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]

omit p_large_enough [NeZero N] in
theorem rankF_walkTG (t : ℕ) : rankFTG (p := p) d (walkChannelNT N a t).toRaw = d - t + 1 := by
  have hn : (walkChannelNT (p := p) N a t).toRaw.name = "walkT" ++ toString t := rfl
  have hw : ("walkT" : String).toList.head? = some 'w' := by decide
  have h : ∃ t', (walkChannelNT (p := p) N a t).toRaw.name = "walkT" ++ toString t' := ⟨t, hn⟩
  rw [rankFTG, hn, if_neg (ne_of_head hw (by decide)), if_neg (ne_of_head hw (by decide)),
    if_neg (ne_of_head hw (by decide)), if_neg (ne_of_head hw (by decide)), ← hn, dif_pos h]
  have hs := Nat.find_spec h
  rw [← name_inj "walkT" (hn.symm.trans hs)]

end

/-- **Ensemble soundness, any N, a, d ≤ a, T.** For any balance check: if a witness for the public
forest opening satisfies all table constraints and balances every channel, the public opening
satisfies `ForestGT`: sorted bit positions in the T trees, and a valuation consistent along every
path under FlashProve's vertex hash with the public leaf digests at the leaves and each tree's
public root at its top. -/
theorem soundnessFTG (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) (balance : Balance (F p)) :
    (ensembleFTG (N := N) d hd hp hT).Soundness balance (fun _ _ => True) (ForestGT d) := by
  have hp' := pow_lt_ofTG hp
  obtain ⟨g4, r4⟩ := (Proto.comp_channels (p := p)).2.2.2.2.2.2
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    apply Proto.soundChannels_of_rank _ (rankFTG d)
    · intro i hi c hc
      simp only [Air.Flat.ChannelInterface.channelsWithGuarantees_component, ensembleFTG] at hc
      have hl : i < d + 5 := by simpa [ensembleFTG, length_tablesFTG] using hi
      rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ d) ∨ d + 1 ≤ i by omega) with h0 | ⟨h1, h2⟩ | h3
      · subst h0
        rw [get_frootTG] at hc
        have h := Proto.mem_of_eq (froot_guarTG hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_walkTG]; omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [get_levelTG j (by omega)] at hc
        have h := Proto.mem_of_eq (level_guarTG _ _ hp') hc
        simp only [List.mem_cons, List.mem_ofFn] at h
        rcases h with h | ⟨_, h⟩
        · rw [h, rankF_walkTG]; omega
        · rw [← h, rankF_vertexTG]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - d - 1, by omega⟩
        rw [get_restTG k (by omega)] at hc
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · have h := Proto.mem_of_eq slot_guarNTG hc; simp at h
        · have h := Proto.mem_of_eq g4 hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · rw [rankF_bytesTG]; omega
          · rw [rankF_byteXorTG]; omega
        · have h := Proto.mem_of_eq Proto.bytes_guar hc; simp at h
        · have h := Proto.mem_of_eq Proto.byteXor_guar hc; simp at h
    · intro i hi c hc
      simp only [Air.Flat.ChannelInterface.channelsWithRequirements_component, ensembleFTG] at hc
      have hl : i < d + 5 := by simpa [ensembleFTG, length_tablesFTG] using hi
      rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ d) ∨ d + 1 ≤ i by omega) with h0 | ⟨h1, h2⟩ | h3
      · subst h0
        rw [get_frootTG] at hc
        have h := Proto.mem_of_eq (froot_reqTG hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_openTG]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [get_levelTG j (by omega)] at hc
        have h := Proto.mem_of_eq (level_reqTG _ _ hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_walkTG]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - d - 1, by omega⟩
        rw [get_restTG k (by omega)] at hc
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · have h := Proto.mem_of_eq slot_reqNTG hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_walkTG]; omega
        · have h := Proto.mem_of_eq r4 hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_vertexTG]
        · have h := Proto.mem_of_eq Proto.bytes_req hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_bytesTG]
        · have h := Proto.mem_of_eq Proto.byteXor_req hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_byteXorTG]
    · exact verifierF_reqTG
    · intro c hc
      simp only [ensembleFTG, channelsFTG, List.mem_append, List.mem_cons, List.mem_ofFn,
        List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensembleFTG, tablesFTG, List.mem_append, List.mem_cons, List.mem_ofFn,
      List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

/-! ### Against the compiled verifier's `runForest` -/

section
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

omit p_large_enough [NeZero N] in
/-- **A forest opening against `runForest`.** Under `ForestGT` (what `soundnessFTG` gives), let φ map
byte digests to the oracle's digests so that FlashProve's vertex hash under cfg becomes g's node
hash, the forest's tree roots be the images of the public roots, its opened leaf numbers strictly
increasing and exactly the slots' positions, and each check's leaf hash under g the image of its
slot's public leaf digest. Then for some `Fo.need` sibling digests, `runForest Fo` says yes under g.
(The hash map φ is the bridge from bytes to `typedOracleFamily`; FlashProve states none,
`Joined/WalkAt.lean`: "Nothing says how g comes from a hash on strings".) -/
theorem runForest_of_forestGTG {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily lam K L)) (Fo : Forest lam L) {d : ℕ} (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : OMsgFT N a T (F p)} (hG : ForestGT d m) (φ : ByteArray → Dig lam)
    (hφ : ∀ x y, φ (vhT (toBA m.cfg) x y) = nodeG g (φ x) (φ y))
    (hR : ∀ x, Fo.treeRoot x = φ (rootOfT m x)) (hidx : Fo.idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ k : Fin N, posN m.b[k] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ k : Fin N, posN m.b[k] = e.1 * 2 ^ Fo.depth + e.2.j →
      g OracleName.leaf e.2.inp = φ (toBA m.lf[k])) :
    ∃ s : List (Dig lam), s.length = Fo.need ∧ (runForest (K := K) Fo s).det g = true := by
  subst hFd
  exact runForest_of_walkOK g Fo hd hG.2.1 (walkOK_map _ _ φ hφ hG.2.2.2) (fun k => (hR _).symm)
    hidx hmem hleaf

end



end FlashVerify.Merkle.ForestGen
