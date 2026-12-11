import FlashVerify.Lane.Layers.K5GroupHear
import FlashVerify.Lane.Lookup.K3LayCourse

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1: the generic Sum composite as ops (lead ruling 181, shape A)

Gadget layer. One masked sumcheck WITH ENDS (upstream `MaskedSum.Call` with `ends = some e`), run
round by round as four ops on an abstract state, generic in the call's lead, its variables (all
`.point z d`, the point `z` PER-PROOF and supplied per round as an op argument) and its ends. It is
K5's `K5GroupSeq.hstep` cases `beg`/`rnd`/`yr`/`val` restricted to a sum, with three changes the
consumer (K3 piece 4, `K3LaySeq.Op`) requires:
* the variable rounds are `.point z d` with `z` an ARGUMENT of the step (a circuit input cell), never
  a plan constant (a circuit-family parameter may depend only on plan/config);
* the Y round REFUSES `isZeroE β = true` (G10 NonZero), so `β ≠ 0` comes out of the run;
* the values round logs ALL of `K3Tie.wholeW`: the end values behind the sum's own slots with factor
  β, then 0 under each own slot with factor −1 (both runs are fixed by the plan constants
  `slot`, `own` and the cells `vals`, `β`).
The step on a view also checks that the round draws elements alone (`alone`: no position, no
trit); at the circuit layer that is a fact of the round's entry, which the consumer discharges.

* `Op`, `SS` (claim, β, target `tp`, log `ev` in `K3Log.Ev`), `sstep`, `sstepV`, `srun`.
* `sumPlan L ps e slot`: the plan entries of one sum of `ptCall L ps e`.
* **`sum_of_ops`**: a run of `srun` over `sumPlan` on window `w` gives `SumSpec`.
* `SumSpec`: `SumOk`'s chunk-side fields plus the values (claim, β, log, its writes and heard
  values) at VALUE level.
* Adapters `sumOk_of`, `stepOk_of`, `bitsOk_of`; call equations `levelCall_eq`, `bitsCall_eq`,
  `noVar_eq`.
-/

namespace FlashVerify.Lane.Layers.HA.SumOps

open OnBytes (E zeroE oneE addE subE mulE isZeroE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW writesOf writesOf_append writesOf_map)
open FlashVerify.Pilot.K3Tie (W runW applyW heardOf wholeW fork1 betaR)
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.First.ProdV (elementsAlone)
open FlashVerify.Lane.Layers.K5G (padEv chalsR)
open FlashVerify.Lane.Layers.HA (chalsOf chalsOf_append)

/-! ## 1. Ops, state, step -/

/-- A round's part of one sum. `beg L`: lead `L` scalars and μ sent, ε drawn (G4). `rnd d`: one
variable round at a point, `d - 1` scalars sent, the challenge drawn. `yr dY`: Y's round (read at
0), `dY` sent, β drawn, never 0 (G5, G10). `val n`: the `n` end values sent (G1 writes). -/
inductive Op where
  | beg (L : ℕ)
  | rnd (d : ℕ)
  | yr (dY : ℕ)
  | val (n : ℕ)
  deriving DecidableEq, Repr

/-- **The sum's state at a round boundary**: the log, the running claim, β, the target `T` (the
start form's public value, set by the consumer before the begin). The log comes FIRST on purpose:
every op appends to it, so a definitional comparison of a stepped state with the old one fails at
the first field instead of unfolding field arithmetic (which overflows the kernel). -/
structure SS where
  ev : List Ev
  claim : E
  beta : E
  tp : E

/-- The values round's writes: `vals` behind the own slots with factor `β`, then 0 under each of
the `own` slots from `slot` on with factor −1 (`K3Tie.wholeW` with `slot = F.next`). -/
def valW (slot own : ℕ) (vals : List E) (β : E) : List W :=
  runW (slot + own) vals β ++ runW slot (List.replicate own zeroE) (subE zeroE oneE)
/-- The begin round's state: claim `μ + ε·T` (`μ` the scalar behind the lead), log ε and `T`. -/
def begS (L : ℕ) (sent : List E) (eps : E) (σ : SS) : SS :=
  { σ with
    claim := addE (sent.getD L zeroE) (mulE eps σ.tp)
    ev := σ.ev ++ [.chal eps, .chal σ.tp] }

/-- A point variable's round on the state: the claim through the round at the challenge; log the
challenge and the claim. -/
def stepP (z : E) (d : ℕ) (s : List E) (r : E) (σ : SS) : SS :=
  { σ with
    claim := valueAt (complete (.point z d) s σ.claim) r
    ev := σ.ev ++ [.chal r, .chal (valueAt (complete (.point z d) s σ.claim) r)] }

/-- Y's round: a point round at 0 that keeps β. -/
def stepY (dY : ℕ) (s : List E) (b : E) (σ : SS) : SS :=
  { stepP zeroE (dY + 1) s b σ with beta := b }

/-- The values round's state: the writes of `whole` and the pads. -/
def valS (n slot own : ℕ) (vals : List E) (σ : SS) : SS :=
  { σ with
    ev := σ.ev ++ (valW slot own vals σ.beta).map evOfW ++ padEv (8 * (n + own)) }

theorem begS_claim (L : ℕ) (sent : List E) (eps : E) (σ : SS) :
    (begS L sent eps σ).claim = addE (sent.getD L zeroE) (mulE eps σ.tp) := by
  simp only [begS]
theorem begS_beta (L : ℕ) (sent : List E) (eps : E) (σ : SS) : (begS L sent eps σ).beta = σ.beta := by
  simp only [begS]
theorem begS_tp (L : ℕ) (sent : List E) (eps : E) (σ : SS) : (begS L sent eps σ).tp = σ.tp := by
  simp only [begS]
theorem begS_ev (L : ℕ) (sent : List E) (eps : E) (σ : SS) :
    (begS L sent eps σ).ev = σ.ev ++ [.chal eps, .chal σ.tp] := by
  simp only [begS]
theorem stepP_claim (z : E) (d : ℕ) (s : List E) (r : E) (σ : SS) :
    (stepP z d s r σ).claim = valueAt (complete (.point z d) s σ.claim) r := by
  simp only [stepP]
theorem stepP_beta (z : E) (d : ℕ) (s : List E) (r : E) (σ : SS) : (stepP z d s r σ).beta = σ.beta := by
  simp only [stepP]
theorem stepP_tp (z : E) (d : ℕ) (s : List E) (r : E) (σ : SS) : (stepP z d s r σ).tp = σ.tp := by
  simp only [stepP]
theorem stepP_ev (z : E) (d : ℕ) (s : List E) (r : E) (σ : SS) :
    (stepP z d s r σ).ev = σ.ev ++ [.chal r, .chal (valueAt (complete (.point z d) s σ.claim) r)] := by
  simp only [stepP]
theorem stepY_claim (dY : ℕ) (s : List E) (b : E) (σ : SS) :
    (stepY dY s b σ).claim = valueAt (complete (.point zeroE (dY + 1)) s σ.claim) b := by
  simp only [stepY, stepP]
theorem stepY_beta (dY : ℕ) (s : List E) (b : E) (σ : SS) : (stepY dY s b σ).beta = b := by
  simp only [stepY, stepP]
theorem stepY_tp (dY : ℕ) (s : List E) (b : E) (σ : SS) : (stepY dY s b σ).tp = σ.tp := by
  simp only [stepY, stepP]
theorem stepY_ev (dY : ℕ) (s : List E) (b : E) (σ : SS) :
    (stepY dY s b σ).ev =
      σ.ev ++ [.chal b, .chal (valueAt (complete (.point zeroE (dY + 1)) s σ.claim) b)] := by
  simp only [stepY, stepP]
theorem valS_claim (n slot own : ℕ) (vals : List E) (σ : SS) :
    (valS n slot own vals σ).claim = σ.claim := by
  simp only [valS]
theorem valS_beta (n slot own : ℕ) (vals : List E) (σ : SS) :
    (valS n slot own vals σ).beta = σ.beta := by
  simp only [valS]
theorem valS_tp (n slot own : ℕ) (vals : List E) (σ : SS) : (valS n slot own vals σ).tp = σ.tp := by
  simp only [valS]
theorem valS_ev (n slot own : ℕ) (vals : List E) (σ : SS) :
    (valS n slot own vals σ).ev =
      σ.ev ++ (valW slot own vals σ.beta).map evOfW ++ padEv (8 * (n + own)) := by
  simp only [valS]

/-- **A round's part of the sum** (gadget layer). `slot own`: plan constants (the ledger counter at
the sum and its own slot count; read by `val`); `z`: the round's PER-PROOF point (a cell; read by
`rnd`); `sent`, `drawn`: what the round sent and drew. The Y round refuses β = 0 (G10). -/
def sstep (o : Op) (slot own : ℕ) (z : E) (σ : SS) (sent drawn : List E) : Option SS :=
  match o, drawn with
  | .beg L, [eps] => if sent.length = L + 1 then some (begS L sent eps σ) else none
  | .rnd d, [r] => if sent.length = d - 1 then some (stepP z d sent r σ) else none
  | .yr dY, [b] =>
    if sent.length = dY ∧ isZeroE b = false then some (stepY dY sent b σ) else none
  | .val n, [] => if sent.length = n then some (valS n slot own sent σ) else none
  | _, _ => none

/-- A plan entry: the op, its two plan constants, and the round's point cell. -/
structure PE where
  op : Op
  slot : ℕ
  own : ℕ
  z : E

/-- The round draws elements alone (no position, no trit). -/
def alone (r : Fmt.RoundView) : Bool := r.drawn.poss.isEmpty && r.drawn.trits.isEmpty

/-- The step on a round view. -/
def sstepV (p : PE) (σ : SS) (r : Fmt.RoundView) : Option SS :=
  if alone r then
    (scalars r.vals).bind fun sent =>
      sstep p.op p.slot p.own p.z σ sent (r.drawn.elems.map OnBytes.E.ofTriple)
  else none

/-- The step folded over plan entries and views, one for one. -/
def srun : List PE → SS → List Fmt.RoundView → Option SS
  | [], σ, [] => some σ
  | p :: pl, σ, r :: rs => (sstepV p σ r).bind fun σ' => srun pl σ' rs
  | _, _, _ => none

theorem srun_cons (p : PE) (pl : List PE) (σ σ'' : SS) (rs : List Fmt.RoundView)
    (H : srun (p :: pl) σ rs = some σ'') :
    ∃ r rs' σ1, rs = r :: rs' ∧ sstepV p σ r = some σ1 ∧ srun pl σ1 rs' = some σ'' := by
  cases rs with
  | nil => simp [srun] at H
  | cons r rs' =>
    simp only [srun, Option.bind_eq_some_iff] at H
    obtain ⟨σ1, a, b⟩ := H
    exact ⟨r, rs', σ1, rfl, a, b⟩

theorem srun_nil {σ σ' : SS} {rs : List Fmt.RoundView} (H : srun [] σ rs = some σ') :
    rs = [] ∧ σ' = σ := by
  cases rs with
  | nil => simp only [srun, Option.some.injEq] at H; exact ⟨rfl, H.symm⟩
  | cons r rs => simp [srun] at H

theorem srun_append : ∀ (a b : List PE) (σ σ'' : SS) (rs : List Fmt.RoundView),
    srun (a ++ b) σ rs = some σ'' →
      ∃ rs1 rs2 σ1, rs = rs1 ++ rs2 ∧ rs1.length = a.length ∧ srun a σ rs1 = some σ1 ∧
        srun b σ1 rs2 = some σ''
  | [], b, σ, σ'', rs, H => ⟨[], rs, σ, rfl, rfl, rfl, H⟩
  | p :: a, b, σ, σ'', rs, H => by
    obtain ⟨r, rs', σ1, rfl, h1, H'⟩ := srun_cons p (a ++ b) σ σ'' rs H
    obtain ⟨rs1, rs2, σ2, rfl, hl, ha, hb⟩ := srun_append a b σ1 σ'' rs' H'
    refine ⟨r :: rs1, rs2, σ2, rfl, by simp [hl], ?_, hb⟩
    simp [srun, h1, ha]

/-! ## 2. Each op inverted -/

theorem drawn_len {r : Fmt.RoundView} {l : List E} (h : r.drawn.elems.map OnBytes.E.ofTriple = l) :
    r.drawn.elems.length = l.length := by
  rw [← h, List.length_map]

theorem roundOf_of {r : Fmt.RoundView} {sent : List E} {x : E} {n : ℕ}
    (hs : scalars r.vals = some sent) (hl : sent.length = n)
    (hd : r.drawn.elems.map OnBytes.E.ofTriple = [x]) :
    roundOf n 1 r = some (sent, [x]) := by
  have hc : (sent.length == n && r.drawn.elems.length == 1) = true := by simp [hl, drawn_len hd]
  simp only [roundOf, hs, Option.bind_some, hc, if_true, hd]

theorem sstepV_inv {p : PE} {σ σ' : SS} {r : Fmt.RoundView} (H : sstepV p σ r = some σ') :
    alone r = true ∧ ∃ sent, scalars r.vals = some sent ∧
      sstep p.op p.slot p.own p.z σ sent (r.drawn.elems.map OnBytes.E.ofTriple) = some σ' := by
  unfold sstepV at H
  split_ifs at H with ha
  obtain ⟨sent, hs, H⟩ := Option.bind_eq_some_iff.mp H
  exact ⟨ha, sent, hs, H⟩

theorem inv_beg {L slot own : ℕ} {z : E} {σ σ' : SS} {r : Fmt.RoundView}
    (H : sstepV ⟨.beg L, slot, own, z⟩ σ r = some σ') :
    alone r = true ∧ ∃ sent eps, scalars r.vals = some sent ∧ sent.length = L + 1 ∧
      r.drawn.elems.map OnBytes.E.ofTriple = [eps] ∧ σ' = begS L sent eps σ := by
  obtain ⟨ha, sent, hs, H⟩ := sstepV_inv H
  refine ⟨ha, ?_⟩
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨eps, _ | ⟨y, t⟩⟩
  · simp [sstep] at H
  · simp only [sstep] at H
    split_ifs at H with hl
    simp only [Option.some.injEq] at H
    exact ⟨sent, eps, hs, hl, rfl, H.symm⟩
  · simp [sstep] at H

theorem inv_rnd {d slot own : ℕ} {z : E} {σ σ' : SS} {r : Fmt.RoundView}
    (H : sstepV ⟨.rnd d, slot, own, z⟩ σ r = some σ') :
    alone r = true ∧ ∃ s x, roundOf (d - 1) 1 r = some (s, [x]) ∧ σ' = stepP z d s x σ := by
  obtain ⟨ha, sent, hs, H⟩ := sstepV_inv H
  refine ⟨ha, ?_⟩
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [sstep] at H
  · simp only [sstep] at H
    split_ifs at H with hl
    simp only [Option.some.injEq] at H
    exact ⟨sent, x, roundOf_of hs hl hd, H.symm⟩
  · simp [sstep] at H

theorem inv_yr {dY slot own : ℕ} {z : E} {σ σ' : SS} {r : Fmt.RoundView}
    (H : sstepV ⟨.yr dY, slot, own, z⟩ σ r = some σ') :
    alone r = true ∧ ∃ s b, roundOf dY 1 r = some (s, [b]) ∧ isZeroE b = false ∧
      σ' = stepY dY s b σ := by
  obtain ⟨ha, sent, hs, H⟩ := sstepV_inv H
  refine ⟨ha, ?_⟩
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [sstep] at H
  · simp only [sstep] at H
    split_ifs at H with hl
    simp only [Option.some.injEq] at H
    exact ⟨sent, x, roundOf_of hs hl.1 hd, hl.2, H.symm⟩
  · simp [sstep] at H

theorem inv_val {n slot own : ℕ} {z : E} {σ σ' : SS} {r : Fmt.RoundView}
    (H : sstepV ⟨.val n, slot, own, z⟩ σ r = some σ') :
    alone r = true ∧ ∃ vals, scalars r.vals = some vals ∧ vals.length = n ∧
      r.drawn.elems.map OnBytes.E.ofTriple = [] ∧ σ' = valS n slot own vals σ := by
  obtain ⟨ha, sent, hs, H⟩ := sstepV_inv H
  refine ⟨ha, ?_⟩
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨x, t⟩
  · simp only [sstep] at H
    split_ifs at H with hl
    simp only [Option.some.injEq] at H
    exact ⟨sent, hs, hl, rfl, H.symm⟩
  · simp [sstep] at H

/-! ## 3. The variable rounds -/

/-- The point variables of `(z, d)` pairs. -/
def ptVars (ps : List (E × ℕ)) : List Var := ps.map fun p => .point p.1 p.2

/-- **The call of one sum with point variables**: lead `L`, variables `ps`, ends `e`. -/
def ptCall (L : ℕ) (ps : List (E × ℕ)) (e : Ends) : Call := ⟨L, ptVars ps, some e⟩

/-- The variable rounds' plan entries. -/
def varPlan (ps : List (E × ℕ)) : List PE := ps.map fun p => ⟨.rnd p.2, 0, 0, p.1⟩

/-- **The plan entries of one sum** of `ptCall L ps e`, ledger counter `slot` at the sum. -/
def sumPlan (L : ℕ) (ps : List (E × ℕ)) (e : Ends) (slot : ℕ) : List PE :=
  ⟨.beg L, 0, 0, zeroE⟩ :: (varPlan ps ++
    [⟨.yr e.dY, 0, 0, zeroE⟩, ⟨.val e.n, slot, ownSlots (ptCall L ps e).all, zeroE⟩])

/-- The variable rounds on the state. -/
def runP : List (E × ℕ) → List (List E × E) → SS → SS
  | [], _, σ => σ
  | _ :: _, [], σ => σ
  | p :: ps, (s, r) :: l, σ => runP ps l (stepP p.1 p.2 s r σ)

theorem runP_nil (l : List (List E × E)) (σ : SS) : runP [] l σ = σ := by
  cases l <;> simp only [runP]

theorem runP_nil' (p : E × ℕ) (ps : List (E × ℕ)) (σ : SS) : runP (p :: ps) [] σ = σ := by
  simp only [runP]

theorem runP_cons (p : E × ℕ) (ps : List (E × ℕ)) (s : List E) (r : E) (l : List (List E × E))
    (σ : SS) : runP (p :: ps) ((s, r) :: l) σ = runP ps l (stepP p.1 p.2 s r σ) := by
  simp only [runP]

theorem after_nil (l : List (List E × E)) (c : E) : after [] l c = c := by
  cases l <;> simp only [after]

theorem after_nil' (v : Var) (vs : List Var) (c : E) : after (v :: vs) [] c = c := by
  simp only [after]

theorem chalsR_nil (l : List (List E × E)) (c : E) : chalsR [] l c = [] := by
  cases l <;> simp only [chalsR]

theorem chalsR_nil' (v : Var) (vs : List Var) (c : E) : chalsR (v :: vs) [] c = [] := by
  simp only [chalsR]

theorem ptVars_cons (p : E × ℕ) (ps : List (E × ℕ)) :
    ptVars (p :: ps) = .point p.1 p.2 :: ptVars ps := by
  simp only [ptVars, List.map_cons]

theorem runP_claim : ∀ (ps : List (E × ℕ)) (l : List (List E × E)) (σ : SS),
    (runP ps l σ).claim = after (ptVars ps) l σ.claim
  | [], l, σ => by rw [runP_nil, ptVars, List.map_nil, after_nil]
  | p :: ps, [], σ => by rw [runP_nil', ptVars_cons, after_nil']
  | p :: ps, (s, r) :: l, σ => by
    rw [runP_cons, runP_claim ps l, stepP_claim, ptVars_cons, after]

theorem runP_beta : ∀ (ps : List (E × ℕ)) (l : List (List E × E)) (σ : SS),
    (runP ps l σ).beta = σ.beta
  | [], l, σ => by rw [runP_nil]
  | p :: ps, [], σ => by rw [runP_nil']
  | p :: ps, (s, r) :: l, σ => by rw [runP_cons, runP_beta ps l, stepP_beta]

theorem runP_tp : ∀ (ps : List (E × ℕ)) (l : List (List E × E)) (σ : SS),
    (runP ps l σ).tp = σ.tp
  | [], l, σ => by rw [runP_nil]
  | p :: ps, [], σ => by rw [runP_nil']
  | p :: ps, (s, r) :: l, σ => by rw [runP_cons, runP_tp ps l, stepP_tp]

theorem runP_ev : ∀ (ps : List (E × ℕ)) (l : List (List E × E)) (σ : SS),
    (runP ps l σ).ev = σ.ev ++ (chalsR (ptVars ps) l σ.claim).map Ev.chal
  | [], l, σ => by rw [runP_nil, ptVars, List.map_nil, chalsR_nil, List.map_nil, List.append_nil]
  | p :: ps, [], σ => by rw [runP_nil', ptVars_cons, chalsR_nil', List.map_nil, List.append_nil]
  | p :: ps, (s, r) :: l, σ => by
    rw [runP_cons, runP_ev ps l, stepP_ev, stepP_claim, ptVars_cons, chalsR]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem runP_fields (ps : List (E × ℕ)) (l : List (List E × E)) (σ : SS) :
    (runP ps l σ).claim = after (ptVars ps) l σ.claim ∧ (runP ps l σ).beta = σ.beta ∧
    (runP ps l σ).tp = σ.tp ∧ (runP ps l σ).ev = σ.ev ++ (chalsR (ptVars ps) l σ.claim).map Ev.chal :=
  ⟨runP_claim ps l σ, runP_beta ps l σ, runP_tp ps l σ, runP_ev ps l σ⟩

theorem srun_vars : ∀ (ps : List (E × ℕ)) (σ σ' : SS) (rs : List Fmt.RoundView),
    srun (varPlan ps) σ rs = some σ' →
    ∃ l : List (List E × E), l.length = ps.length ∧ rs.length = ps.length ∧
      elementsAlone rs = true ∧
      (∀ rest, varRounds (ptVars ps) (rs ++ rest) = some (l, rest)) ∧ σ' = runP ps l σ
  | [], σ, σ', rs, H => by
    obtain ⟨rfl, rfl⟩ := srun_nil H
    exact ⟨[], rfl, rfl, rfl, fun rest => rfl, (runP_nil _ _).symm⟩
  | p :: ps, σ, σ', rs, H => by
    obtain ⟨r, rs', σ1, rfl, h1, H'⟩ := srun_cons _ _ σ σ' rs H
    obtain ⟨ha, s, x, hro, rfl⟩ := inv_rnd h1
    obtain ⟨l, hl, hrl, hal, hvr, rfl⟩ := srun_vars ps _ σ' rs' H'
    refine ⟨(s, x) :: l, by simp [hl], by simp [hrl], ?_, fun rest => ?_,
      (runP_cons _ _ _ _ _ _).symm⟩
    · simp only [elementsAlone, List.all_cons] at hal ⊢
      simp only [alone] at ha
      rw [ha, hal]; rfl
    · simp only [ptVars, List.map_cons, List.cons_append, varRounds, Var.d]
      simp only [ptVars] at hvr
      rw [hro, hvr rest]

theorem varRounds_app (vs' : List Var) : ∀ (vs : List Var) (rs : List Fmt.RoundView)
    (l : List (List E × E)) (rest : List Fmt.RoundView),
    varRounds vs rs = some (l, rest) →
    varRounds (vs ++ vs') rs = (varRounds vs' rest).map fun x => (l ++ x.1, x.2)
  | [], rs, l, rest, h => by
    simp only [varRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hx : varRounds vs' rs with _ | ⟨a, c⟩ <;> simp [hx]
  | v :: vs, [], l, rest, h => by simp [varRounds] at h
  | v :: vs, r :: rs, l, rest, h => by
    simp only [List.cons_append, varRounds] at h ⊢
    rcases hro : roundOf (v.d - 1) 1 r with _ | ⟨s, _ | ⟨g, _ | ⟨g', t⟩⟩⟩ <;>
      simp only [hro] at h ⊢ <;> try exact absurd h (by simp)
    rcases hvr : varRounds vs rs with _ | ⟨l1, rest1⟩
    · simp [hvr] at h
    · simp only [hvr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [varRounds_app vs' vs rs l1 rest1 hvr]
      rcases hx : varRounds vs' rest1 with _ | ⟨a, c⟩ <;> simp [hx]

theorem varRounds_len : ∀ (vs : List Var) (rs : List Fmt.RoundView) (l : List (List E × E))
    (rest : List Fmt.RoundView), varRounds vs rs = some (l, rest) → l.length = vs.length
  | [], rs, l, rest, h => by
    simp only [varRounds, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | v :: vs, [], l, rest, h => by simp [varRounds] at h
  | v :: vs, r :: rs, l, rest, h => by
    simp only [varRounds] at h
    rcases hro : roundOf (v.d - 1) 1 r with _ | ⟨s, _ | ⟨g, _ | ⟨g', t⟩⟩⟩ <;>
      simp only [hro] at h <;> try exact absurd h (by simp)
    rcases hvr : varRounds vs rs with _ | ⟨l1, rest1⟩
    · simp [hvr] at h
    · simp only [hvr, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_cons, List.length_cons, varRounds_len vs rs l1 rest1 hvr]

/-- **What `readAll` reads has one round per variable (Y last).** -/
theorem rounds_len (k : Call) (w : List Fmt.RoundView) (R : Read) (h : readAll k w = some R) :
    R.rounds.length = k.all.length := by
  rcases w with _ | ⟨r, rest⟩
  · simp [readAll] at h
  · simp only [readAll] at h
    generalize firstRound k r = f at h
    generalize hv : varRounds k.all rest = v at h
    generalize k.ends = ke at h
    rcases v with _ | ⟨l, _ | ⟨rv, _ | _⟩⟩ <;>
      rcases f with _ | ⟨a, _ | ⟨mu, _ | _⟩, _ | ⟨eps, _ | _⟩⟩ <;>
      rcases ke with _ | ek <;> dsimp only at h <;>
      first
      | (simp at h; done)
      | (simp only [Option.some.injEq] at h; subst h; exact varRounds_len _ _ _ _ hv)
      | (obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact varRounds_len _ _ _ _ hv)

/-! ## 4. Folds over an appended variable list -/

theorem after_app (vs' : List Var) (l' : List (List E × E)) : ∀ (vs : List Var)
    (l : List (List E × E)) (c : E), l.length = vs.length →
    after (vs ++ vs') (l ++ l') c = after vs' l' (after vs l c)
  | [], [], c, _ => rfl
  | v :: vs, (s, r) :: l, c, hl => by
    simp only [List.cons_append, after]
    exact after_app vs' l' vs l _ (by simpa using hl)

theorem chalsR_app (vs' : List Var) (l' : List (List E × E)) : ∀ (vs : List Var)
    (l : List (List E × E)) (c : E), l.length = vs.length →
    chalsR (vs ++ vs') (l ++ l') c = chalsR vs l c ++ chalsR vs' l' (after vs l c)
  | [], [], c, _ => rfl
  | v :: vs, (s, r) :: l, c, hl => by
    simp only [List.cons_append, chalsR, after, List.cons_append]
    rw [chalsR_app vs' l' vs l _ (by simpa using hl)]

theorem chalsOf_writes (ws : List W) : chalsOf (ws.map evOfW) = [] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [chalsOf, evOfW] using ih

theorem chalsOf_chals (es : List E) : chalsOf (es.map Ev.chal) = es := by
  induction es with
  | nil => rfl
  | cons x es ih => simpa [chalsOf] using ih

/-! ## 5. The spec and the run -/

/-- **The log one sum appends** (gadget layer): ε and the target `T`; per variable round (Y last)
the challenge then the running claim (`K5G.chalsR`); the writes of `whole` (`K3Tie.wholeW`) in
K5's `evOfW` encoding; row pads up to a multiple of 10 cells (`K5G.padEv`, skipped by `writesOf`
and `chalsOf`). -/
def sumLog (k : Call) (F : Fork) (T : E) (R : Read) : List Ev :=
  [.chal R.eps, .chal T] ++ (chalsR k.all R.rounds (addE R.mu (mulE R.eps T))).map Ev.chal ++
    (wholeW k F R).map evOfW ++ padEv (8 * (R.values.length + ownSlots k.all))

theorem writesOf_sumLog (k : Call) (F : Fork) (T : E) (R : Read) :
    writesOf (sumLog k F T R) = wholeW k F R := by
  simp only [sumLog, writesOf_append, writesOf_map, K5G.writesOf_padEv]
  rw [show ([Ev.chal R.eps, Ev.chal T] : List Ev) = [R.eps, T].map Ev.chal from rfl,
    K5G.writesOf_chals, K5G.writesOf_chals]
  simp

theorem chalsOf_sumLog (k : Call) (F : Fork) (T : E) (R : Read) :
    chalsOf (sumLog k F T R) = R.eps :: T :: chalsR k.all R.rounds (addE R.mu (mulE R.eps T)) := by
  simp only [sumLog, chalsOf_append, chalsOf_writes, chalsOf_chals, K5G.chalsOf_padEv]
  simp [chalsOf]

/-- **What one sum's run gives** (gadget layer; call `k`, ends `e`, ledger `F` at the sum's start,
window `w`, target `T`, read `R`, log `ev0` before the sum, state `σ` after it). The first six
fields are `K3LayCourse.SumOk`'s chunk-side fields (`len hal hR hn hU hβ`); the rest are the
ARITHMETIC at value level: the claim is `heardOf`'s claim (`claim_heard`), β is the last
challenge, the target is kept, and the log is `ev0 ++ sumLog k F T R`, whose writes are
`K3Tie.wholeW k F R` and whose heard values are ε, `T`, then the rounds' (challenge, claim) pairs.
The fork itself is never a cell: the consumer rebuilds `applyW (fork1 k F R) (wholeW k F R)`,
`heardOf C k F T R` and `rowForm …` from `F` and `R`. -/
structure SumSpec (k : Call) (e : Ends) (F : Fork) (w : List Fmt.RoundView) (T : E) (R : Read)
    (ev0 : List Ev) (σ : SS) : Prop where
  len : w.length = VerifiableInference.Desc.K3.roundsOf k
  hal : elementsAlone w = true
  hR : readAll k w = some R
  hn : R.values.length = e.n
  hU : (hidingAt (k.all.zip (R.rounds.map (·.2)))).1.length = ownSlots k.all
  hβ : isZeroE (betaR R) = false
  claim : σ.claim = after k.all R.rounds (addE R.mu (mulE R.eps T))
  beta : σ.beta = betaR R
  tp : σ.tp = T
  log : σ.ev = ev0 ++ sumLog k F T R
  writes : writesOf σ.ev = writesOf ev0 ++ wholeW k F R
  chals : chalsOf σ.ev = chalsOf ev0 ++ R.eps :: T :: chalsR k.all R.rounds (addE R.mu (mulE R.eps T))

/-- The spec's claim is `heardOf`'s. -/
theorem claim_heard (C : Aff) (k : Call) (F : Fork) (T : E) (R : Read) :
    (heardOf C k F T R).claim = after k.all R.rounds (addE R.mu (mulE R.eps T)) := by
  simp only [FlashVerify.Pilot.K3Tie.heardOf]

theorem getLastD_snoc (l : List (List E × E)) (x : List E × E) :
    ((l ++ [x]).map (·.2)).getLastD zeroE = x.2 := by
  simp [List.getLastD_eq_getLast?]


/-- **A run of one sum's ops gives its spec** (gadget layer). For any lead `L`, point variables
`ps` (each `(z, d)`, `z` per-proof, `d ≥ 1`), ends `e`, ledger `F` whose counter is the plan's
`slot`: if `srun (sumPlan L ps e slot)` takes the state `σ0` to `σ'` over the window `w`, then `w`
reads as some `R` with `SumSpec (ptCall L ps e) e F w σ0.tp R σ0.ev σ'`.

Non-vacuity: if this were false, a run could end with a claim, β or log that is not upstream's
`after`/`betaR`/`wholeW` of what `readAll` reads off the same window, or over a window `readAll`
rejects (wrong scalar counts, a position drawn, a missing values round), or with β = 0; each of
these is exactly what `K3Parts.sumV_eq`'s hypotheses exclude. -/
theorem sum_of_ops (L : ℕ) (ps : List (E × ℕ)) (e : Ends) (F : Fork) (slot : ℕ)
    (hF : F.next = slot) (hd : ∀ p ∈ ps, 1 ≤ p.2) (σ0 σ' : SS) (w : List Fmt.RoundView)
    (H : srun (sumPlan L ps e slot) σ0 w = some σ') :
    ∃ R, SumSpec (ptCall L ps e) e F w σ0.tp R σ0.ev σ' := by
  obtain ⟨r0, w1, σ1, rfl, h1, H1⟩ := srun_cons _ _ _ _ _ H
  obtain ⟨ha0, sent, eps, hs0, hl0, hd0, rfl⟩ := inv_beg h1
  obtain ⟨wV, w2, σ2, rfl, -, HV, H2⟩ := srun_append _ _ _ _ _ H1
  obtain ⟨l, hl, hrl, haV, hvr, rfl⟩ := srun_vars ps _ _ wV HV
  obtain ⟨ry, w3, σ3, rfl, h3, H3⟩ := srun_cons _ _ _ _ _ H2
  obtain ⟨haY, sy, b, hroY, hb, rfl⟩ := inv_yr h3
  obtain ⟨rv, w4, σ4, rfl, h4, H4⟩ := srun_cons _ _ _ _ _ H3
  obtain ⟨haW, vals, hsv, hlv, hdv, rfl⟩ := inv_val h4
  obtain ⟨rfl, rfl⟩ := srun_nil H4
  obtain ⟨fc, fb, ft, fe⟩ := runP_fields ps l (begS L sent eps σ0)
  rw [begS_claim] at fc fe
  rw [begS_ev] at fe
  rw [begS_tp] at ft
  have hvY : varRounds [Var.point zeroE (e.dY + 1)] [ry, rv] = some ([(sy, b)], [rv]) := by
    simp only [varRounds, Var.d, Nat.add_sub_cancel, hroY]
  have hv : varRounds (ptVars ps ++ [Var.point zeroE (e.dY + 1)]) ((wV ++ [ry]) ++ [rv]) =
      some (l ++ [(sy, b)], [rv]) := by
    rw [List.append_assoc, varRounds_app _ _ _ _ _ (hvr ([ry] ++ [rv]))]
    simp [hvY]
  have hR := K5G.readAll_of L (ptVars ps) e r0 (wV ++ [ry]) rv sent eps (l ++ [(sy, b)]) vals hs0
    hl0 hd0 hv hsv hlv hdv
  have hall : (ptCall L ps e).all = ptVars ps ++ [Var.point zeroE (e.dY + 1)] := by
    simp only [ptCall, Call.all]
  have hlp : l.length = (ptVars ps).length := by simp [hl, ptVars]
  have hβR : betaR ⟨sent.getD L zeroE, eps, l ++ [(sy, b)], vals⟩ = b := by
    simp only [betaR, getLastD_snoc]
  have hW : wholeW (ptCall L ps e) F ⟨sent.getD L zeroE, eps, l ++ [(sy, b)], vals⟩ =
      valW slot (ownSlots (ptCall L ps e).all) vals b := by
    simp only [wholeW, valW, hF, getLastD_snoc]
  refine ⟨⟨sent.getD L zeroE, eps, l ++ [(sy, b)], vals⟩, ?_⟩
  have hlog : (valS e.n slot (ownSlots (ptCall L ps e).all) vals
      (stepY e.dY sy b (runP ps l (begS L sent eps σ0)))).ev =
      σ0.ev ++ sumLog (ptCall L ps e) F σ0.tp ⟨sent.getD L zeroE, eps, l ++ [(sy, b)], vals⟩ := by
    rw [valS_ev, stepY_beta, stepY_ev, fe, fc, sumLog, hW, hall, chalsR_app _ _ _ _ _ hlp]
    simp only [hlv, chalsR, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  refine ⟨?_, ?_, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hR,
    hlv, ?_, ?_, ?_, ?_, ?_, hlog, ?_, ?_⟩
  · simp only [VerifiableInference.Desc.K3.roundsOf, ptCall, ptVars, List.length_cons,
      List.length_append, List.length_map, List.length_nil, Option.isSome_some, ↓reduceIte, hrl]
  · simp only [alone] at ha0 haY haW
    simp only [elementsAlone, List.all_cons, List.all_append, List.all_nil] at haV ⊢
    simp [ha0, haV, haY, haW]
  · refine K5G.hid_len _ _ (by simp [hall]) (by simp [hall, hl, ptVars]) ?_
    intro v hv'
    rw [hall] at hv'
    simp only [ptVars, List.mem_append, List.mem_map, List.mem_singleton] at hv'
    rcases hv' with ⟨p, hp, rfl⟩ | rfl
    · exact hd p hp
    · simp [Var.d]
  · rw [hβR]; exact hb
  · rw [valS_claim, stepY_claim, fc, hall, after_app _ _ _ _ _ hlp]
    simp only [after]
  · rw [valS_beta, stepY_beta, hβR]
  · rw [valS_tp, stepY_tp, ft]
  · rw [hlog, writesOf_append, writesOf_sumLog]
  · rw [hlog, chalsOf_append, chalsOf_sumLog]

/-! ## 6. Adapters for the consumer (K3 piece 4) -/

/-- **`SumSpec` gives `K3LayCourse.SumOk`** with the consumer's plan facts (`he`, `hs`), entry cut
(`hT`) and ledger carries (`hv`, `hm`, `hfree`). -/
theorem sumOk_of {C : Aff} {k : Call} {e : Ends} {F : Fork} {w : List Fmt.RoundView} {T : E}
    {R : Read} {ev0 : List Ev} {σ : SS} (h : SumSpec k e F w T R ev0 σ) (he : k.ends = some e)
    (hs : shapeOk k = true) (hT : F.publicPart C = some T) (hv : F.vp.size = F.ns)
    (hm : F.mf.size = F.ns) (hfree : FreeIn F F.next (F.next + ownSlots k.all + R.values.length)) :
    FlashVerify.Lane.Lookup.K3LayCourse.SumOk C k e F w T R :=
  ⟨h.len, he, hs, hT, h.hal, h.hR, h.hn, h.hU, h.hβ, hv, hm, hfree⟩

/-- The step record of a no-variable sum read as `R` with target `T`. -/
def stepOf (T : E) (R : Read) : FlashVerify.Lane.Lookup.K3Parts.Step :=
  ⟨T, R.mu, R.eps, (R.rounds.headD ([], zeroE)).1, betaR R, R.values⟩

theorem stepOf_read {dY n : ℕ} {w : List Fmt.RoundView} {T : E} {R : Read}
    (hR : readAll (VerifiableInference.Desc.K3.noVar dY n) w = some R) : (stepOf T R).read = R := by
  have hl := rounds_len _ _ _ hR
  obtain ⟨mu, eps, rounds, vals⟩ := R
  simp only [VerifiableInference.Desc.K3.noVar, Call.all, List.nil_append, List.length_singleton]
    at hl
  match rounds, hl with
  | [x], _ => simp [stepOf, FlashVerify.Lane.Lookup.K3Parts.Step.read, betaR]

/-- **`SumSpec` of a no-variable sum gives `K3Parts.StepOk`** for `stepOf T R`, whose read is `R`
(so `s.vals = R.values`, `s.β = betaR R`, `s.T = T` by `rfl`). -/
theorem stepOk_of {dY n : ℕ} {C : Aff} {F : Fork} {w : List Fmt.RoundView} {T : E} {R : Read}
    {ev0 : List Ev} {σ : SS}
    (h : SumSpec (VerifiableInference.Desc.K3.noVar dY n) ⟨dY, n⟩ F w T R ev0 σ)
    (hT : F.publicPart C = some T) (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next (F.next + (dY + 1) + n)) :
    FlashVerify.Lane.Lookup.K3Parts.StepOk dY n (stepOf T R) C F w ∧ (stepOf T R).read = R := by
  have h3 : w.take 3 = w := List.take_of_length_le (by
    rw [h.len]; simp [VerifiableInference.Desc.K3.roundsOf, VerifiableInference.Desc.K3.noVar])
  have hr := stepOf_read (T := T) h.hR
  refine ⟨?_, hr⟩
  unfold FlashVerify.Lane.Lookup.K3Parts.StepOk
  rw [h3, hr]
  exact ⟨h.hal, h.hR, h.hn, h.hβ, hT, hv, hm, hfree⟩

/-- **`SumSpec` of the bits' sum gives `K3LayCourse.BitsOk`**; `hr` is derived from `hR`. -/
theorem bitsOk_of {z : List E} {F : Fork} {w : List Fmt.RoundView} {T : E} {R : Read}
    {ev0 : List Ev} {σ : SS}
    (h : SumSpec (VerifiableInference.Desc.K3.bitsCall z) ⟨2, 1⟩ F w T R ev0 σ)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next (F.next + (2 * z.length + 3) + 1)) :
    FlashVerify.Lane.Lookup.K3LayCourse.BitsOk z F w R :=
  ⟨h.len, h.hal, h.hR, h.hn,
    by rw [rounds_len _ _ _ h.hR]; simp [VerifiableInference.Desc.K3.bitsCall, Call.all], h.hβ,
    hv, hm, hfree⟩

/-! ## 7. The consumer's calls are point calls -/

theorem noVar_eq (dY n : ℕ) : VerifiableInference.Desc.K3.noVar dY n = ptCall 0 [] ⟨dY, n⟩ := by
  simp only [VerifiableInference.Desc.K3.noVar, ptCall, ptVars, List.map_nil]

theorem bitsCall_eq (z : List E) :
    VerifiableInference.Desc.K3.bitsCall z = ptCall 0 (z.map fun x => (x, 3)) ⟨2, 1⟩ := by
  simp [VerifiableInference.Desc.K3.bitsCall, ptCall, ptVars, List.map_map, Function.comp_def]

theorem levelCall_eq (m : ℕ) (z : Array E) (order : List ℕ) :
    FlashVerify.Lane.Lookup.K3Prod.levelCall m z order =
      ptCall 0 (order.map fun b => (z.getD (m - 1 - b) zeroE, 3)) ⟨2, 2⟩ := by
  simp [FlashVerify.Lane.Lookup.K3Prod.levelCall, ptCall, ptVars, VerifiableInference.Desc.First.ProdV.levelVars,
    VerifiableInference.Desc.First.ProdV.levelEnds, List.map_map, Function.comp_def]

end FlashVerify.Lane.Layers.HA.SumOps
