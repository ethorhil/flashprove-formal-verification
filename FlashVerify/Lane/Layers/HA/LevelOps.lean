import FlashVerify.Lane.Layers.HA.SumOps
import FlashVerify.Lane.Layers.HA.StepDown

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1: the Level composite as ops (lead rulings 181/183, shape A)

Gadget layer. One `ProdV.level` (upstream `Johnson/Desc/First/ProdV/Level.lean:82`): the masked
sumcheck with ends of `K3Prod.levelCall m z order` on its first `m + 3` rounds (the Sum composite of
`SumOps`, reused), then the round LINE (nothing sent, `xi` drawn). Level = Sum with G9 `vL·vR`, G10
(β, already refused by `SumOps`' `yr`) and G11 step down (`ha-1-spec.md`, "Composites").

The level runs over `SumOps`' state `SS {ev, claim, beta, tp}` (the consumer's `HS3` cells: claim,
β, form value; log). It adds two ops:
* `lval n` (the level's values round): `SumOps`' `val` step (writes of `K3Tie.wholeW` logged), then
  the two end values `vL`, `vR` are kept in the `beta` and `tp` cells. Both cells are dead at that
  point: β was last read by the values round's own writes, `T` by the begin round (both are logged).
  So no cell is added to the consumer's cut.
* `line` (LINE): nothing sent, `xi` drawn and logged as a heard value (`.chal xi`, padded to a whole
  10-cell block like the consumer's `draw` op); `tp := downT vL vR xi` (G11: the next level's
  target, the public part of `stepDown`'s form, `nextT_of`), `beta := vL·vR` (G9: the level's end
  term `K3Prod.levelEnd`). The claim cell keeps the sum's last claim (`heardOf`'s claim).

The point coordinates `z` stay per-proof: they are the `z` fields of the plan entries (round cells,
read by `rnd`), exactly as in `SumOps.sumPlan`; `m`, `order`, the ends `⟨2,2⟩` and `slot` are plan.

* `LOp`, `LE`, `lstep`, `lstepV`, `lrun`; `levelPlan m z order slot`.
* **`level_of_ops`**: a run of `lrun (levelPlan …)` over `w ++ [line]` gives `LevelSpec`.
* `LevelSpec`: `K3LayCourse.LevelOk`'s chunk-side fields plus the cells and the log.
* **`nextT_of`**: the `tp` cell is the public part of the next start form (`K3Prod.next … .form`)
  on the ledger `level` returns; `nextT_tw`: read in the field it is `(1 − xi)·vL + xi·vR`.
* **`levelOk_of`**: `LevelSpec` + entry cut + ledger carries gives `K3LayCourse.LevelOk`.
-/

namespace FlashVerify.Lane.Layers.HA.LevelOps

open OnBytes (E zeroE oneE addE subE mulE isZeroE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW writesOf writesOf_append writesOf_map)
open FlashVerify.Pilot.K3Tie (W runW applyW wholeW fork1 betaR)
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.First.ProdV (elementsAlone LevelOut stepDown Carried)
open FlashVerify.Lane.Layers.K5G (padEv chalsR)
open FlashVerify.Lane.Layers.HA (chalsOf chalsOf_append)
open FlashVerify.Lane.Layers.HA.SumOps

/-! ## 1. The two level ops on the sum's state -/

/-- **The next target** (G11): the public part of `stepDown`'s start form
`(1 − xi)·slot sL + xi·slot sR` where `sL`, `sR` show `vL`, `vR`, spelled exactly as
`Fork.publicPart` computes it (`downT_pubT`). Read in the field: `(1 − xi)·vL + xi·vR`. -/
def downT (vL vR xi : E) : E :=
  addE (addE (addE (addE zeroE (mulE zeroE (subE oneE xi))) (mulE (addE zeroE (mulE zeroE xi)) oneE))
      (mulE (mulE oneE (subE oneE xi)) vL))
    (mulE (mulE (mulE oneE xi) oneE) vR)

/-- The level's values round: `SumOps`' values round, then `vL`, `vR` kept in `beta`, `tp`. -/
def lvalS (n slot own : ℕ) (vals : List E) (σ : SS) : SS :=
  { valS n slot own vals σ with beta := vals.getD 0 zeroE, tp := vals.getD 1 zeroE }

/-- LINE on the state: log `xi` (padded); `tp` the next target (G11), `beta` the end term (G9). -/
def lineS (xi : E) (σ : SS) : SS :=
  { σ with
    ev := σ.ev ++ ([.chal xi] ++ padEv 5)
    beta := mulE σ.beta σ.tp
    tp := downT σ.beta σ.tp xi }

/-- A level's round op: a sum op, the level's values round, or LINE. -/
inductive LOp where
  | sum (o : Op)
  | lval (n : ℕ)
  | line
  deriving DecidableEq, Repr

/-- **A round's part of a level** (gadget layer); constants and cells as in `SumOps.sstep`. -/
def lstep (o : LOp) (slot own : ℕ) (z : E) (σ : SS) (sent drawn : List E) : Option SS :=
  match o, drawn with
  | .sum o, drawn => sstep o slot own z σ sent drawn
  | .lval n, [] => if sent.length = n then some (lvalS n slot own sent σ) else none
  | .line, [xi] => if sent.length = 0 then some (lineS xi σ) else none
  | _, _ => none

/-- A level plan entry: the op, its two plan constants, the round's point cell. -/
structure LE where
  op : LOp
  slot : ℕ
  own : ℕ
  z : E

/-- The step on a round view (the round draws elements alone). -/
def lstepV (p : LE) (σ : SS) (r : Fmt.RoundView) : Option SS :=
  if alone r then
    (scalars r.vals).bind fun sent =>
      lstep p.op p.slot p.own p.z σ sent (r.drawn.elems.map OnBytes.E.ofTriple)
  else none

/-- The step folded over plan entries and views, one for one. -/
def lrun : List LE → SS → List Fmt.RoundView → Option SS
  | [], σ, [] => some σ
  | p :: pl, σ, r :: rs => (lstepV p σ r).bind fun σ' => lrun pl σ' rs
  | _, _, _ => none

/-- A sum plan entry as a level plan entry. -/
def toLE (p : PE) : LE := ⟨.sum p.op, p.slot, p.own, p.z⟩

/-- The level's point variables `(z[m-1-b], 3)` for `b` in `order` (`levelVars`). -/
def levelPs (m : ℕ) (z : Array E) (order : List ℕ) : List (E × ℕ) :=
  order.map fun b => (z.getD (m - 1 - b) zeroE, 3)

theorem levelCall_eq' (m : ℕ) (z : Array E) (order : List ℕ) :
    FlashVerify.Lane.Lookup.K3Prod.levelCall m z order = ptCall 0 (levelPs m z order) ⟨2, 2⟩ :=
  levelCall_eq m z order

/-- The sum plan without its values round. -/
def sumPre (L : ℕ) (ps : List (E × ℕ)) (e : Ends) : List PE :=
  ⟨.beg L, 0, 0, zeroE⟩ :: (varPlan ps ++ [⟨.yr e.dY, 0, 0, zeroE⟩])

theorem sumPlan_split (L : ℕ) (ps : List (E × ℕ)) (e : Ends) (slot : ℕ) :
    sumPlan L ps e slot = sumPre L ps e ++ [⟨.val e.n, slot, ownSlots (ptCall L ps e).all, zeroE⟩] := by
  simp [sumPlan, sumPre]

/-- **The plan entries of one level** (ledger counter `slot` at the level): the sum's entries of
`ptCall 0 (levelPs m z order) ⟨2,2⟩` with the values round made the level's, then LINE. -/
def levelPlan (m : ℕ) (z : Array E) (order : List ℕ) (slot : ℕ) : List LE :=
  (sumPre 0 (levelPs m z order) ⟨2, 2⟩).map toLE ++
    [⟨.lval 2, slot, ownSlots (ptCall 0 (levelPs m z order) ⟨2, 2⟩).all, zeroE⟩, ⟨.line, 0, 0, zeroE⟩]

/-! ## 2. Runs -/

theorem lrun_cons (p : LE) (pl : List LE) (σ σ'' : SS) (rs : List Fmt.RoundView)
    (H : lrun (p :: pl) σ rs = some σ'') :
    ∃ r rs' σ1, rs = r :: rs' ∧ lstepV p σ r = some σ1 ∧ lrun pl σ1 rs' = some σ'' := by
  cases rs with
  | nil => simp [lrun] at H
  | cons r rs' =>
    simp only [lrun, Option.bind_eq_some_iff] at H
    obtain ⟨σ1, a, b⟩ := H
    exact ⟨r, rs', σ1, rfl, a, b⟩

theorem lrun_nil {σ σ' : SS} {rs : List Fmt.RoundView} (H : lrun [] σ rs = some σ') :
    rs = [] ∧ σ' = σ := by
  cases rs with
  | nil => simp only [lrun, Option.some.injEq] at H; exact ⟨rfl, H.symm⟩
  | cons r rs => simp [lrun] at H

theorem lrun_append : ∀ (a b : List LE) (σ σ'' : SS) (rs : List Fmt.RoundView),
    lrun (a ++ b) σ rs = some σ'' →
      ∃ rs1 rs2 σ1, rs = rs1 ++ rs2 ∧ rs1.length = a.length ∧ lrun a σ rs1 = some σ1 ∧
        lrun b σ1 rs2 = some σ''
  | [], b, σ, σ'', rs, H => ⟨[], rs, σ, rfl, rfl, rfl, H⟩
  | p :: a, b, σ, σ'', rs, H => by
    obtain ⟨r, rs', σ1, rfl, h1, H'⟩ := lrun_cons p (a ++ b) σ σ'' rs H
    obtain ⟨rs1, rs2, σ2, rfl, hl, ha, hb⟩ := lrun_append a b σ1 σ'' rs' H'
    refine ⟨r :: rs1, rs2, σ2, rfl, by simp [hl], ?_, hb⟩
    simp [lrun, h1, ha]

theorem lstepV_toLE (p : PE) (σ : SS) (r : Fmt.RoundView) : lstepV (toLE p) σ r = sstepV p σ r := by
  simp only [lstepV, sstepV, toLE, lstep]

/-- A run of sum entries is `SumOps`' run. -/
theorem lrun_map : ∀ (pl : List PE) (σ : SS) (rs : List Fmt.RoundView),
    lrun (pl.map toLE) σ rs = srun pl σ rs
  | [], σ, [] => rfl
  | [], σ, _ :: _ => rfl
  | _ :: _, σ, [] => rfl
  | p :: pl, σ, r :: rs => by
    simp only [List.map_cons, lrun, srun, lstepV_toLE]
    rcases sstepV p σ r with _ | σ1
    · rfl
    · simp only [Option.bind_some]; exact lrun_map pl σ1 rs

theorem srun_snoc : ∀ (a : List PE) (p : PE) (σ σ1 σ2 : SS) (rs : List Fmt.RoundView)
    (r : Fmt.RoundView), srun a σ rs = some σ1 → sstepV p σ1 r = some σ2 →
    srun (a ++ [p]) σ (rs ++ [r]) = some σ2
  | [], p, σ, σ1, σ2, rs, r, H, h => by
    obtain ⟨rfl, rfl⟩ := srun_nil H
    simp [srun, h]
  | q :: a, p, σ, σ1, σ2, rs, r, H, h => by
    obtain ⟨r0, rs', σ0, rfl, h0, H'⟩ := srun_cons q a σ σ1 rs H
    simp only [List.cons_append, srun, h0, Option.bind_some]
    exact srun_snoc a p σ0 σ1 σ2 rs' r H' h

/-! ## 3. The two level ops inverted -/

theorem lstepV_inv {p : LE} {σ σ' : SS} {r : Fmt.RoundView} (H : lstepV p σ r = some σ') :
    alone r = true ∧ ∃ sent, scalars r.vals = some sent ∧
      lstep p.op p.slot p.own p.z σ sent (r.drawn.elems.map OnBytes.E.ofTriple) = some σ' := by
  unfold lstepV at H
  split_ifs at H with ha
  obtain ⟨sent, hs, H⟩ := Option.bind_eq_some_iff.mp H
  exact ⟨ha, sent, hs, H⟩

/-- The level's values round is `SumOps`' values round, then the two cells. -/
theorem inv_lval {n slot own : ℕ} {z : E} {σ σ' : SS} {r : Fmt.RoundView}
    (H : lstepV ⟨.lval n, slot, own, z⟩ σ r = some σ') :
    ∃ vals, scalars r.vals = some vals ∧
      sstepV ⟨.val n, slot, own, z⟩ σ r = some (valS n slot own vals σ) ∧
      σ' = lvalS n slot own vals σ := by
  obtain ⟨ha, sent, hs, H⟩ := lstepV_inv H
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨x, t⟩
  · simp only [lstep] at H
    split_ifs at H with hl
    simp only [Option.some.injEq] at H
    refine ⟨sent, hs, ?_, H.symm⟩
    simp only [sstepV, ha, if_true, hs, Option.bind_some, hd, sstep, hl]
  · simp [lstep] at H

theorem inv_line {slot own : ℕ} {z : E} {σ σ' : SS} {r : Fmt.RoundView}
    (H : lstepV ⟨.line, slot, own, z⟩ σ r = some σ') :
    alone r = true ∧ ∃ s xi, roundOf 0 1 r = some (s, [xi]) ∧ σ' = lineS xi σ := by
  obtain ⟨ha, sent, hs, H⟩ := lstepV_inv H
  refine ⟨ha, ?_⟩
  generalize hd : r.drawn.elems.map OnBytes.E.ofTriple = ds at H
  rcases ds with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [lstep] at H
  · simp only [lstep] at H
    split_ifs at H with hl
    simp only [Option.some.injEq] at H
    exact ⟨sent, x, roundOf_of hs hl hd, H.symm⟩
  · simp [lstep] at H

/-! ## 4. What `readAll` reads as end values -/

theorem varRounds_suffix : ∀ (vs : List Var) (rs : List Fmt.RoundView) (l : List (List E × E))
    (rest : List Fmt.RoundView), varRounds vs rs = some (l, rest) → ∃ pre, rs = pre ++ rest
  | [], rs, l, rest, h => by
    simp only [varRounds, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [← h.2]; rfl⟩
  | v :: vs, [], l, rest, h => by simp [varRounds] at h
  | v :: vs, r :: rs, l, rest, h => by
    simp only [varRounds] at h
    rcases hro : roundOf (v.d - 1) 1 r with _ | ⟨s, _ | ⟨g, _ | ⟨g', t⟩⟩⟩ <;>
      simp only [hro] at h <;> try exact absurd h (by simp)
    rcases hvr : varRounds vs rs with _ | ⟨l1, rest1⟩
    · simp [hvr] at h
    · simp only [hvr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨pre, hpre⟩ := varRounds_suffix vs rs l1 rest1 hvr
      exact ⟨r :: pre, by rw [hpre, ← h.2]; rfl⟩

/-- **The end values `readAll` reads are the last view's scalars.** -/
theorem readAll_values (k : Call) (e : Ends) (he : k.ends = some e) (wp : List Fmt.RoundView)
    (rv : Fmt.RoundView) (vals : List E) (hs : scalars rv.vals = some vals) (R : Read)
    (h : readAll k (wp ++ [rv]) = some R) : R.values = vals := by
  obtain ⟨r, rest, hrr⟩ : ∃ r rest, wp ++ [rv] = r :: rest := by
    cases wp with
    | nil => exact ⟨rv, [], rfl⟩
    | cons a t => exact ⟨a, t ++ [rv], rfl⟩
  rw [hrr] at h
  simp only [readAll] at h
  rw [he] at h
  generalize hv : varRounds k.all rest = v at h
  generalize firstRound k r = f at h
  rcases v with _ | ⟨l, _ | ⟨rv', _ | _⟩⟩ <;>
    rcases f with _ | ⟨a, _ | ⟨mu, _ | _⟩, _ | ⟨eps, _ | _⟩⟩ <;> dsimp only at h <;>
    first
    | (simp at h; done)
    | skip
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨pre, rfl⟩ := varRounds_suffix _ _ _ _ hv
  have h1 : wp ++ [rv] = (r :: pre) ++ [rv'] := by rw [hrr]; rfl
  have h2 := (List.append_inj' h1 rfl).2
  simp only [List.cons.injEq, and_true] at h2
  subst h2
  simp only [roundOf, hs, Option.bind_some] at hx
  split_ifs at hx
  simp only [Option.some.injEq] at hx
  rw [← hx]

/-! ## 5. The spec and the run -/

/-- The LINE round's log: `xi` heard, padded to a whole 10-cell block. -/
def lineLog (xi : E) : List Ev := [.chal xi] ++ padEv 5

/-- **What one level's run gives** (gadget layer; `k = K3Prod.levelCall m z order`, ledger `F` at
the level's start, sumcheck window `w`, LINE view `line`, target `T`, read `R`, LINE's sent `s` and
draw `xi`, log `ev0` before the level, state `σ` after it). The first five fields are
`K3LayCourse.LevelOk`'s chunk-side fields (`len hal hR hxi hβ`). The rest are the CELLS and the LOG
at value level: the claim is `heardOf`'s claim (`SumOps.claim_heard`), β holds the end term
`K3Prod.levelEnd` (G9), the target is the next level's (`downT`; `nextT_of` ties it to the public
part of `K3Prod.next … .form` on the ledger `level` returns), and the log is `ev0`, the sum's log
(`SumOps.sumLog`), then `xi`; its writes are `K3Tie.wholeW k F R` and its heard values ε, `T`, the
rounds' (challenge, claim) pairs, then `xi`. Fork, row and point are never cells: the consumer
rebuilds `K3Prod.levelOut m z order F R xi (rowForm …)` and `applyW (fork1 k F R) (wholeW k F R)`
from `F`, `R`, `xi`. -/
structure LevelSpec (m : ℕ) (z : Array E) (order : List ℕ) (F : Fork) (w : List Fmt.RoundView)
    (line : Fmt.RoundView) (T : E) (R : Read) (s : List E) (xi : E) (ev0 : List Ev) (σ : SS) :
    Prop where
  len : w.length = m + 3
  hal : elementsAlone (w ++ [line]) = true
  hR : readAll (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) w = some R
  hxi : roundOf 0 1 line = some (s, [xi])
  hβ : isZeroE (betaR R) = false
  claim : σ.claim =
    after (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all R.rounds (addE R.mu (mulE R.eps T))
  beta : σ.beta = FlashVerify.Lane.Lookup.K3Prod.levelEnd (R.rounds.map (·.2)) R.values
  tp : σ.tp = downT (R.values.getD 0 zeroE) (R.values.getD 1 zeroE) xi
  log : σ.ev = ev0 ++ sumLog (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F T R ++ lineLog xi
  writes : writesOf σ.ev = writesOf ev0 ++ wholeW (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R
  chals : chalsOf σ.ev = chalsOf ev0 ++ (R.eps :: T ::
    chalsR (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all R.rounds (addE R.mu (mulE R.eps T)))
    ++ [xi]

theorem roundsOf_level (m : ℕ) (z : Array E) (order : List ℕ) :
    VerifiableInference.Desc.K3.roundsOf (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) =
      order.length + 3 := by
  simp [VerifiableInference.Desc.K3.roundsOf, FlashVerify.Lane.Lookup.K3Prod.levelCall,
    VerifiableInference.Desc.First.ProdV.levelVars, VerifiableInference.Desc.First.ProdV.levelEnds]

/-- **A run of one level's ops gives its spec** (gadget layer). For any `m`, point `z` (per-proof:
the plan entries' point cells), `order` with `m` entries (a plan fact, `orderOk`'s first conjunct),
ledger `F` whose counter is the plan's `slot`: if `lrun (levelPlan m z order slot)` takes `σ0` to
`σ'` over `w ++ [line]`, then `w` reads as some `R`, `line` as `(s, [xi])`, and
`LevelSpec m z order F w line σ0.tp R s xi σ0.ev σ'`. Proved by `SumOps.sum_of_ops` on the first
`m + 3` views and the LINE step.

Non-vacuity: if this were false, a run could end with a target that is not the public part of
`stepDown`'s form (G11), an end term that is not `vL·vR` (G9), a claim, β-check or log that is not
upstream's `after`/`betaR ≠ 0`/`wholeW` of what `readAll` reads off the window, a LINE that sends
something or draws other than one element, or a window `level` rejects; each is exactly what
`K3Prod.level_eq`'s hypotheses (`hal hR hxi hβ`) or `nextT_of` exclude. -/
theorem level_of_ops (m : ℕ) (z : Array E) (order : List ℕ) (F : Fork) (slot : ℕ)
    (hF : F.next = slot) (ho : order.length = m) (σ0 σ' : SS) (w : List Fmt.RoundView)
    (line : Fmt.RoundView) (H : lrun (levelPlan m z order slot) σ0 (w ++ [line]) = some σ') :
    ∃ R s xi, LevelSpec m z order F w line σ0.tp R s xi σ0.ev σ' := by
  unfold levelPlan at H
  rw [show ∀ (a : List LE) (b c : LE), a ++ [b, c] = (a ++ [b]) ++ [c] from fun _ _ _ => by simp] at H
  obtain ⟨rs1, rs2, σ2, heq, hl1, HA, HL⟩ := lrun_append _ _ _ _ _ H
  obtain ⟨rl, rs3, σ3, rfl, hline, HL'⟩ := lrun_cons _ _ _ _ _ HL
  obtain ⟨rfl, rfl⟩ := lrun_nil HL'
  obtain ⟨hw, hl⟩ := List.append_inj' heq rfl
  simp only [List.cons.injEq, and_true] at hl
  subst hw hl
  obtain ⟨haL, s, xi, hxi, rfl⟩ := inv_line hline
  obtain ⟨wp, rs4, σ1, rfl, -, HP, HV⟩ := lrun_append _ _ _ _ _ HA
  obtain ⟨rv, rs5, σv, rfl, hv1, HV'⟩ := lrun_cons _ _ _ _ _ HV
  obtain ⟨rfl, rfl⟩ := lrun_nil HV'
  obtain ⟨vals, hs, hsv, rfl⟩ := inv_lval hv1
  rw [lrun_map] at HP
  have Hs := srun_snoc _ _ _ _ _ _ _ HP hsv
  rw [show (⟨.val 2, slot, ownSlots (ptCall 0 (levelPs m z order) ⟨2, 2⟩).all, zeroE⟩ : PE) =
    ⟨.val (⟨2, 2⟩ : Ends).n, slot, ownSlots (ptCall 0 (levelPs m z order) ⟨2, 2⟩).all, zeroE⟩
    from rfl, ← sumPlan_split] at Hs
  obtain ⟨R, hS⟩ := sum_of_ops 0 (levelPs m z order) ⟨2, 2⟩ F slot hF
    (fun p hp => by
      simp only [levelPs, List.mem_map] at hp
      obtain ⟨b, -, rfl⟩ := hp
      exact (by decide : (1 : ℕ) ≤ 3)) σ0 _ _ Hs
  rw [← levelCall_eq'] at hS
  have hRv : R.values = vals :=
    readAll_values _ ⟨2, 2⟩ rfl wp rv vals hs R hS.hR
  refine ⟨R, s, xi, ?_⟩
  rw [← levelCall_eq']
  have hlog : (lineS xi (lvalS 2 slot (ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all)
      vals σ1)).ev =
      σ0.ev ++ sumLog (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F σ0.tp R ++ lineLog xi := by
    simp only [lineS, lvalS, lineLog]
    rw [hS.log]
  refine ⟨?_, ?_, hS.hR, hxi, hS.hβ, ?_, ?_, ?_, hlog, ?_, ?_⟩
  · rw [hS.len, roundsOf_level, ho]
  · have h1 := hS.hal
    simp only [alone] at haL
    simp only [elementsAlone, List.all_append, List.all_cons, List.all_nil] at h1 ⊢
    rw [h1, haL]; rfl
  · simp only [lineS, lvalS]
    exact hS.claim
  · simp only [lineS, lvalS, FlashVerify.Lane.Lookup.K3Prod.levelEnd, hRv]
  · simp only [lineS, lvalS, hRv]
  · rw [hlog, writesOf_append, writesOf_append, writesOf_sumLog, lineLog, writesOf_append,
      K5G.writesOf_padEv, show ([Ev.chal xi] : List Ev) = [xi].map Ev.chal from rfl,
      K5G.writesOf_chals]
    simp
  · rw [hlog, chalsOf_append, chalsOf_append, chalsOf_sumLog, lineLog, chalsOf_append,
      K5G.chalsOf_padEv, show ([Ev.chal xi] : List Ev) = [xi].map Ev.chal from rfl, chalsOf_chals]
    simp

/-! ## 6. The target is the next start form's public part -/

theorem downT_pubT (o : LevelOut) (look : ℕ → E) :
    K5G.pubT (stepDown o).2 look = downT (look o.sL) (look o.sR) o.xi := by
  unfold K5G.pubT
  rw [← Array.foldl_toList]
  rfl

/-- The two end slots of a level show the end values on the ledger `level` returns. -/
theorem level_shown {m : ℕ} {z : Array E} {order : List ℕ} {F : Fork} {w : List Fmt.RoundView}
    {R : Read} (hR : readAll (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) w = some R)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next
      (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 2)) :
    (applyW (fork1 (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)
        (wholeW (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)).shown
        (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all) =
      some (R.values.getD 0 zeroE) ∧
    (applyW (fork1 (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)
        (wholeW (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)).shown
        (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 1) =
      some (R.values.getD 1 zeroE) := by
  have hn : R.values.length = 2 :=
    (FlashVerify.Lane.Lookup.K3Prod.readAll_shape _ _ rfl w R hR).2
  obtain ⟨hB, hg, -⟩ := hfree
  have hsh : ∀ j, F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all ≤ j →
      j < F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 2 →
      (applyW (fork1 (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)
        (wholeW (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)).shown j =
      some (R.values.getD (j - (F.next +
        ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all)) zeroE) := by
    intro j h1 h2
    have e := K5G.shown_in2 (fork1 (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R) []
      (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all) F.next R.values
      (List.replicate (ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all) zeroE)
      (betaR R) (subE zeroE oneE) j h1 (by rw [hn]; exact h2)
      (by simp only [List.length_replicate]; omega) (by rw [hn]; exact hB)
      (by simp only [List.length_replicate, fork1]; omega) hg hv hm
    rw [List.nil_append] at e
    unfold wholeW
    exact e
  refine ⟨?_, ?_⟩
  · have e := hsh (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all)
      (by omega) (by omega)
    rwa [Nat.sub_self] at e
  · have e := hsh (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 1)
      (by omega) (by omega)
    rwa [Nat.add_sub_cancel_left] at e

/-- **The target cell is the next level's `T`** (gadget layer): on the ledger `level` returns
(`applyW (fork1 k F R) (wholeW k F R)`), the public part of the next start form
`(K3Prod.next c (K3Prod.levelOut m z order F R xi row)).form` is `some σ.tp`, for any carried `c`
and row. Ledger carries `hv hm hfree` as in `LevelOk`.

Non-vacuity: if this were false, the next level's begin round (`SumOps.begS`, claim `μ + ε·σ.tp`)
would hear a target other than the one `K3Prod.level_eq` hands to the next `turn` (`hT` of the next
`LevelOk`). -/
theorem nextT_of {m : ℕ} {z : Array E} {order : List ℕ} {F : Fork} {w : List Fmt.RoundView}
    {line : Fmt.RoundView} {T : E} {R : Read} {s : List E} {xi : E} {ev0 : List Ev} {σ : SS}
    (h : LevelSpec m z order F w line T R s xi ev0 σ) (hv : F.vp.size = F.ns)
    (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next
      (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 2))
    (c : Carried) (row : Aff) :
    (applyW (fork1 (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)
        (wholeW (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)).publicPart
      (FlashVerify.Lane.Lookup.K3Prod.next c
        (FlashVerify.Lane.Lookup.K3Prod.levelOut m z order F R xi row)).form = some σ.tp := by
  obtain ⟨hL, hR'⟩ := level_shown h.hR hv hm hfree
  rw [show (FlashVerify.Lane.Lookup.K3Prod.next c
      (FlashVerify.Lane.Lookup.K3Prod.levelOut m z order F R xi row)).form =
      (stepDown (FlashVerify.Lane.Lookup.K3Prod.levelOut m z order F R xi row)).2 from rfl]
  have e : (stepDown (FlashVerify.Lane.Lookup.K3Prod.levelOut m z order F R xi row)).2.slots.toList =
      [(F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all,
          mulE oneE (subE oneE xi)),
        (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 1,
          mulE (mulE oneE xi) oneE)] := rfl
  rw [K5G.pub_of_look _ _ (fun j => ((applyW (fork1 (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)
        (wholeW (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order) F R)).shown j).getD zeroE)
      (fun x hx => by
        rw [e] at hx
        rcases List.mem_cons.mp hx with e1 | e1
        · rw [e1]; simp only [hL, Option.getD_some]
        · rw [List.mem_singleton] at e1; rw [e1]; simp only [hR', Option.getD_some]),
    downT_pubT, h.tp]
  simp only [FlashVerify.Lane.Lookup.K3Prod.levelOut, hL, hR', Option.getD_some]

/-- **Read in the field, the target is `(1 − xi)·vL + xi·vR`** (G11, `HA.stepDown_publicPart`), with
`vL`, `vR` the level's end values. -/
theorem nextT_tw {m : ℕ} {z : Array E} {order : List ℕ} {F : Fork} {w : List Fmt.RoundView}
    {line : Fmt.RoundView} {T : E} {R : Read} {s : List E} {xi : E} {ev0 : List Ev} {σ : SS}
    (h : LevelSpec m z order F w line T R s xi ev0 σ) (hv : F.vp.size = F.ns)
    (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next
      (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 2)) :
    FlashVerify.Round.tw σ.tp =
      (1 - FlashVerify.Round.tw xi) * FlashVerify.Round.tw (R.values.getD 0 zeroE) +
        FlashVerify.Round.tw xi * FlashVerify.Round.tw (R.values.getD 1 zeroE) := by
  obtain ⟨hL, hR'⟩ := level_shown h.hR hv hm hfree
  obtain ⟨T', hT', htw⟩ := FlashVerify.Lane.Layers.HA.stepDown_publicPart
    (FlashVerify.Lane.Lookup.K3Prod.levelOut m z order F R xi (Aff.ofConst zeroE)) _ _ _ hL hR'
  have e := nextT_of h hv hm hfree {} (Aff.ofConst zeroE)
  rw [show (FlashVerify.Lane.Lookup.K3Prod.next {}
      (FlashVerify.Lane.Lookup.K3Prod.levelOut m z order F R xi (Aff.ofConst zeroE))).form =
      (stepDown (FlashVerify.Lane.Lookup.K3Prod.levelOut m z order F R xi (Aff.ofConst zeroE))).2
      from rfl, hT', Option.some.injEq] at e
  rw [← e]
  exact htw

/-! ## 7. The adapter for the consumer (K3 piece 4) -/

/-- **`LevelSpec` gives `K3LayCourse.LevelOk`** with the consumer's entry cut (`hT`) and ledger
carries (`hv`, `hm`, `hfree`). -/
theorem levelOk_of {m : ℕ} {z : Array E} {order : List ℕ} {C : Aff} {F : Fork}
    {w : List Fmt.RoundView} {line : Fmt.RoundView} {T : E} {R : Read} {s : List E} {xi : E}
    {ev0 : List Ev} {σ : SS} (h : LevelSpec m z order F w line T R s xi ev0 σ)
    (hT : F.publicPart C = some T) (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next
      (F.next + ownSlots (FlashVerify.Lane.Lookup.K3Prod.levelCall m z order).all + 2)) :
    FlashVerify.Lane.Lookup.K3LayCourse.LevelOk m z order C F w line T R s xi :=
  ⟨h.len, h.hal, hT, h.hR, h.hxi, h.hβ, hv, hm, hfree⟩

end FlashVerify.Lane.Layers.HA.LevelOps
