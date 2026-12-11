import FlashVerify.Lane.Batch.K13Rows
import FlashVerify.Round.Psc
import FlashVerify.Field.EqEval
import OnBytes.Slice.ProgMle

/-!
# K13-2: the block `claimCombinationBlock` of kind K13 (the members' batching, 2 + kCol rounds)

Upstream `Johnson/Desc/K13/Kind.lean:125` `claimCombinationBlock X p`: rounds `battRounds p`
(`BAT-sigma`, `PSC epsilon`, `kCol` × `PSC round`); its decision reads the part, asks that no claim
is laid ("K13.batched-once"), runs `batt s.owed kCol rows s.pile s.indexMasks s.d rs`
(`K13/Text.lean:124`) and writes `owed := none`, `lin := some {claim := memberClaim row}`, `d`.

## The split

`batt`'s tests and effects fall in three parts:
1. **local tests** (`BattLocal`): nothing owed; `Own.pileForm`; the pile has `rows` rows; the
   sigma round draws one element `x`; the sumcheck's rounds are heard (`heard`) as `h` with `kCol`
   rounds of two sent coefficients each. (The round shapes are the format's tests on the declared
   rounds; here they are hypotheses that the round cells' layout makes true.)
2. **the statement's effect**: `takeMasksP d ledger (1 + 2 kCol)` (the ground's, common base);
3. **the arithmetic**: upstream's `runSum` hands on `OwnLaws.outOf c S fresh h`
   (`c = Batt.claimOf pile x`, `S = Batt.summandOf pile x`): all its eight size tests hold under
   the local tests (`runSum_ok`), and no other test stands. So
   **`batt_eq`**: under `BattLocal`, `batt … = (takeMasksP …)` mapped to
   `(Batt.rowOf pile (outOf c S fresh h), d')`, and **`claimCombination_eq`** for the block.

## The arithmetic in the field (`tw`, `Round/Psc.lean`)

What the row handed on holds, read in `Cb.Gl.E`:
* `Batt.chiOf pile x` = `x^j` (`tw_chi`), the claim's target `Σ_j x^j t_j` (`tw_target`);
* the sumcheck's start `μ + ε T` and its kCol rounds of weight `plain 3`: `claimAfter` is the
  chain of `roundM 1 [2,1,1]` (`tw_claimAfter`), each one round of the shared gadget
  `Round.PscRound 2 1` (`round_spec_tie`);
* the row's coefficient on row `j`'s maps: `ε · x^j · eq(ψ_j, point)` (`tw_rowMaps`);
* the hiding walk at plain weights: `(L_i g_i, L_i g_i², …, 1, g_k, g_k²)` and `∏ g_i`
  (`hidingWalk_plain`).

**`row_fields`** collects these: the handed-on row's point, target and coefficients in closed form.

## Gadgets

* `localCircuit p`: the local tests' flags (at the end, no claim laid, nothing owed, pile form)
  and the pile count `= rows`, plus the plan-only `1 < rows`. **`claimCombination_sound`**: its
  spec, `LocalRep` (flags = the state's) and `RoundsRep` (the round cells' reading) give the
  block's answer as above; **`claimCombination_complete`**: upstream's yes gives its spec.
  **`roundsRep_of_fit`**: `roundsFit (battRounds p) rs` (the format's test that `Block.step` asks
  first, "the rounds") gives `RoundsRep p rs x h` for some `x`, `h`: the 2 + kCol rounds' items and
  draws make `oneDrawn` and `heard` read, with kCol rounds of two coefficients.
* `RowStep k` (one pile row: `χ' = χ x`, `T' = T + χ t`, `m = ε χ eq(ψ, point)`; 3 `Mul`, 1 `MAdd`
  and `EqEval k`); **`rows_chain`**: chained from `χ = 1`, `T = 0`, it gives `χ_j = x^j` and
  `T_n = Σ x^i t_i` (= `tw_target_sum`).
* the kCol rounds: the shared `Round.PscRound 2 1` with moment cells `2, 1, 1` (`roundP_of_spec`);
  **`rounds_chain`**: chained from `μ + ε T` (one `E3.MAdd`) it gives `claimAfterM`, the row's
  target (`row_fields`).
* the hiding walk: `hideM`'s step is two `E3.Mul` (`hideM_cons`), the mask scale `ε ∏ g` one more.

Not here: the tables that chain these rows (the D-C step, K13-C), and the pile's reading (K13-5,
pile log). The mask form and the weights `g` of the handed-on row are recipes over the pile
(`Batt.rowOf`) with the cells above as their scalars (contract 16.2 rule 3).
-/

namespace FlashVerify.Lane.Batch.K13Batt
open FlashVerify.E3 (P)
open OnBytes OnBytes.Params
open VerifiableInference.Desc
open VerifiableInference.Desc.K13
open VerifiableInference.Desc.Ground (takeMasksP)
open VerifiableInference.Desc.First.End (sentE)
open FlashVerify.Lane.Batch.K13Front (need_bind_iff there_bind_iff flag flag_one)
open FlashVerify.Lane.Batch.K13Rows (bind_ok_iff there_some)

/-! ## 1. Upstream's pieces -/

theorem takeMasksInto_length {L : Type} (o : Nat) :
    ∀ (n : Nat) (d : Desc.Plain.DState L) (acc : Array Nat) (l : List Nat)
      (d' : Desc.Plain.DState L),
      Ground.takeMasksInto o n d acc = some (l, d') → l.length = acc.size + n
  | 0, d, acc, l, d', h => by
    simp only [Ground.takeMasksInto, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, d, acc, l, d', h => by
    simp only [Ground.takeMasksInto] at h
    split at h
    · cases h
    · rw [takeMasksInto_length o n _ _ l d' h]; simp; omega

theorem takeMasksP_length {L : Type} {d : Desc.Plain.DState L} {o n : Nat} {l : List Nat}
    {d' : Desc.Plain.DState L} (h : takeMasksP d o n = some (l, d')) : l.length = n := by
  have := takeMasksInto_length o n d #[] l d' h
  simpa using this

theorem powersLoop_length (x : E) : ∀ (n : Nat) (c : E) (done : List E),
    (Psc.powersLoop x n c done).length = done.length + n
  | 0, c, done => by simp [Psc.powersLoop]
  | n + 1, c, done => by
    rw [Psc.powersLoop, powersLoop_length x n]; simp; omega

theorem chiOf_length (pile : List TensorRow) (x : E) :
    (Batt.chiOf pile x).length = pile.length := by
  unfold Batt.chiOf Psc.powers; rw [powersLoop_length]; simp

/-- The kCol weights of the batching's sumcheck. -/
theorem claimOf_vars {pile : List TensorRow} {kCol : Nat} {x : E}
    (hf : Own.pileForm kCol pile = .ok ()) :
    (Batt.claimOf pile x).vars = List.replicate kCol (Psc.Weight.plain 3) := by
  obtain ⟨r, hr, -, hall⟩ := (Own.pileForm_iff kCol pile).1 hf
  have hpsi := (hall r (List.mem_of_mem_head? hr)).1
  unfold Batt.claimOf
  simp only [hr, Option.map_some, Option.getD_some, hpsi]

theorem hidingEntries_plain (k : Nat) :
    Psc.hidingEntries (List.replicate k (Psc.Weight.plain 3)) = Batt.masksOf k := by
  unfold Psc.hidingEntries Batt.masksOf
  simp [Psc.Weight.plain, List.sum_replicate]; ring

/-! ## 2. `heard`, `oneDrawn`: the rounds read -/

theorem heard_ok {rs : List Fmt.RoundView} {h : Psc.Heard} (hh : heard rs = .ok h) :
    h.values = [] := by
  cases rs with
  | nil => cases hh
  | cons r₀ l =>
    unfold heard at hh
    obtain ⟨a, -, hh⟩ := (bind_ok_iff _ _ _).1 hh
    obtain ⟨mu, -, hh⟩ := (there_bind_iff _ _ _ _).1 hh
    obtain ⟨inX, -, hh⟩ := (bind_ok_iff _ _ _).1 hh
    cases hh; rfl

/-! ## 3. `batt` under its local tests -/

/-- The local tests of the batching. `x`: the sigma draw; `h`: what the sumcheck's rounds say. -/
structure BattLocal (owed : Johnson.Desc.First.ForkGround.RowsOwed) (kCol n : Nat)
    (pile : List TensorRow) (rs : List Fmt.RoundView) (x : E) (h : Psc.Heard) : Prop where
  owed : owed = none
  form : Own.pileForm kCol pile = .ok ()
  count : pile.length = n
  sigma : ∃ r rs', rs = r :: rs' ∧ oneDrawn "K13.sigma-one-drawn" r = .ok x ∧ heard rs' = .ok h
  rounds : h.rounds.length = kCol
  sent : ∀ q ∈ h.rounds, q.1.length = 2

/-- The mask entries as slots of the ledger message. -/
def freshOf (ledger : Nat) (l : List Nat) : List Slot := l.map fun i => ⟨ledger, i⟩

/-- **Under the local tests, all of `runSum`'s size tests hold**: it hands on `outOf`. -/
theorem runSum_ok {kCol : Nat} {pile : List TensorRow} {x : E} {h : Psc.Heard} {fresh : List Slot}
    (hf : Own.pileForm kCol pile = .ok ()) (hk : 1 ≤ kCol) (hv : h.values = [])
    (hr : h.rounds.length = kCol) (hs : ∀ q ∈ h.rounds, q.1.length = 2)
    (hfr : fresh.length = Batt.masksOf kCol) :
    Own.runSum (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h =
      .ok (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h) := by
  have hvars := claimOf_vars (x := x) hf
  have hvo : Psc.varsOf (Batt.claimOf pile x) (Batt.summandOf pile x) =
      List.replicate kCol (Psc.Weight.plain 3) := by
    unfold Psc.varsOf; rw [hvars]; rfl
  refine (Own.runSum_iff _ _ _ _ _).2 ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact Iff.rfl
  · right; rw [hvars]; intro e
    have := congrArg List.length e; simp at this; omega
  · intro w hw; rw [hvars] at hw
    rw [List.eq_of_mem_replicate hw]; decide
  · unfold Psc.masksOf; rw [hvo, hidingEntries_plain, hfr]; rfl
  · rw [hvo, hr, List.length_replicate]
  · rw [hv]; rfl
  · show (OnBytes.zeroE :: _).length = 1 + pile.length
    simp [OnBytes.zipT_eq, chiOf_length]; omega
  · intro p hp
    rw [hvo] at hp
    have h1 := List.of_mem_zip hp
    rw [List.eq_of_mem_replicate h1.1, hs p.2 h1.2]; rfl

theorem rowMaps_length (pile : List TensorRow) (x : E) (fresh : List Slot) (h : Psc.Heard) :
    (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h).rowMaps.length =
      pile.length := by
  show (List.map _ (List.drop 1 (OnBytes.zeroE :: _))).length = _
  simp [OnBytes.zipT_eq, chiOf_length]

/-- **`batt` under its local tests**: the statement's effect alone decides; the row is
`Batt.rowOf pile (outOf …)`. -/
theorem batt_eq {owed : Johnson.Desc.First.ForkGround.RowsOwed} {kCol n : Nat}
    {pile : List TensorRow} {ledger : Nat} {d : St} {rs : List Fmt.RoundView} {x : E}
    {h : Psc.Heard} (hl : BattLocal owed kCol n pile rs x h) :
    batt owed kCol n pile ledger d rs =
      match takeMasksP d ledger (Batt.masksOf kCol) with
      | none => .error "K13.mask-entries"
      | some (l, d') => .ok (Batt.rowOf pile (Own.outOf (Batt.claimOf pile x)
          (Batt.summandOf pile x) (freshOf ledger l) h), d') := by
  obtain ⟨ho, hf, hc, ⟨r, rs', rfl, hx, hh⟩, hr, hs⟩ := hl
  have hk : 1 ≤ kCol := by
    obtain ⟨_, _, hk, _⟩ := (Own.pileForm_iff kCol pile).1 hf; exact hk
  unfold batt
  rw [show owed.isNone = true by rw [ho]; rfl, show (Own.pileForm kCol pile).isOk = true by
    rw [hf]; rfl]
  simp only [K13.need, ↓reduceIte, bind, Except.bind, hx, pure, Except.pure,
    show (pile.length == n) = true from beq_iff_eq.2 hc]
  rcases ht : takeMasksP d ledger (Batt.masksOf kCol) with _ | ⟨l, d'⟩
  · rfl
  · simp only [K13.there, hh]
    have hfr : (freshOf ledger l).length = Batt.masksOf kCol := by
      unfold freshOf; rw [List.length_map]; exact takeMasksP_length ht
    have hrs := runSum_ok (x := x) (fresh := freshOf ledger l) hf hk (heard_ok hh) hr hs hfr
    unfold freshOf at hrs
    simp only [hrs, Except.toOption, rowMaps_length, beq_self_eq_true, ↓reduceIte, freshOf]

/-! ## 4. The block -/

section Block
variable {T Cl : Type}

theorem claimCombination_decide (X : Lens T) (p : Where) (t : T) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    (claimCombinationBlock (Cl := Cl) X p).decide t rs cl = (do
      let s ← X.part t
      K13.need "K13.batched-once" s.lin.isNone
      let o ← batt s.owed p.lin.kCol p.rows s.pile s.indexMasks s.d rs
      pure (X.set t { s with owed := none, lin := some { claim := memberClaim o.1 }, d := o.2 })) :=
  rfl

/-- The state the block hands on, from the row and the statement. -/
def after (X : Lens T) (t : T) (s : K13.Part) (row : TensorRow) (d : St) : T :=
  X.set t { s with owed := none, lin := some { claim := memberClaim row }, d := d }

/-- **The block under its local tests**: its answer is the statement effect's answer, with the
row `Batt.rowOf pile (outOf …)`. -/
theorem claimCombination_eq (X : Lens T) (p : Where) {t : T} {s : K13.Part} {rs : List Fmt.RoundView}
    {x : E} {h : Psc.Heard} (cl : List (List (Nat × List UInt64)))
    (hs : X.get? t = some s) (hlin : s.lin = none)
    (hl : BattLocal s.owed p.lin.kCol p.rows s.pile rs x h) :
    (claimCombinationBlock (Cl := Cl) X p).decide t rs cl =
      match takeMasksP s.d s.indexMasks (Batt.masksOf p.lin.kCol) with
      | none => .error "K13.mask-entries"
      | some (l, d') => .ok (after X t s (Batt.rowOf s.pile (Own.outOf (Batt.claimOf s.pile x)
          (Batt.summandOf s.pile x) (freshOf s.indexMasks l) h)) d') := by
  rw [claimCombination_decide]
  unfold Lens.part
  rw [hs]
  simp only [K13.there, hlin, Option.isNone_none, K13.need, ↓reduceIte, bind, Except.bind,
    batt_eq hl]
  rcases takeMasksP s.d s.indexMasks (Batt.masksOf p.lin.kCol) with _ | ⟨l, d'⟩ <;> rfl

/-- A yes of the block gives `lin = none` and the local tests that the block itself asks (the
sumcheck's sizes, `heard`'s shape, are the format's; see `BattLocal`). -/
theorem claimCombination_ok (X : Lens T) (p : Where) {t t' : T} {rs : List Fmt.RoundView}
    {cl : List (List (Nat × List UInt64))}
    (hok : (claimCombinationBlock (Cl := Cl) X p).decide t rs cl = .ok t') :
    ∃ s, X.get? t = some s ∧ s.lin = none ∧ s.owed = none ∧
      Own.pileForm p.lin.kCol s.pile = .ok () ∧ s.pile.length = p.rows := by
  rw [claimCombination_decide] at hok
  unfold Lens.part at hok
  obtain ⟨s, hs, hok⟩ := (there_bind_iff _ _ _ _).1 hok
  rw [need_bind_iff] at hok
  obtain ⟨hl, hok⟩ := hok
  obtain ⟨o, hb, -⟩ := (bind_ok_iff _ _ _).1 hok
  unfold batt at hb
  rw [need_bind_iff] at hb
  obtain ⟨hown, hb⟩ := hb
  rw [need_bind_iff] at hb
  obtain ⟨hpf, hb⟩ := hb
  refine ⟨s, hs, Option.isNone_iff_eq_none.1 hl, Option.isNone_iff_eq_none.1 hown, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (K13.Own.isOk_iff _).1 hpf
    cases u; exact hu
  · cases rs with
    | nil => cases hb
    | cons r rs' =>
      obtain ⟨x, -, hb⟩ := (bind_ok_iff _ _ _).1 hb
      rw [need_bind_iff] at hb
      exact beq_iff_eq.1 hb.1

end Block

/-! ## 5. The arithmetic in the field -/

section Field
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_zero tw_one roundM)

theorem tw_powersLoop (x : E) : ∀ (n : Nat) (c : E) (done : List E),
    (Psc.powersLoop x n c done).map tw =
      done.reverse.map tw ++ (List.range n).map fun j => tw c * tw x ^ j
  | 0, c, done => by simp [Psc.powersLoop]
  | n + 1, c, done => by
    rw [Psc.powersLoop, tw_powersLoop x n, List.range_succ_eq_map]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.map_map, tw_mul, pow_zero, mul_one]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, pow_succ]
    ring

/-- **`χ_j = x^j`.** -/
theorem tw_chi (pile : List TensorRow) (x : E) :
    (Batt.chiOf pile x).map tw = (List.range pile.length).map fun j => tw x ^ j := by
  unfold Batt.chiOf Psc.powers
  rw [tw_powersLoop]
  simp [tw_one]

theorem tw_foldl_target : ∀ (l : List (E × TensorRow)) (acc : E),
    tw (l.foldl (fun t p => addE t (mulE p.1 p.2.target)) acc) =
      tw acc + (l.map fun p => tw p.1 * tw p.2.target).sum
  | [], acc => by simp
  | p :: l, acc => by
    rw [List.foldl_cons, tw_foldl_target l, tw_add, tw_mul]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **The claim's target**: `Σ_j x^j t_j`. -/
theorem tw_target (pile : List TensorRow) (x : E) :
    tw (Batt.claimOf pile x).target =
      (((Batt.chiOf pile x).zip pile).map fun p => tw p.1 * tw p.2.target).sum := by
  unfold Batt.claimOf
  dsimp only
  rw [OnBytes.zipT_eq, tw_foldl_target, tw_zero, zero_add]

/-- The weight `plain 3` read in the field: moments `2, 1, 1`, fixed coefficient 1. -/
theorem plain3_moment : (Psc.Weight.plain 3).moment.map tw = [1 + 1, 1, 1] := by
  simp [Psc.Weight.plain, tw_add, tw_one]

/-- One round of `plain 3`, in the field. -/
def roundP (sent : List Cb.Gl.E) (claim r : Cb.Gl.E) : Cb.Gl.E := roundM 1 [1 + 1, 1, 1] sent claim r

/-- The claim after the rounds, in the field. -/
def claimAfterM : List (List Cb.Gl.E × Cb.Gl.E) → Cb.Gl.E → Cb.Gl.E
  | [], c => c
  | (q, g) :: rs, c => claimAfterM rs (roundP q c g)

/-- **`claimAfter` at plain weights** is the chain of `roundP` (one `PscRound 2 1` each). -/
theorem tw_claimAfter : ∀ (k : Nat) (rs : List (List E × E)) (c : E), rs.length = k →
    tw (Psc.claimAfter (List.replicate k (Psc.Weight.plain 3)) rs c) =
      claimAfterM (rs.map fun q => (q.1.map tw, tw q.2)) (tw c)
  | 0, [], c, _ => by simp [Psc.claimAfter, claimAfterM]
  | k + 1, (q, g) :: rs, c, hl => by
    rw [List.replicate_succ, Psc.claimAfter, tw_claimAfter k rs _ (by simpa using hl)]
    simp only [List.map_cons, claimAfterM]
    congr 1
    rw [FlashVerify.Round.round_tie _ (FlashVerify.Round.plain_fixedInv 3), plain3_moment]
    rfl
  | 0, _ :: _, _, hl => by simp at hl
  | _ + 1, [], _, hl => by simp at hl

/-- **The row's coefficient on row `j`'s maps**: `ε · χ_j · eq(ψ_j, point)`. -/
theorem rowMaps_eq (pile : List TensorRow) (x : E) (fresh : List Slot) (h : Psc.Heard) :
    (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h).rowMaps =
      ((Batt.chiOf pile x).zip pile).map fun p =>
        mulE h.eps (mulE p.1 (eqEval p.2.psi ((h.rounds.map (·.2)).take
          (Batt.claimOf pile x).vars.length))) := by
  show (((OnBytes.zeroE :: _).drop 1).map _) = _
  simp [OnBytes.zipT_eq]

/-- `eq` read in the field: the product of `eq1` over the coordinates (upstream's
`OnBytes.Slice.readE_eqEval`). -/
theorem tw_eqEval (a b : List E) :
    tw (eqEval a b) = ∏ t ∈ Finset.range (min a.length b.length),
      Alg.eq1 (OnBytes.Slice.readL a t) (OnBytes.Slice.readL b t) :=
  OnBytes.Slice.readE_eqEval a b

/-! ### The hiding walk at plain weights -/

/-- The hiding walk at plain weights, in the field, the challenges in order. -/
def hideM : List Cb.Gl.E → List Cb.Gl.E × Cb.Gl.E
  | [] => ([], 1)
  | [g] => ([1, g, g * g], g)
  | g :: rest => let l := hideM rest; ([l.2 * g, l.2 * g * g] ++ l.1, l.2 * g)

theorem tw_polyAt_plain (g : E) : tw (Psc.polyAt (Psc.Weight.plain 3).psi g) = tw g := by
  rw [FlashVerify.Round.tw_polyAt]
  simp [Psc.Weight.plain, FlashVerify.Round.polyM, tw_zero, tw_one]

/-- **The hiding walk at plain weights** (`Psc.hidingWalk`). -/
theorem tw_hidingWalk : ∀ (gs : List E),
    ((Psc.hidingWalk ((List.replicate gs.length (Psc.Weight.plain 3)).zip gs)).1.map tw,
      tw (Psc.hidingWalk ((List.replicate gs.length (Psc.Weight.plain 3)).zip gs)).2) =
      hideM (gs.map tw)
  | [] => by simp [Psc.hidingWalk, hideM, tw_one]
  | [g] => by
    rw [show Psc.hidingWalk ((List.replicate [g].length (Psc.Weight.plain 3)).zip [g]) =
      (Psc.powers oneE g 3, Psc.polyAt (Psc.Weight.plain 3).psi g) from rfl, tw_polyAt_plain]
    simp [hideM, Psc.powers, Psc.powersLoop, tw_mul, tw_one]
  | g :: g' :: rest => by
    have ih := tw_hidingWalk (g' :: rest)
    rw [List.length_cons, List.replicate_succ, List.zip_cons_cons]
    have e : Psc.hidingWalk ((Psc.Weight.plain 3, g) ::
        (List.replicate (g' :: rest).length (Psc.Weight.plain 3)).zip (g' :: rest)) =
        (let later := Psc.hidingWalk ((List.replicate (g' :: rest).length
            (Psc.Weight.plain 3)).zip (g' :: rest))
         (Psc.powers (mulE later.2 g) g (3 - 1) ++ later.1,
          mulE later.2 (Psc.polyAt (Psc.Weight.plain 3).psi g))) := by
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons]; rfl
    rw [e, show hideM (List.map tw (g :: g' :: rest)) =
      (let l := hideM (List.map tw (g' :: rest))
       ([l.2 * tw g, l.2 * tw g * tw g] ++ l.1, l.2 * tw g)) from rfl, ← ih]
    simp [Psc.powers, Psc.powersLoop, tw_mul, tw_polyAt_plain]

end Field

/-! ## 6. The gadget of one pile row -/

section Gadget
open FlashVerify.E3

structure RowIn (k : ℕ) (F : Type) where
  chi : Ext F
  x : Ext F
  acc : Ext F
  t : Ext F
  eps : Ext F
  psi : Vector (Ext F) k
  point : Vector (Ext F) k
deriving ProvableStruct

structure RowOut (F : Type) where
  chi : Ext F
  acc : Ext F
  m : Ext F
deriving ProvableStruct

def rowMain (k : ℕ) [NeZero k] (i : Var (RowIn k) (F P)) : Circuit (F P) (Var RowOut (F P)) := do
  let e ← E3.EqEval k ⟨i.psi, i.point⟩
  let chi' ← E3.Mul ⟨i.chi, i.x⟩
  let acc' ← E3.MAdd ⟨i.acc, i.chi, i.t⟩
  let ce ← E3.Mul ⟨i.chi, e⟩
  let m ← E3.Mul ⟨i.eps, ce⟩
  return ⟨chi', acc', m⟩

instance rowElaborated (k : ℕ) [NeZero k] : ElaboratedCircuit (F P) (RowIn k) RowOut (rowMain k) := by
  elaborate_circuit

/-- `eq` of two points of `k` cells, in the field. -/
def eqOf (k : ℕ) (a b : Vector (Ext (F P)) k) : Cb.Gl.E :=
  ∏ t ∈ Finset.range k, Alg.eq1 (toE (a.toList.getD t ⟨0, 0, 0⟩)) (toE (b.toList.getD t ⟨0, 0, 0⟩))

def rowSpec (k : ℕ) (i : RowIn k (F P)) (o : RowOut (F P)) : Prop :=
  toE o.chi = toE i.chi * toE i.x ∧ toE o.acc = toE i.acc + toE i.chi * toE i.t ∧
    toE o.m = toE i.eps * (toE i.chi * eqOf k i.psi i.point)

theorem row_soundness (k : ℕ) [NeZero k] :
    Soundness (F P) (rowMain k) (fun _ => True) (rowSpec k) := by
  circuit_proof_start [rowMain, E3.Mul, E3.MAdd, E3.EqEval, E3.mulSpec, E3.maddSpec, E3.eqSpec]
  obtain ⟨he, hc, ha, hce, hm⟩ := h_holds
  refine ⟨hc, ha, hm.trans ?_⟩
  rw [hce, he]
  rfl

theorem row_completeness (k : ℕ) [NeZero k] :
    Completeness (F P) (rowMain k) (fun _ => True) := by
  circuit_proof_start [rowMain, E3.Mul, E3.MAdd, E3.EqEval]

/-- **One pile row of the batching**: `χ' = χ x`, `T' = T + χ t`, `m = ε χ eq(ψ, point)`. -/
def RowStep (k : ℕ) [NeZero k] : FormalCircuit (F P) (RowIn k) RowOut where
  main := rowMain k
  Spec := rowSpec k
  soundness := row_soundness k
  completeness := row_completeness k

end Gadget

/-! ## 7. The row handed on, in the field, and the gadgets' chains -/

section Tie
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_zero tw_one roundM)

/-- A list of powers against the pile: `Σ_i a x^i t_i`. -/
theorem sum_zip_pow (x : E) : ∀ (pile : List TensorRow) (L : List E) (a : Cb.Gl.E),
    L.map tw = (List.range pile.length).map (fun j => a * tw x ^ j) →
    ((L.zip pile).map fun p => tw p.1 * tw p.2.target).sum =
      ∑ i ∈ Finset.range pile.length, a * tw x ^ i * tw (pile.getD i default).target
  | [], L, a, _ => by simp
  | r :: pile, [], a, hL => by simp [List.range_succ_eq_map] at hL
  | r :: pile, l :: L, a, hL => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
      at hL
    obtain ⟨h0, hL⟩ := List.cons.inj hL
    have hL' : L.map tw = (List.range pile.length).map (fun j => (a * tw x) * tw x ^ j) := by
      rw [hL]; congr 1; funext j; simp only [Function.comp, pow_succ]; ring
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_pow x pile L _ hL',
      List.length_cons, Finset.sum_range_succ']
    rw [h0]
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring

/-- **The claim's target in closed form**: `Σ_{i<n} x^i t_i`. -/
theorem tw_target_sum (pile : List TensorRow) (x : E) :
    tw (Batt.claimOf pile x).target =
      ∑ i ∈ Finset.range pile.length, tw x ^ i * tw (pile.getD i default).target := by
  rw [tw_target, sum_zip_pow x pile _ 1 (by rw [tw_chi]; simp)]
  simp

/-- **The row handed on, in the field.** Its point is the challenges; its target is the claim
after the rounds from `μ + ε T`; its coefficient on row `j` is `ε x^j eq(ψ_j, point)`. -/
theorem row_fields {kCol : Nat} {pile : List TensorRow} {x : E} {fresh : List Slot}
    {h : Psc.Heard} (hf : Own.pileForm kCol pile = .ok ()) (hr : h.rounds.length = kCol) :
    (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h).point =
        h.rounds.map (·.2) ∧
    tw (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h).rowTarget =
        claimAfterM (h.rounds.map fun q => (q.1.map tw, tw q.2))
          (tw h.mu + tw h.eps *
            ∑ i ∈ Finset.range pile.length, tw x ^ i * tw (pile.getD i default).target) ∧
    (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h).rowMaps =
        ((Batt.chiOf pile x).zip pile).map fun p =>
          mulE h.eps (mulE p.1 (eqEval p.2.psi (h.rounds.map (·.2)))) := by
  have hv := claimOf_vars (x := x) hf
  have hp : (h.rounds.map (·.2)).take (Batt.claimOf pile x).vars.length = h.rounds.map (·.2) := by
    rw [hv, List.length_replicate, ← hr]; simp
  refine ⟨hp, ?_, ?_⟩
  · show tw (subE (Psc.claimAfter (Psc.varsOf (Batt.claimOf pile x) (Batt.summandOf pile x))
        h.rounds (addE h.mu (mulE h.eps (Batt.claimOf pile x).target)))
        (mulE h.eps ((OnBytes.zeroE :: _).headD zeroE))) = _
    have hvo : Psc.varsOf (Batt.claimOf pile x) (Batt.summandOf pile x) =
        List.replicate kCol (Psc.Weight.plain 3) := by
      unfold Psc.varsOf; rw [hv]; rfl
    rw [hvo, tw_sub, tw_claimAfter kCol _ _ hr, List.headD_cons, tw_mul, tw_zero, mul_zero,
      sub_zero, tw_add, tw_mul, tw_target_sum]
  · rw [rowMaps_eq, hp]

/-- **The rows' gadget chain**: `RowStep` specs from `χ_0 = 1`, `T_0 = 0` give `χ_j = x^j` and
`T_j = Σ_{i<j} x^i t_i` (cells `chi j`, `acc j` before row `j`). -/
theorem rows_chain (x : Cb.Gl.E) (t chi acc : ℕ → Cb.Gl.E) (n : ℕ) (h0 : chi 0 = 1)
    (a0 : acc 0 = 0)
    (hs : ∀ j < n, chi (j + 1) = chi j * x ∧ acc (j + 1) = acc j + chi j * t j) :
    ∀ j ≤ n, chi j = x ^ j ∧ acc j = ∑ i ∈ Finset.range j, x ^ i * t i := by
  intro j
  induction j with
  | zero => intro _; simp [h0, a0]
  | succ j ih =>
    intro hj
    obtain ⟨hc, ha⟩ := ih (by omega)
    obtain ⟨hc', ha'⟩ := hs j (by omega)
    refine ⟨by rw [hc', hc, pow_succ], by rw [ha', ha, hc, Finset.sum_range_succ]⟩

/-- **The rounds' gadget chain**: `PscRound 2 1` specs (moments `2, 1, 1`) chained from `c 0`
give `claimAfterM` (cells `c j` before round `j`). -/
theorem rounds_chain : ∀ (rs : List (List Cb.Gl.E × Cb.Gl.E)) (c : ℕ → Cb.Gl.E),
    (∀ j < rs.length, c (j + 1) = roundP (rs.getD j ([], 0)).1 (c j) (rs.getD j ([], 0)).2) →
    c rs.length = claimAfterM rs (c 0)
  | [], c, _ => rfl
  | q :: rs, c, hs => by
    have h0 := hs 0 (by simp)
    have := rounds_chain rs (fun j => c (j + 1)) (fun j hj => by
      have := hs (j + 1) (by simp; omega)
      simpa using this)
    simp only [List.length_cons, claimAfterM]
    simp only [List.getD_cons_zero, Nat.zero_add] at h0 this
    rw [this, h0]

/-- A `PscRound 2 1` spec with moment cells `2, 1, 1` is one `roundP`. -/
theorem roundP_of_spec (i : FlashVerify.Round.RoundIn 2 3 (F P)) (o : FlashVerify.E3.Ext (F P))
    (h : FlashVerify.Round.roundSpec 2 1 i o)
    (hm : i.mom.toList.map FlashVerify.E3.toE = [1 + 1, 1, 1]) :
    FlashVerify.E3.toE o =
      roundP (i.sent.toList.map FlashVerify.E3.toE) (FlashVerify.E3.toE i.claim)
        (FlashVerify.E3.toE i.r) := by
  rw [h, hm]; rfl

/-- The hiding walk's step, in the field: from the product `L` of the later challenges and `g`,
the coefficients `L g`, `L g²` and the next product `L g`. -/
theorem hideM_cons (g g' : Cb.Gl.E) (rest : List Cb.Gl.E) :
    hideM (g :: g' :: rest) =
      ([(hideM (g' :: rest)).2 * g, (hideM (g' :: rest)).2 * g * g] ++ (hideM (g' :: rest)).1,
        (hideM (g' :: rest)).2 * g) := rfl

end Tie

/-! ## 8. The local tests as a gadget, and the block against upstream -/

section Local

/-- The cells of the batching's local tests. -/
structure LocalIn (F : Type) where
  /-- 1: the state stands at the chain's end -/
  atEnd : F
  /-- 1: no claim is laid yet -/
  linNone : F
  /-- 1: nothing is owed -/
  owedNone : F
  /-- 1: the pile has the batching's form (`Own.pileForm`) -/
  formOk : F
  /-- the pile's row count -/
  pileLen : F
deriving ProvableStruct

/-- The plan-only tests: `1 < rows` (the block's `planOk`), and `rows` fits the field. -/
def staticOk (p : Where) : Bool := decide (1 < p.rows) && decide (p.rows < 2 ^ 63)

def localMain (p : Where) (x : Var LocalIn (F P)) : Circuit (F P) Unit := do
  assertZero (Expression.const (if staticOk p then (0 : F P) else 1))
  assertZero (x.atEnd - 1)
  assertZero (x.linNone - 1)
  assertZero (x.owedNone - 1)
  assertZero (x.formOk - 1)
  assertZero (x.pileLen - Expression.const ((p.rows : ℕ) : F P))

instance localElaborated (p : Where) : ElaboratedCircuit (F P) LocalIn unit (localMain p) := by
  elaborate_circuit

def LocalSpec (p : Where) (x : LocalIn (F P)) : Prop :=
  staticOk p = true ∧ x.atEnd = 1 ∧ x.linNone = 1 ∧ x.owedNone = 1 ∧ x.formOk = 1 ∧
    x.pileLen = ((p.rows : ℕ) : F P)

theorem local_soundness (p : Where) :
    GeneralFormalCircuit.Soundness (Input := LocalIn) (Output := unit) (F P) (localMain p)
      (fun _ _ => True) (fun x _ _ => LocalSpec p x) := by
  circuit_proof_start [localMain]
  obtain ⟨hs, h1, h2, h3, h4, h5⟩ := h_holds
  refine ⟨?_, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4,
    sub_eq_zero.mp h5⟩
  by_contra hc
  rw [if_neg hc] at hs
  exact one_ne_zero hs

theorem local_completeness (p : Where) :
    GeneralFormalCircuit.Completeness (Input := LocalIn) (Output := unit) (F P) (localMain p)
      (fun x _ _ => LocalSpec p x) (fun x _ _ => LocalSpec p x) := by
  circuit_proof_start [localMain]
  have hS := h_assumptions
  simp only [LocalSpec] at h_assumptions
  obtain ⟨hs, h1, h2, h3, h4, h5⟩ := h_assumptions
  exact ⟨⟨by rw [if_pos hs], by rw [h1, sub_self], by rw [h2, sub_self], by rw [h3, sub_self],
    by rw [h4, sub_self], by rw [h5, sub_self]⟩, hS⟩

/-- **The batching's local tests** as a gadget. -/
def localCircuit (p : Where) : GeneralFormalCircuit (F P) LocalIn unit where
  main := localMain p
  elaborated := localElaborated p
  Assumptions _ _ := True
  Spec x _ _ := LocalSpec p x
  ProverAssumptions x _ _ := LocalSpec p x
  ProverSpec x _ _ := LocalSpec p x
  soundness := local_soundness p
  completeness := local_completeness p

variable {T Cl : Type}

/-- The flag cells are the state's. -/
structure LocalRep (X : Lens T) (p : Where) (x : LocalIn (F P)) (t : T) : Prop where
  atEnd : x.atEnd = flag (X.get? t).isSome
  ofPart : ∀ s, X.get? t = some s →
    x.linNone = flag s.lin.isNone ∧ x.owedNone = flag s.owed.isNone ∧
      x.formOk = flag (Own.pileForm p.lin.kCol s.pile).isOk ∧ x.pileLen.val = s.pile.length

/-- What the round cells must say (their layout and `Rep` with upstream's rounds, below the
format's own tests on the declared rounds): the sigma draw `x` and what the sumcheck heard. -/
structure RoundsRep (p : Where) (rs : List Fmt.RoundView) (x : E) (h : Psc.Heard) : Prop where
  sigma : ∃ r rs', rs = r :: rs' ∧ oneDrawn "K13.sigma-one-drawn" r = .ok x ∧ heard rs' = .ok h
  rounds : h.rounds.length = p.lin.kCol
  sent : ∀ q ∈ h.rounds, q.1.length = 2

/-! ### `RoundsRep` from the format's round test `roundsFit (battRounds p)` -/

/-- One declared round of `roundsFit`: the round's items are its cut, it draws `drawE` elements. -/
theorem fit_cons {d : Fmt.DeclaredRound} {ds : List Fmt.DeclaredRound} {rs : List Fmt.RoundView}
    (h : roundsFit (d :: ds) rs = true) :
    ∃ r rs', rs = r :: rs' ∧ r.vals.map itemOf = d.items.filter (· != .root) ∧
      r.drawn.elems.length = d.entry.drawE ∧ roundsFit ds rs' = true := by
  cases rs with
  | nil => simp [roundsFit] at h
  | cons r rs' =>
    simp only [roundsFit, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hv, hd⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hf⟩ := h
    exact ⟨r, rs', rfl, hv, hd, hf⟩

theorem sentE_of_items (r : Fmt.RoundView) :
    ∀ n, r.vals.map itemOf = List.replicate n .e → ∃ l, sentE r = some l ∧ l.length = n := by
  obtain ⟨vals, drawn⟩ := r
  unfold sentE
  dsimp only
  induction vals with
  | nil =>
    intro n h
    cases n with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ n => simp at h
  | cons v vs ih =>
    intro n h
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.map_cons, List.replicate_succ, List.cons.injEq] at h
      obtain ⟨hv, hvs⟩ := h
      obtain ⟨l, hl, hlen⟩ := ih n hvs
      cases v
      case e x => exact ⟨E.ofTriple x :: l, by simp [List.mapM_cons, hl], by simp [hlen]⟩
      all_goals simp [itemOf] at hv

theorem oneDrawn_of_eq (name : String) {r : Fmt.RoundView} {t : UInt64 × UInt64 × UInt64}
    (h : r.drawn.elems = [t]) : oneDrawn name r = .ok (E.ofTriple t) := by
  unfold oneDrawn; rw [h]; rfl

theorem fit_rounds (p : Where) : ∀ (k : Nat) (rs : List Fmt.RoundView),
    roundsFit (List.replicate k { entry := roundEntry p }) rs = true →
    ∃ l, rs.mapM oneRound = .ok l ∧ l.length = k ∧ ∀ q ∈ l, q.1.length = 2
  | 0, rs, h => by
    cases rs with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons => simp [roundsFit] at h
  | k + 1, rs, h => by
    rw [List.replicate_succ] at h
    obtain ⟨r, rs', rfl, hv, hd, hf⟩ := fit_cons h
    obtain ⟨l, hl, hlen, hq⟩ := fit_rounds p k rs' hf
    obtain ⟨q, hq', hql⟩ := sentE_of_items r 2 (hv.trans (by simp [Fmt.DeclaredRound.items, Fmt.Entry.cut, roundEntry]))
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 (hd.trans rfl)
    refine ⟨(q, E.ofTriple t) :: l, ?_, by simp [hlen], ?_⟩
    · have ho : oneRound r = .ok (q, E.ofTriple t) := by
        unfold oneRound
        rw [hq']
        simp only [K13.there, bind, Except.bind, oneDrawn_of_eq _ ht, pure, Except.pure]
      rw [List.mapM_cons, ho, hl]; rfl
    · intro q' hq''
      rcases List.mem_cons.1 hq'' with rfl | hm
      · exact hql
      · exact hq q' hm

/-- **The bridge from the format's round test**: rounds that fit `battRounds p` read as a sigma
draw and a heard sumcheck of `kCol` rounds of two coefficients each: `RoundsRep`. -/
theorem roundsRep_of_fit (p : Where) {rs : List Fmt.RoundView}
    (hf : roundsFit (battRounds p) rs = true) : ∃ x h, RoundsRep p rs x h := by
  obtain ⟨r, rs₁, rfl, -, hd, hf⟩ := fit_cons hf
  obtain ⟨r₀, rs₂, rfl, hv₀, hd₀, hf⟩ := fit_cons hf
  obtain ⟨l, hl, hlen, hq⟩ := fit_rounds p _ rs₂ hf
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 (hd.trans rfl)
  obtain ⟨t₀, ht₀⟩ := List.length_eq_one_iff.1 (hd₀.trans rfl)
  obtain ⟨q₀, hq₀, hq₀l⟩ := sentE_of_items r₀ 1 (hv₀.trans (by simp [Fmt.DeclaredRound.items, Fmt.Entry.cut, epsEntry]))
  obtain ⟨mu, rfl⟩ : ∃ mu, q₀ = [mu] := List.length_eq_one_iff.1 hq₀l
  have ho : oneRound r₀ = .ok ([mu], E.ofTriple t₀) := by
    unfold oneRound
    rw [hq₀]
    simp only [K13.there, bind, Except.bind, oneDrawn_of_eq _ ht₀, pure, Except.pure]
  have hh : heard (r₀ :: rs₂) = .ok ⟨mu, E.ofTriple t₀, l, []⟩ := by
    unfold heard
    simp only [ho, hl, K13.there, bind, Except.bind, List.head?_cons, pure, Except.pure]
  exact ⟨_, _, ⟨⟨r, r₀ :: rs₂, rfl, oneDrawn_of_eq _ ht, hh⟩, hlen, hq⟩⟩

/-- **Soundness against upstream**: the local gadget's spec, `LocalRep` and the rounds give the
block's answer: the statement effect `takeMasksP`'s, with the row `Batt.rowOf pile (outOf …)`, whose
field values are `row_fields` (point, target, coefficients) and `tw_hidingWalk` (masks). -/
theorem claimCombination_sound (X : Lens T) (p : Where) {x : LocalIn (F P)} {t : T}
    {rs : List Fmt.RoundView} {xd : E} {h : Psc.Heard} (cl : List (List (Nat × List UInt64)))
    (hs : LocalSpec p x) (hr : LocalRep X p x t) (hR : RoundsRep p rs xd h) :
    ∃ s, X.get? t = some s ∧
      (claimCombinationBlock (Cl := Cl) X p).decide t rs cl =
        match takeMasksP s.d s.indexMasks (Batt.masksOf p.lin.kCol) with
        | none => .error "K13.mask-entries"
        | some (l, d') => .ok (after X t s (Batt.rowOf s.pile (Own.outOf (Batt.claimOf s.pile xd)
            (Batt.summandOf s.pile xd) (freshOf s.indexMasks l) h)) d') := by
  obtain ⟨hst, h1, h2, h3, h4, h5⟩ := hs
  simp only [staticOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨-, h63⟩ := hst
  obtain ⟨s, hsp⟩ := Option.isSome_iff_exists.1 (flag_one (hr.atEnd.symm.trans h1))
  obtain ⟨hl, ho, hf, hn⟩ := hr.ofPart s hsp
  have hlin : s.lin = none := Option.isNone_iff_eq_none.1 (flag_one (hl.symm.trans h2))
  have hown : s.owed = none := Option.isNone_iff_eq_none.1 (flag_one (ho.symm.trans h3))
  have hform : Own.pileForm p.lin.kCol s.pile = .ok () := by
    obtain ⟨u, hu⟩ := (K13.Own.isOk_iff _).1 (flag_one (hf.symm.trans h4))
    cases u; exact hu
  have hcount : s.pile.length = p.rows := by
    rw [← hn]; exact FlashVerify.Lane.Batch.K13Front.natCast_val_eq h63 h5
  exact ⟨s, hsp, claimCombination_eq X p cl hsp hlin
    ⟨hown, hform, hcount, hR.sigma, hR.rounds, hR.sent⟩⟩

/-- **Completeness against upstream**: `LocalRep` and upstream's yes give the local gadget's spec. -/
theorem claimCombination_complete (X : Lens T) (p : Where) {x : LocalIn (F P)} {t t' : T}
    {rs : List Fmt.RoundView} {cl : List (List (Nat × List UInt64))}
    (hr : LocalRep X p x t) (hst : staticOk p = true)
    (hok : (claimCombinationBlock (Cl := Cl) X p).decide t rs cl = .ok t') : LocalSpec p x := by
  obtain ⟨s, hsp, hlin, hown, hform, hcount⟩ := claimCombination_ok X p hok
  obtain ⟨hl, ho, hf, hn⟩ := hr.ofPart s hsp
  refine ⟨hst, by rw [hr.atEnd, hsp]; rfl, by rw [hl, hlin]; rfl, by rw [ho, hown]; rfl,
    by rw [hf, hform]; rfl, ?_⟩
  rw [← ZMod.natCast_zmod_val x.pileLen, hn, hcount]

end Local

end FlashVerify.Lane.Batch.K13Batt
