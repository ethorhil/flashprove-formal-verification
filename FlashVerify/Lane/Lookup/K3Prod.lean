import FlashVerify.Pilot.K3Tie

/-!
# K3-5: the product-tree levels (`ProdV.level`, `ProdV.turn`, `ProdV.run`) on the ledger

Spec: upstream's own text, `Johnson/Desc/First/ProdV/Level.lean` (`level` :82, `turn` :115,
`run` :124). A level is one masked sumcheck with ends (`MaskedSum.whole`, end term `v₀·v₁`) on its
first `m + 3` rounds, then the round LINE (nothing sent, one element `xi` drawn).

* `level_eq`: where the rounds read, Y's draw is not 0 and the `2m + 5` slots from `next` on are
  free, `level` returns `levelOut …` and the ledger with exactly `wholeW` written (the pilot's
  `K3Tie.whole_eq`, reused).
* `ownSlots_level`: a level uses `2·m + 3` own slots (so `2m + 5` with the two end values).
* `layBack_size`, `layBack_get`: `layBack` is the order-indexed set: coordinate `m-1-order[l]` gets
  challenge `l` (for an `orderOk` order).
* `run_succ`, `run_iff`: a run of `n` levels, **generic in `n`**: `run` returns `y` iff the
  inductive chain `Runs` of `n` levels (each a `level` call, row pushed, `stepDown`) leads to `y`.
* `run_point_size`: after `n + 1` levels the point has `m0 + n + 1` coordinates.
-/

namespace FlashVerify.Lane.Lookup.K3Prod

open OnBytes (E zeroE oneE addE subE mulE isZeroE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.First.ProdV
open FlashVerify.Pilot.K3Tie

/-! ## The call of one level -/

/-- The masked-sumcheck call of a level (as `level` builds it). -/
def levelCall (m : ℕ) (z : Array E) (order : List ℕ) : Call :=
  { lead := 0, vs := levelVars m z order, ends := some levelEnds }

theorem levelCall_d (m : ℕ) (z : Array E) (order : List ℕ) :
    ∀ v ∈ (levelCall m z order).all, v.d = 3 := by
  intro v hv
  simp only [levelCall, Call.all, levelVars, levelEnds, List.mem_append, List.mem_map,
    List.mem_singleton] at hv
  rcases hv with ⟨b, -, rfl⟩ | rfl <;> rfl

theorem levelCall_length (m : ℕ) (z : Array E) (order : List ℕ) :
    (levelCall m z order).all.length = order.length + 1 := by
  simp [levelCall, Call.all, levelVars]

theorem foldl_d3 : ∀ (vs : List Var) (n : ℕ), (∀ v ∈ vs, v.d = 3) →
    vs.foldl (fun n v => n + (v.d - 1)) n = n + 2 * vs.length
  | [], n, _ => by simp
  | v :: vs, n, h => by
    rw [List.foldl_cons, h v (by simp), foldl_d3 vs _ (fun w hw => h w (by simp [hw]))]
    simp; omega

/-- **A level's own slots**: `2·m + 3` (m variables and Y, each 2 sent coefficients, plus one). -/
theorem ownSlots_level (m : ℕ) (z : Array E) (order : List ℕ) :
    ownSlots (levelCall m z order).all = 2 * order.length + 3 := by
  unfold ownSlots
  rw [foldl_d3 _ _ (levelCall_d m z order), levelCall_length]
  omega

theorem powersFrom_length (x : E) : ∀ (n : ℕ) (a : E), (powersFrom x n a).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [powersFrom, powersFrom_length x n]

theorem hidingAt_d3 : ∀ (l : List (Var × E)), l ≠ [] → (∀ x ∈ l, x.1.d = 3) →
    (hidingAt l).1.length = 2 * l.length + 1
  | [], h, _ => absurd rfl h
  | [x], _, h => by simp [hidingAt, powersFrom_length, h x (by simp)]
  | x :: y :: rest, _, h => by
    show (powersFrom _ (x.1.d - 1) _ ++ (hidingAt (y :: rest)).1).length = _
    rw [List.length_append, powersFrom_length, h x (by simp),
      hidingAt_d3 (y :: rest) (by simp) (fun w hw => h w (by simp [hw]))]
    simp; omega

/-! ## What `readAll` gives -/

theorem roundOf_length {n k : ℕ} {r : Fmt.RoundView} {s d : List E}
    (h : roundOf n k r = some (s, d)) : s.length = n := by
  unfold roundOf at h
  cases hs : scalars r.vals with
  | none => simp [hs] at h
  | some s' =>
    simp only [hs, Option.bind_some] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    · simp at h

theorem varRounds_length : ∀ (vs : List Var) (rs : List Fmt.RoundView) (l : List (List E × E))
    (rest : List Fmt.RoundView), varRounds vs rs = some (l, rest) → l.length = vs.length
  | [], rs, l, rest, h => by simp [varRounds] at h; simp [← h.1]
  | _ :: _, [], _, _, h => by simp [varRounds] at h
  | v :: vs, r :: rs, l, rest, h => by
    simp only [varRounds] at h
    split at h
    · rename_i s g l' rest' _ h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [varRounds_length vs rs l' rest' h2]
    · simp at h

theorem readAll_shape (k : Call) (e : Ends) (he : k.ends = some e) (rs : List Fmt.RoundView)
    (R : Read) (h : readAll k rs = some R) :
    R.rounds.length = k.all.length ∧ R.values.length = e.n := by
  unfold readAll at h
  rcases rs with _ | ⟨r, rest⟩
  · simp at h
  simp only at h
  split at h
  · rename_i hk; rw [he] at hk; simp at hk
  · rename_i hv hk
    rw [he] at hk
    cases hk
    obtain ⟨⟨a, d⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨varRounds_length _ _ _ _ hv, roundOf_length hx⟩
  · simp at h

/-! ## One level -/

/-- What a level hands back, on what was read. -/
def levelOut (m : ℕ) (z : Array E) (order : List ℕ) (F : Fork) (R : Read) (xi : E) (row : Aff) :
    LevelOut :=
  { r := layBack m order ((R.rounds.map (·.2)).take m),
    sL := F.next + ownSlots (levelCall m z order).all,
    sR := F.next + ownSlots (levelCall m z order).all + 1, xi := xi, row := row }

/-- The level's end term `v₀ · v₁` (as `level` passes it). -/
def levelEnd : List E → List E → E := fun _ v => mulE (v.getD 0 zeroE) (v.getD 1 zeroE)

/-- **One level is its writes.** Where the `m + 4` rounds draw elements alone, the first `m + 3`
read as the level's masked sumcheck, the next (LINE) sends nothing and draws `xi`, Y's draw β is
not 0, and the `2m + 5` slots from `next` on are free: `level` returns `levelOut` with the
sumcheck's row, the ledger with the counter moved and exactly `wholeW` written, and the rounds
behind LINE. -/
theorem level_eq (m : ℕ) (z : Array E) (order : List ℕ) (C : Aff) (F : Fork)
    (rs : List Fmt.RoundView) (T : E) (R : Read) (line : Fmt.RoundView)
    (rest : List Fmt.RoundView) (s : List E) (xi : E)
    (hal : elementsAlone (rs.take (m + 4)) = true)
    (hT : F.publicPart C = some T)
    (hR : readAll (levelCall m z order) (rs.take (m + 3)) = some R)
    (hline : rs.drop (m + 3) = line :: rest)
    (hxi : roundOf 0 1 line = some (s, [xi]))
    (hβ : isZeroE (betaR R) = false)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next (F.next + ownSlots (levelCall m z order).all + 2)) :
    level m z order C F rs =
      some (levelOut m z order F R xi
          (rowForm (heardOf C (levelCall m z order) F T R) (levelEnd (R.rounds.map (·.2)) R.values) {}),
        applyW (fork1 (levelCall m z order) F R) (wholeW (levelCall m z order) F R), rest) := by
  obtain ⟨hlen, hn⟩ := readAll_shape _ levelEnds rfl _ R hR
  have hs : shapeOk (levelCall m z order) = true := by
    simp [shapeOk, levelCall, levelVars, levelEnds, Var.d]
  have hU : (hidingAt ((levelCall m z order).all.zip (R.rounds.map (·.2)))).1.length =
      ownSlots (levelCall m z order).all := by
    have hz : ((levelCall m z order).all.zip (R.rounds.map (·.2))).length = order.length + 1 := by
      simp [hlen, levelCall_length]
    rw [hidingAt_d3 _ (by rw [← List.length_pos_iff_ne_nil, hz]; omega)
      (fun x hx => levelCall_d m z order x.1 (List.of_mem_zip hx).1), hz, ownSlots_level]
    omega
  have hw := whole_eq C (levelCall m z order) levelEnds levelEnd F (rs.take (m + 3)) T R rfl hs hT hR
    hn hU hv hm (by rw [hn]; exact hfree)
  unfold level
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [show (fun (_ : List E) (v : List E) => mulE (v.getD 0 zeroE) (v.getD 1 zeroE)) = levelEnd
    from rfl, show ({ lead := 0, vs := levelVars m z order, ends := some levelEnds } : Call) =
    levelCall m z order from rfl, hw, hline]
  simp only [hxi]
  rw [show (heardOf C (levelCall m z order) F T R).r.getLastD zeroE = betaR R from rfl, hβ]
  rfl

/-! ## `layBack`: the order-indexed set -/

theorem foldl_set_size (m : ℕ) : ∀ (ps : List (ℕ × E)) (a : Array E),
    (ps.foldl (fun (r : Array E) x => r.set! (m - 1 - x.1) x.2) a).size = a.size
  | [], _ => rfl
  | p :: ps, a => by rw [List.foldl_cons, foldl_set_size m ps]; simp

theorem layBack_size (m : ℕ) (order : List ℕ) (cs : List E) : (layBack m order cs).size = m := by
  unfold layBack; rw [foldl_set_size]; simp

theorem foldl_set_other (m : ℕ) : ∀ (ps : List (ℕ × E)) (a : Array E) (i : ℕ),
    (∀ p ∈ ps, m - 1 - p.1 ≠ i) →
    (ps.foldl (fun (r : Array E) x => r.set! (m - 1 - x.1) x.2) a)[i]? = a[i]?
  | [], _, _, _ => rfl
  | p :: ps, a, i, h => by
    rw [List.foldl_cons, foldl_set_other m ps _ i (fun q hq => h q (by simp [hq]))]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    rw [if_neg (h p (by simp))]

theorem foldl_set_get (m : ℕ) : ∀ (ps : List (ℕ × E)) (a : Array E), a.size = m →
    (ps.map (·.1)).Nodup → (∀ p ∈ ps, p.1 < m) →
    ∀ q ∈ ps, (ps.foldl (fun (r : Array E) x => r.set! (m - 1 - x.1) x.2) a)[m - 1 - q.1]? = some q.2
  | [], _, _, _, _, q, hq => by simp at hq
  | p :: ps, a, ha, hnd, hlt, q, hq => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hq with rfl | hq'
    · rw [foldl_set_other m ps _ _ (fun r hr he => hnd.1 ⟨r, hr, by
        have := hlt r (by simp [hr]); have := hlt q (by simp); omega⟩)]
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      have := hlt q (by simp)
      simp [ha]
      omega
    · exact foldl_set_get m ps _ (by simp [ha]) hnd.2 (fun r hr => hlt r (by simp [hr])) q hq'

/-- **`layBack` is the order-indexed set**: for an `orderOk` order and `m` challenges, coordinate
`m - 1 - order[l]` of the point is challenge `l`. -/
theorem layBack_get (m : ℕ) (order : List ℕ) (cs : List E) (hok : orderOk m order = true)
    (hcs : cs.length = m) (l : ℕ) (hl : l < m) :
    (layBack m order cs)[m - 1 - order.getD l 0]? = cs[l]? := by
  simp only [orderOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlen, hlt⟩, hcnt⟩ := hok
  have hnd : order.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro b
    by_cases hb : b < m
    · have := hcnt b (List.mem_range.mpr hb); omega
    · rw [List.count_eq_zero_of_not_mem (fun h => hb (hlt b h))]; omega
  have hzl : (order.zip cs).length = m := by simp [hlen, hcs]
  have hmap : (order.zip cs).map (·.1) = order := by
    rw [List.map_fst_zip]; omega
  have hq : (order.getD l 0, cs[l]'(by omega)) ∈ order.zip cs := by
    rw [List.mem_iff_getElem]
    refine ⟨l, by omega, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show l < order.length by omega)]
  unfold layBack
  rw [foldl_set_get m (order.zip cs) _ (by simp) (by rw [hmap]; exact hnd)
    (fun p hp => hlt p.1 (List.of_mem_zip hp).1) _ hq, List.getElem?_eq_getElem (by omega)]

/-! ## A run of levels, generic in the level count -/

/-- The carried state after a level: row pushed, then the step down. -/
def next (s : Carried) (o : LevelOut) : Carried :=
  { rows := s.rows.push o.row, point := (stepDown o).1, form := (stepDown o).2 }

theorem turn_eq (order : List ℕ) (s : Carried) (m : ℕ) (F : Fork) (rs : List Fmt.RoundView) :
    turn order s m F rs = (level m s.point order s.form F rs).map fun x => (next s x.1, x.2) := rfl

theorem run_zero (m0 : ℕ) (orders : ℕ → List ℕ) (s : Carried) (F : Fork) (rs : List Fmt.RoundView) :
    run m0 0 orders s F rs = some (s, F, rs) := rfl

/-- **One more level**: a run of `n + 1` levels is the run of `n` levels, then one turn. -/
theorem run_succ (m0 n : ℕ) (orders : ℕ → List ℕ) (s : Carried) (F : Fork)
    (rs : List Fmt.RoundView) :
    run m0 (n + 1) orders s F rs =
      (run m0 n orders s F rs).bind fun x => turn (orders (m0 + n)) x.1 (m0 + n) x.2.1 x.2.2 := by
  unfold run
  rw [List.range_succ, List.foldlM_append]
  rcases hx : List.foldlM (m := Option)
    (fun (x : Carried × Fork × List Fmt.RoundView) i => turn (orders (m0 + i)) x.1 (m0 + i) x.2.1 x.2.2)
    (s, F, rs) (List.range n) with _ | x
  · rfl
  · simp only [bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
    cases turn (orders (m0 + n)) x.1 (m0 + n) x.2.1 x.2.2 <;> rfl

/-- The chain of `n` levels: each level hears at the carried point and form, then `next`. -/
inductive Runs (m0 : ℕ) (orders : ℕ → List ℕ) :
    ℕ → Carried × Fork × List Fmt.RoundView → Carried × Fork × List Fmt.RoundView → Prop
  | zero (x) : Runs m0 orders 0 x x
  | succ (n : ℕ) (x y : Carried × Fork × List Fmt.RoundView) (o : LevelOut) (G : Fork)
      (rest : List Fmt.RoundView) :
      Runs m0 orders n x y →
      level (m0 + n) y.1.point (orders (m0 + n)) y.1.form y.2.1 y.2.2 = some (o, G, rest) →
      Runs m0 orders (n + 1) x (next y.1 o, G, rest)

/-- **A run is its chain of levels**, for every level count `n`. -/
theorem run_iff (m0 : ℕ) (orders : ℕ → List ℕ) : ∀ (n : ℕ) (s : Carried) (F : Fork)
    (rs : List Fmt.RoundView) (y : Carried × Fork × List Fmt.RoundView),
    run m0 n orders s F rs = some y ↔ Runs m0 orders n (s, F, rs) y
  | 0, s, F, rs, y => by
    rw [run_zero]
    constructor
    · rintro ⟨⟩; exact .zero _
    · intro h; cases h; rfl
  | n + 1, s, F, rs, y => by
    rw [run_succ]
    constructor
    · intro h
      obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp h
      rw [turn_eq, Option.map_eq_some_iff] at ht
      obtain ⟨⟨o, G, rest⟩, hl, rfl⟩ := ht
      exact .succ n _ x o G rest ((run_iff m0 orders n s F rs x).mp hx) hl
    · intro h
      cases h with
      | succ _ _ x o G rest hr hl =>
        rw [(run_iff m0 orders n s F rs x).mpr hr]
        simp only [Option.bind_some, turn_eq, hl, Option.map_some]

/-- A level's point has `m` coordinates. -/
theorem level_r_size {m : ℕ} {z : Array E} {order : List ℕ} {C : Aff} {F : Fork}
    {rs : List Fmt.RoundView} {o : LevelOut} {G : Fork} {rest : List Fmt.RoundView}
    (h : level m z order C F rs = some (o, G, rest)) : o.r.size = m := by
  unfold level at h
  split at h
  · simp at h
  · split at h
    · split at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, layBack_size]
      · simp at h
    · simp at h

/-- **The point's length after `n + 1` levels**: `m0 + n + 1`. -/
theorem run_point_size (m0 : ℕ) (orders : ℕ → List ℕ) (x y : Carried × Fork × List Fmt.RoundView)
    (n : ℕ) (h : Runs m0 orders (n + 1) x y) : y.1.point.size = m0 + n + 1 := by
  cases h with
  | succ _ _ _ o _ _ _ hl =>
    show (#[o.xi] ++ o.r).size = _
    rw [Array.size_append, level_r_size hl]
    simp; omega

end FlashVerify.Lane.Lookup.K3Prod
