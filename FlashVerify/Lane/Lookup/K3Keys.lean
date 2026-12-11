import FlashVerify.Lane.Lookup.K3Prod

/-!
# Lane Lookup, card K3-3: the parts' key trees (`keysV`)

Spec: upstream's own text, `K3.keysV` (Johnson/Desc/First/Look/Via/Rounds.lean:187): for each part
`(v, i)` with root `C`, one `ProdV.run 0 v (f.orders i)` from the empty point, the rows carried on.

* `keysV_iff`: `keysV` returns `y` iff the chain `Keys` of runs gives `y` (both ways, any list).
* `keysV_runs`: the same chain, each run read as K3-5's level chain `Runs` (`K3Prod.run_iff`).
* `keys_length`: the keys list has `min (#parts) (#roots)` members (so upstream's guard at R:253,
  `keys.length == parts.length`, holds iff there are at least as many roots as parts).
* `keys_point_size`: each key point after `v + 1` levels has `v + 1` coordinates.
-/

namespace FlashVerify.Lane.Lookup.K3Keys

open OnBytes (E zeroE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.First.ProdV (Carried run)
open VerifiableInference.Desc.K3 (Hr Face keysV)
open FlashVerify.Lane.Lookup.K3Prod (Runs run_iff run_point_size)

abbrev St := Fork × List Fmt.RoundView
abbrev Out := Array Aff × List (Array E × Aff)

/-- The chain of the parts' runs, one after the other. -/
inductive Keys (f : Face) :
    List (ℕ × ℕ) → List Aff → Array Aff → Fork → List Fmt.RoundView →
      Out → Fork → List Fmt.RoundView → Prop
  | nilL (Cs rows F rs) : Keys f [] Cs rows F rs (rows, []) F rs
  | nilR (x xs rows F rs) : Keys f (x :: xs) [] rows F rs (rows, []) F rs
  | cons (x : ℕ × ℕ) (xs C Cs rows F rs) (k : Carried) (G : Fork) (rs' : List Fmt.RoundView)
      (y : Out) (H : Fork) (rest : List Fmt.RoundView) :
      run 0 x.1 (f.orders x.2) { rows := rows, point := #[], form := C } F rs = some (k, G, rs') →
      Keys f xs Cs k.rows G rs' y H rest →
      Keys f (x :: xs) (C :: Cs) rows F rs (y.1, (k.point, k.form) :: y.2) H rest

/-- **`keysV` is its chain of runs**, both ways. -/
theorem keysV_iff (f : Face) : ∀ (xs : List (ℕ × ℕ)) (Cs : List Aff) (rows : Array Aff) (F : Fork)
    (rs : List Fmt.RoundView) (y : Out) (H : Fork) (rest : List Fmt.RoundView),
    keysV f xs Cs rows F rs = some (y, H, rest) ↔ Keys f xs Cs rows F rs y H rest
  | [], Cs, rows, F, rs, y, H, rest => by
    show some ((rows, []), F, rs) = _ ↔ _
    constructor
    · intro h; cases h; exact .nilL _ _ _ _
    · intro h; cases h; rfl
  | x :: xs, [], rows, F, rs, y, H, rest => by
    show some ((rows, []), F, rs) = _ ↔ _
    constructor
    · intro h; cases h; exact .nilR _ _ _ _ _
    · intro h; cases h; rfl
  | x :: xs, C :: Cs, rows, F, rs, y, H, rest => by
    show VerifiableInference.Desc.K3.Hr.andThen
      (Hr.of (run 0 x.1 (f.orders x.2) { rows := rows, point := #[], form := C })) _ F rs = _ ↔ _
    unfold VerifiableInference.Desc.K3.Hr.andThen
    constructor
    · intro h
      split at h
      · rename_i k G rs' hk
        simp only at h
        change VerifiableInference.Desc.K3.Hr.andThen _ _ _ _ = _ at h
        unfold VerifiableInference.Desc.K3.Hr.andThen at h
        split at h
        · rename_i y' H' rest' hy
          simp only [pure, VerifiableInference.Desc.K3.Hr.ret, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .cons x xs C Cs rows F rs k G rs' y' H' rest' hk
            ((keysV_iff f xs Cs k.rows G rs' y' H' rest').mp hy)
        · simp at h
      · simp at h
    · intro h
      cases h with
      | cons _ _ _ _ _ _ _ k G rs' y' _ _ hk hy =>
        rw [show Hr.of (run 0 x.1 (f.orders x.2) { rows := rows, point := #[], form := C }) F rs
          = some (k, G, rs') from hk]
        simp only
        change VerifiableInference.Desc.K3.Hr.andThen _ _ _ _ = _
        unfold VerifiableInference.Desc.K3.Hr.andThen
        rw [(keysV_iff f xs Cs k.rows G rs' y' H rest).mpr hy]
        rfl

/-- **`keysV` read as level chains**: each part's run is K3-5's `Runs` of `v` levels from the
empty point. -/
theorem keysV_runs (f : Face) (xs : List (ℕ × ℕ)) (Cs : List Aff) (rows : Array Aff) (F : Fork)
    (rs : List Fmt.RoundView) (y : Out) (H : Fork) (rest : List Fmt.RoundView)
    (h : keysV f xs Cs rows F rs = some (y, H, rest)) :
    Keys f xs Cs rows F rs y H rest ∧
      ∀ (x : ℕ × ℕ) (_C : Aff) (_rows' : Array Aff) (F' : Fork) (rs' : List Fmt.RoundView)
        (z : Carried × Fork × List Fmt.RoundView),
        run 0 x.1 (f.orders x.2) { rows := _rows', point := #[], form := _C } F' rs' = some z ↔
        Runs 0 (f.orders x.2) x.1 ({ rows := _rows', point := #[], form := _C }, F', rs') z :=
  ⟨(keysV_iff f xs Cs rows F rs y H rest).mp h,
    fun x _ _ F' rs' z => run_iff 0 (f.orders x.2) x.1 _ F' rs' z⟩

/-- **How many keys**: `min (#parts) (#roots)`. -/
theorem keys_length (f : Face) {xs : List (ℕ × ℕ)} {Cs : List Aff} {rows : Array Aff} {F : Fork}
    {rs : List Fmt.RoundView} {y : Out} {H : Fork} {rest : List Fmt.RoundView}
    (h : Keys f xs Cs rows F rs y H rest) : y.2.length = min xs.length Cs.length := by
  induction h with
  | nilL => simp
  | nilR => simp
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => simp only [List.length_cons, ih]; omega

/-- **A key point's size**: a part with `v + 1` key bits ends at a point of `v + 1` coordinates. -/
theorem keys_point_size (f : Face) (v i : ℕ) (C : Aff) (rows : Array Aff) (F : Fork)
    (rs : List Fmt.RoundView) (z : Carried × Fork × List Fmt.RoundView)
    (h : run 0 (v + 1) (f.orders i) { rows := rows, point := #[], form := C } F rs = some z) :
    z.1.point.size = v + 1 := by
  have := run_point_size 0 (f.orders i) _ z v ((run_iff 0 (f.orders i) (v + 1) _ F rs z).mp h)
  omega

end FlashVerify.Lane.Lookup.K3Keys
