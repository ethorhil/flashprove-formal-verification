import Johnson.Desc.First.Att.SeatN

/-!
# Step 4.6 K5-4: K5's 48 claim sites, at the value level

K5's block at segment `l`, group `g` is `k5AtN W l g before` (`First/Att/SeatN.lean`). Its claims
are `runsN p` for the group's plan `p = W.A[g]`: four named runs, pinned upstream by `runsN_names`:
**"first", "keys", "join", "second"** (K5-0 guessed two of them). 12 groups × 4 = 48 sites; every
statement here is generic in `g` (only `W.A[g]? = some p` is used).

What each run claims, as a function of the state (all ignore the claim count handed in):
* "first": `firstK`: the forms of `Runs.firstRun i K` (i, K from `inOf`); state unturned.
* "keys": no claim; it passes iff `keysOfK` is some; state unturned.
* "join": upstream K3 `joinRun` at `seatCalls claimOf` with the keys `keysOfO p`: one claim
  `claimOf x.1`, `x = joinF g KF F []`, behind tests fork/heard/unpaid/keys; state `putFork x.2.1`.
  (No other lane has proved `joinRun`'s equation yet; `joinRun_ok_iff` here is generic in the seat.)
* "second": the forms of `Runs.secondRun i K`; state unturned.

Main names: `claims_eq`, `lookup_first/keys/join/second`, `first_ok_iff`, `keys_ok_iff`,
`joinRun_ok_iff`, `join_ok_iff`, `second_ok_iff`, `Spec`, **`site_spec`** (one statement for all
48 sites), `run_base` (the count handed in is not read).

## Intended glue to Batch's `ClaimAppend.Fact` (CL-1, `Lane/Batch/Claims.lean`; not imported)
```
-- for o = (j, name) with bs[j]? = some b, h : k5AtN W l g before = some b, name ∈ the four:
-- obtain ⟨run, hl, hr⟩ := site_spec h name hname
-- Fact's first conjunct: ∃ run, (bs[j]?.bind (·.claims.lookup name)) = some run ∧
--   run m.base s = .ok (ys, s')    -- from hl and (hr m.base s ys s').2 (Spec p name s ys s')
-- canonCls ys: Batch's (not re-proved here); items/k: the message's encoding of ys.
```
-/

namespace FlashVerify.Lane.Layers.K5Claims
open OnBytes OnBytes.Model
open VerifiableInference.Desc (Claim Block named need)
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S)

/-- The block's claims are the group's `runsN`. -/
theorem claims_eq {W : Verify.Public} {l g : Nat} {before : List (Nat × Nat)}
    {b : Block S Claim} (h : k5AtN W l g before = some b) :
    ∃ p, W.A[g]? = some p ∧ b.claims = runsN p := by
  unfold k5AtN at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨p, hp, rfl⟩

section
variable (p : Attention.Plan)

abbrev sc := seatCO (parCOf p)
abbrev pc := parCOf p

theorem lookup_first : (runsN p).lookup "first" =
    some (runN fun _ s => named "K5.first" (firstK (sc p) (pc p) s)) := rfl
theorem lookup_keys : (runsN p).lookup "keys" =
    some (runN fun _ s => named "K5.keys" (keysK (sc p) (pc p) s)) := rfl
theorem lookup_join : (runsN p).lookup "join" =
    some (runN (VerifiableInference.Desc.K3.joinRun
      (VerifiableInference.Desc.K3.seatCalls (Cl := Aff) id) (keysOfO p))) := rfl
theorem lookup_second : (runsN p).lookup "second" =
    some (runN fun _ s => named "K5.second" (secondK (sc p) (pc p) s)) := rfl
end

theorem runN_ok_iff (r : Nat → S → Except String (List Aff × S)) (n : Nat) (s : S)
    (ys : List Claim) (s' : S) :
    runN r n s = .ok (ys, s') ↔ ∃ zs, r n s = .ok (zs, s') ∧ ys = zs.map claimOf := by
  unfold runN
  cases r n s with
  | error e => simp [Except.map]
  | ok x =>
    obtain ⟨zs, t⟩ := x
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨zs, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

theorem named_ok_iff {α : Type} (nm : String) (o : Option α) (x : α) :
    named nm o = .ok x ↔ o = some x := by
  cases o <;> simp [named]

variable {T : Type}

theorem firstK_some_iff (seat : SeatC T) (c : ParC) (s : T) (zs : List Aff) (s' : T) :
    firstK seat c s = some (zs, s') ↔
      s' = s ∧ ∃ iK r, inOf seat c s = some iK ∧ Runs.firstRun iK.1 iK.2 = some r ∧ zs = r.1 := by
  unfold firstK
  cases hi : inOf seat c s with
  | none => simp [bind, Option.bind]
  | some iK =>
    obtain ⟨i, K⟩ := iK
    simp only [bind, Option.bind, pure]
    generalize hr : Runs.firstRun i K = o
    cases o with
    | none => simp [hr]
    | some r =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, _, _, rfl, hr, rfl⟩
      · rintro ⟨rfl, _, _, h1, h2, rfl⟩
        cases h1; simp only at h2; rw [hr] at h2; cases h2; exact ⟨rfl, rfl⟩

theorem secondK_some_iff (seat : SeatC T) (c : ParC) (s : T) (zs : List Aff) (s' : T) :
    secondK seat c s = some (zs, s') ↔
      s' = s ∧ ∃ iK, inOf seat c s = some iK ∧ Runs.secondRun iK.1 iK.2 = some zs := by
  unfold secondK
  cases hi : inOf seat c s with
  | none => simp [bind, Option.bind]
  | some iK =>
    obtain ⟨i, K⟩ := iK
    simp only [bind, Option.bind, pure]
    generalize hr : Runs.secondRun i K = o
    cases o with
    | none => simp [hr]
    | some r =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, _, rfl, hr⟩
      · rintro ⟨rfl, _, h1, h2⟩
        cases h1; simp only at h2; rw [hr] at h2; cases h2; exact ⟨rfl, rfl⟩

theorem keysK_some_iff (seat : SeatC T) (c : ParC) (s : T) (zs : List Aff) (s' : T) :
    keysK seat c s = some (zs, s') ↔ zs = [] ∧ s' = s ∧ (keysOfK seat c s).isSome := by
  unfold keysK
  cases keysOfK seat c s <;> simp [eq_comm]

section
variable {Cl : Type}
open VerifiableInference.Desc.K3

/-- **K3's "join"**, generic in the seat: one claim `seat.claim x.1` with `x` the join form,
behind the fork, the hearing, the unpaid join debt and the caller's keys; the record marked. -/
theorem joinRun_ok_iff (seat : Seat T Cl) (keys : T → Option (Array Aff)) (n : Nat) (s : T)
    (ys : List Cl) (s' : T) :
    joinRun seat keys n s = .ok (ys, s') ↔
      ∃ F gh KF x, seat.fork s = some F ∧ seat.heard s = some gh ∧ unpaid F gh.owedJoin = true ∧
        keys s = some KF ∧ VerifiableInference.Desc.First.Look.joinF gh KF F [] = some x ∧
        ys = [seat.claim x.1] ∧ s' = seat.mark s x.2.1 := by
  unfold joinRun
  cases hF : seat.fork s with
  | none => simp [named, bind, Except.bind]
  | some F =>
    cases hg : seat.heard s with
    | none => simp [named, bind, Except.bind]
    | some gh =>
      cases hu : unpaid F gh.owedJoin with
      | false => simp_all [named, need, bind, Except.bind]
      | true =>
        cases hk : keys s with
        | none => simp_all [named, need, bind, Except.bind]
        | some KF =>
          cases hx : VerifiableInference.Desc.First.Look.joinF gh KF F [] with
          | none => simp_all [named, need, bind, Except.bind]
          | some x =>
            simp only [named, need, bind, Except.bind, hu, hk, hx, if_true, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩; exact ⟨F, gh, KF, x, rfl, rfl, hu, rfl, hx, rfl, rfl⟩
            · rintro ⟨_, _, _, _, h1, h2, -, h4, h5, rfl, rfl⟩
              cases h1; cases h2; cases h4; rw [hx] at h5; cases h5; exact ⟨rfl, rfl⟩
end

section
variable (p : Attention.Plan) (n : Nat) (s : S) (ys : List Claim) (s' : S)

theorem first_ok_iff :
    runN (fun _ s => named "K5.first" (firstK (sc p) (pc p) s)) n s = .ok (ys, s') ↔
      s' = s ∧ ∃ iK r, inOf (sc p) (pc p) s = some iK ∧ Runs.firstRun iK.1 iK.2 = some r ∧
        ys = r.1.map claimOf := by
  rw [runN_ok_iff]
  simp only [named_ok_iff, firstK_some_iff]
  constructor
  · rintro ⟨_, ⟨rfl, iK, r, h1, h2, rfl⟩, rfl⟩; exact ⟨rfl, iK, r, h1, h2, rfl⟩
  · rintro ⟨rfl, iK, r, h1, h2, rfl⟩; exact ⟨_, ⟨rfl, iK, r, h1, h2, rfl⟩, rfl⟩

theorem keys_ok_iff :
    runN (fun _ s => named "K5.keys" (keysK (sc p) (pc p) s)) n s = .ok (ys, s') ↔
      ys = [] ∧ s' = s ∧ (keysOfK (sc p) (pc p) s).isSome := by
  rw [runN_ok_iff]
  simp only [named_ok_iff, keysK_some_iff]
  constructor
  · rintro ⟨_, ⟨rfl, rfl, h⟩, rfl⟩; exact ⟨rfl, rfl, h⟩
  · rintro ⟨rfl, rfl, h⟩; exact ⟨[], ⟨rfl, rfl, h⟩, rfl⟩

theorem second_ok_iff :
    runN (fun _ s => named "K5.second" (secondK (sc p) (pc p) s)) n s = .ok (ys, s') ↔
      s' = s ∧ ∃ iK zs, inOf (sc p) (pc p) s = some iK ∧ Runs.secondRun iK.1 iK.2 = some zs ∧
        ys = zs.map claimOf := by
  rw [runN_ok_iff]
  simp only [named_ok_iff, secondK_some_iff]
  constructor
  · rintro ⟨zs, ⟨rfl, iK, h1, h2⟩, rfl⟩; exact ⟨rfl, iK, zs, h1, h2, rfl⟩
  · rintro ⟨rfl, iK, zs, h1, h2, rfl⟩; exact ⟨zs, ⟨rfl, iK, h1, h2⟩, rfl⟩

theorem join_ok_iff :
    runN (VerifiableInference.Desc.K3.joinRun
      (VerifiableInference.Desc.K3.seatCalls (Cl := Aff) id) (keysOfO p)) n s = .ok (ys, s') ↔
      ∃ F gh KF x, s.fork? = some F ∧ s.lookHeard? = some gh ∧
        VerifiableInference.Desc.K3.unpaid F gh.owedJoin = true ∧ keysOfO p s = some KF ∧
        VerifiableInference.Desc.First.Look.joinF gh KF F [] = some x ∧ ys = [claimOf x.1] ∧ s' = s.putFork x.2.1 := by
  rw [runN_ok_iff]
  simp only [joinRun_ok_iff]
  constructor
  · rintro ⟨_, ⟨F, gh, KF, x, h1, h2, h3, h4, h5, rfl, rfl⟩, rfl⟩
    exact ⟨F, gh, KF, x, h1, h2, h3, h4, h5, rfl, rfl⟩
  · rintro ⟨F, gh, KF, x, h1, h2, h3, h4, h5, rfl, rfl⟩
    exact ⟨[x.1], ⟨F, gh, KF, x, h1, h2, h3, h4, h5, rfl, rfl⟩, rfl⟩
end

/-- **What the site `name` of a K5 block with plan `p` claims** from state `s`. -/
def Spec (p : Attention.Plan) (name : String) (s : S) (ys : List Claim) (s' : S) : Prop :=
  if name = "first" then
    s' = s ∧ ∃ iK r, inOf (sc p) (pc p) s = some iK ∧ Runs.firstRun iK.1 iK.2 = some r ∧
      ys = r.1.map claimOf
  else if name = "keys" then ys = [] ∧ s' = s ∧ (keysOfK (sc p) (pc p) s).isSome
  else if name = "join" then
    ∃ F gh KF x, s.fork? = some F ∧ s.lookHeard? = some gh ∧
      VerifiableInference.Desc.K3.unpaid F gh.owedJoin = true ∧ keysOfO p s = some KF ∧
      VerifiableInference.Desc.First.Look.joinF gh KF F [] = some x ∧ ys = [claimOf x.1] ∧ s' = s.putFork x.2.1
  else
    s' = s ∧ ∃ iK zs, inOf (sc p) (pc p) s = some iK ∧ Runs.secondRun iK.1 iK.2 = some zs ∧
      ys = zs.map claimOf

/-- **All 48 sites at once**: at any group `g` with plan `p`, each of the four names has a run,
it does not read the count handed in, and it returns exactly what `Spec` says. -/
theorem site_spec {W : Verify.Public} {l g : Nat} {before : List (Nat × Nat)}
    {b : Block S Claim} (h : k5AtN W l g before = some b) (name : String)
    (hn : name ∈ ["first", "keys", "join", "second"]) :
    ∃ p, W.A[g]? = some p ∧ ∃ run, b.claims.lookup name = some run ∧
      ∀ n s ys s', run n s = .ok (ys, s') ↔ Spec p name s ys s' := by
  obtain ⟨p, hp, hc⟩ := claims_eq h
  refine ⟨p, hp, ?_⟩
  rw [hc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨_, lookup_first p, fun n s ys s' => by rw [first_ok_iff]; simp [Spec]⟩
  · exact ⟨_, lookup_keys p, fun n s ys s' => by rw [keys_ok_iff]; simp [Spec]⟩
  · exact ⟨_, lookup_join p, fun n s ys s' => by rw [join_ok_iff]; simp [Spec]⟩
  · exact ⟨_, lookup_second p, fun n s ys s' => by rw [second_ok_iff]; simp [Spec]⟩

/-- The count handed in is not read: any run of a K5 block at any base gives the same. -/
theorem run_base {W : Verify.Public} {l g : Nat} {before : List (Nat × Nat)}
    {b : Block S Claim} (h : k5AtN W l g before = some b) (name : String)
    (hn : name ∈ ["first", "keys", "join", "second"]) {run} (hl : b.claims.lookup name = some run)
    (n m : Nat) (s : S) : run n s = run m s := by
  obtain ⟨p, hp, hc⟩ := claims_eq h
  rw [hc] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · rw [lookup_first] at hl; cases hl; rfl
  · rw [lookup_keys] at hl; cases hl; rfl
  · rw [lookup_join] at hl; cases hl; rfl
  · rw [lookup_second] at hl; cases hl; rfl

end FlashVerify.Lane.Layers.K5Claims

