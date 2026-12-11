import Johnson.Desc.First.K4.AtCLaws
import Johnson.Desc.First.K4.BlockLaws

/-!
# Step 4.6 K4-3: K4's claim sites and after sites, at the value level

K4 has 12 instances in the proof file's first chain (`docs/lane-packs/K4.md`); each instance is the
block `blockAtC p` (`Johnson/Desc/First/K4/AtC.lean`) and states two claim runs, "front" and
"back" (24 claim sites), and one after run, "free-slot" (12 after sites). Everything here is generic
in the instance's parameters `p : Par` (no unrolling over the 12 instances, no counts fixed).

What each site emits, as a function of the carried record `t : S`:

* `front_ok`: "front" returns `(ys, t')` iff `t` is in a layers' link with part `q` (`part? t`),
  what was heard is `o`, `frontOf p o q.F = some (fs, F)`, `ys = fs.toList.map claimOf` and
  `t' = setPart t (q with F := F)`. `frontOf p` is `formsFrontNoRows` when `p.k3Runs` (K3 states
  group 1 itself), else `formsFront`.
* `back_ok`: the same with `formsBack`.
* `front_count_free`, `back_count_free`: neither run reads the count of claims handed to it
  (the `base` of CL-1's message): any count gives the same result.
* `freeSlot_ok`: "free-slot" returns `t'` iff `t` is in a layers' link with part `q`, heard `o`,
  `freeSlotOk p.hp.used o.wo.sFv q.F` holds and `t' = setPart t q`. It has type `S → Except _ S`:
  it reads no claim data, so on the ledger side it needs only CL-0's order counter.
* `front_claims_canon_shape`: every claim K4 emits is `claimOf a` = `{ form := a }` (no runs, no
  `eqFirst`), so Batch's `canonCl` on it is canonicity of the form alone (not proved here: Batch's).

## Intended glue (not proved here; Batch's `Claims.lean` is not on this branch)

```
-- bs[i]? = some (blockAtC p), order[m.run]? = some (i, "front"),
-- front_ok gives `run m.base t = .ok (ys, t')`; with `each (i,"front") ys t' = .ok ()`,
-- `canonCls ys`, `m.items = encClaims ys`, `m.k = ys.length`:
theorem k4_front_fact (hb : bs[i]? = some (blockAtC p)) (ho : order[m.run]? = some (i, "front"))
    (hq : part? t = some q) (hown : q.1.own = some o) (hf : frontOf p o q.1.F = some (fs, F))
    (he : each (i, "front") (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) = .ok ())
    (hc : canonCls (fs.toList.map claimOf)) (hi : m.items = encClaims (fs.toList.map claimOf))
    (hk : m.k = fs.size) :
    m.Fact each bs order t (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2))
-- proof: ⟨⟨(i,"front"), ho, frontRun p, by rw [hb]; exact front_lookup p,
--          (front_ok p _ _ _ _).2 ⟨q, o, fs, F, hq, hown, hf, rfl, rfl⟩, he⟩, hc, hi, by simp [hk]⟩
-- and the same for "back" (back_lookup, back_ok); for "free-slot":
theorem k4_after_fact (hb : bs[i]? = some (blockAtC p)) (ho : order[k]? = some (i, "free-slot"))
    (hq : part? t = some q) (hown : q.1.own = some o)
    (hf : freeSlotOk p.hp.used o.wo.sFv q.1.F = true) : AfterFact bs order k t (setPart t q)
-- proof: ⟨_, ho, freeSlotRun p, by rw [hb]; exact freeSlot_lookup p, (freeSlot_ok p _ _).2 ⟨…⟩⟩
```
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Layers.K4

open OnBytes OnBytes.Model OnBytes.Model.Layer
open VerifiableInference.Desc (Block Claim named)
open VerifiableInference.Desc.First (S LayOwn)
open OnBytes.Desc.First.K4 (Par part? setPart seatOwn runOf frontOf freeSlot blockAtC blockAtS
  claimOf block)

abbrev K4Part : Type := OnBytes.Desc.First.K4.Part

/-! ## 1. The three runs as plain functions -/

/-- A claim run of `blockAtC`: K4's run at the part, lifted to `S`, forms made claims. -/
def liftRun (g : K4Part → Except String (List Aff × K4Part)) (t : S) : Except String (List Claim × S) :=
  ((named "the part is not there" (part? t)).bind fun q =>
    (g q).map fun y => (y.1, setPart t y.2)).map fun y => (y.1.map claimOf, y.2)

/-- The run "front" of `blockAtC p` (the count is ignored). -/
def frontRun (p : Par) : Nat → S → Except String (List Claim × S) :=
  fun _ => liftRun (runOf seatOwn "K4.claims-front" (frontOf p))

/-- The run "back" of `blockAtC p`. -/
def backRun : Nat → S → Except String (List Claim × S) :=
  fun _ => liftRun (runOf seatOwn "K4.claims-back" OnBytes.Desc.First.K4.formsBack)

/-- The run "free-slot" of `blockAtC p`. -/
def freeSlotRun (p : Par) (t : S) : Except String S :=
  (named "the part is not there" (part? t)).bind fun q => (freeSlot seatOwn p.hp q).map (setPart t)

theorem front_lookup (p : Par) : (blockAtC p).claims.lookup "front" = some (frontRun p) := by
  unfold blockAtC frontRun liftRun frontOf
  rfl

theorem back_lookup (p : Par) : (blockAtC p).claims.lookup "back" = some backRun := by
  unfold blockAtC backRun liftRun
  rfl

theorem freeSlot_lookup (p : Par) : (blockAtC p).after.lookup "free-slot" = some (freeSlotRun p) := by
  unfold blockAtC freeSlotRun
  rfl

/-- The claim runs do not read the count of claims gathered so far. -/
theorem front_count_free (p : Par) (n n' : Nat) : frontRun p n = frontRun p n' := rfl
theorem back_count_free (n n' : Nat) : backRun n = backRun n' := rfl

/-! ## 2. What they return -/

theorem liftRun_ok (g : K4Part → Except String (List Aff × K4Part)) (t : S) (ys : List Claim) (t' : S) :
    liftRun g t = .ok (ys, t') ↔
      ∃ q fs q', part? t = some q ∧ g q = .ok (fs, q') ∧ ys = fs.map claimOf ∧ t' = setPart t q' := by
  unfold liftRun
  constructor
  · intro h
    cases hq : part? t with
    | none => simp [hq, named, Except.bind, Except.map] at h
    | some q =>
      cases hg : g q with
      | error e => simp [hq, hg, named, Except.bind, Except.map] at h
      | ok x =>
        obtain ⟨fs, q'⟩ := x
        simp only [hq, hg, named, Except.bind, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨q, fs, q', rfl, hg, h.1.symm, h.2.symm⟩
  · rintro ⟨q, fs, q', hq, hg, rfl, rfl⟩
    simp only [hq, hg, named, Except.bind, Except.map]

theorem liftRun_runOf_ok (name : String) (f : Own → Fork → Option (Array Aff × Fork)) (t : S)
    (ys : List Claim) (t' : S) :
    liftRun (runOf seatOwn name f) t = .ok (ys, t') ↔
      ∃ q o fs F, part? t = some q ∧ q.1.own = some o ∧ f o q.1.F = some (fs, F) ∧
        ys = fs.toList.map claimOf ∧ t' = setPart t ({ q.1 with F := F }, q.2) := by
  rw [liftRun_ok]
  constructor
  · rintro ⟨q, cl, q', hq, hr, rfl, rfl⟩
    obtain ⟨o, fs, F, ho, hf, rfl, rfl⟩ := (OnBytes.Desc.First.K4.runOf_ok seatOwn name f q _ cl).1 hr
    exact ⟨q, o, fs, F, hq, ho, hf, rfl, rfl⟩
  · rintro ⟨q, o, fs, F, hq, ho, hf, rfl, rfl⟩
    exact ⟨q, fs.toList, _, hq,
      (OnBytes.Desc.First.K4.runOf_ok seatOwn name f q _ _).2 ⟨o, fs, F, ho, hf, rfl, rfl⟩, rfl, rfl⟩

/-- **Claim site "front"** (12 sites, one per instance). -/
theorem front_ok (p : Par) (n : Nat) (t : S) (ys : List Claim) (t' : S) :
    frontRun p n t = .ok (ys, t') ↔
      ∃ q o fs F, part? t = some q ∧ q.1.own = some o ∧ frontOf p o q.1.F = some (fs, F) ∧
        ys = fs.toList.map claimOf ∧ t' = setPart t ({ q.1 with F := F }, q.2) :=
  liftRun_runOf_ok _ _ t ys t'

/-- **Claim site "back"** (12 sites). -/
theorem back_ok (n : Nat) (t : S) (ys : List Claim) (t' : S) :
    backRun n t = .ok (ys, t') ↔
      ∃ q o fs F, part? t = some q ∧ q.1.own = some o ∧
        OnBytes.Desc.First.K4.formsBack o q.1.F = some (fs, F) ∧
        ys = fs.toList.map claimOf ∧ t' = setPart t ({ q.1 with F := F }, q.2) :=
  liftRun_runOf_ok _ _ t ys t'

/-- **After site "free-slot"** (12 sites): a test only; no claim data is read. -/
theorem freeSlot_ok (p : Par) (t t' : S) :
    freeSlotRun p t = .ok t' ↔
      ∃ q o, part? t = some q ∧ q.1.own = some o ∧
        OnBytes.Desc.First.K4.freeSlotOk p.hp.used o.wo.sFv q.1.F = true ∧ t' = setPart t q := by
  unfold freeSlotRun freeSlot
  constructor
  · intro h
    cases hq : part? t with
    | none => simp [hq, named, Except.bind] at h
    | some q =>
      cases ho : q.1.own with
      | none => simp [hq, ho, seatOwn, named, bind, Except.bind, Except.map] at h
      | some o =>
        cases hb : OnBytes.Desc.First.K4.freeSlotOk p.hp.used o.wo.sFv q.1.F with
        | false =>
          simp [hq, ho, hb, seatOwn, named, bind, Except.bind, Except.map,
            OnBytes.Desc.First.K4.test, VerifiableInference.Desc.need, pure, Except.pure] at h
        | true =>
          simp [hq, ho, hb, seatOwn, named, bind, Except.bind, Except.map,
            OnBytes.Desc.First.K4.test, VerifiableInference.Desc.need, pure, Except.pure] at h
          exact ⟨q, o, rfl, ho, hb, h.symm⟩
  · rintro ⟨q, o, hq, ho, hb, rfl⟩
    simp [hq, ho, hb, seatOwn, named, bind, Except.bind, Except.map,
      OnBytes.Desc.First.K4.test, VerifiableInference.Desc.need, pure, Except.pure]

/-- Every claim K4 emits is a bare form: `claimOf a = { form := a }`, no runs, no `eqFirst`. -/
theorem claims_are_forms (p : Par) (n : Nat) (t : S) (ys : List Claim) (t' : S)
    (h : frontRun p n t = .ok (ys, t') ∨ backRun n t = .ok (ys, t')) :
    ∀ c ∈ ys, c.runs = #[] ∧ c.eqFirst = none ∧ ∃ a, c = claimOf a := by
  have key : ∃ fs : Array Aff, ys = fs.toList.map claimOf := by
    rcases h with h | h
    · obtain ⟨_, _, fs, _, _, _, _, rfl, _⟩ := (front_ok p n t ys t').1 h; exact ⟨fs, rfl⟩
    · obtain ⟨_, _, fs, _, _, _, _, rfl, _⟩ := (back_ok n t ys t').1 h; exact ⟨fs, rfl⟩
  obtain ⟨fs, rfl⟩ := key
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
  exact ⟨rfl, rfl, a, rfl⟩

end FlashVerify.Lane.Layers.K4
