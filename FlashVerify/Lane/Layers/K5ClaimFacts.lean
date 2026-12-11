import FlashVerify.Lane.Layers.K5Claims
import FlashVerify.Lane.Batch.Claims

/-!
# Step 4.6 K5-4 (glue): K5's 48 claim sites as CL-1 facts

K5's block at segment `l`, group `g` is `k5AtN W l g before` (`K5Claims.lean`), with the group's
plan `p = W.A[g]`. Here each of its four runs (**first, keys, join, second**) is turned into the
fact Batch's ledger (`FlashVerify/Lane/Batch/Claims.lean`, CL-1) takes. Everything is generic in
the group, the segment, the block's index `j` in `bs` and the order position `m.run`; `m.base` is
free (K5's runs ignore the count, `run_base`).

* `k5_runFact`: any of the four names, with `Spec p name s ys s'` (K5Claims' `site_spec`), gives
  `ClaimAppend.RunFact`, the run part of the fact.
* `k5_first_runFact`, `k5_keys_runFact`, `k5_join_runFact`, `k5_second_runFact`: the same, with
  each run's own conditions written out.
* `k5_first_fact`, `k5_join_fact`, `k5_second_fact`: with the message's items decoding to the
  run's claims (`decClaims m.k m.items = some (ys, [])`), the full `ClaimAppend.Fact`, through
  Batch's `ClaimAppend.Fact.ofDec` (canonicity from decoding, not re-proved). "join" claims one form.
* `k5_keys_fact`: "keys" claims nothing: **the empty append** (`items = []`, `k = 0`) is a full
  `ClaimAppend.Fact` with no decode hypothesis (`canonCls []` holds outright).
* `k5_fact`: the generic full fact (all four names, through `Spec` and `Fact.ofDec`).

For the per-run ledger (`InvR`, flag `logged`), use `(k5_…_fact …).factB b` (Batch's
`ClaimAppend.Fact.factB`); K5's runs are logged (`b = true`).

Canonicity is Batch's (CL-1 decision 2, `Fact.ofDec` / `decClaims_dec`). K5's claims are bare
forms (`claimOf a = { form := a }`). The test `each o ys s' = .ok ()` is a hypothesis (`he`).

Compared with the intended glue in K5Claims' header: Batch's `ClaimAppend.Fact` is unchanged
(first conjunct = `RunFact`, plus `canonCls ys`, `items = encClaims ys`, `k = ys.length`); the
header's sketch left out the test `he` and predates `Fact.ofDec`, which is used here instead of a
`canonCls ys` hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Layers.K5Claims

open OnBytes OnBytes.Model
open VerifiableInference.Desc (Claim Block)
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Batch (ClaimAppend decClaims)

variable {each : ℕ × String → List Claim → S → Except String Unit} {bs : List (Block S Claim)}
  {order : List (ℕ × String)}

/-- **Any K5 site, run part.** Block `j` is K5's block at segment `l`, group `g` (plan `p`); the
order's run `m.run` is `(j, name)` for one of the four names; the state goes `s → (ys, s')` as
`Spec` says; the test passes. Any `m.base`. -/
theorem k5_runFact {W : Verify.Public} {l g j : ℕ} {before : List (ℕ × ℕ)} {b : Block S Claim}
    {p : Attention.Plan} {name : String} {m : ClaimAppend} {s s' : S} {ys : List Claim}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (hn : name ∈ ["first", "keys", "join", "second"]) (ho : order[m.run]? = some (j, name))
    (hs : Spec p name s ys s') (he : each (j, name) ys s' = .ok ()) :
    m.RunFact each bs order s ys s' := by
  obtain ⟨p', hp', run, hl, hr⟩ := site_spec h name hn
  rw [hp] at hp'
  cases hp'
  refine ⟨(j, name), ho, run, ?_, (hr m.base s ys s').2 hs, he⟩
  show ((bs[j]?).bind fun b => b.claims.lookup name) = some run
  rw [hb]
  exact hl

/-- **Any K5 site, full fact**, with the claims canonical and the message their cells. -/
theorem k5_fact {W : Verify.Public} {l g j : ℕ} {before : List (ℕ × ℕ)} {b : Block S Claim}
    {p : Attention.Plan} {name : String} {m : ClaimAppend} {s s' : S} {ys : List Claim}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (hn : name ∈ ["first", "keys", "join", "second"]) (ho : order[m.run]? = some (j, name))
    (hs : Spec p name s ys s') (he : each (j, name) ys s' = .ok ())
    (hd : decClaims m.k m.items = some (ys, [])) :
    m.Fact each bs order s ys s' :=
  ClaimAppend.Fact.ofDec (k5_runFact hb h hp hn ho hs he) hd

private theorem join_ne_first : ("join" : String) ≠ "first" := by decide
private theorem join_ne_keys : ("join" : String) ≠ "keys" := by decide
private theorem keys_ne_first : ("keys" : String) ≠ "first" := by decide
private theorem second_ne_first : ("second" : String) ≠ "first" := by decide
private theorem second_ne_join : ("second" : String) ≠ "join" := by decide
private theorem second_ne_keys : ("second" : String) ≠ "keys" := by decide

section
variable {W : Verify.Public} {l g j : ℕ} {before : List (ℕ × ℕ)} {b : Block S Claim}
  {p : Attention.Plan} {m : ClaimAppend} {s : S}

/-- **Site "first", run part** (12 sites): the forms of `Runs.firstRun i K`, state unturned. -/
theorem k5_first_runFact {iK r}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "first")) (hi : inOf (sc p) (pc p) s = some iK)
    (hr : Runs.firstRun iK.1 iK.2 = some r) (he : each (j, "first") (r.1.map claimOf) s = .ok ()) :
    m.RunFact each bs order s (r.1.map claimOf) s :=
  k5_runFact hb h hp (by simp) ho (by rw [Spec, if_pos rfl]; exact ⟨rfl, iK, r, hi, hr, rfl⟩) he

/-- **Site "keys", run part** (12 sites): no claim; passes iff `keysOfK` is some. -/
theorem k5_keys_runFact
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "keys")) (hk : (keysOfK (sc p) (pc p) s).isSome)
    (he : each (j, "keys") [] s = .ok ()) :
    m.RunFact each bs order s [] s :=
  k5_runFact hb h hp (by simp) ho
    (by rw [Spec, if_neg keys_ne_first, if_pos rfl]; exact ⟨rfl, rfl, hk⟩) he

/-- **Site "join", run part** (12 sites): K3's `joinRun`, one claim `claimOf x.1`, fork marked. -/
theorem k5_join_runFact {F gh KF x}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "join")) (hF : s.fork? = some F) (hg : s.lookHeard? = some gh)
    (hu : VerifiableInference.Desc.K3.unpaid F gh.owedJoin = true) (hK : keysOfO p s = some KF)
    (hx : VerifiableInference.Desc.First.Look.joinF gh KF F [] = some x)
    (he : each (j, "join") [claimOf x.1] (s.putFork x.2.1) = .ok ()) :
    m.RunFact each bs order s [claimOf x.1] (s.putFork x.2.1) :=
  k5_runFact hb h hp (by simp) ho
    (by rw [Spec, if_neg join_ne_first, if_neg join_ne_keys, if_pos rfl]
        exact ⟨F, gh, KF, x, hF, hg, hu, hK, hx, rfl, rfl⟩) he

/-- **Site "second", run part** (12 sites): the forms of `Runs.secondRun i K`, state unturned. -/
theorem k5_second_runFact {iK} {zs : List Aff}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "second")) (hi : inOf (sc p) (pc p) s = some iK)
    (hr : Runs.secondRun iK.1 iK.2 = some zs) (he : each (j, "second") (zs.map claimOf) s = .ok ()) :
    m.RunFact each bs order s (zs.map claimOf) s :=
  k5_runFact hb h hp (by simp) ho
    (by rw [Spec, if_neg second_ne_first, if_neg second_ne_keys, if_neg second_ne_join]
        exact ⟨rfl, iK, zs, hi, hr, rfl⟩) he

/-- **Site "first"** (12 sites): Batch's `ClaimAppend.Fact`. -/
theorem k5_first_fact {iK r}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "first")) (hi : inOf (sc p) (pc p) s = some iK)
    (hr : Runs.firstRun iK.1 iK.2 = some r) (he : each (j, "first") (r.1.map claimOf) s = .ok ())
    (hd : decClaims m.k m.items = some (r.1.map claimOf, [])) :
    m.Fact each bs order s (r.1.map claimOf) s :=
  ClaimAppend.Fact.ofDec (k5_first_runFact hb h hp ho hi hr he) hd

/-- **Site "keys"** (12 sites): **the empty append** is Batch's `ClaimAppend.Fact`, outright. -/
theorem k5_keys_fact
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "keys")) (hk : (keysOfK (sc p) (pc p) s).isSome)
    (he : each (j, "keys") [] s = .ok ()) (hit : m.items = []) (hk0 : m.k = 0) :
    m.Fact each bs order s [] s :=
  ⟨k5_keys_runFact hb h hp ho hk he, fun _ hc => absurd hc List.not_mem_nil, hit, hk0⟩

/-- **Site "join"** (12 sites): Batch's `ClaimAppend.Fact`, one claim. -/
theorem k5_join_fact {F gh KF x}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "join")) (hF : s.fork? = some F) (hg : s.lookHeard? = some gh)
    (hu : VerifiableInference.Desc.K3.unpaid F gh.owedJoin = true) (hK : keysOfO p s = some KF)
    (hx : VerifiableInference.Desc.First.Look.joinF gh KF F [] = some x)
    (he : each (j, "join") [claimOf x.1] (s.putFork x.2.1) = .ok ())
    (hd : decClaims m.k m.items = some ([claimOf x.1], [])) :
    m.Fact each bs order s [claimOf x.1] (s.putFork x.2.1) :=
  ClaimAppend.Fact.ofDec (k5_join_runFact hb h hp ho hF hg hu hK hx he) hd

/-- **Site "second"** (12 sites): Batch's `ClaimAppend.Fact`. -/
theorem k5_second_fact {iK} {zs : List Aff}
    (hb : bs[j]? = some b) (h : k5AtN W l g before = some b) (hp : W.A[g]? = some p)
    (ho : order[m.run]? = some (j, "second")) (hi : inOf (sc p) (pc p) s = some iK)
    (hr : Runs.secondRun iK.1 iK.2 = some zs) (he : each (j, "second") (zs.map claimOf) s = .ok ())
    (hd : decClaims m.k m.items = some (zs.map claimOf, [])) :
    m.Fact each bs order s (zs.map claimOf) s :=
  ClaimAppend.Fact.ofDec (k5_second_runFact hb h hp ho hi hr he) hd
end

end FlashVerify.Lane.Layers.K5Claims
