import FlashVerify.Lane.Head.K6Dense
import Johnson.Desc.Kinds.HeadCaller
import FlashVerify.Lane.Batch.Claims
import Johnson.Desc.SeatGuard
import Johnson.Desc.FoldKeeps

/-!
# Step 4.6 K6-2: K6's one step (the output head's own rounds)

The kind is `HeadCaller.kindWithJoin` (`Johnson/Desc/Kinds/HeadCaller.lean:58`): bare `Head.kind`
with the lookup's run "join" put in second place. One step, `16 + 2·lPd + 4·lt` rounds, 82 at the
stored shape lt = 10, lPd = 13 (d = 5120); four claim runs, no after-check.

* §1 `rounds_length`, `k6_rounds`, `k6_rounds_82`: the rounds, the general formula and the stored
  shape (`lPd_5120`).
* §2 `k6_claim_names`, `k6_after`, `k6_claims_eq`: the four runs in the driver's order norm, join,
  policy, logits; join is `K3.joinRun look (callerKeys p L)`.
* §3 `k6_decide`: K6's decision accepts exactly when the letters in front are there, the tape reads
  strictly as the declared rounds, the hearing runs and uses the rounds up, and the ledger and what
  was heard are laid; the new record also holds the claim on the weights (`forTheMerge`).
* §4 `norm_run`, `policy_run`, `logits_run`, `join_run`: what each run gives, by the letters.
* §5 the CL-1 hook: `k6_factB` gives CL-1's `ClaimAppend.FactB b` (in-chunk channel, no claim
  crosses a cut) for the message `k6Msg`; `k6_fact_norm` / `_policy` / `_logits` / `_join` give it
  for each run from the letters, the link's test and (when logged) canonicity.
* §6 the token reads: the request's token data (not a claim) is carried by its blob handle only
  (`k6_tokens_of_digest`, K6-1's `logits_of_digest`), never cell by cell.

* §5b (K6-2b) canonical claims: the hooks go through CL-1's `FactB.ofDec`; the decode
  `decClaims k items = some (ys, [])` is `k6_dec`, from canonicity, and canonicity of a form's claim
  (`asClaim`, the link's `K3.seatCalls asClaim`) is `FormOK` (`canonCl_asClaim`), closed under
  upstream's form arithmetic by the `canonE_*` lemmas (`formOK_addMul`, `formOK_scale`,
  `formOK_add`, `formOK_sub`, `formOK_slot`, `formOK_ent`, `formOK_ofConst`). `k6_fact_*_ofDec`
  take `FormOK` of the run's forms instead of `canonCls ys`.

Carried (not proved here): the link's test (`each o ys s' = ok`), as in CL-1's `FactB`; and
`FormOK` of the 35 forms at the letters: the coefficients are canonical by `formOK_addMul` wherever
a form is a sum, difference or multiple, but the slot and entry numbers (and a letter's own forms,
`Reads.entry`, `Aff.ofConst` of a letter) are letters, not shown below `P` by anything here. The
logits claim's value (`hAV`) is now a theorem: K6-1's `logits_claim` (§6, `k6_tokens_claim`).
-/

namespace FlashVerify.Lane.Head.K6Step

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head

/-! ## 1. The rounds -/

section Rounds
variable [Head.Sizes]

theorem lNI_one : Norm.lNI = 0 := rfl

/-- **The head's rounds**: `16 + 2·lPd + 4·lt` (NI = 1, so lNI = 0 and no JOIN round). -/
theorem rounds_length : (Head.rounds).length = 16 + 2 * Norm.lPd + 4 * Norm.lt := by
  simp only [Head.rounds, Norm.rounds, FinalNorm.rounds, List.length_append,
    drawPoint.rounds, sendThenBatch.rounds, drawJoin.rounds, level.rounds, sumcheck.rounds,
    List.length_cons, List.length_replicate, List.length_nil, lNI_one]
  simp only [beq_self_eq_true, if_true, List.length_nil]
  omega

end Rounds

/-- clog2 5120 = 13. -/
theorem lPd_5120 : clog2 5120 = 13 := by decide

section Kind
variable {S Cl : Type}

/-- **K6's rounds** (bare kind and the kind with join have the same). -/
theorem k6_rounds (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) :
    (kindWithJoin look L link piece p).rounds.length =
      (let _ := p.sizes; 16 + 2 * Norm.lPd + 4 * Norm.lt) := by
  show (p.declare (let _ := p.sizes; Head.rounds)).length = _
  simp only [Par.declare, List.length_map]
  exact @rounds_length p.sizes

/-- **82 rounds at the stored shape** lt = 10, d = 5120 (lPd = 13). -/
theorem k6_rounds_82 (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par)
    (hlt : p.sizes.lt = 10) (hd : p.sizes.d = 5120) :
    (kindWithJoin look L link piece p).rounds.length = 82 := by
  rw [k6_rounds]
  show 16 + 2 * clog2 p.sizes.d + 4 * p.sizes.lt = 82
  rw [hlt, hd, lPd_5120]

/-! ## 2. The claims, in order -/

theorem k6_claim_names (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) :
    (kindWithJoin look L link piece p).claims.map (·.1) = ["norm", "join", "policy", "logits"] :=
  rfl

theorem k6_after (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) :
    (kindWithJoin look L link piece p).after = [] := rfl

/-- The bare kind's run of a name: the letters, then the named list of forms. -/
def headRun (look : K3.Seat S Cl) (p : Par) (L : Seat S) (first : Bool) (name : String) :
    ℕ → S → Except String (List Cl × S) := fun _ s => do
  let (g, b, x) ← lettersAt p L s
  let fs ← named "the run is there" ((claims).lookup name)
  pure (fs.map look.claim, if first then L.setKeyForms s
    ((g.calls.map fun c => keyVector key
      c.1 c.2)) else s)

/-- **The four runs**: norm (it also hands the key vectors to the seat), join, policy, logits. -/
theorem k6_claims_eq (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) :
    (kindWithJoin look L link piece p).claims =
      [("norm", headRun look p L true "norm"), ("join", K3.joinRun look (callerKeys p L)),
       ("policy", headRun look p L false "policy"), ("logits", headRun look p L false "logits")] :=
  rfl

/-! ## 3. The decision -/

theorem ex_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem need_ok {n : String} {b : Bool} {a : Unit} : need n b = .ok a ↔ b = true := by
  cases b <;> simp [need]

theorem named_ok {α : Type} {n : String} {o : Option α} {a : α} :
    named n o = .ok a ↔ o = some a := by
  cases o <;> simp [named]

theorem ex_pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- **K6's decision, accepted**: the letters in front (`given`) are there, the tape reads strictly
as the declared rounds, the hearing runs and uses the rounds up, the ledger and what was heard are
laid, and the new record holds the claim on the weights. No column is owed. -/
theorem k6_decide (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) (s s' : S)
    (rs : List Fmt.RoundView) :
    (kindWithJoin look L link piece p).decide s rs [] = .ok s' ↔
    ∃ (g : Given) (y : _) (H : HeardAll) (F : OnBytes.Model.Fork) (left : List Fmt.RoundView)
      (s1 s2 : S),
      given p L s = .ok g ∧
      First.Tape.tapeT { rows := fun e => e.name == "BAT-sigma" } rs
        ((p.declare (Head.rounds)).map (·.entry)) = some y ∧
      Head.hear (L.ledger s) rs =
        some (H, F, left) ∧
      left.isEmpty = true ∧ L.setLedger s F = .ok s1 ∧ L.setHeard s1 H = .ok s2 ∧
      s' = L.setWeightClaim s2
        ((fun (_ : Given) (_ : Behind) => forTheMerge) g ⟨H.1, H.2.1, H.2.2⟩) := by
  show decideBy (fun _ => Head.rounds) (fun _ => Head.hear) (fun _ _ => forTheMerge) p L s rs =
    .ok s' ↔ _
  unfold decideBy
  constructor
  · intro h
    obtain ⟨g, hg, h⟩ := ex_bind_ok.mp h
    obtain ⟨y, hy, h⟩ := ex_bind_ok.mp h
    obtain ⟨⟨H, F, left⟩, hH, h⟩ := ex_bind_ok.mp h
    obtain ⟨_, hl, h⟩ := ex_bind_ok.mp h
    obtain ⟨s1, h1, h⟩ := ex_bind_ok.mp h
    obtain ⟨s2, h2, h⟩ := ex_bind_ok.mp h
    rw [named_ok] at hy hH
    rw [need_ok] at hl
    rw [ex_pure_ok] at h
    exact ⟨g, y, H, F, left, s1, s2, hg, hy, hH, hl, h1, h2, h.symm⟩
  · rintro ⟨g, y, H, F, left, s1, s2, hg, hy, hH, hl, h1, h2, rfl⟩
    simp only [hg, named, hy, hH, need, hl, h1, h2, bind, Except.bind, pure, Except.pure, if_true]

/-! ## 4. The runs, by the letters -/

/-- The bare runs: given the letters, the run gives the named forms as claims. -/
theorem headRun_ok (look : K3.Seat S Cl) (p : Par) (L : Seat S) (first : Bool) (name : String)
    (n : ℕ) (s : S) (r : List Cl × S) :
    headRun look p L first name n s = .ok r ↔
    ∃ (g : Given) (b : Behind) (x : Places) (fs : List Form),
      lettersAt p L s = .ok (g, b, x) ∧
      (claims).lookup name = some fs ∧
      r = (fs.map look.claim, if first then L.setKeyForms s
        ((g.calls.map fun c => keyVector key c.1 c.2)) else s) := by
  unfold headRun
  constructor
  · intro h
    obtain ⟨⟨g, b, x⟩, hl, h⟩ := ex_bind_ok.mp h
    obtain ⟨fs, hf, h⟩ := ex_bind_ok.mp h
    rw [named_ok] at hf
    rw [ex_pure_ok] at h
    exact ⟨g, b, x, fs, hl, hf, h.symm⟩
  · rintro ⟨g, b, x, fs, hl, hf, rfl⟩
    simp only [hl, named, hf, bind, Except.bind, pure, Except.pure]

/-- **norm**: `FinalNorm.forms` at the letters; the record gets the calls' key vectors. -/
theorem norm_run (look : K3.Seat S Cl) (p : Par) (L : Seat S) (n : ℕ) (s : S) (r : List Cl × S) :
    headRun look p L true "norm" n s = .ok r ↔
    ∃ (g : Given) (b : Behind) (x : Places), lettersAt p L s = .ok (g, b, x) ∧
      r = ((FinalNorm.forms).map look.claim,
        L.setKeyForms s ((g.calls.map fun c => keyVector key c.1 c.2))) := by
  rw [headRun_ok]
  constructor
  · rintro ⟨g, b, x, fs, hl, hf, rfl⟩
    exact ⟨g, b, x, hl, by rw [← Option.some.inj hf]; rfl⟩
  · rintro ⟨g, b, x, hl, rfl⟩
    exact ⟨g, b, x, _, hl, rfl, rfl⟩

/-- **policy**: mean, count, clip, table at the letters; the record stays. -/
theorem policy_run (look : K3.Seat S Cl) (p : Par) (L : Seat S) (n : ℕ) (s : S) (r : List Cl × S) :
    headRun look p L false "policy" n s = .ok r ↔
    ∃ (g : Given) (b : Behind) (x : Places), lettersAt p L s = .ok (g, b, x) ∧
      r = ((policy).map look.claim, s) := by
  rw [headRun_ok]
  constructor
  · rintro ⟨g, b, x, fs, hl, hf, rfl⟩
    exact ⟨g, b, x, hl, by rw [← Option.some.inj hf]; rfl⟩
  · rintro ⟨g, b, x, hl, rfl⟩
    exact ⟨g, b, x, _, hl, rfl, rfl⟩

/-- **logits**: the sumcheck's own form and the end value's tie, at the letters; the record stays. -/
theorem logits_run (look : K3.Seat S Cl) (p : Par) (L : Seat S) (n : ℕ) (s : S) (r : List Cl × S) :
    headRun look p L false "logits" n s = .ok r ↔
    ∃ (g : Given) (b : Behind) (x : Places), lettersAt p L s = .ok (g, b, x) ∧
      r = ((logitForms).map look.claim, s) := by
  rw [headRun_ok]
  constructor
  · rintro ⟨g, b, x, fs, hl, hf, rfl⟩
    exact ⟨g, b, x, hl, by rw [← Option.some.inj hf]; rfl⟩
  · rintro ⟨g, b, x, hl, rfl⟩
    exact ⟨g, b, x, _, hl, rfl, rfl⟩

/-- **join**: the lookup's `joinF` on the caller's key vectors (`callerKeys`), one claim, the mark. -/
theorem join_run (look : K3.Seat S Cl) (p : Par) (L : Seat S) (n : ℕ) (s : S) (r : List Cl × S) :
    K3.joinRun look (callerKeys p L) n s = .ok r ↔
    ∃ (F : OnBytes.Model.Fork) (g : _) (KF : Array OnBytes.Model.Aff) (x : _),
      look.fork s = some F ∧ look.heard s = some g ∧
      K3.unpaid F g.owedJoin = true ∧ callerKeys p L s = some KF ∧
      First.Look.joinF g KF F [] = some x ∧ r = ([look.claim x.1], look.mark s x.2.1) := by
  unfold K3.joinRun
  constructor
  · intro h
    obtain ⟨F, hF, h⟩ := ex_bind_ok.mp h
    obtain ⟨g, hg, h⟩ := ex_bind_ok.mp h
    obtain ⟨_, hu, h⟩ := ex_bind_ok.mp h
    obtain ⟨KF, hK, h⟩ := ex_bind_ok.mp h
    obtain ⟨x, hx, h⟩ := ex_bind_ok.mp h
    rw [named_ok] at hF hg hK hx
    rw [need_ok] at hu
    rw [ex_pure_ok] at h
    exact ⟨F, g, KF, x, hF, hg, hu, hK, hx, h.symm⟩
  · rintro ⟨F, g, KF, x, hF, hg, hu, hK, hx, rfl⟩
    simp only [hF, hg, hu, hK, hx, named, need, bind, Except.bind, pure, Except.pure, if_true]

end Kind

/-! ## 4b. K6's block behind the seat's guard

The first chain holds K6's block as `Block.guarded same hearsReply (kindWithJoin …)`
(`Johnson/Desc/SeatGuard.lean:64`, `First.firstChain`; `same` is `Blocks.same`, at the stored files
`ProofFile.sameReply`). The guard keeps the rounds and the place; it puts `seatSame same` behind the
decision (but at a place `but` names), behind each run of claims and behind each `after`. Where the
guard's test passes the guarded block says what the bare block says (`guarded_decide_ok`,
`guarded_run_ok`); where it fails the guarded block refuses (`guarded_decide_fail`).

`GuardK6 same …` (the guard passes at every step K6's block takes) is class (c): upstream's
`Keeps.k6Join_whole` gives it from the seat's setters (`setLedger`, `setHeard`, `setWeightClaim`,
`setKeyForms`, `look.mark`) keeping `same`, reflexive and transitive (as `kindJoinAt_quiet` does at
`Quiet`). -/

section Guard
variable {S Cl : Type}
open VerifiableInference.Desc.Keeps (Whole Decides FnCl)

/-- **The guard passes at K6's block**: its decision and its runs of claims and `after` keep `same`. -/
def GuardK6 (same : S → S → Bool) (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ) (p : Par) :
    Prop :=
  Whole (fun s s' => same s s' = true) (kindWithJoin look L link piece p)

/-- The guarded block keeps the rounds. -/
theorem guarded_rounds (same : S → S → Bool) (but : Place → Bool) (b : Block S Cl) :
    (b.guarded same but).rounds = b.rounds := rfl

/-- The guarded block keeps the place. -/
theorem guarded_place (same : S → S → Bool) (but : Place → Bool) (b : Block S Cl) :
    (b.guarded same but).place = b.place := rfl

/-- **Where the guard passes, the guarded decision is the bare one.** -/
theorem guarded_decide_ok {same : S → S → Bool} {but : Place → Bool} {b : Block S Cl} {s s' : S}
    {rs : List Fmt.RoundView} {gs : List (List (ℕ × List UInt64))}
    (h : b.decide s rs gs = .ok s') (hs : but b.place = true ∨ same s s' = true) :
    (b.guarded same but).decide s rs gs = .ok s' := by
  show (if but b.place then b.decide s rs gs else (b.decide s rs gs).bind (seatSame same s)) = _
  by_cases hp : but b.place = true
  · rw [if_pos hp]; exact h
  · rw [if_neg hp, h]
    show seatSame same s s' = _
    unfold seatSame
    rw [if_pos (hs.resolve_left hp)]

/-- **Where the guard fails, the guarded block refuses** (a place `but` does not name, a bare
decision whose state fails `same`). -/
theorem guarded_decide_fail {same : S → S → Bool} {but : Place → Bool} {b : Block S Cl} {s s' : S}
    {rs : List Fmt.RoundView} {gs : List (List (ℕ × List UInt64))}
    (h : b.decide s rs gs = .ok s') (hp : but b.place = false) (hs : same s s' = false) :
    ∀ t, (b.guarded same but).decide s rs gs ≠ .ok t := by
  intro t ht
  change (if but b.place then b.decide s rs gs else (b.decide s rs gs).bind (seatSame same s)) =
    .ok t at ht
  rw [hp, if_neg (by decide), h] at ht
  change seatSame same s s' = .ok t at ht
  unfold seatSame at ht
  rw [hs, if_neg (by decide)] at ht
  cases ht

/-- A guarded decision that returns is the bare decision (any guard). -/
theorem decide_of_guarded {same : S → S → Bool} {but : Place → Bool} {b : Block S Cl} {s s' : S}
    {rs : List Fmt.RoundView} {gs : List (List (ℕ × List UInt64))}
    (h : (b.guarded same but).decide s rs gs = .ok s') : b.decide s rs gs = .ok s' := by
  change (if but b.place then b.decide s rs gs else (b.decide s rs gs).bind (seatSame same s)) =
    .ok s' at h
  split at h
  · exact h
  · cases hd : b.decide s rs gs with
    | error e => rw [hd] at h; cases h
    | ok m =>
      rw [hd] at h
      change seatSame same s m = .ok s' at h
      unfold seatSame at h
      split at h
      · cases h; rfl
      · cases h

/-- A lookup in a list mapped on its values. -/
theorem lookup_map_snd {X Y : Type} (a : String) (g : X → Y) :
    ∀ l : List (String × X), (l.map fun c => (c.1, g c.2)).lookup a = (l.lookup a).map g
  | [] => rfl
  | (k, v) :: l => by
    simp only [List.map_cons, List.lookup]
    cases a == k
    · exact lookup_map_snd a g l
    · rfl

/-- A value that a lookup finds is in the list. -/
theorem mem_of_lookup {X : Type} (a : String) (v : X) :
    ∀ l : List (String × X), l.lookup a = some v → ∃ k, (k, v) ∈ l
  | [] => fun h => by cases h
  | (k, w) :: l => fun h => by
    simp only [List.lookup] at h
    cases hk : a == k
    · rw [hk] at h
      obtain ⟨k', hm⟩ := mem_of_lookup a v l h
      exact ⟨k', List.mem_cons_of_mem _ hm⟩
    · rw [hk] at h
      cases h
      exact ⟨k, List.mem_cons_self⟩

/-- The guarded run of claims for a bare run. -/
def guardRun (same : S → S → Bool) (rn : ℕ → S → Except String (List Cl × S)) :
    ℕ → S → Except String (List Cl × S) :=
  fun n t => (rn n t).bind fun y => (seatSame same t y.2).map fun _ => y

/-- **The guarded block's run under a name is the guarded bare run.** -/
theorem guarded_lookup {same : S → S → Bool} {but : Place → Bool} {b : Block S Cl} {name : String}
    {rn : ℕ → S → Except String (List Cl × S)} (h : b.claims.lookup name = some rn) :
    (b.guarded same but).claims.lookup name = some (guardRun same rn) := by
  show (b.claims.map fun c => (c.1, guardRun same c.2)).lookup name = _
  rw [lookup_map_snd name (guardRun same) b.claims, h]
  rfl

/-- **Where the guard passes, the guarded run says what the bare run says.** -/
theorem guarded_run_ok {same : S → S → Bool} {rn : ℕ → S → Except String (List Cl × S)} {n : ℕ}
    {s s' : S} {ys : List Cl} (hr : rn n s = .ok (ys, s')) (hs : same s s' = true) :
    guardRun same rn n s = .ok (ys, s') := by
  unfold guardRun
  rw [hr]
  show (seatSame same s s').map (fun _ => (ys, s')) = _
  unfold seatSame
  rw [if_pos hs]
  rfl

/-- At K6's block the guard passes for a run of claims that returns. -/
theorem guardK6_run {same : S → S → Bool} {look : K3.Seat S Cl} {L : Seat S} {link piece : ℕ}
    {p : Par} (hG : GuardK6 same look L link piece p) {name : String}
    {rn : ℕ → S → Except String (List Cl × S)}
    (hl : (kindWithJoin look L link piece p).claims.lookup name = some rn) {n : ℕ} {s s' : S}
    {ys : List Cl} (hr : rn n s = .ok (ys, s')) : same s s' = true := by
  obtain ⟨k, hm⟩ := mem_of_lookup name rn _ hl
  exact hG.2.1 _ hm n s (ys, s') hr

/-- At K6's block the guard passes for a decision that returns. -/
theorem guardK6_decide {same : S → S → Bool} {look : K3.Seat S Cl} {L : Seat S} {link piece : ℕ}
    {p : Par} (hG : GuardK6 same look L link piece p) {s s' : S} {rs : List Fmt.RoundView}
    {gs : List (List (ℕ × List UInt64))}
    (h : (kindWithJoin look L link piece p).decide s rs gs = .ok s') : same s s' = true :=
  hG.1 s rs gs s' h

end Guard

/-! ## 4c. What K6's chunk uses of the block at its index (`K6Block`)

K6's chunk statements take the block at the chain's index as a variable `B` (`hb : bs[j]? = some B`,
as 4.4's `ChainSeq.chainSeq_step_at_link`) and ONE fact on it, `K6Block Pre B …`: its rounds and
place are `kindWithJoin …`'s, each of `kindWithJoin …`'s runs of claims is one of `B`'s with the same
result where it returns, and at an entry record with `Pre` a decision of `kindWithJoin …` that
returns is `B`'s. No wrapper is named. Instances: the bare block (`k6Block_bare`), the guarded block
(`K6Block.guard`, given `GuardK6`), and the stored block (`K6Stored.k6Block_stored`: guard, the lot's
`guardMark`, upstream's `tested`). `Pre` is the entry test the wrappers add in front of K6's decision
(none for bare and guarded; at the stored block `startOk` and an unmarked record). -/

section Block
variable {S Cl : Type}

/-- **What K6's chunk uses of the block at its index.** -/
structure K6Block (Pre : S → Prop) (B : Block S Cl) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) : Prop where
  rounds : B.rounds = (kindWithJoin look L link piece p).rounds
  place : B.place = (kindWithJoin look L link piece p).place
  runs : ∀ name rn, (kindWithJoin look L link piece p).claims.lookup name = some rn →
    ∃ rn', B.claims.lookup name = some rn' ∧
      ∀ n s ys s', rn n s = .ok (ys, s') → rn' n s = .ok (ys, s')
  decide : ∀ s rs gs s', Pre s → (kindWithJoin look L link piece p).decide s rs gs = .ok s' →
    B.decide s rs gs = .ok s'

/-- **(i) The bare block.** -/
theorem k6Block_bare (Pre : S → Prop) (look : K3.Seat S Cl) (L : Seat S) (link piece : ℕ)
    (p : Par) : K6Block Pre (kindWithJoin look L link piece p) look L link piece p :=
  ⟨rfl, rfl, fun _ rn h => ⟨rn, h, fun _ _ _ _ hr => hr⟩, fun _ _ _ _ _ h => h⟩

/-- **(ii) Behind the seat's guard**: a block with `K6Block` keeps it behind `Block.guarded`, given
the guard passes at K6's block (`GuardK6`). -/
theorem K6Block.guard {Pre : S → Prop} {B : Block S Cl} {look : K3.Seat S Cl} {L : Seat S}
    {link piece : ℕ} {p : Par} {same : S → S → Bool} (but : Place → Bool)
    (hG : GuardK6 same look L link piece p) (hB : K6Block Pre B look L link piece p) :
    K6Block Pre (B.guarded same but) look L link piece p where
  rounds := hB.rounds
  place := hB.place
  runs := fun name rn hl => by
    obtain ⟨rn', hl', hf⟩ := hB.runs name rn hl
    exact ⟨guardRun same rn', guarded_lookup hl', fun n s ys s' hr =>
      guarded_run_ok (hf n s ys s' hr) (guardK6_run hG hl hr)⟩
  decide := fun s rs gs s' hp hd =>
    guarded_decide_ok (hB.decide s rs gs s' hp hd) (Or.inr (guardK6_decide hG hd))

/-- **(ii) The guarded block.** -/
theorem k6Block_guarded (Pre : S → Prop) {look : K3.Seat S Cl} {L : Seat S} {link piece : ℕ}
    {p : Par} {same : S → S → Bool} (but : Place → Bool) (hG : GuardK6 same look L link piece p) :
    K6Block Pre ((kindWithJoin look L link piece p).guarded same but) look L link piece p :=
  (k6Block_bare Pre look L link piece p).guard but hG

/-- A `K6Block` at a stronger entry test. -/
theorem K6Block.mono {Pre Pre' : S → Prop} {B : Block S Cl} {look : K3.Seat S Cl} {L : Seat S}
    {link piece : ℕ} {p : Par} (h : ∀ s, Pre' s → Pre s) (hB : K6Block Pre B look L link piece p) :
    K6Block Pre' B look L link piece p :=
  ⟨hB.rounds, hB.place, hB.runs, fun s rs gs s' hp => hB.decide s rs gs s' (h s hp)⟩

end Block

/-! ## 5. The CL-1 hook

Each of K6's four runs is one CL-1 message (`Lane/Batch/Claims.lean`, `ClaimAppend`) through the
in-chunk claim channel; no claim crosses a cut. `k6_factB` gives `ClaimAppend.FactB b` for the
message `⟨run, base, ys.length, encClaims ys⟩`, which `append_stepR` / `append_completesR` /
`claimsInBy_of_appendsR` take. Canonicity is asked only for a logged run (`hc`); `canonCls` is
decidable. -/

section Hook
open FlashVerify.Lane.Batch (ClaimAppend encClaims canonCls)
variable {S : Type}
local notation "Cl" => VerifiableInference.Desc.Claim
variable {Pre : S → Prop} {B : Block S Cl}

/-- K6's message for a run: index in the order, count handed in, the claims' cells. -/
def k6Msg (run base : ℕ) (ys : List Cl) : ClaimAppend := ⟨run, base, ys.length, encClaims ys⟩

/-- **The fact for one of K6's runs**: K6's block at the order's index, the named run goes to
`(ys, s')`, the link's test passes, canonicity when logged. -/
theorem k6_factB (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (name : String) (s s' : S) (ys : List Cl)
    (ho : order[run]? = some (j, name)) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (rn : ℕ → S → Except String (List Cl × S))
    (hl : (kindWithJoin look L link piece p).claims.lookup name = some rn)
    (hr : rn base s = .ok (ys, s')) (he : each (j, name) ys s' = .ok ())
    (hc : b = true → canonCls ys) :
    (k6Msg run base ys).FactB b each bs order s ys s' :=
  let ⟨rn', hl', hf⟩ := hB.runs name rn hl
  ⟨⟨(j, name), ho, rn', by simp [hb, hl'], hf base s ys s' hr, he⟩, rfl, fun h => ⟨hc h, rfl⟩⟩

/-- **norm into the ledger**: at the letters, the claims are `FinalNorm.forms`; the record gets the
key vectors. -/
theorem k6_fact_norm (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "norm")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hlt : lettersAt p L s = .ok (g, bh, x)) :
    let ys := FinalNorm.forms.map look.claim
    let s' := L.setKeyForms s (g.calls.map fun c => keyVector key c.1 c.2)
    each (j, "norm") ys s' = .ok () → (b = true → canonCls ys) →
    (k6Msg run base ys).FactB b each bs order s ys s' := fun he hc =>
  k6_factB b each bs order look L link piece p run base j "norm" s _ _ ho hb hB _
    (by rw [k6_claims_eq]; rfl) ((norm_run look p L base s _).mpr ⟨g, bh, x, hlt, rfl⟩) he hc

/-- **policy into the ledger**: mean, count, clip, table; the record stays. -/
theorem k6_fact_policy (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "policy")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hlt : lettersAt p L s = .ok (g, bh, x)) :
    let ys := policy.map look.claim
    each (j, "policy") ys s = .ok () → (b = true → canonCls ys) →
    (k6Msg run base ys).FactB b each bs order s ys s := fun he hc =>
  k6_factB b each bs order look L link piece p run base j "policy" s _ _ ho hb hB _
    (by rw [k6_claims_eq]; rfl) ((policy_run look p L base s _).mpr ⟨g, bh, x, hlt, rfl⟩) he hc

/-- **logits into the ledger**: `logitForms`; the record stays. -/
theorem k6_fact_logits (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "logits")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hlt : lettersAt p L s = .ok (g, bh, x)) :
    let ys := logitForms.map look.claim
    each (j, "logits") ys s = .ok () → (b = true → canonCls ys) →
    (k6Msg run base ys).FactB b each bs order s ys s := fun he hc =>
  k6_factB b each bs order look L link piece p run base j "logits" s _ _ ho hb hB _
    (by rw [k6_claims_eq]; rfl) ((logits_run look p L base s _).mpr ⟨g, bh, x, hlt, rfl⟩) he hc

/-- **join into the ledger**: one claim, the lookup's `joinF` on `callerKeys`; the ledger is marked. -/
theorem k6_fact_join (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s s' : S) (ys : List Cl)
    (ho : order[run]? = some (j, "join")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hr : K3.joinRun look (callerKeys p L) base s = .ok (ys, s'))
    (he : each (j, "join") ys s' = .ok ()) (hc : b = true → canonCls ys) :
    (k6Msg run base ys).FactB b each bs order s ys s' :=
  k6_factB b each bs order look L link piece p run base j "join" s s' ys ho hb hB _
    (by rw [k6_claims_eq]; rfl) hr he hc

/-! ### 5b. K6-2b: the hooks by decoding (`FactB.ofDec`)

The message's items are `encClaims ys`; they decode to `ys` with nothing left exactly when the
claims are canonical (`k6_dec`). Canonicity of the claim of a form comes from the form
(`canonCl_asClaim`), and upstream's form arithmetic keeps it (`formOK_*`, by `canonE_mulE`,
`canonE_addE`, `canonE_subE`, `canonE_oneE`, `canonE_zeroE`). -/

open FlashVerify.Lane.Batch (decClaims decClaims_enc canonCl canonEnt canonSlot canonE_addE
  canonE_mulE canonE_subE canonE_oneE canonE_zeroE)
open FlashVerify.Log (canonE)
open OnBytes.Model (Aff Ent)
open FlashVerify.Contract (P)

/-- **The decode** of K6's message for a run: its items give back its claims, nothing left. -/
theorem k6_dec (run base : ℕ) (ys : List Cl) (hc : canonCls ys) :
    decClaims (k6Msg run base ys).k (k6Msg run base ys).items = some (ys, []) := by
  have h := decClaims_enc hc []
  rwa [List.append_nil] at h

/-- The link's claim of a form (`Johnson/Stored/HeadAddsAtS.lean:40`, `K3.seatCalls asClaim`). -/
def asClaim (f : Aff) : Cl := { form := f }

/-- **A form fit for the claim log**: its counts and numbers below `P`, its elements canonical. -/
def FormOK (f : Aff) : Prop :=
  f.ents.size < P ∧ f.slots.size < P ∧ canonE f.const ∧ (∀ e ∈ f.ents.toList, canonEnt e) ∧
    ∀ q ∈ f.slots.toList, canonSlot q

/-- The numbers of a form below `P` (its coefficients may be anything). -/
def IdxOK (f : Aff) : Prop :=
  (∀ e ∈ f.ents.toList, e.tree < P ∧ e.row < P ∧ e.idx < P) ∧ ∀ q ∈ f.slots.toList, q.1 < P

theorem P_pos : 0 < P := lt_trans Nat.zero_lt_one FlashVerify.Lane.Batch.one_lt_P

/-- **A form's claim is canonical** when the form is fit. -/
theorem canonCl_asClaim {f : Aff} (h : FormOK f) : canonCl (asClaim f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨P_pos, h1, h2, P_pos, h3, h4, h5, fun r hr => ?_⟩
  simp [asClaim] at hr

theorem foldl_push_eq {α β : Type} (g : β → α) (b : Array β) (a : Array α) :
    b.foldl (fun l x => l.push (g x)) a = a ++ b.map g := by
  have key : ∀ (l : List β) (a : Array α),
      (l.foldl (fun l x => l.push (g x)) a).toList = a.toList ++ l.map g := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih]; simp
  apply Array.ext'
  rw [← Array.foldl_toList, key, Array.toList_append, Array.toList_map]

/-- **`addMul` keeps fitness**: a fit first form, and a second whose numbers are below `P` (its
coefficients are multiplied, so canonical), with the counts below `P`. -/
theorem formOK_addMul {a b : Aff} (k : OnBytes.E) (ha : FormOK a) (hb : IdxOK b)
    (he : a.ents.size + b.ents.size < P) (hs : a.slots.size + b.slots.size < P) :
    FormOK (Aff.addMul a b k) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  unfold Aff.addMul
  simp only [foldl_push_eq]
  refine ⟨by simpa using he, by simpa using hs, canonE_addE _ _, fun e he' => ?_, fun q hq => ?_⟩
  · simp only [Array.toList_append, Array.toList_map, List.mem_append, List.mem_map] at he'
    rcases he' with he' | ⟨e0, he0, rfl⟩
    · exact a4 e he'
    · obtain ⟨t1, t2, t3⟩ := b1 e0 he0
      exact ⟨t1, t2, t3, canonE_mulE _ _⟩
  · simp only [Array.toList_append, Array.toList_map, List.mem_append, List.mem_map] at hq
    rcases hq with hq | ⟨q0, hq0, rfl⟩
    · exact a5 q hq
    · exact ⟨b2 q0 hq0, canonE_mulE _ _⟩

theorem idxOK_of_formOK {f : Aff} (h : FormOK f) : IdxOK f :=
  ⟨fun e he => ⟨(h.2.2.2.1 e he).1, (h.2.2.2.1 e he).2.1, (h.2.2.2.1 e he).2.2.1⟩,
    fun q hq => (h.2.2.2.2 q hq).1⟩

/-- The empty form. -/
theorem formOK_empty : FormOK ({} : Aff) :=
  ⟨P_pos, P_pos, canonE_zeroE, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- A multiple `k • f` (`Aff.scale`) of a form whose numbers are below `P`. -/
theorem formOK_scale {f : Aff} (k : OnBytes.E) (hf : IdxOK f) (he : f.ents.size < P)
    (hs : f.slots.size < P) : FormOK (Aff.scale f k) :=
  formOK_addMul k formOK_empty hf (by simpa using he) (by simpa using hs)

/-- A sum `a + b`. -/
theorem formOK_add {a b : Aff} (ha : FormOK a) (hb : IdxOK b) (he : a.ents.size + b.ents.size < P)
    (hs : a.slots.size + b.slots.size < P) : FormOK (a + b) :=
  formOK_addMul _ ha hb he hs

/-- A difference `a - b`. -/
theorem formOK_sub {a b : Aff} (ha : FormOK a) (hb : IdxOK b) (he : a.ents.size + b.ents.size < P)
    (hs : a.slots.size + b.slots.size < P) : FormOK (a - b) :=
  formOK_addMul _ ha hb he hs

/-- The hidden value under a slot below `P`. -/
theorem formOK_slot {j : ℕ} (hj : j < P) : FormOK (Aff.slot j) :=
  ⟨P_pos, FlashVerify.Lane.Batch.one_lt_P, canonE_zeroE, fun _ h => by simp [Aff.slot] at h,
    fun q hq => by
      simp [Aff.slot] at hq
      subst hq
      exact ⟨hj, canonE_oneE⟩⟩

/-- An entry with its numbers below `P`. -/
theorem formOK_ent {t r i : ℕ} (ht : t < P) (hr : r < P) (hi : i < P) : FormOK (Aff.ent t r i) :=
  ⟨FlashVerify.Lane.Batch.one_lt_P, P_pos, canonE_zeroE, fun e he => by
      simp [Aff.ent] at he
      subst he
      exact ⟨ht, hr, hi, canonE_oneE⟩,
    fun _ h => by simp [Aff.ent] at h⟩

/-- A canonical constant. -/
theorem formOK_ofConst {v : OnBytes.E} (h : canonE v) : FormOK (Aff.ofConst v) :=
  ⟨P_pos, P_pos, h, fun _ h => by simp [Aff.ofConst] at h, fun _ h => by simp [Aff.ofConst] at h⟩

/-- **The decode from fit forms**: the claims of fit forms decode from their message. -/
theorem k6_dec_forms (run base : ℕ) (fs : List Aff) (h : ∀ f ∈ fs, FormOK f) :
    decClaims (k6Msg run base (fs.map asClaim)).k (k6Msg run base (fs.map asClaim)).items =
      some (fs.map asClaim, []) :=
  k6_dec run base _ fun c hc => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
    exact canonCl_asClaim (h f hf)

/-- **The fact for one of K6's runs, by decoding** (`FactB.ofDec`): the run part, and the decode
when logged. -/
theorem k6_factB_ofDec (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (name : String) (s s' : S) (ys : List Cl)
    (ho : order[run]? = some (j, name)) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (rn : ℕ → S → Except String (List Cl × S))
    (hl : (kindWithJoin look L link piece p).claims.lookup name = some rn)
    (hr : rn base s = .ok (ys, s')) (he : each (j, name) ys s' = .ok ())
    (hd : b = true → decClaims (k6Msg run base ys).k (k6Msg run base ys).items = some (ys, [])) :
    (k6Msg run base ys).FactB b each bs order s ys s' :=
  let ⟨rn', hl', hf⟩ := hB.runs name rn hl
  ClaimAppend.FactB.ofDec ⟨(j, name), ho, rn', by simp [hb, hl'], hf base s ys s' hr, he⟩ rfl hd

/-- **norm, by decoding**: at the link's claim of a form, fit forms suffice. -/
theorem k6_fact_norm_ofDec (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "norm")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hlt : lettersAt p L s = .ok (g, bh, x)) (hcl : look.claim = asClaim)
    (hF : b = true → ∀ f ∈ FinalNorm.forms, FormOK f) :
    let ys := FinalNorm.forms.map look.claim
    let s' := L.setKeyForms s (g.calls.map fun c => keyVector key c.1 c.2)
    each (j, "norm") ys s' = .ok () → (k6Msg run base ys).FactB b each bs order s ys s' :=
  fun he => k6_factB_ofDec b each bs order look L link piece p run base j "norm" s _ _ ho hb hB _
    (by rw [k6_claims_eq]; rfl) ((norm_run look p L base s _).mpr ⟨g, bh, x, hlt, rfl⟩) he
    (fun hb' => by rw [hcl]; exact k6_dec_forms run base _ (hF hb'))

/-- **policy, by decoding.** -/
theorem k6_fact_policy_ofDec (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "policy")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hlt : lettersAt p L s = .ok (g, bh, x)) (hcl : look.claim = asClaim)
    (hF : b = true → ∀ f ∈ policy, FormOK f) :
    let ys := policy.map look.claim
    each (j, "policy") ys s = .ok () → (k6Msg run base ys).FactB b each bs order s ys s :=
  fun he => k6_factB_ofDec b each bs order look L link piece p run base j "policy" s _ _ ho hb hB _
    (by rw [k6_claims_eq]; rfl) ((policy_run look p L base s _).mpr ⟨g, bh, x, hlt, rfl⟩) he
    (fun hb' => by rw [hcl]; exact k6_dec_forms run base _ (hF hb'))

/-- **logits, by decoding.** -/
theorem k6_fact_logits_ofDec (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "logits")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hlt : lettersAt p L s = .ok (g, bh, x)) (hcl : look.claim = asClaim)
    (hF : b = true → ∀ f ∈ logitForms, FormOK f) :
    let ys := logitForms.map look.claim
    each (j, "logits") ys s = .ok () → (k6Msg run base ys).FactB b each bs order s ys s :=
  fun he => k6_factB_ofDec b each bs order look L link piece p run base j "logits" s _ _ ho hb hB _
    (by rw [k6_claims_eq]; rfl) ((logits_run look p L base s _).mpr ⟨g, bh, x, hlt, rfl⟩) he
    (fun hb' => by rw [hcl]; exact k6_dec_forms run base _ (hF hb'))

/-- **join, by decoding**: one claim, the lookup's `joinF` form. -/
theorem k6_fact_join_ofDec (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl) (L : Seat S)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (F : OnBytes.Model.Fork) (g : _)
    (KF : Array OnBytes.Model.Aff) (xj : _)
    (ho : order[run]? = some (j, "join")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look L link piece p)
    (hF : look.fork s = some F) (hg : look.heard s = some g) (hu : K3.unpaid F g.owedJoin = true)
    (hK : callerKeys p L s = some KF) (hx : First.Look.joinF g KF F [] = some xj)
    (hcl : look.claim = asClaim) (hfit : b = true → FormOK xj.1) :
    each (j, "join") [look.claim xj.1] (look.mark s xj.2.1) = .ok () →
    (k6Msg run base [look.claim xj.1]).FactB b each bs order s [look.claim xj.1]
      (look.mark s xj.2.1) :=
  fun he => k6_factB_ofDec b each bs order look L link piece p run base j "join" s _ _ ho hb hB _
    (by rw [k6_claims_eq]; rfl)
    ((join_run look p L base s _).mpr ⟨F, g, KF, xj, hF, hg, hu, hK, hx, rfl⟩) he
    (fun hb' => by
      rw [hcl]
      exact k6_dec_forms run base [xj.1] (fun f hf => by
        rw [List.mem_singleton] at hf; rw [hf]; exact hfit hb'))

end Hook

/-! ## 6. The token reads, by the digest

The logits claim's vocabulary sum Σ_v AV[v]·eqW(X, v) holds the request's tokens. They enter as one
blob whose handle is the bound claim's (`CutHashI`, hash a parameter); the chunk never holds one cell
per token. With the claim's value carried as the AV pairing (`hAV`), the value is the token path's
sum minus the dense recursion at the placed columns, or the hash collides. -/

section Tokens
open OnBytes FlashVerify.Tables FlashVerify.Tables.Dense FlashVerify.Tables.TokenRead
open FlashVerify.Contract FlashVerify.Contract.Ledger FlashVerify.Lane.Head.K6Dense OnBytes.Slice

theorem k6_tokens_of_digest (H : CutHashI) (tokOf : List (F P) → Array ℕ)
    (etOf : List (F P) → Array E) (c c' : List (F P))
    (hd : BlobFor.cellList.handle H c' = BlobFor.cellList.handle H c)
    (Lp : List ℕ) (s n V T : ℕ) (hn : Lp.getD s 0 = n)
    (hbig : n < 2 ^ (OnBytes.Model.topBit + 1)) (hVn : V ≤ n) (zj z : Array E)
    (wx sR : Cb.Gl.E) (htok : ∀ t, t < T → (tokOf c).getD t 0 < V) (hV : V ≤ 2 ^ z.size)
    (hpos : ∀ v, v < V →
      (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp (OnBytes.Model.topBit + 1) 0).1 s n).getD
        v 0 < 2 ^ zj.size)
    (lv : ℕ) (hl1 : lv ≤ zj.size) (hl2 : lv ≤ z.size) (claimed : Cb.Gl.E)
    (hAV : claimed = ∑ v ∈ Finset.range V,
        (wx * readV (psiBody V T (tokOf c') (etOf c')) v -
          sR * readV (OnBytes.Model.eqTab zj)
            ((OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp (OnBytes.Model.topBit + 1) 0).1
              s n).getD v 0)) * readV (OnBytes.Model.eqTab z) v) :
    claimed = wx * tokenSum tokOf etOf T z c -
        sR * denseRec lv zj.size z.size (colPt zj) (colPt z)
          (fun i => (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp
            (OnBytes.Model.topBit + 1) 0).1 s n).getD i 0) V ∨ H.Collision := by
  subst hAV
  exact logits_of_digest H tokOf etOf c c' hd Lp s n V T hn hbig hVn zj z wx sR htok hV hpos lv hl1 hl2

/-- **The weights claim's value with no premise** (K6-2's `hAV`, closed by K6-1's
`logits_claim`): `weightsClaim`'s factor AV at HD0's placed columns, paired with the column eq
table, is wx0 times the token path's sum minus sR times the dense recursion. -/
theorem k6_tokens_claim (Lp : List ℕ) (s n V T : ℕ) (hn : Lp.getD s 0 = n)
    (hbig : n < 2 ^ (OnBytes.Model.topBit + 1)) (hVn : V ≤ n) (zj z : Array E) (sR wx0 : E)
    (eH : Array E) (hOn : Array Bool) (win : Array ℕ) (hV0 : 0 < V)
    (hwin : ∀ t, t < T → hOn.getD t false = true → win.getD t 0 < V) (hV : V ≤ 2 ^ z.size)
    (hpos : ∀ v, v < V →
      (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp (OnBytes.Model.topBit + 1) 0).1 s n).getD
        v 0 < 2 ^ zj.size)
    (lv : ℕ) (hl1 : lv ≤ zj.size) (hl2 : lv ≤ z.size) :
    readE (dotBody V (avBody V T sR wx0
        ((OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp (OnBytes.Model.topBit + 1) 0).1 s
          n).map fun p => (OnBytes.Model.eqTab zj).getD p zeroE) eH hOn win)
        (OnBytes.Model.eqTab z)) =
      readE wx0 * ∑ t ∈ Finset.range T,
          readV (etM T hOn eH) t * eqW z.size (colPt z) ((tokM T hOn win).getD t 0) -
        readE sR * denseRec lv zj.size z.size (colPt zj) (colPt z)
          (fun i => (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp
            (OnBytes.Model.topBit + 1) 0).1 s n).getD i 0) V :=
  logits_claim Lp s n V T hn hbig hVn zj z sR wx0 eH hOn win hV0 hwin hV hpos lv hl1 hl2

end Tokens

end FlashVerify.Lane.Head.K6Step
