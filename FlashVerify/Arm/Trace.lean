import FlashVerify.Lane.Head.RoundChannel.Spec
import FlashVerify.Transcript.Tie
import OnBytes.TypedOracleCompiler.Run.ChainFrom
import Fmt.ParsedReadLaws
import Fmt.Parsed

/-!
# Arm ties, piece A5a: the lenient trace of one chain from Head's round reader

Upstream's `whole_line` asks, per chain, `StretchFacts O P C K ds rs ros c roots pl`, whose core is
`TraceL (Fmt.HO O) P rs ros c roots` (Run/PageIs.lean). The `ros : List Fmt.RoundOut` are ours to
choose. Here we build them from what Head's round reader (`RoundChannel.readRounds`) reads, and show
the trace at `O = Fmt.oracle`:

* `roundOfDecl d k os`: the reader's round of a declared round (entry, kind, the entry's cut, the
  opens' sources `os`); `RoundFor d r` says `r` is such a round (`roundFor_of_round`: every round
  upstream's `DeclaredRound.round` makes is one).
* `outOf w dr op`: the round as read (message = `messageBytesOf w.1`, values `w.1`, nonce `w.2`,
  drawn `dr`, list `listOf dr.poss`, openings `op`); `outsOf ws vs ops` over a chain.
* `readRounds_append`, `readRounds_append_some`: a run over `ds₁ ++ ds₂` is the two runs chained.
* `OpensL`: the openings clause of `TraceL` alone (a hypothesis: openings are not read by
  `readRounds`).
* **`traceL_of_readRounds`**: from `readRounds lab c ds ws = some (vs, c')`, rounds `rs` for `ds`,
  `P.field = .two`, the round counter staying below `2 ^ 63`, message sizes, the items' ranges
  (`fitsItem`) and `OpensL`: `TraceL`, `passL` and `endOf = ⟨lab, c'.rho, c'.round⟩`, all at
  `Fmt.HO Fmt.oracle`, from the chain `⟨lab, c.rho, c.round⟩`.

Round counting: `queryW` at chain `⟨lab, rho, n⟩` hashes at round `n + 1` and returns a chain with
round `n + 1`; `askOK`/`rowBs` in `TraceL` use `c.round + 1` at chain `c`. Both start from the carry's
`round` (rounds done), so they agree with no shift.
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open FlashVerify.Lane.Head.RoundChannel (readRound readRounds callsOf)
open FlashVerify.Contract (ChainCarry messageBytesOf roundViewOf)
open FlashVerify.Transcript.Tie (CallDom query_step rowBs_oracle nextOf_oracle)
open VerifiableInference.Desc (itemOf)
open _root_.Run.PQ (nextOf)

/-! ## The reader's rounds and outputs -/

/-- **The reader's round of a declared round** at kind `k`, with the opens' sources `os`. -/
def roundOfDecl (d : Fmt.DeclaredRound) (k : Fmt.Kind) (os : List (Fmt.Shape × Fmt.Src)) :
    Fmt.Round :=
  ⟨d.entry, k, d.items, os⟩

/-- `r` is the reader's round of `d`: kind by `d`'s name, `d`'s entry, `d`'s cut (opens free). -/
def RoundFor (d : Fmt.DeclaredRound) (r : Fmt.Round) : Prop :=
  Fmt.kindOf d.entry.name = some r.kind ∧ r.entry = d.entry ∧ r.items = d.items

theorem roundFor_roundOfDecl (d : Fmt.DeclaredRound) (k : Fmt.Kind)
    (os : List (Fmt.Shape × Fmt.Src)) (hk : Fmt.kindOf d.entry.name = some k) :
    RoundFor d (roundOfDecl d k os) :=
  ⟨hk, rfl, rfl⟩

/-- Upstream's `DeclaredRound.round` (Fmt/Parsed.lean) makes a `roundOfDecl`. -/
theorem roundFor_of_round (earlier : List (List ByteArray × ByteArray)) (d : Fmt.DeclaredRound)
    (r : Fmt.Round) (h : d.round earlier = some r) :
    ∃ k os, Fmt.kindOf d.entry.name = some k ∧ r = roundOfDecl d k os := by
  unfold Fmt.DeclaredRound.round at h
  cases hk : Fmt.kindOf d.entry.name with
  | none => rw [hk] at h; simp at h
  | some k =>
    rw [hk] at h
    simp only [Option.bind_some] at h
    cases ho : d.opens.mapM (fun (o : Fmt.Shape × Fmt.TreeSource) =>
        (o.2.src earlier).map fun s => (o.1, s)) with
    | none => rw [ho] at h; simp at h
    | some os =>
      rw [ho] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨k, os, rfl, h.symm⟩

/-- **One round as read**: message `messageBytesOf w.1`, values `w.1`, nonce `w.2`, drawn `dr`,
list `listOf dr.poss`, openings `op`. -/
def outOf (w : List Fmt.ItemValue × ℕ) (dr : Fmt.Drawn)
    (op : List (Fmt.Shape × List ℕ × Fmt.OpenOut)) : Fmt.RoundOut :=
  ⟨messageBytesOf w.1, w.1, w.2, dr, Fmt.listOf dr.poss, op⟩

/-- The rounds as read over a chain: items and nonces `ws`, the reader's views `vs` (their drawn
values), the openings `ops`. -/
def outsOf : List (List Fmt.ItemValue × ℕ) → List Fmt.RoundView →
    List (List (Fmt.Shape × List ℕ × Fmt.OpenOut)) → List Fmt.RoundOut
  | w :: ws, v :: vs, op :: ops => outOf w v.drawn op :: outsOf ws vs ops
  | _, _, _ => []

/-- **The openings clause of `TraceL`**, alone, along the roots sent. -/
def OpensL (P : Fmt.Plan) : List Fmt.Round → List Fmt.RoundOut → Array ByteArray → Prop
  | r :: rs, ro :: ros, roots =>
    List.Forall₂ (_root_.Run.PQ.OpenFacts P (roots ++ (Fmt.rootsOf ro.vals).toArray) ro.drawn.poss)
        r.opens ro.opens ∧
      OpensL P rs ros (roots ++ (Fmt.rootsOf ro.vals).toArray)
  | _, _, _ => True

/-! ## `readRound` / `readRounds` taken apart -/

/-- The carry after a round (as `readRound` makes it). -/
def carryAfter (c : ChainCarry) (ch : Fmt.Chain) (vals : List Fmt.ItemValue) : ChainCarry :=
  { c with rho := ch.rho, round := ch.round, roots := c.roots ++ FlashVerify.Lane.Head.RoundChannel.rootsOf vals }

theorem readRound_some (lab : ℕ) (c : ChainCarry) (d : Fmt.DeclaredRound)
    (w : List Fmt.ItemValue × ℕ) (v : Fmt.RoundView) (c1 : ChainCarry)
    (h : readRound lab c d w = some (v, c1)) :
    ∃ k ch blocks, Fmt.kindOf d.entry.name = some k ∧ w.1.map itemOf = d.items ∧
      Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, c.rho, c.round⟩ (messageBytesOf w.1) k
        d.entry.work w.2 (callsOf d k) = some (ch, blocks) ∧
      v = roundViewOf w.1 (Fmt.drawRound .two d.entry k (Fmt.rowOf blocks)) ∧
      c1 = carryAfter c ch w.1 := by
  unfold readRound at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · rename_i hi
      split at h
      · cases h
      · rename_i ch blocks hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨k, ch, blocks, hk, hi, hq, h.1.symm, h.2.symm⟩
    · cases h

theorem readRounds_cons_some (lab : ℕ) (c c' : ChainCarry) (d : Fmt.DeclaredRound)
    (ds : List Fmt.DeclaredRound) (w : List Fmt.ItemValue × ℕ) (ws : List (List Fmt.ItemValue × ℕ))
    (vs : List Fmt.RoundView) (h : readRounds lab c (d :: ds) (w :: ws) = some (vs, c')) :
    ∃ v c1 vs', readRound lab c d w = some (v, c1) ∧ readRounds lab c1 ds ws = some (vs', c') ∧
      vs = v :: vs' := by
  simp only [readRounds] at h
  cases h1 : readRound lab c d w with
  | none => rw [h1] at h; simp at h
  | some x =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : readRounds lab x.2 ds ws with
    | none => rw [h2] at h; simp at h
    | some y =>
      rw [h2] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨x.1, x.2, y.1, rfl, by rw [h2, ← h.2], h.1.symm⟩

/-- The lengths of a successful run. -/
theorem readRounds_length (lab : ℕ) : ∀ (c c' : ChainCarry) (ds : List Fmt.DeclaredRound)
    (ws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView),
    readRounds lab c ds ws = some (vs, c') → ws.length = ds.length ∧ vs.length = ds.length
  | c, c', [], [], vs, h => by
    simp only [readRounds, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨rfl, rfl⟩
  | c, c', d :: ds, w :: ws, vs, h => by
    obtain ⟨v, c1, vs', -, h2, rfl⟩ := readRounds_cons_some lab c c' d ds w ws vs h
    obtain ⟨e1, e2⟩ := readRounds_length lab c1 c' ds ws vs' h2
    exact ⟨by simp [e1], by simp [e2]⟩
  | _, _, [], _ :: _, _, h => by simp [readRounds] at h
  | _, _, _ :: _, [], _, h => by simp [readRounds] at h

/-! ## 2. Runs chain -/

/-- **A run over `ds₁ ++ ds₂` is the two runs chained.** -/
theorem readRounds_append (lab : ℕ) : ∀ (c : ChainCarry) (ds₁ ds₂ : List Fmt.DeclaredRound)
    (ws₁ ws₂ : List (List Fmt.ItemValue × ℕ)), ws₁.length = ds₁.length →
    readRounds lab c (ds₁ ++ ds₂) (ws₁ ++ ws₂) =
      (readRounds lab c ds₁ ws₁).bind fun x =>
        (readRounds lab x.2 ds₂ ws₂).map fun y => (x.1 ++ y.1, y.2)
  | c, [], ds₂, [], ws₂, _ => by
    simp only [List.nil_append, readRounds, Option.bind_some, List.nil_append]
    cases readRounds lab c ds₂ ws₂ <;> rfl
  | c, d :: ds₁, ds₂, w :: ws₁, ws₂, hl => by
    have ih := fun c' => readRounds_append lab c' ds₁ ds₂ ws₁ ws₂ (by simpa using hl)
    simp only [List.cons_append, readRounds, ih]
    cases readRound lab c d w with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases readRounds lab x.2 ds₁ ws₁ with
      | none => rfl
      | some y =>
        simp only [Option.bind_some, Option.map_some]
        cases readRounds lab y.2 ds₂ ws₂ <;> simp
  | _, [], _, _ :: _, _, hl => by simp at hl
  | _, _ :: _, _, [], _, hl => by simp at hl

/-- The chained form, for a successful run. -/
theorem readRounds_append_some (lab : ℕ) (c c'' : ChainCarry) (ds₁ ds₂ : List Fmt.DeclaredRound)
    (ws₁ ws₂ : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView)
    (hl : ws₁.length = ds₁.length) :
    readRounds lab c (ds₁ ++ ds₂) (ws₁ ++ ws₂) = some (vs, c'') ↔
      ∃ vs₁ c' vs₂, readRounds lab c ds₁ ws₁ = some (vs₁, c') ∧
        readRounds lab c' ds₂ ws₂ = some (vs₂, c'') ∧ vs = vs₁ ++ vs₂ := by
  rw [readRounds_append lab c ds₁ ds₂ ws₁ ws₂ hl]
  constructor
  · intro h
    cases h1 : readRounds lab c ds₁ ws₁ with
    | none => rw [h1] at h; simp at h
    | some x =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : readRounds lab x.2 ds₂ ws₂ with
      | none => rw [h2] at h; simp at h
      | some y =>
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨x.1, x.2, y.1, rfl, by rw [h2, ← h.2], h.1.symm⟩
  · rintro ⟨vs₁, c', vs₂, h1, h2, rfl⟩
    rw [h1]
    simp only [Option.bind_some]
    rw [h2]
    rfl

/-! ## 3. The trace -/

theorem askOK_of_queryW (c : Fmt.Chain) (msg : ByteArray) (k : Fmt.Kind) (work nonce K : ℕ)
    (ch : Fmt.Chain) (blocks : Array ByteArray)
    (h : Fmt.Chain.queryW (m := Id) Fmt.formatHash c msg k work nonce K = some (ch, blocks)) :
    Fmt.askOK c.label c.rho (c.round + 1) msg k work nonce = true := by
  unfold Fmt.Chain.queryW at h
  split at h
  · assumption
  · simp at h

theorem whole_items (f : Fmt.Fld) (l : List Fmt.ItemValue)
    (hf : ∀ v ∈ l, v.fitsItem f (itemOf v) = true) :
    Fmt.whole (Fmt.readItems f (l.map itemOf)) (messageBytesOf l) = some l := by
  have key : ∀ m : List Fmt.ItemValue, (∀ v ∈ m, v.fitsItem f (itemOf v) = true) →
      ∀ y ∈ m.zip (m.map itemOf), y.1.fitsItem f y.2 = true := by
    intro m
    induction m with
    | nil => intro _ y hy; simp at hy
    | cons x m ih =>
      intro hm y hy
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hm x List.mem_cons_self
      · exact ih (fun v hv => hm v (List.mem_cons_of_mem _ hv)) y hy
  exact Fmt.whole_of_undoes (Fmt.undoes_items f (l.map itemOf)) l
    ⟨by simp, key l hf⟩

/-- **The lenient trace of one chain from Head's round reader.** -/
theorem traceL_of_readRounds (P : Fmt.Plan) (hP : P.field = .two) (lab : ℕ) :
    ∀ (c c' : ChainCarry) (ds : List Fmt.DeclaredRound) (ws : List (List Fmt.ItemValue × ℕ))
      (vs : List Fmt.RoundView) (rs : List Fmt.Round)
      (ops : List (List (Fmt.Shape × List ℕ × Fmt.OpenOut))) (roots : Array ByteArray),
    readRounds lab c ds ws = some (vs, c') →
    List.Forall₂ RoundFor ds rs →
    ops.length = ds.length →
    c.round + ds.length < 2 ^ 63 →
    (∀ w ∈ ws, (messageBytesOf w.1).size + 16 ≤ 2 ^ 32 - 144) →
    (∀ w ∈ ws, ∀ v ∈ w.1, v.fitsItem P.field (itemOf v) = true) →
    OpensL P rs (outsOf ws vs ops) roots →
    _root_.Run.PQ.TraceL (Fmt.HO Fmt.oracle) P rs (outsOf ws vs ops) ⟨lab, c.rho, c.round⟩ roots ∧
      _root_.Run.PQ.passL (Fmt.HO Fmt.oracle) rs (outsOf ws vs ops) ⟨lab, c.rho, c.round⟩ = true ∧
      TypedOracleCompiler.Run.PQ.endOf (Fmt.HO Fmt.oracle) rs (outsOf ws vs ops)
        ⟨lab, c.rho, c.round⟩ = ⟨lab, c'.rho, c'.round⟩
  | c, c', [], [], vs, rs, ops, roots, h, hr, _, _, _, _, _ => by
    simp only [readRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hr
    exact ⟨trivial, rfl, rfl⟩
  | c, c', d :: ds, w :: ws, vs, rs, ops, roots, h, hr, hops, hround, hmsg, hfit, hop => by
    obtain ⟨v, c1, vs', h1, h2, rfl⟩ := readRounds_cons_some lab c c' d ds w ws vs h
    obtain ⟨k, ch, blocks, hk, hi, hq, rfl, hc1⟩ := readRound_some lab c d w v c1 h1
    obtain ⟨⟨e, k', its, os⟩, rs', ⟨hk', he, his⟩, hrs, rfl⟩ :
        ∃ r rs', RoundFor d r ∧ List.Forall₂ RoundFor ds rs' ∧ rs = r :: rs' := by
      cases hr with
      | cons a b => exact ⟨_, _, a, b, rfl⟩
    obtain ⟨op, ops', rfl⟩ : ∃ op ops', ops = op :: ops' := by
      cases ops with
      | nil => simp at hops
      | cons op ops' => exact ⟨op, ops', rfl⟩
    simp only at he his hk'
    subst he his
    rw [hk] at hk'
    cases hk'
    -- the round and its output
    set C0 : Fmt.Chain := ⟨lab, c.rho, c.round⟩ with hC0
    set r : Fmt.Round := ⟨d.entry, k, d.items, os⟩ with hr0
    set ro : Fmt.RoundOut :=
      outOf w (roundViewOf w.1 (Fmt.drawRound .two d.entry k (Fmt.rowOf blocks))).drawn op with hro
    have hq' : Fmt.Chain.queryW (m := Id) Fmt.formatHash C0 ro.msg r.kind r.entry.work ro.nonce
        ((Fmt.wordsAtMost r.entry r.kind + 3) / 4) = some (ch, blocks) := hq
    have hask := askOK_of_queryW _ _ _ _ _ _ _ _ hq'
    have hd : CallDom C0.label C0.rho (C0.round + 1) ro.msg := by
      simp only [Fmt.askOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hask
      refine ⟨hask.1.1.1.1.1.1.1, ?_, hmsg w List.mem_cons_self, hask.1.1.1.1.1.1.2⟩
      simp only [List.length_cons] at hround
      show c.round + 1 < 2 ^ 63
      omega
    obtain ⟨hn, hm, hp⟩ := query_step C0 r ro ch blocks hq'
    have hnext : nextOf (Fmt.HO Fmt.oracle) C0 r ro = ⟨lab, c1.rho, c1.round⟩ := by
      rw [nextOf_oracle C0 r ro hd, hn, hc1]
      have hl : ch.label = lab := by rw [← hn]; rfl
      cases ch
      simp only at hl
      rw [hl]
      rfl
    have hround' : ch.round = c.round + 1 := by rw [← hn]; rfl
    obtain ⟨hop1, hop2⟩ := hop
    have ih := traceL_of_readRounds P hP lab _ c' ds ws vs' rs' ops'
      (roots ++ (Fmt.rootsOf ro.vals).toArray) h2 hrs (by simpa using hops)
      (by simp only [List.length_cons] at hround; rw [hc1]; show ch.round + ds.length < 2 ^ 63; omega)
      (fun w' hw' => hmsg w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' => hfit w' (List.mem_cons_of_mem _ hw')) hop2
    rw [← hnext] at ih
    obtain ⟨t1, t2, t3⟩ := ih
    have hrow := rowBs_oracle C0 r ro hd
    refine ⟨⟨hask, ?_, ?_, rfl, hop1, t1⟩, ?_, t3⟩
    · show Fmt.whole (Fmt.readItems P.field d.items) (messageBytesOf w.1) = some w.1
      rw [← hi]
      exact whole_items P.field w.1 (hfit w List.mem_cons_self)
    · show Fmt.drawRound .two d.entry k (Fmt.rowOf blocks) = _
      rw [hrow, hm, hP]
    · show (Fmt.passesA r.entry.work (_root_.Run.PQ.rowBs (Fmt.HO Fmt.oracle) C0 r ro) &&
        _root_.Run.PQ.passL (Fmt.HO Fmt.oracle) rs' (outsOf ws vs' ops')
          (nextOf (Fmt.HO Fmt.oracle) C0 r ro)) = true
      rw [hrow, hp, t2]
      rfl
  | _, _, [], _ :: _, _, _, _, _, h, _, _, _, _, _, _ => by simp [readRounds] at h
  | _, _, _ :: _, [], _, _, _, _, h, _, _, _, _, _, _ => by simp [readRounds] at h

/-- The counter after a run: `c'.round = c.round + ds.length`. -/
theorem readRounds_round (lab : ℕ) : ∀ (c c' : ChainCarry) (ds : List Fmt.DeclaredRound)
    (ws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView),
    readRounds lab c ds ws = some (vs, c') → c'.round = c.round + ds.length
  | c, c', [], [], vs, h => by
    simp only [readRounds, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; rfl
  | c, c', d :: ds, w :: ws, vs, h => by
    obtain ⟨v, c1, vs', h1, h2, rfl⟩ := readRounds_cons_some lab c c' d ds w ws vs h
    obtain ⟨k, ch, blocks, -, -, hq, -, rfl⟩ := readRound_some lab c d w v c1 h1
    rw [readRounds_round lab _ c' ds ws vs' h2]
    unfold Fmt.Chain.queryW at hq
    split at hq
    · change (if Fmt.passesA _ _ then some (_, _) else none) = some (ch, blocks) at hq
      split at hq
      · simp only [Option.some.injEq, Prod.mk.injEq] at hq
        rw [← hq.1]
        simp only [carryAfter, List.length_cons]
        omega
      · simp at hq
    · simp at hq
  | _, _, [], _ :: _, _, h => by simp [readRounds] at h
  | _, _, _ :: _, [], _, h => by simp [readRounds] at h

/-- The two `rootsOf` agree: Head's (`filterMap`) and upstream's (`Fmt.rootsOf`). -/
theorem rootsOf_eq : ∀ l : List Fmt.ItemValue,
    FlashVerify.Lane.Head.RoundChannel.rootsOf l = Fmt.rootsOf l
  | [] => rfl
  | .root d :: l => by
    simp only [FlashVerify.Lane.Head.RoundChannel.rootsOf, List.filterMap_cons, Fmt.rootsOf] at *
    rw [← rootsOf_eq l]; rfl
  | .f _ :: l | .e _ :: l | .word _ :: l | .answer _ :: l => by
    simp only [FlashVerify.Lane.Head.RoundChannel.rootsOf, List.filterMap_cons, Fmt.rootsOf] at *
    rw [← rootsOf_eq l]; rfl

end FlashVerify.Arm
