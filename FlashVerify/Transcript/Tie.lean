import FlashVerify.Transcript.Rounds
import Run.ChainRow
import Run.PageIsChain
import Fmt.Rules23Laws

/-!
# The tie from our chain to the chain that `executableVerifier` runs

`executableVerifier` runs the parsed-form chain with typed oracle functions made from the string
hash `Fmt.oracle` (docs/transcript-design.md). Upstream proves:
* `Run.famB_row`: the typed blocks of a round's chain answer, at the oracle functions that O
  induces, are `Fmt.blockW (Fmt.HO O) …`;
* `Run.PQ.pi_chain`: the compiled chain (`chainP`) at those functions draws what the lenient reader's
  output says (`LaxFacts (Fmt.HO O) S o`, whose rounds are `TraceL`), and passes exactly when
  `passL (Fmt.HO O)` does.

Here, at `O = Fmt.oracle` and on the hash's domain:
* `callW_oracle`, `blockW_oracle`, `fetchW_oracle`: `Fmt.HO Fmt.oracle` is `Fmt.formatHash` at a
  transcript call (via `Fmt.HO_oracle`), so the page's blocks are our `queryW` blocks;
* `famB_oracle`: upstream's typed blocks at `Fmt.oracle` are `Fmt.blockW Fmt.formatHash …`;
* `query_step`: one `Chain.queryW Fmt.formatHash` that returns `some (c', vb)` is the lenient
  reader's next chain (`nextOf`) and verifier message (`msgA (rowBs …)`), and its work test passes;
* `tie_rows`: over a list of rounds, if our `chainW` returns `some (cf, vbs)`, the lenient reader's
  rows at `Fmt.HO Fmt.oracle` are `vbs`, its last chain is `cf`, and `passL` holds;
* `tie_draws`: so, under `TraceL`, the reader's draws (which `pi_chain` gives the compiled chain)
  are `drawRound` of our verifier blocks.
* `compiled_draws`, `compiled_draws_of_circuit`: with `pi_chain` at `Fmt.oracle`, the compiled chain
  `chainP` succeeds, draws `drawRound` of our (or `Rounds.chainCircuit`'s) verifier blocks, and
  passes its work tests.

Not covered: from `chainP` (the evaluable form of the compiled verifier, `Run.Thin`) to the
executable's `chainBX` (LessWire.lean, no olean; its head says it is `recomputeChain` word for
word). See docs/transcript-design.md.
-/

namespace FlashVerify.Transcript.Tie
open FlashVerify.Transcript.Call FlashVerify.Transcript.Rounds

/-! ## The hash over the realised oracle is `formatHash` at a transcript call -/

theorem hDom_call (lab i : ℕ) (rho bytes : ByteArray) (hlab : lab < 2 ^ 48) (hi : i < 2 ^ 63)
    (hs : bytes.size ≤ 2 ^ 32 - 144) (hr : rho.size = 32) :
    Fmt.hDom 162 lab i rho bytes = true := by
  simp [Fmt.hDom, Fmt.isNumber, Fmt.numbers, Fmt.treeBound, Fmt.hasTree, Fmt.idxOK, Fmt.hasStart,
    Fmt.leafOK, Fmt.isLeaf, hr]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-- The domain facts of a round's calls: label, round, message size, start size. -/
structure CallDom (lab : ℕ) (rho : ByteArray) (i : ℕ) (msg : ByteArray) : Prop where
  lab : lab < 2 ^ 48
  i : i < 2 ^ 63
  msg : msg.size + 16 ≤ 2 ^ 32 - 144
  rho : rho.size = 32

theorem size_tail (kind : Fmt.Kind) (w nonce j : ℕ) : (Fmt.tail kind w nonce j).size = 16 := by
  simp [Fmt.tail, Fmt.u64n, Fmt.size_u64]

theorem callW_oracle {lab : ℕ} {rho : ByteArray} {i : ℕ} {msg : ByteArray} (hd : CallDom lab rho i msg)
    (kind : Fmt.Kind) (w nonce j : ℕ) :
    Fmt.callW (m := Id) (Fmt.HO Fmt.oracle) lab rho i msg kind w nonce j =
      Fmt.callW (m := Id) Fmt.formatHash lab rho i msg kind w nonce j :=
  Fmt.HO_oracle 162 lab i rho _ (hDom_call lab i rho _ hd.lab hd.i
    (by rw [ByteArray.size_append, size_tail]; exact hd.msg) hd.rho)

theorem blockW_oracle {lab : ℕ} {rho : ByteArray} {i : ℕ} {msg : ByteArray}
    (hd : CallDom lab rho i msg) (kind : Fmt.Kind) (w nonce b : ℕ) :
    Fmt.blockW (Fmt.HO Fmt.oracle) lab rho i msg kind w nonce b =
      Fmt.blockW Fmt.formatHash lab rho i msg kind w nonce b := by
  unfold Fmt.blockW
  rw [callW_oracle hd]

theorem fetchW_oracle {lab : ℕ} {rho : ByteArray} {i : ℕ} {msg : ByteArray}
    (hd : CallDom lab rho i msg) (kind : Fmt.Kind) (w nonce n : ℕ) :
    Fmt.fetchW (m := Id) (Fmt.HO Fmt.oracle) lab rho i msg kind w nonce n =
      Fmt.fetchW (m := Id) Fmt.formatHash lab rho i msg kind w nonce n := by
  have s1 := Fmt.size_fetchW (Fmt.HO Fmt.oracle) lab rho i msg kind w nonce n
  have s2 := Fmt.size_fetchW Fmt.formatHash lab rho i msg kind w nonce n
  apply Array.ext (by rw [s1, s2])
  intro k h1 h2
  have g1 := Fmt.fetchW_getD (Fmt.HO Fmt.oracle) lab rho i msg kind w nonce n k (by rwa [s1] at h1)
  have g2 := Fmt.fetchW_getD Fmt.formatHash lab rho i msg kind w nonce n k (by rwa [s2] at h2)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at g1
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some] at g2
  rw [g1, g2, blockW_oracle hd]

/-! ## Upstream's typed blocks at `Fmt.oracle` -/

section Typed
open Compile Compile.Batch Iop Rom Run

variable {I X : Type} (Lf : Unit → BatchProtocol I X) {tg : Tag}

/-- **The parsed-form chain's typed answer at `Fmt.oracle`** is the page's block at
`Fmt.formatHash`, i.e. our `queryW` block. -/
theorem famB_oracle (D : PageD (Lf ()) tg) (K : ℕ) (i : ℕ) (ρ : List Bool) (rt : Option (Dig 256))
    (pl : PlainPart (shapeOf (Lf ()) tg) (annOf (Lf ()) tg))
    (kind : Fmt.Kind) (hk : kind.num = D.kind (i + 1)) (j : Fin (K + 1))
    (hd : CallDom D.label (bitsToBytes ρ) (i + 1) (D.msg (i + 1) (rt.map digToBytes) pl)) :
    (famB Lf Fmt.oracle D K (.fb tg) (⟨i + 1, .f2 none ρ, rt, pl⟩ : FbIn 256 (Lf ()) tg)).getD
        j.val ByteArray.empty =
      Fmt.blockW Fmt.formatHash D.label (bitsToBytes ρ) (i + 1)
        (D.msg (i + 1) (rt.map digToBytes) pl) kind (D.work (i + 1))
        (D.nonce (i + 1) pl) (blockNo (D.work (i + 1)) K j) := by
  rw [famB_row Lf Fmt.oracle Fmt.size_oracle D K i ρ rt pl kind hk j, blockW_oracle hd]

end Typed

/-! ## One round, and the lenient reader's rows -/

section Rows
open Run.PQ

/-- **One query is the lenient reader's round**: if `Chain.queryW Fmt.formatHash` returns
`some (c', vb)` for a round with the reader's `K`, then `c'` is the reader's next chain, `vb` its
verifier message, and the work test passes. -/
theorem query_step (c : Fmt.Chain) (r : Fmt.Round) (ro : Fmt.RoundOut) (c' : Fmt.Chain)
    (vb : Array ByteArray)
    (h : Fmt.Chain.queryW (m := Id) Fmt.formatHash c ro.msg r.kind r.entry.work ro.nonce
      ((Fmt.wordsAtMost r.entry r.kind + 3) / 4) = some (c', vb)) :
    nextOf Fmt.formatHash c r ro = c' ∧ Fmt.msgA r.entry.work (rowBs Fmt.formatHash c r ro) = vb ∧
      Fmt.passesA r.entry.work (rowBs Fmt.formatHash c r ro) = true := by
  unfold Fmt.Chain.queryW at h
  split at h
  · change (if Fmt.passesA r.entry.work (rowBs Fmt.formatHash c r ro) then
        some (⟨c.label, Fmt.nextA r.entry.work (rowBs Fmt.formatHash c r ro), c.round + 1⟩,
          Fmt.msgA r.entry.work (rowBs Fmt.formatHash c r ro)) else none) = some (c', vb) at h
    split at h
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨h1, h2, hp⟩
    · simp at h
  · simp at h

theorem rowBs_oracle (c : Fmt.Chain) (r : Fmt.Round) (ro : Fmt.RoundOut)
    (hd : CallDom c.label c.rho (c.round + 1) ro.msg) :
    rowBs (Fmt.HO Fmt.oracle) c r ro = rowBs Fmt.formatHash c r ro := by
  unfold rowBs
  exact fetchW_oracle hd _ _ _ _

theorem nextOf_oracle (c : Fmt.Chain) (r : Fmt.Round) (ro : Fmt.RoundOut)
    (hd : CallDom c.label c.rho (c.round + 1) ro.msg) :
    nextOf (Fmt.HO Fmt.oracle) c r ro = nextOf Fmt.formatHash c r ro := by
  unfold nextOf
  rw [rowBs_oracle c r ro hd]

/-- The rounds as our chain takes them: the reader's message and nonce, the round's `K`. -/
def roundsOf : List Fmt.Round → List Fmt.RoundOut → List RoundIn
  | r :: rs, ro :: ros =>
    ⟨ro.msg, r.kind, r.entry.work, ro.nonce, (Fmt.wordsAtMost r.entry r.kind + 3) / 4⟩ ::
      roundsOf rs ros
  | _, _ => []

/-- The lenient reader's verifier messages and last chain. -/
def rowsL (h : Run.HId) : List Fmt.Round → List Fmt.RoundOut → Fmt.Chain →
    List (Array ByteArray) × Fmt.Chain
  | r :: rs, ro :: ros, c =>
    let x := rowsL h rs ros (nextOf h c r ro)
    (Fmt.msgA r.entry.work (rowBs h c r ro) :: x.1, x.2)
  | _, _, c => ([], c)

/-- Every round's calls are on the hash's domain (along the chain). -/
def DomL : List Fmt.Round → List Fmt.RoundOut → Fmt.Chain → Prop
  | r :: rs, ro :: ros, c =>
    CallDom c.label c.rho (c.round + 1) ro.msg ∧ DomL rs ros (nextOf Fmt.formatHash c r ro)
  | _, _, _ => True

theorem chainW_some_cons (c : Fmt.Chain) (x : RoundIn) (xs : List RoundIn) (cf : Fmt.Chain)
    (vbs : List (Array ByteArray)) (h : chainW c (x :: xs) = some (cf, vbs)) :
    ∃ c' vb vbs', Fmt.Chain.queryW (m := Id) Fmt.formatHash c x.msg x.kind x.w x.nonce x.K =
      some (c', vb) ∧ chainW c' xs = some (cf, vbs') ∧ vbs = vb :: vbs' := by
  simp only [chainW] at h
  split at h
  · simp at h
  · rename_i c' vb hq
    cases hr : chainW c' xs with
    | none => rw [hr] at h; simp at h
    | some y =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨c', vb, y.2, hq, by rw [← h1, hr], h2.symm⟩

/-- **The tie, over a list of rounds**: if our chain over the reader's rounds returns
`some (cf, vbs)`, then the lenient reader's rows at `Fmt.HO Fmt.oracle` are `vbs`, its last chain is
`cf`, and every round's work test passes (`passL`). -/
theorem tie_rows : ∀ (rs : List Fmt.Round) (ros : List Fmt.RoundOut) (c cf : Fmt.Chain)
    (vbs : List (Array ByteArray)), rs.length = ros.length → DomL rs ros c →
    chainW c (roundsOf rs ros) = some (cf, vbs) →
    rowsL (Fmt.HO Fmt.oracle) rs ros c = (vbs, cf) ∧ passL (Fmt.HO Fmt.oracle) rs ros c = true
  | [], [], c, cf, vbs, _, _, h => by
    simp only [roundsOf, chainW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | r :: rs, ro :: ros, c, cf, vbs, hl, ⟨hd, hD⟩, h => by
    simp only [roundsOf] at h
    obtain ⟨c', vb, vbs', hq, hc, rfl⟩ := chainW_some_cons _ _ _ _ _ h
    obtain ⟨hn, hm, hp⟩ := query_step c r ro c' vb hq
    rw [← hn] at hc
    have ih := tie_rows rs ros _ cf vbs' (by simpa using hl) hD hc
    rw [← nextOf_oracle c r ro hd] at ih
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [rowsL, ih1, rowBs_oracle c r ro hd, hm]
    · simp only [passL, rowBs_oracle c r ro hd, hp, ih2, Bool.and_self]
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl

/-- **The draws**: under the reader's facts on its rounds (`TraceL`, part of `LaxFacts`), each
round's draw is `Fmt.drawRound` of the row of our verifier message. -/
theorem tie_draws (P : Fmt.Plan) : ∀ (rs : List Fmt.Round) (ros : List Fmt.RoundOut)
    (c : Fmt.Chain) (roots : Array ByteArray),
    TraceL (Fmt.HO Fmt.oracle) P rs ros c roots →
    ros.map (·.drawn) = List.zipWith (fun r vb => Fmt.drawRound P.field r.entry r.kind (Fmt.rowOf vb))
      rs (rowsL (Fmt.HO Fmt.oracle) rs ros c).1
  | [], [], _, _, _ => rfl
  | r :: rs, ro :: ros, c, roots, ⟨_, _, hdr, _, _, ht⟩ => by
    simp only [List.map_cons, rowsL, List.zipWith_cons_cons]
    rw [hdr, tie_draws P rs ros _ _ ht]
  | [], _ :: _, _, _, h => by simp [TraceL] at h
  | _ :: _, [], _, _, h => by simp [TraceL] at h

end Rows

/-! ## With `pi_chain`: the compiled chain draws from our verifier messages -/

section Compiled
open Rom Iop Compile Compile.Batch Run.Twin Run.Thin Run.PQ

/-- **The compiled chain at `Fmt.oracle` draws `Fmt.drawRound` of our verifier messages.** Under
`pi_chain`'s hypotheses (at `O = Fmt.oracle`), if our chain over the reader's rounds, from the
reader's first value, returns `some (cf, vbs)` (as `Rounds.chainCircuit`'s spec says of its output
words), then the compiled chain `chainP` succeeds, its draws are `drawRound` of the rows of `vbs`,
and its work tests pass. -/
theorem compiled_draws (S : Fmt.Spec) (C : CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (dec : View → Bool) (hok : ok S = true) (hkit : KitFits S.plan.field C K chal)
    (hroom : ∀ r ∈ S.rounds, Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K)
    (o : Fmt.ChainOut) (run : ByteArray) (pl : Plains (uL C (rds S)))
    (hL : LaxFacts (Fmt.HO Fmt.oracle) S o) (hrun : o.run = some run)
    (hpl : plainsSL C (rds S) o.rounds.toList = some pl)
    (cf : Fmt.Chain) (vbs : List (Array ByteArray))
    (hlen : S.rounds.length = o.rounds.toList.length)
    (hD : DomL S.rounds o.rounds.toList ⟨S.label, o.rho0, 0⟩)
    (hc : chainW ⟨S.label, o.rho0, 0⟩ (roundsOf S.rounds o.rounds.toList) = some (cf, vbs)) :
    ∃ (ρ : Rho (uL C (rds S))) (v : Bits),
      chainP (fun _ => LbS C (rds S) dec) (_root_.Run.famOf Fmt.oracle (PDS S C dec) (K + 1)) id none .onl
          [_root_.Run.bytesToDig o.pd] (some () : Option Unit) (_root_.Run.bytesToBits run) (fun _ => false)
          (SOf C (rds S)) (allLo (SOf C (rds S))) (wqS C K chal (rds S) dec).sh
          (embPS C (rds S) dec) 0 .first ((_root_.Run.rootsB o).map _root_.Run.bytesToDig) ((), pl) =
        some ((default, ρ), ((none, some none), rtSL C (rds S) o.rounds.toList), .loc v) ∧
      drawnSL C (rds S) ρ = List.zipWith
        (fun r vb => Fmt.drawRound S.plan.field r.entry r.kind (Fmt.rowOf vb)) S.rounds vbs ∧
      passSL C (rds S) ρ = true := by
  obtain ⟨ρ, v, h1, h2, h3⟩ := Run.PQ.pi_chain Fmt.oracle Fmt.size_oracle S C K chal dec hok hkit
    hroom o run pl hL hrun hpl
  obtain ⟨hr, hp⟩ := tie_rows _ _ _ _ _ hlen hD hc
  have hd := tie_draws S.plan S.rounds o.rounds.toList _ _ hL.trace
  refine ⟨ρ, v, h1, ?_, ?_⟩
  · rw [h2, hd, hr]
  · rw [h3, hp]


section Circuit
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
  [p_48 : Fact (p > 2^48)]
open FlashVerify.Narrow

omit [Fact p.Prime] p_large_enough p_32 p_48 in
/-- **From `Rounds.chainCircuit`'s spec to the compiled chain.** If the circuit's inputs are the
reader's (start = the reader's first value, the rounds = the reader's rounds with the reader's
`K`), the compiled chain draws `drawRound` of the circuit's verifier blocks (`blocksL rs out`). -/
theorem compiled_draws_of_circuit (S : Fmt.Spec) (C : CK) (K : ℕ)
    (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (dec : View → Bool) (hok : ok S = true)
    (hkit : KitFits S.plan.field C K chal)
    (hroom : ∀ r ∈ S.rounds, Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K)
    (o : Fmt.ChainOut) (run : ByteArray) (pl : Plains (uL C (rds S)))
    (hL : LaxFacts (Fmt.HO Fmt.oracle) S o) (hrun : o.run = some run)
    (hpl : plainsSL C (rds S) o.rounds.toList = some pl)
    (hlen : S.rounds.length = o.rounds.toList.length)
    (hD : DomL S.rounds o.rounds.toList ⟨S.label, o.rho0, 0⟩)
    (rs : List QP) (x : CIn (tot rs) (F p)) (out : Vector (Vector (Word (F p)) 8) (totC rs))
    (hs : ChainSpec S.label rs 0 x out) (hrho : wordsBA (x.rho.toList.map Word.toU) = o.rho0)
    (hr : roundsIn rs x.rest = roundsOf S.rounds o.rounds.toList) :
    ∃ (ρ : Rho (uL C (rds S))) (v : Bits),
      chainP (fun _ => LbS C (rds S) dec) (_root_.Run.famOf Fmt.oracle (PDS S C dec) (K + 1)) id
          none .onl [_root_.Run.bytesToDig o.pd] (some () : Option Unit) (_root_.Run.bytesToBits run)
          (fun _ => false) (SOf C (rds S)) (allLo (SOf C (rds S))) (wqS C K chal (rds S) dec).sh
          (embPS C (rds S) dec) 0 .first ((_root_.Run.rootsB o).map _root_.Run.bytesToDig) ((), pl) =
        some ((default, ρ), ((none, some none), rtSL C (rds S) o.rounds.toList), .loc v) ∧
      drawnSL C (rds S) ρ = List.zipWith
        (fun r vb => Fmt.drawRound S.plan.field r.entry r.kind (Fmt.rowOf vb)) S.rounds
        (blocksL rs out) ∧
      passSL C (rds S) ρ = true := by
  unfold ChainSpec at hs
  rw [hrho, hr] at hs
  exact compiled_draws S C K chal dec hok hkit hroom o run pl hL hrun hpl _ _ hlen hD hs

end Circuit
end Compiled

/-! ## The chain values are 32 bytes: `DomL` without its size clause -/

section Sizes
open Run.PQ

theorem size_blockW (lab : ℕ) (rho : ByteArray) (i : ℕ) (msg : ByteArray) (kind : Fmt.Kind)
    (w nonce b : ℕ) (hb : b % 2 < 2) :
    (Fmt.blockW Fmt.formatHash lab rho i msg kind w nonce b).size = 32 := by
  unfold Fmt.blockW
  have h64 : (Fmt.callW (m := Id) Fmt.formatHash lab rho i msg kind w nonce (b / 2)).size = 64 := by
    show (Fmt.formatHash 162 lab i rho _).size = 64
    rw [Fmt.size_H]; rfl
  rw [ByteArray.size_extract, h64]
  omega

/-- The next chain value of a round is 32 bytes. -/
theorem size_nextOf (c : Fmt.Chain) (r : Fmt.Round) (ro : Fmt.RoundOut) :
    (nextOf Fmt.formatHash c r ro).rho.size = 32 := by
  unfold nextOf Fmt.nextA rowBs
  have hfb : 1 ≤ Fmt.firstBlock r.entry.work := by unfold Fmt.firstBlock; split <;> omega
  rw [Fmt.fetchW_getD _ _ _ _ _ _ _ _ _ _ (by omega)]
  exact size_blockW _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by norm_num))

/-- The domain facts of a round's calls, but the start's size. -/
structure CallDom0 (lab i : ℕ) (msg : ByteArray) : Prop where
  lab : lab < 2 ^ 48
  i : i < 2 ^ 63
  msg : msg.size + 16 ≤ 2 ^ 32 - 144

/-- `DomL` without the chain values' size: label, round index, message sizes. -/
def DomL0 : List Fmt.Round → List Fmt.RoundOut → Fmt.Chain → Prop
  | r :: rs, ro :: ros, c =>
    CallDom0 c.label (c.round + 1) ro.msg ∧ DomL0 rs ros (nextOf Fmt.formatHash c r ro)
  | _, _, _ => True

/-- **The size clause of `DomL` follows** from a 32-byte start. -/
theorem domL_of : ∀ (rs : List Fmt.Round) (ros : List Fmt.RoundOut) (c : Fmt.Chain),
    c.rho.size = 32 → DomL0 rs ros c → DomL rs ros c
  | r :: rs, ro :: ros, c, h0, ⟨⟨hl, hi, hm⟩, hD⟩ =>
    ⟨⟨hl, hi, hm, h0⟩, domL_of rs ros _ (size_nextOf c r ro) hD⟩
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial

end Sizes

end FlashVerify.Transcript.Tie
