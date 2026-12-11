import FlashVerify.Transcript.Query

/-!
# Several rounds of a transcript chain

FlashProve's chain reader (`Fmt.step`, Fmt/Rules8.lean) calls `Chain.queryW Fmt.formatHash` once per
round, each round on the chain the round before returned. `chainW` is that sequence of queries over a
fixed list of rounds (the reading of the messages and the openings left out); see
docs/transcript-design.md for why this is the target.

* `chainW`, `chainW_nil`, `chainW_cons`: the fold.
* `circuit`: two `Query.circuit`s in sequence, round 2's start being round 1's next chain value
  (the four words `nextV`); spec: `chainW` over the two rounds.
* `chainCircuit lab hlab rs r`: any fixed schedule `rs` of rounds; spec `ChainSpec` (`chainW` over
  the schedule), complete under `ChainAss`.
-/

namespace FlashVerify.Transcript.Rounds
open FlashVerify.Narrow FlashVerify.Transcript.Call FlashVerify.Transcript.Query

/-- One round's data as the chain reader passes them to `Chain.queryW`. -/
structure RoundIn where
  msg : ByteArray
  kind : Fmt.Kind
  w : ℕ
  nonce : ℕ
  K : ℕ

/-- **The chain over a fixed list of rounds**: `Chain.queryW` at `Fmt.formatHash`, round after
round; the final chain and each round's verifier blocks. -/
def chainW : Fmt.Chain → List RoundIn → Option (Fmt.Chain × List (Array ByteArray))
  | c, [] => some (c, [])
  | c, r :: rs =>
    match Fmt.Chain.queryW (m := Id) Fmt.formatHash c r.msg r.kind r.w r.nonce r.K with
    | none => none
    | some (c', vb) => (chainW c' rs).map fun x => (x.1, vb :: x.2)

theorem chainW_nil (c : Fmt.Chain) : chainW c [] = some (c, []) := rfl

theorem chainW_cons (c : Fmt.Chain) (msg : ByteArray) (kind : Fmt.Kind) (w nonce K : ℕ)
    (rs : List RoundIn) (c' : Fmt.Chain) (vb : Array ByteArray)
    (h : Fmt.Chain.queryW (m := Id) Fmt.formatHash c msg kind w nonce K = some (c', vb)) :
    chainW c (⟨msg, kind, w, nonce, K⟩ :: rs) = (chainW c' rs).map fun x => (x.1, vb :: x.2) := by
  simp only [chainW]
  rw [h]

/-! ## Two rounds in sequence -/

section Two
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
  [p_48 : Fact (p > 2^48)]
set_option linter.unusedSectionVars false

/-- Where a round's next chain value starts in call 0's eight words (block `firstBlock w - 1`). -/
def nextOff (w : ℕ) : ℕ := 4 * (Fmt.firstBlock w - 1)

theorem nextOff_le (w : ℕ) : nextOff w + 3 < 8 := by
  unfold nextOff Fmt.firstBlock; split <;> omega

/-- A round's next chain value: four words of call 0. -/
def nextV {F : Type} {w K : ℕ} (cs : Vector (Vector (Word F) 8) (calls w K)) : Vector (Word F) 4 :=
  #v[(cs[0]'(NeZero.pos _))[nextOff w]'(by have := nextOff_le w; omega),
    (cs[0]'(NeZero.pos _))[nextOff w + 1]'(by have := nextOff_le w; omega),
    (cs[0]'(NeZero.pos _))[nextOff w + 2]'(by have := nextOff_le w; omega),
    (cs[0]'(NeZero.pos _))[nextOff w + 3]'(nextOff_le w)]

/-- A round's verifier blocks, read from its calls' words (as in `Query.Spec`). -/
def blocksV {m : ℕ} (w K : ℕ) (cs : Vector (Vector (Word (F p)) 8) m) : Array ByteArray :=
  Array.ofFn (n := K) fun k =>
    wordsBA (half (csW cs ((Fmt.firstBlock w + k) / 2)) ((Fmt.firstBlock w + k) % 2))

omit p_large_enough p_32 p_48 in
theorem next_eq {w K : ℕ} (cs : Vector (Vector (Word (F p)) 8) (calls w K)) :
    wordsBA (half (csW cs ((Fmt.firstBlock w - 1) / 2)) ((Fmt.firstBlock w - 1) % 2)) =
      wordsBA ((nextV cs).toList.map Word.toU) := by
  have h0 : (Fmt.firstBlock w - 1) / 2 = 0 := by
    have := firstBlock_le w; omega
  have h1 : (Fmt.firstBlock w - 1) % 2 = Fmt.firstBlock w - 1 := by
    have := firstBlock_le w; omega
  rw [h0, h1, csW_getElem cs 0 (NeZero.pos _), vec8_toList (cs[0]'(NeZero.pos _))]
  unfold nextV nextOff
  have := firstBlock_pos w
  have := firstBlock_le w
  have : Fmt.firstBlock w = 1 ∨ Fmt.firstBlock w = 2 := by omega
  rcases this with h | h <;> simp only [h] <;> rfl

omit p_large_enough p_32 p_48 in
theorem eval_nextV (env : Environment (F p)) {w K : ℕ}
    (cs : ProvableVector (ProvableVector Word 8) (calls w K) (Expression (F p))) :
    (eval env (nextV cs : ProvableVector Word 4 (Expression (F p))) : ProvableVector Word 4 (F p)) =
      nextV (eval env cs : ProvableVector (ProvableVector Word 8) (calls w K) (F p)) := by
  rw [eval_vector]
  unfold nextV
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, getElem_eval_vector]

structure TwoIn (n1 n2 : ℕ) (F : Type) where
  rho : Vector (Word F) 4
  msg1 : Vector (Word F) n1
  nonce1 : Word F
  msg2 : Vector (Word F) n2
  nonce2 : Word F
deriving ProvableStruct

structure TwoOut (w1 K1 w2 K2 : ℕ) (F : Type) where
  o1 : ProvableVector (ProvableVector Word 8) (calls w1 K1) F
  o2 : ProvableVector (ProvableVector Word 8) (calls w2 K2) F
deriving ProvableStruct

/-- The parameters of one round of the schedule, with the facts `Query.circuit` needs. -/
structure QP where
  n : ℕ
  kind : Fmt.Kind
  w : ℕ
  K : ℕ
  hn : 8 * n + 32 < 2 ^ 64
  hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)
  hk : kind ≠ .nothing ∨ w = 0

def main (lab r : ℕ) (hlab : lab < 2 ^ 48) (a b : QP) (x : Var (TwoIn a.n b.n) (F p)) :
    Circuit (F p) (Var (TwoOut a.w a.K b.w b.K) (F p)) := do
  let o1 ← Query.circuit a.n lab r a.kind a.w a.K a.hn a.hw hlab a.hk ⟨x.rho, x.msg1, x.nonce1⟩
  let o2 ← Query.circuit b.n lab (r + 1) b.kind b.w b.K b.hn b.hw hlab b.hk
    ⟨nextV o1, x.msg2, x.nonce2⟩
  return ⟨o1, o2⟩

instance elaborated (lab r : ℕ) (hlab : lab < 2 ^ 48) (a b : QP) :
    ElaboratedCircuit (F p) (TwoIn a.n b.n) (TwoOut a.w a.K b.w b.K) (main lab r hlab a b) := by
  elaborate_circuit

/-- **Two rounds**: FlashProve's chain over them, from `⟨lab, rho, r⟩`, ends in
`⟨lab, next₂, r + 2⟩` with the two rounds' verifier blocks, all read from the output words. -/
@[irreducible] def Spec (lab r : ℕ) (a b : QP) (x : TwoIn a.n b.n (F p))
    (o : TwoOut a.w a.K b.w b.K (F p)) : Prop :=
  chainW ⟨lab, wordsBA (x.rho.toList.map Word.toU), r⟩
      [⟨wordsBA (x.msg1.toList.map Word.toU), a.kind, a.w, x.nonce1.toU.toNat, a.K⟩,
        ⟨wordsBA (x.msg2.toList.map Word.toU), b.kind, b.w, x.nonce2.toU.toNat, b.K⟩] =
    some (⟨lab, wordsBA ((nextV o.o2).toList.map Word.toU), r + 2⟩,
      [blocksV a.w a.K o.o1, blocksV b.w b.K o.o2])

omit p_large_enough p_32 p_48 in
/-- **Two rounds' spec from the two `Query` specs**, round 2 starting at round 1's next value. -/
theorem spec_of (lab r : ℕ) (a b : QP) (x : TwoIn a.n b.n (F p))
    (O1 : ProvableVector (ProvableVector Word 8) (calls a.w a.K) (F p))
    (O2 : ProvableVector (ProvableVector Word 8) (calls b.w b.K) (F p))
    (rho2 : Vector (Word (F p)) 4) (hr : rho2 = nextV O1)
    (S1 : Query.Spec lab r a.kind a.w a.K ⟨x.rho, x.msg1, x.nonce1⟩ O1)
    (S2 : Query.Spec lab (r + 1) b.kind b.w b.K ⟨rho2, x.msg2, x.nonce2⟩ O2) :
    Spec lab r a b x ⟨O1, O2⟩ := by
  subst hr
  unfold Query.Spec at S1 S2
  rw [← next_eq] at S2
  unfold Spec
  rw [chainW_cons _ _ _ _ _ _ _ _ _ S1.1, chainW_cons _ _ _ _ _ _ _ _ _ S2.1, chainW_nil]
  simp only [Option.map_some]
  rw [next_eq]
  rfl

set_option maxHeartbeats 4000000 in
theorem soundness (lab r : ℕ) (hlab : lab < 2 ^ 48) (a b : QP) :
    GeneralFormalCircuit.Soundness (F p) (main lab r hlab a b) (fun _ _ => True)
      (fun x o _ => Spec lab r a b x o) := by
  circuit_proof_start [main, Query.circuit]
  obtain ⟨S1, S2⟩ := h_holds
  exact spec_of lab r a b _ _ _ _ (eval_nextV env _) S1 S2

/-- The honest prover: round 1's inputs pass `Query.Assumptions`, and round 2's do on round 1's
next value (for the outputs round 1's spec allows). -/
def Assumptions (lab r : ℕ) (a b : QP) (x : TwoIn a.n b.n (F p)) : Prop :=
  Query.Assumptions lab r a.kind a.w ⟨x.rho, x.msg1, x.nonce1⟩ ∧
  ∀ O1 : ProvableVector (ProvableVector Word 8) (calls a.w a.K) (F p),
    Query.Spec lab r a.kind a.w a.K ⟨x.rho, x.msg1, x.nonce1⟩ O1 →
    Query.Assumptions lab (r + 1) b.kind b.w ⟨nextV O1, x.msg2, x.nonce2⟩

set_option maxHeartbeats 4000000 in
theorem completeness (lab r : ℕ) (hlab : lab < 2 ^ 48) (a b : QP) :
    GeneralFormalCircuit.Completeness (F p) (main lab r hlab a b)
      (fun x _ _ => Assumptions lab r a b x) (fun x o _ => Spec lab r a b x o) := by
  circuit_proof_start [main, Query.circuit, Assumptions]
  obtain ⟨A1, A2⟩ := h_assumptions
  obtain ⟨E1, E2⟩ := h_env
  have S1 := E1 A1
  have A2' := A2 _ S1
  rw [← eval_nextV] at A2'
  have S2 := E2 A2'
  exact ⟨⟨A1, A2'⟩, spec_of lab r a b _ _ _ _ (eval_nextV env.toEnvironment _) S1 S2⟩

/-- **Two rounds of a transcript chain**: sound for any witness (spec: FlashProve's chain over the
two rounds), complete for an honest prover. -/
def circuit (lab r : ℕ) (hlab : lab < 2 ^ 48) (a b : QP) :
    GeneralFormalCircuit (F p) (TwoIn a.n b.n) (TwoOut a.w a.K b.w b.K) where
  main := main lab r hlab a b
  elaborated := elaborated lab r hlab a b
  Spec x o _ := Spec lab r a b x o
  ProverAssumptions x _ _ := Assumptions lab r a b x
  ProverSpec x o _ := Spec lab r a b x o
  soundness := soundness lab r hlab a b
  completeness := completeness lab r hlab a b

end Two

/-! ## Any number of rounds

The inputs are the start `rho` and one flat vector of words: for each round its message words, then
its nonce word. The output is all calls' words, round after round. `chainP rs r` is built by
recursion on the schedule `rs` (as `EqTable`): a step circuit takes the circuit of the remaining
rounds as a parameter, with the facts that its spec is the chain's (`ChainC`). The step's
`ElaboratedCircuit` is written by hand (`stepElaborated`: constant length, channel lists), as
`elaborate_circuit` with a circuit parameter ran into a kernel timeout.
* `chainCircuit lab hlab rs r`, `chainCircuit_spec` (soundness: the spec is `ChainSpec`),
  `chainCircuit_honest` / `chainCircuit_proverSpec` (completeness under `ChainAss`). -/

section Chain
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
  [p_48 : Fact (p > 2^48)]
set_option linter.unusedSectionVars false

/-- The number of input words of a schedule: each round's message words and its nonce. -/
def tot : List QP → ℕ
  | [] => 0
  | a :: rs => a.n + 1 + tot rs

/-- The number of calls of a schedule. -/
def totC : List QP → ℕ
  | [] => 0
  | a :: rs => calls a.w a.K + totC rs

structure CIn (m : ℕ) (F : Type) where
  rho : Vector (Word F) 4
  rest : Vector (Word F) m
deriving ProvableStruct

/-- The first round's message words. -/
def msgOf {α : Type} {n m : ℕ} (v : Vector α (n + 1 + m)) : Vector α n :=
  Vector.ofFn fun i => v[i.val]'(by omega)

/-- The first round's nonce word. -/
def nonceOf {α : Type} {n m : ℕ} (v : Vector α (n + 1 + m)) : α := v[n]'(by omega)

/-- The words of the remaining rounds. -/
def restOf {α : Type} {n m : ℕ} (v : Vector α (n + 1 + m)) : Vector α m :=
  Vector.ofFn fun i => v[n + 1 + i.val]'(by omega)

/-- The first `k` entries. -/
def fstV {α : Type} {k m : ℕ} (v : Vector α (k + m)) : Vector α k :=
  Vector.ofFn fun i => v[i.val]'(by omega)

/-- The entries after the first `k`. -/
def sndV {α : Type} {k m : ℕ} (v : Vector α (k + m)) : Vector α m :=
  Vector.ofFn fun i => v[k + i.val]'(by omega)

omit [Fact p.Prime] p_large_enough p_32 p_48 in
theorem fstV_append {α : Type} {k m : ℕ} (a : Vector α k) (b : Vector α m) : fstV (a ++ b) = a := by
  ext i hi; simp [fstV]

omit [Fact p.Prime] p_large_enough p_32 p_48 in
theorem sndV_append {α : Type} {k m : ℕ} (a : Vector α k) (b : Vector α m) : sndV (a ++ b) = b := by
  ext i hi; simp [sndV]

/-- The schedule's rounds, read from the input words, as the chain reader passes them. -/
def roundsIn : (rs : List QP) → Vector (Word (F p)) (tot rs) → List RoundIn
  | [], _ => []
  | a :: rs, v => ⟨wordsBA ((msgOf (n := a.n) v).toList.map Word.toU), a.kind, a.w,
      (nonceOf (n := a.n) v).toU.toNat, a.K⟩ :: roundsIn rs (restOf (n := a.n) v)

/-- Each round's verifier blocks, read from the output words. -/
def blocksL : (rs : List QP) → Vector (Vector (Word (F p)) 8) (totC rs) → List (Array ByteArray)
  | [], _ => []
  | a :: rs, o => blocksV a.w a.K (fstV (k := calls a.w a.K) o) :: blocksL rs (sndV o)

/-- The last chain value: `rho` after no round, else the last round's next value. -/
def finalV : (rs : List QP) → Vector (Word (F p)) 4 → Vector (Vector (Word (F p)) 8) (totC rs) →
    Vector (Word (F p)) 4
  | [], rho, _ => rho
  | a :: rs, _, o => finalV rs (nextV (fstV (k := calls a.w a.K) o)) (sndV o)

/-- **The chain's spec**: FlashProve's chain over the schedule, from `⟨lab, rho, r⟩`, ends in
`⟨lab, final, r + |rs|⟩` with each round's verifier blocks, all read from the words. -/
def ChainSpec (lab : ℕ) (rs : List QP) (r : ℕ) (x : CIn (tot rs) (F p))
    (o : Vector (Vector (Word (F p)) 8) (totC rs)) : Prop :=
  chainW ⟨lab, wordsBA (x.rho.toList.map Word.toU), r⟩ (roundsIn rs x.rest) =
    some (⟨lab, wordsBA ((finalV rs x.rho o).toList.map Word.toU), r + rs.length⟩, blocksL rs o)

/-- The honest prover: each round's inputs pass `Query.Assumptions` on the chain value the round
before returned. -/
def ChainAss (lab : ℕ) : (rs : List QP) → (r : ℕ) → CIn (tot rs) (F p) → Prop
  | [], _, _ => True
  | a :: rs, r, x =>
    Query.Assumptions lab r a.kind a.w ⟨x.rho, msgOf (n := a.n) x.rest, nonceOf (n := a.n) x.rest⟩ ∧
    ∀ O1 : ProvableVector (ProvableVector Word 8) (calls a.w a.K) (F p),
      Query.Spec lab r a.kind a.w a.K ⟨x.rho, msgOf (n := a.n) x.rest, nonceOf (n := a.n) x.rest⟩ O1 →
      ChainAss lab rs (r + 1) ⟨nextV O1, restOf (n := a.n) x.rest⟩

omit p_large_enough p_32 p_48 in
/-- **One more round in front.** -/
theorem chainSpec_cons (lab : ℕ) (a : QP) (rs : List QP) (r : ℕ) (x : CIn (tot (a :: rs)) (F p))
    (O1 : ProvableVector (ProvableVector Word 8) (calls a.w a.K) (F p))
    (O2 : Vector (Vector (Word (F p)) 8) (totC rs))
    (S1 : Query.Spec lab r a.kind a.w a.K ⟨x.rho, msgOf (n := a.n) x.rest, nonceOf (n := a.n) x.rest⟩ O1)
    (S2 : ChainSpec lab rs (r + 1) ⟨nextV O1, restOf (n := a.n) x.rest⟩ O2) :
    ChainSpec lab (a :: rs) r x (O1 ++ O2 : Vector (Vector (Word (F p)) 8) (calls a.w a.K + totC rs)) := by
  unfold Query.Spec at S1
  unfold ChainSpec at S2 ⊢
  rw [← next_eq] at S2
  simp only [roundsIn]
  rw [chainW_cons _ _ _ _ _ _ _ _ _ S1.1, S2]
  simp only [Option.map_some, finalV, blocksL, fstV_append, sndV_append, List.length_cons]
  rw [show r + 1 + rs.length = r + (rs.length + 1) by omega]
  rfl

@[reducible] def COut (m : ℕ) := ProvableVector (ProvableVector Word 8) m

omit p_large_enough p_32 p_48 in
theorem eval_msgOf (env : Environment (F p)) {n m : ℕ} (v : Vector (Word (Expression (F p))) (n + 1 + m)) :
    (eval env (msgOf v : ProvableVector Word n (Expression (F p))) : ProvableVector Word n (F p)) =
      msgOf (eval env (v : ProvableVector Word (n + 1 + m) (Expression (F p))) :
        ProvableVector Word (n + 1 + m) (F p)) := by
  rw [eval_vector, eval_vector]
  ext i hi
  simp [msgOf]

omit p_large_enough p_32 p_48 in
theorem eval_restOf (env : Environment (F p)) {n m : ℕ} (v : Vector (Word (Expression (F p))) (n + 1 + m)) :
    (eval env (restOf v : ProvableVector Word m (Expression (F p))) : ProvableVector Word m (F p)) =
      restOf (eval env (v : ProvableVector Word (n + 1 + m) (Expression (F p))) :
        ProvableVector Word (n + 1 + m) (F p)) := by
  rw [eval_vector, eval_vector]
  ext i hi
  simp [restOf]

omit p_large_enough p_32 p_48 in
theorem eval_nonceOf (env : Environment (F p)) {n m : ℕ} (v : Vector (Word (Expression (F p))) (n + 1 + m)) :
    ProvableStruct.eval env (nonceOf v) =
      nonceOf (eval env (v : ProvableVector Word (n + 1 + m) (Expression (F p))) :
        ProvableVector Word (n + 1 + m) (F p)) := by
  unfold nonceOf
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]

/-- Two output vectors one after the other. -/
def appV {E : Type} {k m : ℕ} (a : ProvableVector (ProvableVector Word 8) k E)
    (b : ProvableVector (ProvableVector Word 8) m E) : ProvableVector (ProvableVector Word 8) (k + m) E :=
  a ++ b

omit p_large_enough p_32 p_48 in
theorem eval_appV (env : Environment (F p)) {k m : ℕ}
    (a : ProvableVector (ProvableVector Word 8) k (Expression (F p)))
    (b : ProvableVector (ProvableVector Word 8) m (Expression (F p))) :
    (eval env (appV a b) : ProvableVector (ProvableVector Word 8) (k + m) (F p)) =
      appV (eval env a) (eval env b) := by
  unfold appV
  rw [eval_vector, eval_vector, eval_vector, Vector.map_append]

omit p_large_enough p_32 p_48 in
theorem step_of (lab : ℕ) (a : QP) (rs : List QP) (r : ℕ) (x : CIn (tot (a :: rs)) (F p))
    (msgv : Vector (Word (F p)) a.n) (nonce : Word (F p)) (rho2 : Vector (Word (F p)) 4)
    (restv : Vector (Word (F p)) (tot rs))
    (O1 : ProvableVector (ProvableVector Word 8) (calls a.w a.K) (F p))
    (O2 : Vector (Vector (Word (F p)) 8) (totC rs)) (O : Vector (Vector (Word (F p)) 8) (totC (a :: rs)))
    (hm : msgv = msgOf (n := a.n) (m := tot rs) x.rest) (hn : nonce = nonceOf (n := a.n) (m := tot rs) x.rest)
    (hr : rho2 = nextV O1) (hrest : restv = restOf (n := a.n) (m := tot rs) x.rest)
    (hO : O = appV O1 O2)
    (S1 : Query.Spec lab r a.kind a.w a.K ⟨x.rho, msgv, nonce⟩ O1)
    (S2 : ChainSpec lab rs (r + 1) ⟨rho2, restv⟩ O2) :
    ChainSpec lab (a :: rs) r x O := by
  subst hm hn hr hrest hO
  exact chainSpec_cons lab a rs r x O1 O2 S1 S2


theorem query_localLength (n lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0)
    (x : Var (Call.Inputs n) (F p)) (o : ℕ) :
    ((Query.circuit (p := p) n lab r kind w K hn hw hlab hk) x).localLength o =
      calls w K * (8 + (nf n + 1) * (8 * 2)) + 2 := by
  simp only [circuit_norm, Query.circuit]
  ring

/-- One round in front of the circuit `T` of the remaining rounds. -/
def stepMain (lab r : ℕ) (hlab : lab < 2 ^ 48) (a : QP) (rs : List QP)
    (T : GeneralFormalCircuit (F p) (CIn (tot rs)) (COut (totC rs)))
    (x : Var (CIn (tot (a :: rs))) (F p)) : Circuit (F p) (Var (COut (totC (a :: rs))) (F p)) := do
  let o1 ← Query.circuit a.n lab r a.kind a.w a.K a.hn a.hw hlab a.hk
    ⟨x.rho, msgOf (n := a.n) (m := tot rs) x.rest, nonceOf (n := a.n) (m := tot rs) x.rest⟩
  let o2 ← T ⟨nextV o1, restOf (n := a.n) (m := tot rs) x.rest⟩
  return appV o1 o2

set_option maxHeartbeats 1000000 in
/-- The step's elaboration, by hand: the tail has a constant length `LT`. -/
instance stepElaborated (lab r : ℕ) (hlab : lab < 2 ^ 48) (a : QP) (rs : List QP)
    (T : GeneralFormalCircuit (F p) (CIn (tot rs)) (COut (totC rs))) (LT : ℕ)
    (hTL : ∀ x, T.localLength x = LT) :
    ElaboratedCircuit (F p) (CIn (tot (a :: rs))) (COut (totC (a :: rs)))
      (stepMain lab r hlab a rs T) where
  localLength _ := calls a.w a.K * (8 + (nf a.n + 1) * (8 * 2)) + 2 + LT
  localLength_eq x o := by
    simp only [stepMain, circuit_norm, hTL, Query.circuit]
    ring
  channelsLawful := by
    intro x o
    simp only [stepMain, circuit_norm, seval]
  channelsWithGuarantees :=
    (Query.circuit (p := p) a.n lab r a.kind a.w a.K a.hn a.hw hlab a.hk).channelsWithGuarantees ++
      T.channelsWithGuarantees

set_option maxHeartbeats 4000000 in
theorem step_soundness (lab r : ℕ) (hlab : lab < 2 ^ 48) (a : QP) (rs : List QP)
    (T : GeneralFormalCircuit (F p) (CIn (tot rs)) (COut (totC rs))) (LT : ℕ)
    (hTL : ∀ x, T.localLength x = LT)
    (hTA : ∀ x d, T.Assumptions x d) (hTS : ∀ x o d, T.Spec x o d → ChainSpec lab rs (r + 1) x o) :
    @GeneralFormalCircuit.Soundness _ _ _ _ (F p) _ (stepMain lab r hlab a rs T)
      (stepElaborated lab r hlab a rs T LT hTL) (fun _ _ => True)
      (fun x o _ => ChainSpec lab (a :: rs) r x o) := by
  circuit_proof_start [stepMain, Query.circuit]
  obtain ⟨er, erest⟩ := h_input
  obtain ⟨S1, S2⟩ := h_holds
  have S2' := hTS _ _ _ (S2 (hTA _ _))
  refine ⟨step_of lab a rs r ⟨input_rho, input_rest⟩ _ _ _ _ _ _ _
    (by rw [eval_msgOf]; exact congrArg _ erest) (by rw [eval_nonceOf]; exact congrArg _ erest)
    (eval_nextV env _) (by rw [eval_restOf]; exact congrArg _ erest) (eval_appV env _ _) S1 S2',
    Or.inr (hTA _ _)⟩

set_option maxHeartbeats 4000000 in
theorem step_completeness (lab r : ℕ) (hlab : lab < 2 ^ 48) (a : QP) (rs : List QP)
    (T : GeneralFormalCircuit (F p) (CIn (tot rs)) (COut (totC rs))) (LT : ℕ)
    (hTL : ∀ x, T.localLength x = LT)
    (hTPA : ∀ x d h, ChainAss lab rs (r + 1) x → T.ProverAssumptions x d h)
    (hTPS : ∀ x o h, T.ProverSpec x o h → ChainSpec lab rs (r + 1) x o) :
    @GeneralFormalCircuit.Completeness _ _ _ _ (F p) _ (stepMain lab r hlab a rs T)
      (stepElaborated lab r hlab a rs T LT hTL) (fun x _ _ => ChainAss lab (a :: rs) r x)
      (fun x o _ => ChainSpec lab (a :: rs) r x o) := by
  circuit_proof_start [stepMain, Query.circuit]
  obtain ⟨er, erest⟩ := h_input
  obtain ⟨E1, E2⟩ := h_env
  obtain ⟨A1, A2⟩ := h_assumptions
  have em : eval env.toEnvironment (msgOf input_var_rest) = msgOf (n := a.n) (m := tot rs) input_rest := by
    rw [eval_msgOf]; exact congrArg _ erest
  have en : ProvableStruct.eval env.toEnvironment (nonceOf input_var_rest) =
      nonceOf (n := a.n) (m := tot rs) input_rest := by
    rw [eval_nonceOf]; exact congrArg _ erest
  have erst : eval env.toEnvironment (restOf input_var_rest) =
      restOf (n := a.n) (m := tot rs) input_rest := by
    rw [eval_restOf]; exact congrArg _ erest
  rw [em, en] at E1 ⊢
  have S1 := E1 A1
  have hpa := hTPA _ env.data env.hint (A2 _ S1)
  rw [eval_nextV, erst] at E2 ⊢
  have G := E2 hpa
  exact ⟨⟨A1, hpa⟩, step_of lab a rs r ⟨input_rho, input_rest⟩ _ _ _ _ _ _ _ rfl rfl rfl rfl
    (eval_appV env.toEnvironment _ _) S1 (hTPS _ _ _ G.2)⟩

/-- The step as a circuit, given the circuit of the remaining rounds and its facts. -/
def stepC (lab r : ℕ) (hlab : lab < 2 ^ 48) (a : QP) (rs : List QP)
    (T : GeneralFormalCircuit (F p) (CIn (tot rs)) (COut (totC rs))) (LT : ℕ)
    (hTL : ∀ x, T.localLength x = LT)
    (hTA : ∀ x d, T.Assumptions x d) (hTS : ∀ x o d, T.Spec x o d → ChainSpec lab rs (r + 1) x o)
    (hTPA : ∀ x d h, ChainAss lab rs (r + 1) x → T.ProverAssumptions x d h)
    (hTPS : ∀ x o h, T.ProverSpec x o h → ChainSpec lab rs (r + 1) x o)
    (hR : T.channelsWithRequirements = []) :
    GeneralFormalCircuit (F p) (CIn (tot (a :: rs))) (COut (totC (a :: rs))) where
  main := stepMain lab r hlab a rs T
  elaborated := stepElaborated lab r hlab a rs T LT hTL
  Spec x o _ := ChainSpec lab (a :: rs) r x o
  ProverAssumptions x _ _ := ChainAss lab (a :: rs) r x
  ProverSpec x o _ := ChainSpec lab (a :: rs) r x o
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [stepMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [hR]
  soundness := step_soundness lab r hlab a rs T LT hTL hTA hTS
  completeness := step_completeness lab r hlab a rs T LT hTL hTPA hTPS

/-- No rounds: no cells, the chain stays. -/
def baseMain (_x : Var (CIn 0) (F p)) : Circuit (F p) (Var (COut 0) (F p)) :=
  pure (#v[] : Vector (Vector (Word (Expression (F p))) 8) 0)

instance baseElaborated : ElaboratedCircuit (F p) (CIn 0) (COut 0) baseMain := by
  elaborate_circuit

omit p_large_enough p_32 p_48 in
theorem chainSpec_nil (lab r : ℕ) (x : CIn (tot []) (F p)) (o : Vector (Vector (Word (F p)) 8) (totC [])) :
    ChainSpec lab [] r x o := by
  unfold ChainSpec; rfl

def baseC (lab r : ℕ) : GeneralFormalCircuit (F p) (CIn (tot [])) (COut (totC [])) where
  main := baseMain
  elaborated := baseElaborated
  Spec x o _ := ChainSpec lab [] r x o
  ProverAssumptions x _ _ := ChainAss lab [] r x
  ProverSpec x o _ := ChainSpec lab [] r x o
  soundness := by
    circuit_proof_start [baseMain]
    exact chainSpec_nil lab r _ _
  completeness := by
    circuit_proof_start [baseMain]
    exact chainSpec_nil lab r _ _

/-- A chain circuit for a schedule, with the facts the step needs. -/
structure ChainC (lab : ℕ) (rs : List QP) (r : ℕ) where
  c : GeneralFormalCircuit (F p) (CIn (tot rs)) (COut (totC rs))
  L : ℕ
  hL : ∀ x, c.localLength x = L
  hA : ∀ x d, c.Assumptions x d
  hS : ∀ x o d, c.Spec x o d → ChainSpec lab rs r x o
  hPA : ∀ x d h, ChainAss lab rs r x → c.ProverAssumptions x d h
  hPS : ∀ x o h, c.ProverSpec x o h → ChainSpec lab rs r x o
  hR : c.channelsWithRequirements = []

/-- **The chain circuit for any fixed schedule of rounds**, by recursion on the schedule. -/
def chainP (lab : ℕ) (hlab : lab < 2 ^ 48) : (rs : List QP) → (r : ℕ) → ChainC (p := p) lab rs r
  | [], r => ⟨baseC lab r, 0, fun _ => rfl, fun _ _ => trivial, fun _ _ _ h => h,
      fun _ _ _ h => h, fun _ _ _ h => h, rfl⟩
  | a :: rs, r =>
    let t := chainP lab hlab rs (r + 1)
    ⟨stepC lab r hlab a rs t.c t.L t.hL t.hA t.hS t.hPA t.hPS t.hR,
      calls a.w a.K * (8 + (nf a.n + 1) * (8 * 2)) + 2 + t.L, fun _ => rfl, fun _ _ => trivial,
      fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, rfl⟩

/-- The chain circuit. -/
def chainCircuit (lab : ℕ) (hlab : lab < 2 ^ 48) (rs : List QP) (r : ℕ) :
    GeneralFormalCircuit (F p) (CIn (tot rs)) (COut (totC rs)) :=
  (chainP lab hlab rs r).c

/-- **Soundness**: for any fixed schedule, the circuit's spec is FlashProve's chain over it. -/
theorem chainCircuit_spec (lab : ℕ) (hlab : lab < 2 ^ 48) (rs : List QP) (r : ℕ)
    {x : CIn (tot rs) (F p)} {o : COut (totC rs) (F p)} {d : ProverData (F p)}
    (h : (chainCircuit lab hlab rs r).Spec x o d) : ChainSpec lab rs r x o :=
  (chainP lab hlab rs r).hS x o d h

/-- **Completeness**: the honest prover's assumptions are `ChainAss`, and its outputs satisfy the
chain's spec. -/
theorem chainCircuit_honest (lab : ℕ) (hlab : lab < 2 ^ 48) (rs : List QP) (r : ℕ)
    {x : CIn (tot rs) (F p)} {d : ProverData (F p)} {hh : ProverHint (F p)}
    (h : ChainAss lab rs r x) : (chainCircuit lab hlab rs r).ProverAssumptions x d hh :=
  (chainP lab hlab rs r).hPA x d hh h

theorem chainCircuit_proverSpec (lab : ℕ) (hlab : lab < 2 ^ 48) (rs : List QP) (r : ℕ)
    {x : CIn (tot rs) (F p)} {o : COut (totC rs) (F p)} {hh : ProverHint (F p)}
    (h : (chainCircuit lab hlab rs r).ProverSpec x o hh) : ChainSpec lab rs r x o :=
  (chainP lab hlab rs r).hPS x o hh h

end Chain

end FlashVerify.Transcript.Rounds
