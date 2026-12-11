import FlashVerify.Transcript.Call
import Fmt.Rules5Row

/-!
# One round of a transcript chain (`Fmt.Chain.queryW`) as a circuit

A round `r + 1` of a chain with label `lab` and value `rho` hashes the prover's message (`n` words)
and the nonce in `(N + 1) / 2` calls (`Call.circuit`, j = 0, 1, …), `N = firstBlock w + K` blocks of
32 bytes: block `b` is half `b % 2` of call `b / 2` (`Fmt.fetchW_getD`). Then
* the test of work (`passesA`): the low `w` bits of word 0 of call 0 are 0;
* the next chain value (`nextA`): block `firstBlock w - 1`;
* the verifier's message (`msgA`): blocks `firstBlock w … N - 1`.

* `query_eq`: on values, `Chain.queryW` is `some (⟨lab, next, r + 1⟩, blocks)` read from the calls'
  words, if `askOK` holds and the work test passes on word 0.
* `Gate`: the work test on the low limb of word 0 (for `16 ≤ w ≤ 32`), or `nonce = 0` for `w = 0`.
* `Query.circuit`: the calls (`Circuit.mapFinRange`) and the gate; spec `query_eq`'s statement.
-/

namespace FlashVerify.Transcript.Query
open Run.Blake2b
open FlashVerify.Transcript.Call

/-! ## Values -/

/-- Half `h` (0 or 1) of a call's eight words. -/
def half (l : List UInt64) (h : ℕ) : List UInt64 := (l.drop (4 * h)).take 4

theorem extract_half (l : List UInt64) (hl : l.length = 8) (h : ℕ) (hh : h < 2) :
    (wordsBA l).extract (32 * h) (32 * h + 32) = wordsBA (half l h) := by
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    have e : wordsBA [a0, a1, a2, a3, a4, a5, a6, a7] =
        wordsBA [a0, a1, a2, a3] ++ wordsBA [a4, a5, a6, a7] := wordsBA_append [a0, a1, a2, a3] _
    have s1 := size_wordsBA [a0, a1, a2, a3]
    have s2 := size_wordsBA [a4, a5, a6, a7]
    simp only [List.length_cons, List.length_nil] at s1 s2
    rw [e]
    have : h = 0 ∨ h = 1 := by omega
    rcases this with rfl | rfl
    · exact ByteArray.extract_append_eq_left (by rw [s1])
    · exact ByteArray.extract_append_eq_right (by rw [s1]) (by rw [s1, s2])

/-- The number of calls of a round with `N = firstBlock w + K` blocks, as `_ + 1`. -/
def calls (w K : ℕ) : ℕ := (Fmt.firstBlock w + K - 1) / 2 + 1

theorem calls_eq (w K : ℕ) : (Fmt.firstBlock w + K + 1) / 2 = calls w K := by
  unfold calls Fmt.firstBlock; split <;> omega

theorem firstBlock_pos (w : ℕ) : 1 ≤ Fmt.firstBlock w := by
  unfold Fmt.firstBlock; split <;> omega

theorem firstBlock_le (w : ℕ) : Fmt.firstBlock w ≤ 2 := by
  unfold Fmt.firstBlock; split <;> omega

/-- **One round on values.** If call `j`'s 64 bytes are the words `cs j` (for every call of the
round), `askOK` holds and the work test passes on word 0 of call 0, then the round gives the chain
`⟨lab, next, r + 1⟩` and the verifier's message, both read from the words. -/
theorem query_eq (lab r : ℕ) (rho msg : ByteArray) (kind : Fmt.Kind) (w nonce K : ℕ)
    (cs : ℕ → List UInt64) (hl : ∀ j, (cs j).length = 8)
    (hc : ∀ j, j < calls w K → wordsBA (cs j) = Fmt.call lab rho (r + 1) msg kind w nonce j)
    (hask : Fmt.askOK lab rho (r + 1) msg kind w nonce = true)
    (hpass : w = 0 ∨ ((cs 0).getD 0 0).toNat % 2 ^ w = 0) :
    Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, rho, r⟩ msg kind w nonce K =
      some (⟨lab, wordsBA (half (cs ((Fmt.firstBlock w - 1) / 2)) ((Fmt.firstBlock w - 1) % 2)),
        r + 1⟩, Array.ofFn (n := K) fun k =>
          wordsBA (half (cs ((Fmt.firstBlock w + k) / 2)) ((Fmt.firstBlock w + k) % 2))) := by
  have hfp := firstBlock_pos w
  -- the fetched blocks
  have hb : ∀ b, b < Fmt.firstBlock w + K →
      (Fmt.fetchW (m := Id) Fmt.formatHash lab rho (r + 1) msg kind w nonce
        (Fmt.firstBlock w + K)).getD b ByteArray.empty = wordsBA (half (cs (b / 2)) (b % 2)) := by
    intro b hbN
    rw [Fmt.fetchW_getD _ _ _ _ _ _ _ _ _ _ hbN]
    unfold Fmt.blockW
    have hj : b / 2 < calls w K := by rw [← calls_eq]; omega
    rw [show Fmt.callW (m := Id) Fmt.formatHash lab rho (r + 1) msg kind w nonce (b / 2) =
      Fmt.call lab rho (r + 1) msg kind w nonce (b / 2) from rfl, ← hc _ hj,
      extract_half _ (hl _) _ (Nat.mod_lt _ (by norm_num))]
  have hsz := Fmt.size_fetchW Fmt.formatHash lab rho (r + 1) msg kind w nonce
    (Fmt.firstBlock w + K)
  unfold Fmt.Chain.queryW
  simp only [hask, if_true]
  show (if Fmt.passesA w (Fmt.fetchW (m := Id) Fmt.formatHash lab rho (r + 1) msg kind w nonce
      (Fmt.firstBlock w + K)) then _ else none) = _
  have hp : Fmt.passesA w (Fmt.fetchW (m := Id) Fmt.formatHash lab rho (r + 1) msg kind w nonce
      (Fmt.firstBlock w + K)) = true := by
    unfold Fmt.passesA
    rcases hpass with h0 | h1
    · simp [h0]
    · rw [hb 0 (by omega), ← load_eq_wordAt, show (0 : ℕ) = 8 * 0 from rfl, load_wordsBA]
      have e : (half (cs (0 / 2)) (0 % 2)).getD 0 0 = (cs 0).getD 0 0 := by
        have := hl 0
        match cs 0, this with
        | [a0, a1, a2, a3, a4, a5, a6, a7], _ => rfl
      rw [e, h1]
      simp
  rw [if_pos hp]
  unfold Fmt.nextA Fmt.msgA
  rw [hb _ (by omega)]
  congr 3
  apply Array.ext
  · simp [hsz]
  · intro k h1 h2
    rw [Array.getElem_extract, Array.getElem_ofFn]
    have hk : Fmt.firstBlock w + k < Fmt.firstBlock w + K := by
      simp [hsz] at h1; omega
    have := hb _ hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hk)] at this
    exact this

theorem askOK_true (lab r : ℕ) (r0 r1 r2 r3 : UInt64) (msg : List UInt64) (kind : Fmt.Kind)
    (w : ℕ) (x : UInt64) (hlab : lab < 2 ^ 48) (hw : w ≤ 64) (hx : w ≠ 0 ∨ x = 0)
    (hk : kind ≠ .nothing ∨ w = 0) :
    Fmt.askOK lab (wordsBA [r0, r1, r2, r3]) (r + 1) (wordsBA msg) kind w x.toNat = true := by
  unfold Fmt.askOK
  have hs := size_wordsBA [r0, r1, r2, r3]
  have hm := size_wordsBA msg
  simp only [List.length_cons, List.length_nil] at hs
  have hxl := x.toNat_lt
  simp only [hs, hm, hlab, hw, decide_true, Bool.true_and, beq_self_eq_true, Bool.and_true,
    Nat.le_add_left, Nat.mul_mod_right]
  rcases hx with hx | rfl
  · rcases hk with hk | hk
    · simp [hx, hk, hxl]
    · exact absurd hk hx
  · rcases hk with hk | hk <;> simp [hk]

/-! ## The work gate -/

section Circuit
open FlashVerify.Narrow
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
  [p_48 : Fact (p > 2^48)]
set_option linter.unusedSectionVars false

/-- The gate's inputs: the low limb of word 0 of call 0, and the nonce word. -/
structure GateIn (F : Type) where
  lo : F
  nonce : Word F
deriving ProvableStruct

/-- For `w ≠ 0`: `lo = 2^w · (k0 + 256 k1)` with two byte cells `k0 k1` (so the low `w` bits of
`lo` are 0, as `2^w · 2^16 < p`). For `w = 0`: the nonce is 0 (`askOK`). The byte cells are
witnessed and range-checked in both cases, so the layout does not depend on `w`. -/
def gateMain (w : ℕ) (g : Var GateIn (F p)) : Circuit (F p) Unit := do
  let k0 : Expression (F p) ← witness ((((g.lo.val >>> (UInt64.ofNat w : Witgen.U64Expr (F p)))
    &&& 255).toField) : field (Witgen.FExpr (F p)))
  let k1 : Expression (F p) ← witness (((((g.lo.val >>> (UInt64.ofNat w : Witgen.U64Expr (F p)))
    >>> (UInt64.ofNat 8 : Witgen.U64Expr (F p))) &&& 255).toField) : field (Witgen.FExpr (F p)))
  bytes.channel.pull k0
  bytes.channel.pull k1
  assertZero (if w = 0 then g.nonce.lo else g.lo - ((2 ^ w : ℕ) : F p) * (k0 + k1 * 256))
  assertZero (if w = 0 then g.nonce.hi else 0)

instance gateElaborated (w : ℕ) : ElaboratedCircuit (F p) GateIn unit (gateMain w) := by
  elaborate_circuit

def GateSpec (w : ℕ) (g : GateIn (F p)) : Prop :=
  (w = 0 → g.nonce.lo = 0 ∧ g.nonce.hi = 0) ∧ (w ≠ 0 → g.lo.val % 2 ^ w = 0)

omit p_large_enough p_32 in
theorem byte_val {n : ℕ} : ((n &&& 255 : ℕ) : F p).val = n &&& 255 := by
  have hp := p_48.out
  have : n &&& 255 ≤ 255 := Nat.and_le_right
  exact ZMod.val_natCast_of_lt (by omega)

theorem gate_soundness (w : ℕ) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) :
    FormalAssertion.Soundness (F p) (gateMain w) (fun g => g.lo.val < 2 ^ 32) (GateSpec w) := by
  circuit_proof_start [gateMain, bytes]
  obtain ⟨e0, e1, e2⟩ := h_input
  obtain ⟨k0, k1, c1, c2⟩ := h_holds
  rcases hw with rfl | ⟨hw1, hw2⟩
  · simp only [if_true] at c1 c2
    rw [e1] at c1
    rw [e2] at c2
    exact ⟨fun _ => ⟨c1, c2⟩, fun h => absurd rfl h⟩
  · have hw0 : w ≠ 0 := by omega
    refine ⟨fun h => absurd h hw0, fun _ => ?_⟩
    simp only [hw0, circuit_norm, e0] at c1
    have hl : input_lo = (((2 ^ w * ((env.get i₀).val + (env.get (i₀ + 1)).val * 256)) : ℕ) : F p) := by
      rw [sub_eq_zero.mp c1]
      push_cast [ZMod.natCast_val, ZMod.cast_id', id]
      rfl
    have hp := p_48.out
    have h2w : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hw2
    have hb : (env.get i₀).val + (env.get (i₀ + 1)).val * 256 < 2 ^ 16 := by omega
    have hlt : 2 ^ w * ((env.get i₀).val + (env.get (i₀ + 1)).val * 256) < p := by
      calc 2 ^ w * ((env.get i₀).val + (env.get (i₀ + 1)).val * 256) < 2 ^ 32 * 2 ^ 16 :=
            Nat.mul_lt_mul_of_le_of_lt h2w hb (by positivity)
        _ < p := by norm_num at hp ⊢; omega
    show input_lo.val % 2 ^ w = 0
    rw [hl, ZMod.val_natCast_of_lt hlt, Nat.mul_mod_right]

theorem gate_completeness (w : ℕ) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) :
    FormalAssertion.Completeness (F p) (gateMain w) (fun g => g.lo.val < 2 ^ 32) (GateSpec w) := by
  circuit_proof_start [gateMain, bytes]
  obtain ⟨e0, e1, e2⟩ := h_input
  obtain ⟨g0, g1⟩ := h_env
  obtain ⟨s0, s1⟩ := h_spec
  have hp := p_48.out
  refine ⟨?_, ?_, ?_⟩
  · rw [g0, byte_val]; exact Nat.lt_succ_of_le Nat.and_le_right
  · rw [g1, byte_val]; exact Nat.lt_succ_of_le Nat.and_le_right
  rcases hw with rfl | ⟨hw1, hw2⟩
  · obtain ⟨n0, n1⟩ := s0 rfl
    simp only [if_true]
    exact ⟨by rw [e1]; exact n0, by rw [e2]; exact n1⟩
  · have hw0 : w ≠ 0 := by omega
    have hm := s1 hw0
    simp only [hw0, circuit_norm, e0, g0, g1, and_true]
    set L := input_lo.val with hLdef
    have hK : L >>> w = L / 2 ^ w := Nat.shiftRight_eq_div_pow L w
    have h2w : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw1
    have hlt : L / 2 ^ w < 2 ^ 16 := by
      apply Nat.div_lt_of_lt_mul
      calc L < 2 ^ 32 := h_assumptions
        _ = 2 ^ 16 * 2 ^ 16 := by norm_num
        _ ≤ 2 ^ w * 2 ^ 16 := Nat.mul_le_mul_right _ h2w
    have hA : L / 2 ^ w &&& 255 = L / 2 ^ w % 256 :=
      Nat.and_two_pow_sub_one_eq_mod (L / 2 ^ w) 8
    have hB' : ∀ K : ℕ, K < 2 ^ 16 → K >>> 8 &&& 255 = K / 256 := by
      intro K hK
      rw [Nat.shiftRight_eq_div_pow, show (255 : ℕ) = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 8 = 256 from rfl]
      omega
    have hB := hB' _ hlt
    have hL : L = 2 ^ w * (L / 2 ^ w % 256 + L / 2 ^ w / 256 * 256) := by
      have e : L / 2 ^ w % 256 + L / 2 ^ w / 256 * 256 = L / 2 ^ w := by omega
      rw [e, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
    have hc := congrArg (fun n : ℕ => (n : F p)) hL
    simp only [hLdef, ZMod.natCast_zmod_val] at hc
    rw [hK, hA, hB]
    rw [sub_eq_zero]
    conv_lhs => rw [hc]
    push_cast
    ring

/-- **The work gate** (for `w = 0` or `16 ≤ w ≤ 32`): on a low limb below `2^32`, its low `w` bits
are 0 (`w ≠ 0`), or the nonce is 0 (`w = 0`). Needs `p > 2^48`. -/
def Gate (w : ℕ) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) : FormalAssertion (F p) GateIn where
  main := gateMain w
  Assumptions g := g.lo.val < 2 ^ 32
  Spec := GateSpec w
  soundness := gate_soundness w hw
  completeness := gate_completeness w hw

/-! ## Words and limbs -/

omit p_48 in
theorem toU_toNat_word {W : Word (F p)} (h : W.Ok) : W.toU.toNat = W.lo.val + 2 ^ 32 * W.hi.val := by
  obtain ⟨hl, hh⟩ := h
  simp only [Word.toU, Word.value, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

omit p_48 in
theorem toU_mod {W : Word (F p)} (h : W.Ok) {w : ℕ} (hw : w ≤ 32) :
    W.toU.toNat % 2 ^ w = W.lo.val % 2 ^ w := by
  rw [toU_toNat_word h, show 2 ^ 32 * W.hi.val = 2 ^ w * (2 ^ (32 - w) * W.hi.val) by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hw], Nat.add_mul_mod_self_left]

omit p_48 in
theorem toU_zero {W : Word (F p)} (h0 : W.lo = 0) (h1 : W.hi = 0) : W.toU = 0 := by
  simp [Word.toU, Word.value, h0, h1]

omit p_48 in
theorem zero_of_toU {W : Word (F p)} (h : W.Ok) (hz : W.toU = 0) : W.lo = 0 ∧ W.hi = 0 := by
  have hv := toU_toNat_word h
  rw [hz] at hv
  simp only [UInt64.toNat_zero] at hv
  exact ⟨(ZMod.val_eq_zero _).mp (by omega), (ZMod.val_eq_zero _).mp (by omega)⟩

omit p_large_enough p_32 p_48 in
theorem wordAt_wordsBA (l : List UInt64) : Fmt.wordAt (wordsBA l) 0 = l.getD 0 0 := by
  rw [← load_eq_wordAt, show (0 : ℕ) = 8 * 0 from rfl, load_wordsBA]

/-! ## The round circuit -/

instance (w K : ℕ) : NeZero (calls w K) := ⟨by unfold calls; omega⟩

/-- Call `j`'s words (eight zero words beyond the calls). -/
def csW {m : ℕ} (cs : Vector (Vector (Word (F p)) 8) m) (j : ℕ) : List UInt64 :=
  (cs.toList.getD j (Vector.replicate 8 ⟨0, 0⟩)).toList.map Word.toU

omit p_large_enough p_32 p_48 in
theorem csW_length {m : ℕ} (cs : Vector (Vector (Word (F p)) 8) m) (j : ℕ) :
    (csW cs j).length = 8 := by
  simp [csW]

omit p_large_enough p_32 p_48 in
theorem csW_getElem {m : ℕ} (cs : Vector (Vector (Word (F p)) 8) m) (j : ℕ) (hj : j < m) :
    csW cs j = cs[j].toList.map Word.toU := by
  simp [csW, List.getD_eq_getElem?_getD, hj]

theorem call_localLength (n lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (x : Var (Call.Inputs n) (F p)) (o : ℕ) :
    ((Call.circuit (p := p) n lab i kind w j hn) x).localLength o =
      8 + (nf n + 1) * (8 * 2) := by
  simp only [circuit_norm, Call.circuit]
  omega

@[reducible] def Output (w K : ℕ) := ProvableVector (ProvableVector Word 8) (calls w K)

def main (n lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (x : Var (Call.Inputs n) (F p)) :
    Circuit (F p) (Var (Output w K) (F p)) := do
  let cs ← Circuit.mapFinRange (calls w K) (fun j => Call.circuit n lab (r + 1) kind w j.val hn x)
    ⟨_, fun j o => call_localLength n lab (r + 1) kind w j.val hn x o⟩
  Gate w hw ⟨((cs[0]'(NeZero.pos _))[0]).lo, x.nonce⟩
  return cs

instance elaborated (n lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) :
    ElaboratedCircuit (F p) (Call.Inputs n) (Output w K) (main n lab r kind w K hn hw) := by
  elaborate_circuit

/-- **The round's spec**: FlashProve's `Chain.queryW` on the inputs' values gives the chain
`⟨lab, next, r + 1⟩` and the verifier's `K` blocks, read from the calls' words; all output limbs
are below `2^32`. (Irreducible, so that circuit proofs keep it folded.) -/
@[irreducible] def Spec {n : ℕ} (lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (x : Call.Inputs n (F p))
    (cs : Output w K (F p)) : Prop :=
  Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, wordsBA (x.rho.toList.map Word.toU), r⟩
      (wordsBA (x.msg.toList.map Word.toU)) kind w x.nonce.toU.toNat K =
    some (⟨lab, wordsBA (half (csW cs ((Fmt.firstBlock w - 1) / 2)) ((Fmt.firstBlock w - 1) % 2)),
      r + 1⟩, Array.ofFn (n := K) fun k =>
        wordsBA (half (csW cs ((Fmt.firstBlock w + k) / 2)) ((Fmt.firstBlock w + k) % 2))) ∧
  ∀ j : Fin (calls w K), ∀ q : Fin 8, cs[j][q].Ok

/-- **The round's spec from its sub-facts**: the calls' specs and the gate's. -/
theorem spec_of {n : ℕ} (lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32))
    (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) (xv : Call.Inputs n (F p))
    (cs : Output w K (F p))
    (hcs : ∀ j : Fin (calls w K), Call.Spec lab (r + 1) kind w j xv cs[j])
    (hg : (cs[0]'(NeZero.pos _))[0].lo.val < 2 ^ 32 →
      GateSpec w ⟨(cs[0]'(NeZero.pos _))[0].lo, xv.nonce⟩) :
    Spec lab r kind w K xv cs := by
  have ok : ∀ (j : Fin (calls w K)) (q : Fin 8), cs[j][q].Ok := fun j q => (hcs j).1 q
  have g := hg (ok ⟨0, NeZero.pos _⟩ 0).1
  unfold Spec
  refine ⟨?_, ok⟩
  have hx : w ≠ 0 ∨ xv.nonce.toU = 0 := by
    by_cases h : w = 0
    · obtain ⟨n0, n1⟩ := g.1 h
      exact Or.inr (toU_zero n0 n1)
    · exact Or.inl h
  have hask := askOK_true lab r xv.rho[0].toU xv.rho[1].toU xv.rho[2].toU xv.rho[3].toU
    (xv.msg.toList.map Word.toU) kind w xv.nonce.toU hlab (by omega) hx hk
  rw [vec4_toList xv.rho]
  simp only [List.map_cons, List.map_nil]
  have hc0 : (csW cs 0).getD 0 0 = (cs[0]'(NeZero.pos _))[0].toU := by
    rw [csW_getElem cs 0 (NeZero.pos _)]
    simp [List.getD_eq_getElem?_getD]
  apply query_eq lab r _ _ kind w _ K (csW cs) (csW_length cs) _ hask
  · by_cases h : w = 0
    · exact Or.inl h
    · right
      have o00 : (cs[0]'(NeZero.pos _))[0].Ok := ok ⟨0, NeZero.pos _⟩ 0
      rw [hc0, toU_mod (w := w) o00 (by omega)]
      exact g.2 h
  · intro j hj
    rw [csW_getElem cs j hj]
    have h2 := (hcs ⟨j, hj⟩).2
    rw [vec4_toList xv.rho] at h2
    simpa only [List.map_cons, List.map_nil] using h2

omit p_large_enough p_32 p_48 in
theorem get_mapFinRange (env : Environment (F p)) {m : ℕ}
    (f : Fin m → Vector (Word (Expression (F p))) 8) (j : Fin m) :
    (eval env (Vector.mapFinRange m f : ProvableVector (ProvableVector Word 8) m (Expression (F p))) :
      ProvableVector (ProvableVector Word 8) m (F p))[j] = eval env (f j) := by
  rw [Fin.getElem_fin, eval_vector, Vector.getElem_map, Vector.getElem_mapFinRange]

omit p_large_enough p_32 p_48 in
theorem get0_mapFinRange (env : Environment (F p)) {m : ℕ} [NeZero m]
    (f : Fin m → Vector (Word (Expression (F p))) 8) :
    ((eval env (Vector.mapFinRange m f : ProvableVector (ProvableVector Word 8) m (Expression (F p))) :
      ProvableVector (ProvableVector Word 8) m (F p))[0]'(NeZero.pos m))[0] =
      ProvableStruct.eval env (f ⟨0, NeZero.pos m⟩)[0] := by
  rw [eval_vector, Vector.getElem_map, Vector.getElem_mapFinRange, ← ProvableStruct.eval_eq_eval,
    getElem_eval_vector]

set_option maxHeartbeats 4000000 in
theorem soundness (n lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) :
    GeneralFormalCircuit.Soundness (F p) (main n lab r kind w K hn hw) (fun _ _ => True)
      (fun x o _ => Spec lab r kind w K x o) := by
  circuit_proof_start [main, Call.circuit, Gate]
  obtain ⟨er, em, en0, en1⟩ := h_input
  obtain ⟨HC, HG⟩ := h_holds
  apply spec_of lab r kind w K hw hlab hk _ _
  · intro j
    rw [get_mapFinRange (p := p)]
    exact HC j
  · rw [get0_mapFinRange (p := p)]
    exact HG

/-- The honest prover's inputs: `Ok` limbs, the nonce 0 when `w = 0`, and a nonce that passes the
test of work (FlashProve's `passesA` on the first call). (Irreducible, kept folded.) -/
@[irreducible] def Assumptions {n : ℕ} (lab r : ℕ) (kind : Fmt.Kind) (w : ℕ) (x : Call.Inputs n (F p)) : Prop :=
  Call.Assumptions x ∧ (w = 0 → x.nonce.toU = 0) ∧
  (w ≠ 0 → (Fmt.wordAt (Fmt.call lab (wordsBA (x.rho.toList.map Word.toU)) (r + 1)
    (wordsBA (x.msg.toList.map Word.toU)) kind w x.nonce.toU.toNat 0) 0).toNat % 2 ^ w = 0)

omit p_large_enough p_32 p_48 in
theorem Assumptions.call {n : ℕ} {lab r : ℕ} {kind : Fmt.Kind} {w : ℕ} {x : Call.Inputs n (F p)}
    (h : Assumptions lab r kind w x) : Call.Assumptions x := by
  unfold Assumptions at h; exact h.1

omit p_large_enough p_32 p_48 in
theorem ps_get0 (env : Environment (F p)) (v : Vector (Word (Expression (F p))) 8) :
    ProvableStruct.eval env v[0] = (eval env v : ProvableVector Word 8 (F p))[0] := by
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]

omit p_large_enough p_32 p_48 in
theorem word0_of {n : ℕ} (lab i : ℕ) (kind : Fmt.Kind) (w : ℕ) (xv : Call.Inputs n (F p))
    (o : Vector (Word (F p)) 8) (h : Call.Spec lab i kind w 0 xv o) :
    Fmt.wordAt (Fmt.call lab (wordsBA (xv.rho.toList.map Word.toU)) i
      (wordsBA (xv.msg.toList.map Word.toU)) kind w xv.nonce.toU.toNat 0) 0 = o[0].toU := by
  rw [← h.2, wordAt_wordsBA, vec8_toList]
  rfl

/-- The gate's honest inputs, from call 0's spec and the prover's assumptions. -/
theorem gate_of {n : ℕ} (lab r : ℕ) (kind : Fmt.Kind) (w : ℕ) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32))
    (xv : Call.Inputs n (F p)) (hA : Assumptions lab r kind w xv)
    (o : Vector (Word (F p)) 8) (h : Call.Spec lab (r + 1) kind w 0 xv o) :
    o[0].lo.val < 2 ^ 32 ∧ GateSpec w ⟨o[0].lo, xv.nonce⟩ := by
  unfold Assumptions at hA
  obtain ⟨⟨-, -, hn⟩, hz, hm⟩ := hA
  have o0 : o[0].Ok := h.1 0
  refine ⟨o0.1, fun h0 => zero_of_toU hn (hz h0), fun h0 => ?_⟩
  have := hm h0
  rw [word0_of lab (r + 1) kind w xv o h, toU_mod o0 (by omega)] at this
  exact this

set_option maxHeartbeats 4000000 in
theorem completeness (n lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) :
    GeneralFormalCircuit.Completeness (F p) (main n lab r kind w K hn hw)
      (fun x _ _ => Assumptions lab r kind w x) (fun x o _ => Spec lab r kind w K x o) := by
  circuit_proof_start [main, Call.circuit, Gate]
  have hCA := Assumptions.call h_assumptions
  have HC := fun j => h_env j hCA
  have G := gate_of lab r kind w hw _ h_assumptions _ (HC ⟨0, NeZero.pos _⟩)
  refine ⟨⟨hCA, ?_⟩, ?_⟩
  · rw [ps_get0 (p := p)]
    exact G
  · apply spec_of lab r kind w K hw hlab hk _ _
    · intro j
      rw [get_mapFinRange (p := p)]
      exact HC j
    · rw [get0_mapFinRange (p := p)]
      intro _
      rw [ps_get0 (p := p)]
      exact G.2

/-- **One round of a transcript chain** (`Fmt.Chain.queryW` at `Fmt.formatHash`) for `n` message
words, label `lab`, round `r + 1`, kind, `w` bits of work (`0` or `16 … 32`) and `K` verifier
blocks. Sound for any witness: the output words give FlashProve's next chain and verifier message.
Complete when the inputs are `Ok`, the nonce is 0 for `w = 0` and passes the work test. Needs
`p > 2^48` (Goldilocks: yes). -/
def circuit (n lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) :
    GeneralFormalCircuit (F p) (Call.Inputs n) (Output w K) where
  main := main n lab r kind w K hn hw
  elaborated := elaborated n lab r kind w K hn hw
  Spec x o _ := Spec lab r kind w K x o
  ProverAssumptions x _ _ := Assumptions lab r kind w x
  ProverSpec x o _ := Spec lab r kind w K x o
  soundness := soundness n lab r kind w K hn hw hlab hk
  completeness := completeness n lab r kind w K hn hw hlab hk

end Circuit

end FlashVerify.Transcript.Query
