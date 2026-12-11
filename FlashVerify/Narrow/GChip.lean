import FlashVerify.Blake2b.GBridge
import Clean.Air.Lookup
import Clean.Air.WitnessGeneration

/-!
# The `blake2b_g` chip for the narrow layout (docs/layout-narrow.md)

Words travel on the `blake2b_g` channel as two 32-bit limbs. The channel's guarantee `GOK` says:
all limbs are below `2^32`, and the output words are FlashProve's `Run.Blake2b.G` of the input
words.

* `row` / `gComponent`: the chip. One row per distinct G fact (demand mode): six input words as
  bytes, range-checked through `bytes`, the proved `G.circuit`, and a push of the packed message.
  Its soundness proves `GOK` for every push (`gok_of`, from `G.spec_eq_G`).
* `GPull.circuit`: the consumer side, a `FormalCircuit` on limbs. It witnesses `G` in u64
  witness IR (`prog`, proved equal to `Run.Blake2b.G` by `prog_eval`) and pulls one fact; its
  spec is the guarantee.
* `gspec_virt`: a guarantee is `G.Spec` on "virtual" byte words, so `Round.chain` and
  `Compress.chain` apply unchanged.

Needs `p > 2^32` (Goldilocks: yes) so that four bytes pack into one field element without wrap.
-/

namespace FlashVerify.Narrow
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]

/-- A 64-bit word as two 32-bit limbs, low first. -/
structure Word (F : Type) where
  lo : F
  hi : F
deriving ProvableStruct

def Word.Ok (w : Word (F p)) : Prop := w.lo.val < 2^32 ∧ w.hi.val < 2^32
def Word.value (w : Word (F p)) : ℕ := w.lo.val + 2^32 * w.hi.val
def Word.toU (w : Word (F p)) : UInt64 := UInt64.ofNat w.value

/-- A `blake2b_g` message: G's six inputs (`s0 s1` are the two message words), four outputs. -/
structure GMsg (F : Type) where
  s0 : Word F
  s1 : Word F
  a : Word F
  b : Word F
  c : Word F
  d : Word F
  a' : Word F
  b' : Word F
  c' : Word F
  d' : Word F
deriving ProvableStruct

/-- The `blake2b_g` guarantee, stated against FlashProve's `Run.Blake2b.G`. -/
def GOK (m : GMsg (F p)) : Prop :=
  (m.s0.Ok ∧ m.s1.Ok ∧ m.a.Ok ∧ m.b.Ok ∧ m.c.Ok ∧ m.d.Ok) ∧
  (m.a'.Ok ∧ m.b'.Ok ∧ m.c'.Ok ∧ m.d'.Ok) ∧
  m.a'.toU = (Run.Blake2b.G m.s0.toU m.s1.toU m.a.toU m.b.toU m.c.toU m.d.toU).a ∧
  m.b'.toU = (Run.Blake2b.G m.s0.toU m.s1.toU m.a.toU m.b.toU m.c.toU m.d.toU).b ∧
  m.c'.toU = (Run.Blake2b.G m.s0.toU m.s1.toU m.a.toU m.b.toU m.c.toU m.d.toU).c ∧
  m.d'.toU = (Run.Blake2b.G m.s0.toU m.s1.toU m.a.toU m.b.toU m.c.toU m.d.toU).d

def gChannel : Channel (F p) GMsg where
  name := "blake2b_g"
  Guarantees m _ := GOK m

def lo (w : U64 (Expression (F p))) : Expression (F p) :=
  w.x0 + w.x1 * 256 + w.x2 * 65536 + w.x3 * 16777216
def hi (w : U64 (Expression (F p))) : Expression (F p) :=
  w.x4 + w.x5 * 256 + w.x6 * 65536 + w.x7 * 16777216
/-- A byte word's two limbs, as linear forms (no new cells). -/
def pack (w : U64 (Expression (F p))) : Word (Expression (F p)) := ⟨lo w, hi w⟩

def checkWord (w : U64 (Expression (F p))) : Circuit (F p) Unit := do
  bytes.channel.pull w.x0
  bytes.channel.pull w.x1
  bytes.channel.pull w.x2
  bytes.channel.pull w.x3
  bytes.channel.pull w.x4
  bytes.channel.pull w.x5
  bytes.channel.pull w.x6
  bytes.channel.pull w.x7

/-- Range check of a word: its eight limbs are bytes. -/
def checkNormalized : FormalAssertion (F p) U64 where
  main w := checkWord w
  Spec w := w.Normalized
  soundness := by
    circuit_proof_start [checkWord, bytes]
    subst h_input
    simpa [U64.Normalized, circuit_norm, explicit_provable_type] using h_holds
  completeness := by
    circuit_proof_start [checkWord, bytes]
    subst h_input
    simpa [U64.Normalized, circuit_norm, explicit_provable_type] using h_spec

def packV (x : U64 (F p)) : Word (F p) :=
  ⟨x.x0 + x.x1 * 256 + x.x2 * 65536 + x.x3 * 16777216,
    x.x4 + x.x5 * 256 + x.x6 * 65536 + x.x7 * 16777216⟩

theorem eval_pack (env : Environment (F p)) (w : U64 (Expression (F p))) :
    ProvableStruct.eval env (pack w) = packV (eval env w) := by
  rw [← ProvableStruct.eval_eq_eval]
  simp only [pack, packV, lo, hi, circuit_norm, explicit_provable_type]

omit p_large_enough in
/-- Four bytes packed into one field element keep their value (no wrap, since `p > 2^32`). -/
theorem val_pack4 {x0 x1 x2 x3 : F p} (h0 : x0.val < 256) (h1 : x1.val < 256) (h2 : x2.val < 256)
    (h3 : x3.val < 256) :
    (x0 + x1 * 256 + x2 * 65536 + x3 * 16777216).val =
      x0.val + x1.val * 256 + x2.val * 65536 + x3.val * 16777216 := by
  have e : x0 + x1 * 256 + x2 * 65536 + x3 * 16777216 =
      ((x0.val + x1.val * 256 + x2.val * 65536 + x3.val * 16777216 : ℕ) : F p) := by
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    rfl
  rw [e, ZMod.val_cast_of_lt]
  have := p_32.out
  omega

omit p_large_enough in
theorem packV_ok {x : U64 (F p)} (hx : x.Normalized) :
    (packV x).Ok ∧ (packV x).toU = G.toU x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have el := val_pack4 h0 h1 h2 h3
  have eh := val_pack4 h4 h5 h6 h7
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [packV]; rw [el]; omega
  · simp only [packV]; rw [eh]; omega
  · simp only [Word.toU, Word.value, G.toU, U64.value, packV]
    rw [el, eh]
    congr 1
    ring

omit p_large_enough in
theorem toU_eq {x : U64 (F p)} {X : UInt64} (h : x.value = X.toNat) : G.toU x = X := by
  unfold G.toU; rw [h, UInt64.ofNat_toNat]

/-- The G circuit's contract, read on packed words, is the channel's guarantee. -/
theorem gok_of {i : G.Inputs (F p)} {o : G.Outputs (F p)} (hi : G.Assumptions i)
    (hs : G.Spec i o) :
    GOK ⟨packV i.s0, packV i.s1, packV i.a, packV i.b, packV i.c, packV i.d,
      packV o.a, packV o.b, packV o.c, packV o.d⟩ := by
  obtain ⟨ea, eb, ec, ed⟩ := G.spec_eq_G hi hs
  obtain ⟨hs0, hs1, ha, hb, hc, hd⟩ := hi
  obtain ⟨-, na, nb, nc, nd⟩ := hs
  obtain ⟨k0, u0⟩ := packV_ok hs0
  obtain ⟨k1, u1⟩ := packV_ok hs1
  obtain ⟨k2, u2⟩ := packV_ok ha
  obtain ⟨k3, u3⟩ := packV_ok hb
  obtain ⟨k4, u4⟩ := packV_ok hc
  obtain ⟨k5, u5⟩ := packV_ok hd
  obtain ⟨k6, u6⟩ := packV_ok na
  obtain ⟨k7, u7⟩ := packV_ok nb
  obtain ⟨k8, u8⟩ := packV_ok nc
  obtain ⟨k9, u9⟩ := packV_ok nd
  refine ⟨⟨k0, k1, k2, k3, k4, k5⟩, ⟨k6, k7, k8, k9⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9] <;>
    exact toU_eq ‹_›

/-- A chip row: G's six input words as bytes, and the row's multiplicity. -/
structure Row (F : Type) where
  i : G.Inputs F
  m : F
deriving ProvableStruct

def rowMain (r : Var Row (F p)) : Circuit (F p) Unit := do
  checkNormalized r.i.s0
  checkNormalized r.i.s1
  checkNormalized r.i.a
  checkNormalized r.i.b
  checkNormalized r.i.c
  checkNormalized r.i.d
  let o ← G.circuit r.i
  gChannel.emit r.m ⟨pack r.i.s0, pack r.i.s1, pack r.i.a, pack r.i.b, pack r.i.c, pack r.i.d,
    pack o.a, pack o.b, pack o.c, pack o.d⟩

instance rowElaborated : ElaboratedCircuit (F p) Row unit rowMain := by
  elaborate_circuit

/-- The chip's circuit: range checks, G, and the push. Sound for any witness: every push
(multiplicity `≠ 0`) carries a message that satisfies `GOK`. -/
def row : GeneralFormalCircuit (F p) Row unit where
  name := "blake2b_g"
  main := rowMain
  elaborated := rowElaborated
  ProverAssumptions r _ _ := G.Assumptions r.i
  Spec _ _ _ := True
  channelsWithRequirements := [gChannel.toRaw]
  soundness := by
    circuit_proof_start [rowMain, checkNormalized, G.circuit, gChannel]
    obtain ⟨⟨e0, e1, e2, e3, e4, e5⟩, -⟩ := h_input
    obtain ⟨n0, n1, n2, n3, n4, n5, hG⟩ := h_holds
    intro _
    simp only [eval_pack, e0, e1, e2, e3, e4, e5]
    have hA : G.Assumptions (p := p) ⟨input_i_s0, input_i_s1, input_i_a, input_i_b, input_i_c,
      input_i_d⟩ := ⟨n0, n1, n2, n3, n4, n5⟩
    exact gok_of hA (hG hA)
  completeness := by
    circuit_proof_start [rowMain, checkNormalized, G.circuit, gChannel]
    obtain ⟨n0, n1, n2, n3, n4, n5⟩ := h_assumptions
    exact ⟨n0, n1, n2, n3, n4, n5, n0, n1, n2, n3, n4, n5⟩

/-- Byte `k` (0..3) of a 32-bit limb, as a witness cell. -/
def limbByte (limb : Expression (F p)) (k : ℕ) : Cell (F p) :=
  .witness (((limb.val >>> (UInt64.ofNat (8 * k) : Witgen.U64Expr (F p))) &&& 255).toField)

/-- A word's eight byte cells, from its two limbs. -/
def wordCells (w : Word (Expression (F p))) : U64 (Cell (F p)) :=
  ⟨limbByte w.lo 0, limbByte w.lo 1, limbByte w.lo 2, limbByte w.lo 3,
    limbByte w.hi 0, limbByte w.hi 1, limbByte w.hi 2, limbByte w.hi 3⟩

/-- The G chip: one row per distinct G fact pulled from `blake2b_g`; its multiplicity counts
the pulls. -/
def gComponent : Component (F p) where
  circuit := row
  generation := .demand {
    trigger := .pull
    channel := gChannel
    input msg := pure ⟨⟨wordCells msg.s0, wordCells msg.s1, wordCells msg.a, wordCells msg.b,
      wordCells msg.c, wordCells msg.d⟩, .multiplicity⟩
  }

/-! ## Pulling one G fact (the consumer side) -/

namespace GPull
open Witgen

structure Inputs (F : Type) where
  s0 : Word F
  s1 : Word F
  a : Word F
  b : Word F
  c : Word F
  d : Word F
deriving ProvableStruct

structure Outputs (F : Type) where
  a : Word F
  b : Word F
  c : Word F
  d : Word F
deriving ProvableStruct

/-- A word as a u64 witness value: `lo + hi * 2^32`. -/
def wordU (w : Word (Expression (F p))) : U64Expr (F p) :=
  .add (.val (.expr w.lo)) (.shiftL (.val (.expr w.hi)) (.const 32))

/-- `Run.Blake2b.rotr64` in the witness IR. -/
def rotrU (x : U64Expr (F p)) (c : UInt64) : U64Expr (F p) :=
  .lor (.shiftR x (.const c)) (.shiftL x (.const (64 - c)))

/-- A u64 witness value as two limbs. -/
def split (x : U64Expr (F p)) : Word (FExpr (F p)) :=
  ⟨.ofU64 (.land x (.const 0xFFFFFFFF)), .ofU64 (.shiftR x (.const 32))⟩

/-- The witness program: FlashProve's `G` step by step, each intermediate word shared. -/
def prog (i : Var Inputs (F p)) : M (F p) (Outputs (FExpr (F p))) := do
  let s0 ← letU (wordU i.s0)
  let s1 ← letU (wordU i.s1)
  let a ← letU (wordU i.a)
  let b ← letU (wordU i.b)
  let c ← letU (wordU i.c)
  let d ← letU (wordU i.d)
  let a1 ← letU (.add (.add a b) s0)
  let d1 ← letU (rotrU (.lxor d a1) 32)
  let c1 ← letU (.add c d1)
  let b1 ← letU (rotrU (.lxor b c1) 24)
  let a2 ← letU (.add (.add a1 b1) s1)
  let d2 ← letU (rotrU (.lxor d1 a2) 16)
  let c2 ← letU (.add c1 d2)
  let b2 ← letU (rotrU (.lxor b1 c2) 63)
  return ⟨split a2, split b2, split c2, split d2⟩

/-- A `UInt64` as a limb word (the value `split` computes). -/
def splitV (x : UInt64) : Word (F p) :=
  ⟨((x &&& 0xFFFFFFFF).toNat : F p), ((x >>> 32).toNat : F p)⟩

/-- The u64 value the witness IR reads from a word of expressions. -/
def wE (env : Environment (F p)) (w : Word (Expression (F p))) : UInt64 :=
  UInt64.ofNat (w.lo.eval env).val + (UInt64.ofNat (w.hi.eval env).val <<< 32)

/-- The program's steps, written out. -/
def steps (i : Var Inputs (F p)) : List (Step (F p)) :=
  [.letU (wordU i.s0), .letU (wordU i.s1), .letU (wordU i.a), .letU (wordU i.b),
    .letU (wordU i.c), .letU (wordU i.d),
    .letU (.add (.add (.localVar 2) (.localVar 3)) (.localVar 0)),
    .letU (rotrU (.lxor (.localVar 5) (.localVar 6)) 32),
    .letU (.add (.localVar 4) (.localVar 7)),
    .letU (rotrU (.lxor (.localVar 3) (.localVar 8)) 24),
    .letU (.add (.add (.localVar 6) (.localVar 9)) (.localVar 1)),
    .letU (rotrU (.lxor (.localVar 7) (.localVar 10)) 16),
    .letU (.add (.localVar 8) (.localVar 11)),
    .letU (rotrU (.lxor (.localVar 9) (.localVar 12)) 63)]

def out : Outputs (FExpr (F p)) :=
  ⟨split (.localVar 10), split (.localVar 13), split (.localVar 12), split (.localVar 11)⟩

omit p_large_enough p_32 in
theorem prog_run (i : Var Inputs (F p)) : prog i #[] = (out, (steps i).toArray) := rfl

/-- `G`'s fourteen words, as the witness steps compute them. -/
def gLocals (s0 s1 a b c d : UInt64) : Array (F p ⊕ UInt64) :=
  let a1 := a + b + s0
  let d1 := Run.Blake2b.rotr64 (d ^^^ a1) 32
  let c1 := c + d1
  let b1 := Run.Blake2b.rotr64 (b ^^^ c1) 24
  let a2 := a1 + b1 + s1
  let d2 := Run.Blake2b.rotr64 (d1 ^^^ a2) 16
  let c2 := c1 + d2
  let b2 := Run.Blake2b.rotr64 (b1 ^^^ c2) 63
  #[.inr s0, .inr s1, .inr a, .inr b, .inr c, .inr d, .inr a1, .inr d1, .inr c1, .inr b1, .inr a2,
    .inr d2, .inr c2, .inr b2]

omit p_large_enough p_32 in
set_option maxHeartbeats 4000000 in
theorem steps_eval (env : ProverEnvironment (F p)) (i : Var Inputs (F p)) :
    evalSteps env (steps i) = gLocals (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
      (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
      (wE env.toEnvironment i.d) := rfl

omit p_large_enough p_32 in
theorem eval_word (ctx : Ctx (F p)) (w : Word (FExpr (F p))) :
    Witgen.eval ctx w = ⟨FExpr.eval ctx w.lo, FExpr.eval ctx w.hi⟩ := by
  simp only [circuit_norm, explicit_provable_type]

omit p_large_enough p_32 in
theorem eval_outputs (ctx : Ctx (F p)) (o : Outputs (FExpr (F p))) :
    Witgen.eval ctx o = ⟨Witgen.eval ctx o.a, Witgen.eval ctx o.b, Witgen.eval ctx o.c,
      Witgen.eval ctx o.d⟩ := by
  rw [StructEval.eval_eq_eval]
  rfl

omit p_large_enough p_32 in
set_option maxHeartbeats 4000000 in
theorem prog_eval (env : ProverEnvironment (F p)) (i : Var Inputs (F p)) :
    M.eval env (prog i) =
      ⟨splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).a,
        splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).b,
        splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).c,
        splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).d⟩ := by
  rw [M.eval, prog_run]
  dsimp only
  rw [steps_eval, eval_outputs]
  simp only [out, eval_word]
  rfl

omit p_large_enough in
/-- Splitting a `UInt64` into limbs gives an `Ok` word that reads back as the same `UInt64`. -/
theorem splitV_ok (x : UInt64) : (splitV (p := p) x).Ok ∧ (splitV (p := p) x).toU = x := by
  have hp := p_32.out
  have hl : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2^32 := by
    rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2^32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hh : (x >>> 32).toNat = x.toNat / 2^32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hx := x.toNat_lt
  have vl : ((x &&& 0xFFFFFFFF).toNat : F p).val = x.toNat % 2^32 := by
    rw [ZMod.val_cast_of_lt (by rw [hl]; omega), hl]
  have vh : ((x >>> 32).toNat : F p).val = x.toNat / 2^32 := by
    rw [ZMod.val_cast_of_lt (by rw [hh]; omega), hh]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [splitV]; rw [vl]; omega
  · simp only [splitV]; rw [vh]; omega
  · simp only [Word.toU, Word.value, splitV]
    rw [vl, vh, Nat.mod_add_div, UInt64.ofNat_toNat]

omit p_large_enough in
/-- On an `Ok` word, the witness IR's reading `lo + (hi <<< 32)` is the word's `UInt64`. -/
theorem wU_eq {w : Word (F p)} (hw : w.Ok) :
    UInt64.ofNat w.lo.val + (UInt64.ofNat w.hi.val <<< 32) = w.toU := by
  obtain ⟨hl, hh⟩ := hw
  apply UInt64.toNat_inj.mp
  simp only [Word.toU, Word.value, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
  have e1 : w.lo.val % 2^64 = w.lo.val := Nat.mod_eq_of_lt (by omega)
  have e2 : w.hi.val % 2^64 = w.hi.val := Nat.mod_eq_of_lt (by omega)
  have e3 : w.hi.val * 2^32 % 2^64 = w.hi.val * 2^32 := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, e3]
  omega

omit p_large_enough p_32 in
theorem eval_wordE (env : Environment (F p)) (w : Word (Expression (F p))) :
    eval env w = ⟨Expression.eval env w.lo, Expression.eval env w.hi⟩ := by
  simp only [circuit_norm, explicit_provable_type]

omit p_large_enough in
theorem wE_eq (env : Environment (F p)) (w : Word (Expression (F p))) (hw : (eval env w).Ok) :
    wE env w = (eval env w).toU := by
  rw [← wU_eq hw, eval_wordE]
  rfl

omit p_large_enough in
/-- Honest outputs: the limbs of FlashProve's `G` on `Ok` input words satisfy the guarantee. -/
theorem gok_split {w0 w1 w2 w3 w4 w5 : Word (F p)} (h0 : w0.Ok) (h1 : w1.Ok) (h2 : w2.Ok)
    (h3 : w3.Ok) (h4 : w4.Ok) (h5 : w5.Ok) :
    GOK ⟨w0, w1, w2, w3, w4, w5,
      splitV (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).a,
      splitV (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).b,
      splitV (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).c,
      splitV (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).d⟩ := by
  obtain ⟨ka, ua⟩ := splitV_ok (p := p) (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).a
  obtain ⟨kb, ub⟩ := splitV_ok (p := p) (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).b
  obtain ⟨kc, uc⟩ := splitV_ok (p := p) (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).c
  obtain ⟨kd, ud⟩ := splitV_ok (p := p) (Run.Blake2b.G w0.toU w1.toU w2.toU w3.toU w4.toU w5.toU).d
  exact ⟨⟨h0, h1, h2, h3, h4, h5⟩, ⟨ka, kb, kc, kd⟩, ua, ub, uc, ud⟩

/-- The message of a pull: inputs and witnessed outputs. -/
def msg {α : Type} (i : Inputs α) (o : Outputs α) : GMsg α :=
  ⟨i.s0, i.s1, i.a, i.b, i.c, i.d, o.a, o.b, o.c, o.d⟩

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let o ← witnessProgram (value := Outputs) (prog i)
  gChannel.pull (msg i o)
  return o

instance elaborated : ElaboratedCircuit (F p) Inputs Outputs main := by
  elaborate_circuit

def Assumptions (i : Inputs (F p)) : Prop :=
  i.s0.Ok ∧ i.s1.Ok ∧ i.a.Ok ∧ i.b.Ok ∧ i.c.Ok ∧ i.d.Ok

def Spec (i : Inputs (F p)) (o : Outputs (F p)) : Prop := GOK (msg i o)

omit p_large_enough p_32 in
theorem prog_eval' (env : ProverEnvironment (F p)) (i : Var Inputs (F p)) :
    Witgen.eval { env := env, locals := evalSteps env (prog i #[]).2.toList } (prog i #[]).1 =
      ⟨splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).a,
        splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).b,
        splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).c,
        splitV (Run.Blake2b.G (wE env.toEnvironment i.s0) (wE env.toEnvironment i.s1)
          (wE env.toEnvironment i.a) (wE env.toEnvironment i.b) (wE env.toEnvironment i.c)
          (wE env.toEnvironment i.d)).d⟩ :=
  prog_eval env i

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [gChannel]
  obtain ⟨⟨e0, e1⟩, ⟨e2, e3⟩, ⟨e4, e5⟩, ⟨e6, e7⟩, ⟨e8, e9⟩, e10, e11⟩ := h_input
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  convert h_holds using 1
  rw [← ProvableStruct.eval_eq_eval]
  simp only [msg, circuit_norm, explicit_provable_type]

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start [gChannel]
  obtain ⟨⟨e0, e1⟩, ⟨e2, e3⟩, ⟨e4, e5⟩, ⟨e6, e7⟩, ⟨e8, e9⟩, e10, e11⟩ := h_input
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  rw [prog_eval'] at h_env
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h_assumptions
  have hw : ∀ x y : Expression (F p),
      (⟨x.eval env.toEnvironment, y.eval env.toEnvironment⟩ : Word (F p)).Ok →
      wE env.toEnvironment ⟨x, y⟩ =
        (⟨x.eval env.toEnvironment, y.eval env.toEnvironment⟩ : Word (F p)).toU := by
    intro x y h; rw [← wU_eq h]; rfl
  simp only [hw _ _ h0, hw _ _ h1, hw _ _ h2, hw _ _ h3, hw _ _ h4, hw _ _ h5] at h_env
  rw [← ProvableStruct.eval_eq_eval]
  simp only [msg, circuit_norm, explicit_provable_type]
  simp only [Outputs.mk.injEq] at h_env
  obtain ⟨ea, eb, ec, ed⟩ := h_env
  rw [ea, eb, ec, ed]
  exact gok_split h0 h1 h2 h3 h4 h5

def circuit : FormalCircuit (F p) Inputs Outputs where
  main
  elaborated
  Assumptions
  Spec
  soundness
  completeness

end GPull

/-! ## Virtual words: limb facts as facts about `U64` values -/

/-- A limb word as a byte-limbed `U64` value (not cells): what `Round.chain` and
`Compress.chain` take as hypotheses. -/
def virt (w : Word (F p)) : U64 (F p) := U64.fromUInt64 w.toU

omit p_32 in
theorem toU_virt (w : Word (F p)) : G.toU (virt w) = w.toU := by
  have : Fact (p > 512) := .mk (by linarith [p_large_enough.elim])
  unfold G.toU virt; rw [U64.value_fromUInt64, UInt64.ofNat_toNat]

omit p_32 in
/-- **Bridge.** A `blake2b_g` guarantee is the G circuit's contract on virtual words, so
`Round.chain` applies unchanged. -/
theorem gspec_virt {m : GMsg (F p)} (h : GOK m) :
    G.Assumptions ⟨virt m.s0, virt m.s1, virt m.a, virt m.b, virt m.c, virt m.d⟩ ∧
    G.Spec ⟨virt m.s0, virt m.s1, virt m.a, virt m.b, virt m.c, virt m.d⟩
      ⟨virt m.a', virt m.b', virt m.c', virt m.d'⟩ := by
  obtain ⟨-, -, ea, eb, ec, ed⟩ := h
  refine ⟨⟨U64.fromUInt64_normalized _, U64.fromUInt64_normalized _, U64.fromUInt64_normalized _,
    U64.fromUInt64_normalized _, U64.fromUInt64_normalized _, U64.fromUInt64_normalized _⟩, ?_,
    U64.fromUInt64_normalized _, U64.fromUInt64_normalized _, U64.fromUInt64_normalized _,
    U64.fromUInt64_normalized _⟩
  have : Fact (p > 512) := .mk (by linarith [p_large_enough.elim])
  simp only [virt, U64.value_fromUInt64]
  rw [G.refG_eq, ea, eb, ec, ed]



end FlashVerify.Narrow
