import FlashVerify.Lane.Prox.K12ChunkRead
import FlashVerify.Lane.Prox.K12Fold
import FlashVerify.Lane.Prox.RecordNat
import FlashVerify.Transcript.Draws

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option Elab.async false

/-! K12-C's small fold rows. Arithmetic inputs are read from the very message
passed to RC-1; the challenge comes from that reader's drawn cells. The input
claim and reader counter/rho come from the carry. No view-binding hypothesis
can substitute different coefficients, challenges or incoming claims.

The saved cells are the last committed whole-part state. These rows preserve
them while updating the physical reader/claim. Committing the final row to
the K12 record, allocating its group and building its cut recipe remain the
enclosing shape's duty. -/
namespace FlashVerify.Lane.Prox.K12ChunkFold

open FlashVerify.Contract
open FlashVerify.E3 (Ext toE)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Transcript.Draws (W3)
open FlashVerify.Round (tw)

/-- Message words need local limb bounds: RoundOK authenticates their bytes
but does not itself assert that the supplied limbs are below 2^32. -/
def decodeWordMain (w : Var FlashVerify.Narrow.Word (F P)) :
    Circuit (F P) (Expression (F P)) := do
  Gadgets.ToBits.rangeCheck 32 (Record.record_pow_lt 32 (by omega)) w.lo
  Gadgets.ToBits.rangeCheck 32 (Record.record_pow_lt 32 (by omega)) w.hi
  return w.lo + 4294967296 * w.hi

instance decodeWordElaborated : ElaboratedCircuit (F P) FlashVerify.Narrow.Word field
    decodeWordMain := by elaborate_circuit

def DecodeWord (w : FlashVerify.Narrow.Word (F P)) (o : F P) : Prop :=
  w.Ok ∧ o = w.lo + 4294967296 * w.hi

def decodeWord : GeneralFormalCircuit (F P) FlashVerify.Narrow.Word field where
  main := decodeWordMain
  Spec w o _ := DecodeWord w o
  ProverAssumptions w _ _ := w.Ok
  ProverSpec w o _ := DecodeWord w o
  soundness := by
    circuit_proof_start [decodeWordMain, Gadgets.ToBits.rangeCheck]
    exact ⟨h_holds, rfl⟩
  completeness := by
    circuit_proof_start [decodeWordMain, Gadgets.ToBits.rangeCheck]
    exact ⟨h_assumptions, h_assumptions, rfl⟩

theorem decodeWord_value (w : FlashVerify.Narrow.Word (F P)) (o : F P)
    (h : DecodeWord w o) : o = OnBytes.Slice.toF (wordOf w) := by
  have hw := FlashVerify.Transcript.Query.toU_toNat_word (p := P) (W := w) h.1
  rw [h.2, OnBytes.Slice.toF, wordOf, hw]
  push_cast
  simp only [ZMod.natCast_zmod_val]

def decodeEMain (x : Var W3 (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let a ← decodeWord x.a
  let b ← decodeWord x.b
  let c ← decodeWord x.c
  return ⟨a, b, c⟩

instance decodeEElaborated : ElaboratedCircuit (F P) W3 Ext decodeEMain := by
  elaborate_circuit

def DecodeE (x : W3 (F P)) (o : Ext (F P)) : Prop :=
  DecodeWord x.a o.c0 ∧ DecodeWord x.b o.c1 ∧ DecodeWord x.c o.c2

def WordsOK (x : W3 (F P)) : Prop := x.a.Ok ∧ x.b.Ok ∧ x.c.Ok

def decodeE : GeneralFormalCircuit (F P) W3 Ext where
  main := decodeEMain
  Spec x o _ := DecodeE x o
  ProverAssumptions x _ _ := WordsOK x
  ProverSpec x o _ := DecodeE x o
  soundness := by
    circuit_proof_start [decodeEMain, decodeWord]
    obtain ⟨ha, hb, hc⟩ := h_holds
    exact ⟨ha, hb, hc⟩
  completeness := by
    circuit_proof_start [decodeEMain, decodeWord]
    obtain ⟨ha, hb, hc⟩ := h_assumptions
    exact ⟨⟨ha, hb, hc⟩, h_env.1 ha,
      h_env.2.1 hb, h_env.2.2 hc⟩

theorem decodeE_value (x : W3 (F P)) (o : Ext (F P)) (h : DecodeE x o) :
    toE o = tw (OnBytes.E.ofTriple (wordOf x.a, wordOf x.b, wordOf x.c)) := by
  apply Code.Cubic.ext
  · exact decodeWord_value x.a o.c0 h.1
  · exact decodeWord_value x.b o.c1 h.2.1
  · exact decodeWord_value x.c o.c2 h.2.2

/-- Read a triple of consecutive words. The offset and bounds are layout
constants, never witness selectors. -/
def msgE {n : Nat} {F : Type} (msg : Vector (FlashVerify.Narrow.Word F) n)
    (off : Nat) (h : off + 3 ≤ n) : W3 F :=
  ⟨msg[off], msg[off + 1], msg[off + 2]⟩

theorem eval_word_at {n : Nat} (env : Environment (F P))
    (v : Vector (FlashVerify.Narrow.Word (Expression (F P))) n)
    (x : Vector (FlashVerify.Narrow.Word (F P)) n) (h : eval env v = x)
    (j : Nat) (hj : j < n) : ProvableStruct.eval env v[j] = x[j] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

/-- The saved whole-part state and the live reader/claim are distinct. -/
structure Cells (C : TypeMap) (F : Type) where
  saved : C F
  reader : CarryC F
  claim : Ext F
deriving ProvableStruct

structure Input (C : TypeMap) (d : Fmt.DeclaredRound) (F : Type) where
  x : Cells C F
  hint : RIn (msgWords d) d.entry (sealedOf d) F
deriving ProvableStruct

def readInput {C : TypeMap} {d : Fmt.DeclaredRound} {F : Type} (a : Input C d F) :
    K12ChunkRead.RoundIn d F := ⟨a.x.reader, a.hint⟩

section Rows
variable (C : TypeMap) [ProvableType C] (lab : Nat) (d : Fmt.DeclaredRound) (k : Fmt.Kind)
  (hd : 0 < d.entry.drawE)

def startMain (off : Nat) (hm : off + 3 ≤ msgWords d)
    (a : Var (Input C d) (F P)) : Circuit (F P) (Var (Cells C) (F P)) := do
  let reader ← K12ChunkRead.roundCircuit lab d k (readInput a)
  let sum ← decodeE (msgE a.hint.msg off hm)
  let claim ← E3.MAdd ⟨sum, a.hint.drawn.elems[0], a.x.claim⟩
  return ⟨a.x.saved, reader, claim⟩

instance startElaborated (off : Nat) (hm : off + 3 ≤ msgWords d) :
    ElaboratedCircuit (F P) (Input C d) (Cells C) (startMain C lab d k hd off hm) := by
  elaborate_circuit

def StartSpec (off : Nat) (hm : off + 3 ≤ msgWords d)
    (a : Input C d (F P)) (o : Cells C (F P)) (data : ProverData (F P)) : Prop :=
  (K12ChunkRead.roundCircuit lab d k).Spec (readInput a) o.reader data ∧
  o.saved = a.x.saved ∧
  ∃ sum, DecodeE (msgE a.hint.msg off hm) sum ∧
    toE o.claim = toE sum + toE a.hint.drawn.elems[0] * toE a.x.claim

def start (off : Nat) (hm : off + 3 ≤ msgWords d) :
    GeneralFormalCircuit (F P) (Input C d) (Cells C) where
  main := startMain C lab d k hd off hm
  Spec := StartSpec C lab d k hd off hm
  ProverAssumptions a data hint :=
    (K12ChunkRead.roundCircuit lab d k).ProverAssumptions (readInput a) data hint ∧
      WordsOK (msgE a.hint.msg off hm)
  soundness := by
    circuit_proof_start [startMain, readInput, StartSpec, E3.MAdd]
    obtain ⟨hx, hr0, hrho, hmsg, hn, hnext, he, hz⟩ := h_input
    have h0 := eval_word_at env _ _ hmsg off (by omega)
    have h1 := eval_word_at env _ _ hmsg (off + 1) (by omega)
    have h2 := eval_word_at env _ _ hmsg (off + 2) (by omega)
    have hg := K12Base.eval_ext_at env _ _ he.1 0 hd
    obtain ⟨hr, hs, hc⟩ := h_holds
    simp_all only [K12ChunkRead.roundCircuit, K12ChunkRead.roundInput,
      decodeE, msgE, circuit_norm]
    simp only [← hmsg, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval] at hs hc ⊢
    exact ⟨_, hs, hc⟩
  completeness := by
    circuit_proof_start [startMain, readInput, StartSpec, E3.MAdd]
    obtain ⟨hx, hr0, hrho, hmsg, hn, hnext, he, hz⟩ := h_input
    have h0 := eval_word_at env.toEnvironment _ _ hmsg off (by omega)
    have h1 := eval_word_at env.toEnvironment _ _ hmsg (off + 1) (by omega)
    have h2 := eval_word_at env.toEnvironment _ _ hmsg (off + 2) (by omega)
    simp_all only [K12ChunkRead.roundCircuit, K12ChunkRead.roundInput,
      decodeE, msgE, circuit_norm]
    simpa only [← hmsg, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval]
      using h_assumptions.2

def roundMain (off0 off2 : Nat) (hm0 : off0 + 3 ≤ msgWords d) (hm2 : off2 + 3 ≤ msgWords d)
    (a : Var (Input C d) (F P)) : Circuit (F P) (Var (Cells C) (F P)) := do
  let reader ← K12ChunkRead.roundCircuit lab d k (readInput a)
  let c0 ← decodeE (msgE a.hint.msg off0 hm0)
  let c2 ← decodeE (msgE a.hint.msg off2 hm2)
  let claim ← K12FoldRound.circuit ⟨a.x.claim, c0, c2, a.hint.drawn.elems[0]⟩
  return ⟨a.x.saved, reader, claim⟩

instance roundElaborated (off0 off2 : Nat) (hm0 : off0 + 3 ≤ msgWords d)
    (hm2 : off2 + 3 ≤ msgWords d) : ElaboratedCircuit (F P) (Input C d) (Cells C)
      (roundMain C lab d k hd off0 off2 hm0 hm2) := by elaborate_circuit

def RoundSpec (off0 off2 : Nat) (hm0 : off0 + 3 ≤ msgWords d) (hm2 : off2 + 3 ≤ msgWords d)
    (a : Input C d (F P)) (o : Cells C (F P)) (data : ProverData (F P)) : Prop :=
  (K12ChunkRead.roundCircuit lab d k).Spec (readInput a) o.reader data ∧
  o.saved = a.x.saved ∧
  ∃ c0 c2, DecodeE (msgE a.hint.msg off0 hm0) c0 ∧
    DecodeE (msgE a.hint.msg off2 hm2) c2 ∧
    K12FoldRound.Spec ⟨a.x.claim, c0, c2, a.hint.drawn.elems[0]⟩ o.claim

def round (off0 off2 : Nat) (hm0 : off0 + 3 ≤ msgWords d) (hm2 : off2 + 3 ≤ msgWords d) :
    GeneralFormalCircuit (F P) (Input C d) (Cells C) where
  main := roundMain C lab d k hd off0 off2 hm0 hm2
  Spec := RoundSpec C lab d k hd off0 off2 hm0 hm2
  ProverAssumptions a data hint :=
    (K12ChunkRead.roundCircuit lab d k).ProverAssumptions (readInput a) data hint ∧
      WordsOK (msgE a.hint.msg off0 hm0) ∧ WordsOK (msgE a.hint.msg off2 hm2)
  soundness := by
    circuit_proof_start [roundMain, readInput, RoundSpec, K12FoldRound.circuit]
    obtain ⟨hx, hr0, hrho, hmsg, hn, hnext, he, hz⟩ := h_input
    have h00 := eval_word_at env _ _ hmsg off0 (by omega)
    have h01 := eval_word_at env _ _ hmsg (off0 + 1) (by omega)
    have h02 := eval_word_at env _ _ hmsg (off0 + 2) (by omega)
    have h20 := eval_word_at env _ _ hmsg off2 (by omega)
    have h21 := eval_word_at env _ _ hmsg (off2 + 1) (by omega)
    have h22 := eval_word_at env _ _ hmsg (off2 + 2) (by omega)
    have hg := K12Base.eval_ext_at env _ _ he.1 0 hd
    obtain ⟨hr, h0, h2, hc⟩ := h_holds
    simp_all only [K12ChunkRead.roundCircuit, K12ChunkRead.roundInput,
      decodeE, msgE, circuit_norm]
    simp only [← hmsg, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval] at h0 h2 hc ⊢
    exact ⟨_, _, h0, h2, hc⟩
  completeness := by
    circuit_proof_start [roundMain, readInput, RoundSpec, K12FoldRound.circuit]
    obtain ⟨hx, hr0, hrho, hmsg, hn, hnext, he, hz⟩ := h_input
    have h00 := eval_word_at env.toEnvironment _ _ hmsg off0 (by omega)
    have h01 := eval_word_at env.toEnvironment _ _ hmsg (off0 + 1) (by omega)
    have h02 := eval_word_at env.toEnvironment _ _ hmsg (off0 + 2) (by omega)
    have h20 := eval_word_at env.toEnvironment _ _ hmsg off2 (by omega)
    have h21 := eval_word_at env.toEnvironment _ _ hmsg (off2 + 1) (by omega)
    have h22 := eval_word_at env.toEnvironment _ _ hmsg (off2 + 2) (by omega)
    simp_all only [K12ChunkRead.roundCircuit, K12ChunkRead.roundInput,
      decodeE, msgE, circuit_norm]
    simpa only [← hmsg, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval]
      using h_assumptions.2

end Rows

/-- The raw coefficient represented by a message triple; no independent
decoded-view value is supplied by the caller. -/
def coefficient (x : W3 (F P)) : OnBytes.E :=
  OnBytes.E.ofTriple (wordOf x.a, wordOf x.b, wordOf x.c)

section Facts
variable (C : TypeMap) [ProvableType C] (lab : Nat) (d : Fmt.DeclaredRound) (k : Fmt.Kind)
  (hd : 0 < d.entry.drawE)

theorem start_claim (off : Nat) (hm : off + 3 ≤ msgWords d)
    (a : Input C d (F P)) (o : Cells C (F P)) (data : ProverData (F P))
    (hs : (start C lab d k hd off hm).Spec a o data) :
    o.saved = a.x.saved ∧
    toE o.claim = tw (OnBytes.maddE (coefficient (msgE a.hint.msg off hm))
      (K12FoldRound.word a.hint.drawn.elems[0]) (K12FoldRound.word a.x.claim)) := by
  obtain ⟨hr, hsave, sum, hsum, hc⟩ := hs
  refine ⟨hsave, ?_⟩
  unfold coefficient
  rw [K12Fold.tw_maddE, K12FoldRound.tw_word, K12FoldRound.tw_word,
    ← decodeE_value _ _ hsum]
  exact hc

theorem round_claim (off0 off2 : Nat) (hm0 : off0 + 3 ≤ msgWords d)
    (hm2 : off2 + 3 ≤ msgWords d)
    (a : Input C d (F P)) (o : Cells C (F P)) (data : ProverData (F P))
    (hs : (round C lab d k hd off0 off2 hm0 hm2).Spec a o data) :
    o.saved = a.x.saved ∧
    toE o.claim = tw (OnBytes.foldClaimRound (K12FoldRound.word a.x.claim)
      (coefficient (msgE a.hint.msg off0 hm0)) (coefficient (msgE a.hint.msg off2 hm2))
      (K12FoldRound.word a.hint.drawn.elems[0])) := by
  obtain ⟨hr, hsave, c0, c2, h0, h2, hc⟩ := hs
  exact ⟨hsave, K12FoldRound.spec_tie _ _ _ _ _ _ hc
    (K12FoldRound.tw_word _).symm (decodeE_value _ _ h0) (decodeE_value _ _ h2)
    (K12FoldRound.tw_word _).symm⟩

/-- Both fold shapes expose the same RC-1 link, so a prefix can accumulate
ReadChain evidence without advancing the saved whole-part state. -/
theorem start_read (off : Nat) (hm : off + 3 ≤ msgWords d)
    (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (a : Input C d (F P)) (o : Cells C (F P)) (data : ProverData (F P))
    (hs : (start C lab d k hd off hm).Spec a o data) :
    ReadSpec lab d k a.x.reader (rmsg lab d (K12ChunkRead.roundInput (readInput a)))
      (rvals d (K12ChunkRead.roundInput (readInput a))) o.reader :=
  K12ChunkRead.round_read lab d k hk hlab hw (readInput a) o.reader data hs.1

theorem round_read (off0 off2 : Nat) (hm0 : off0 + 3 ≤ msgWords d)
    (hm2 : off2 + 3 ≤ msgWords d)
    (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (a : Input C d (F P)) (o : Cells C (F P)) (data : ProverData (F P))
    (hs : (round C lab d k hd off0 off2 hm0 hm2).Spec a o data) :
    ReadSpec lab d k a.x.reader (rmsg lab d (K12ChunkRead.roundInput (readInput a)))
      (rvals d (K12ChunkRead.roundInput (readInput a))) o.reader :=
  K12ChunkRead.round_read lab d k hk hlab hw (readInput a) o.reader data hs.1

end Facts

end FlashVerify.Lane.Prox.K12ChunkFold
