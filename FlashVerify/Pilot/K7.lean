import FlashVerify.Compose.Laws
import FlashVerify.Narrow.Vertex
import FlashVerify.Transcript.Draws
import FlashVerify.Contract.Repr
import Clean.Gadgets.Bits
import Johnson.Stored.ReplySeatAt

/-!
# Step 4.5 pilot: K7, the next token

The real block is `Reply.blockAt link V` on the proof file's first-chain record `First.S`
(`Johnson/Stored/ReplySeatAt.lean`): the head's link entered and not opened, then K7's decision on
the seat `out.reply`. One round, `REPLY`, 24 bytes (one element), nothing drawn.

* **Payload** (`Payload`): the element is a token of the vocabulary: `c1 = c2 = 0`, `c0 < V`, by two
  `nb`-bit range checks (on `c0` and on `V − 1 − c0`, so a wrapped subtraction cannot pass).
  *Source:* Codex's separate prep, `reference/K7Payload.lean` (prep folder
  `~/Documents/Codex/2026-11-07/flashprove-clean-handoff-work-see-if`, 7 Nov 2026), itself built on
  our `Tables.Tok.lt_of_range`/`tok_completeness` (`305ec8f`); reviewed and imported with its input
  moved to `E3.Ext` (decision 8). Its later files (`K7Concrete`, `K7Entry`, …) are not imported:
  `k7_step` below states the same block step through `Compose.blockStep`.
* **`k7_step`**: at **any** `First.S` with the head entered and unopened and no reply heard, the real
  block on the round view of an element whose cells pass the payload steps to the record with the
  reply written, taking no column (`Contract.blockStep`, so `chainAt`'s "nothing left over" holds by
  the laws). `k7_frame`: every field but `out.reply` stays.
* **`Row`**: the K7 row's gadget on the round's three message words (as the contract's
  `roundChannel` gives them): each word range-checked to bytes (`DWord`), read as a canonical cell
  (`Draws.DrawL`), then the payload. Spec: the words are canonical, the cells are the words, and the
  payload holds. `row_step`: the row's spec gives `k7_step` on the view the words spell.
-/

namespace FlashVerify.Pilot.K7

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S HeadOwn)
open VerifiableInference.Desc.Kinds
open FlashVerify.Contract (extWordsOf roundViewOf)
open FlashVerify.E3 (Ext)
open FlashVerify.Draw (P P_eq)

/-! ## 1. The payload (from Codex's `K7Payload.lean`, input as `E3.Ext`) -/

theorem small_pow {nb : ℕ} (hp : 2 ^ (nb + 1) < P) : 2 ^ nb < P := by
  have : 2 ^ nb < 2 ^ (nb + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- Two short ranges prevent field subtraction from wrapping into a false token. -/
theorem lt_of_ranges {nb V : ℕ} (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb)
    (hp : 2 ^ (nb + 1) < P) (w : F P) (hw : w.val < 2 ^ nb)
    (hd : (((V - 1 : ℕ) : F P) - w).val < 2 ^ nb) : w.val < V := by
  have e : (((V - 1 : ℕ) : F P) - w) + w = ((V - 1 : ℕ) : F P) := sub_add_cancel _ _
  have hv := congrArg ZMod.val e
  have hpow : 2 ^ (nb + 1) = 2 ^ nb + 2 ^ nb := by rw [pow_succ]; omega
  rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- The element is a token below `V`. -/
def payloadSpec (V : ℕ) (x : Ext (F P)) : Prop := x.c1 = 0 ∧ x.c2 = 0 ∧ x.c0.val < V

def payloadMain (nb V : ℕ) (hp : 2 ^ (nb + 1) < P) (x : Var Ext (F P)) : Circuit (F P) Unit := do
  x.c1 === 0
  x.c2 === 0
  Gadgets.ToBits.rangeCheck nb (small_pow hp) x.c0
  Gadgets.ToBits.rangeCheck nb (small_pow hp) (Expression.const ((V - 1 : ℕ) : F P) - x.c0)

instance payloadElaborated (nb V : ℕ) (hp : 2 ^ (nb + 1) < P) :
    ElaboratedCircuit (F P) Ext unit (payloadMain nb V hp) := by elaborate_circuit

theorem payload_soundness (nb V : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb)
    (hp : 2 ^ (nb + 1) < P) :
    FormalAssertion.Soundness (F P) (payloadMain nb V hp) (fun _ => True) (payloadSpec V) := by
  circuit_proof_start [payloadMain, Gadgets.ToBits.rangeCheck, payloadSpec]
  obtain ⟨h1, h2, hw, hd⟩ := h_holds
  exact ⟨h1, h2, lt_of_ranges hV hbound hp _ hw hd⟩

theorem payload_completeness (nb V : ℕ) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P) :
    FormalAssertion.Completeness (F P) (payloadMain nb V hp) (fun _ => True) (payloadSpec V) := by
  circuit_proof_start [payloadMain, Gadgets.ToBits.rangeCheck, payloadSpec]
  obtain ⟨h1, h2, hw⟩ := h_spec
  refine ⟨h1, h2, by omega, ?_⟩
  have e : ((V - 1 : ℕ) : F P) - input_c0 = ((V - 1 - input_c0.val : ℕ) : F P) := by
    rw [Nat.cast_sub (show input_c0.val ≤ V - 1 by omega), ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by have := small_pow hp; omega)]
  omega

/-- **The payload assertion**: no channel, no soundness assumption. -/
def Payload (nb V : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P) :
    FormalAssertion (F P) Ext where
  main := payloadMain nb V hp
  Spec := payloadSpec V
  soundness := payload_soundness nb V hV hbound hp
  completeness := payload_completeness nb V hbound hp

/-! ## 2. The real block's step -/

/-- The element the cells spell, as upstream's element. -/
def eOf (x : Ext (F P)) : OnBytes.E := OnBytes.E.ofTriple (extWordsOf x)

/-- The round view of the K7 round with the element `x`: one element, nothing drawn. -/
def viewOf (x : Ext (F P)) : Fmt.RoundView := roundViewOf [.e (extWordsOf x)] ⟨[], [], [], none⟩

/-- The record with the reply written. -/
def writeReply (s : S) (h : OnBytes.E) : S := { s with out := { s.out with reply := some h } }

theorem u64OfF_toNat (c : F P) : (Contract.u64OfF c).toNat = c.val := by
  unfold Contract.u64OfF
  apply UInt64.toNat_ofNat_of_lt'
  exact lt_trans (ZMod.val_lt c) (by rw [P_eq]; norm_num)

/-- The payload is upstream's `isToken` on the spelled element. -/
theorem isToken_of_payload {V : ℕ} {x : Ext (F P)} (h : payloadSpec V x) :
    OnBytes.Desc.Reply.isToken V (eOf x) = true := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [OnBytes.Desc.Reply.isToken, eOf, extWordsOf, OnBytes.E.ofTriple, OnBytes.E.mk3,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, h1]; rfl
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, h2]; rfl
  · rw [u64OfF_toNat]; exact h3

/-- **K7 at any first-chain record**: the head entered and unopened, no reply heard, and an element
that passes the payload: the real block takes its round and no column, and writes the reply. -/
theorem k7_step (ft link V : ℕ) (s : S) (head : HeadOwn) (hhead : s.here = .head head)
    (hclosed : head.opened = false) (hempty : s.out.reply = none) (x : Ext (F P))
    (hpay : payloadSpec V x) :
    Contract.blockStep ft (Reply.blockAt link V) s ([viewOf x], []) = some (writeReply s (eOf x)) := by
  rw [Compose.blockStep_eq_some, Block.step_ok]
  refine ⟨rfl, rfl, ?_, rfl⟩
  show (Reply.blockAt link V).decide s [noDigest (viewOf x)] [] = _
  have ht := isToken_of_payload hpay
  unfold eOf at ht
  simp [Reply.blockAt, Reply.entered, Reply.kind, hhead, hclosed, Reply.decideE, Reply.seatAt,
    hempty, viewOf, roundViewOf, noDigest, OnBytes.Desc.Reply.readReply, ht, writeReply, eOf]

/-- **Frame**: the step writes `out.reply` and nothing else. -/
theorem k7_frame (s : S) (h : OnBytes.E) :
    writeReply s h = { s with out := { s.out with reply := some h } } ∧
      (writeReply s h).here = s.here ∧ (writeReply s h).st = s.st ∧ (writeReply s h).book = s.book ∧
      (writeReply s h).check = s.check ∧ (writeReply s h).req = s.req :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. The K7 row: from the round's message words -/

namespace Row

open FlashVerify.Narrow
open FlashVerify.Transcript.Draws (DrawL DrawLSpec)

/-- **The row's spec**: the three words are canonical, the cells are those words, and the element
is a token below `V`. -/
def Spec (V : ℕ) (msg : Vector (Word (F P)) 3) (x : Ext (F P)) : Prop :=
  (∀ j : Fin 3, msg[j].Ok ∧ msg[j].toU.toNat < P) ∧
    extWordsOf x = (msg[0].toU, msg[1].toU, msg[2].toU) ∧ payloadSpec V x

/-- What an honest round gives: canonical words whose element is a token. -/
def Honest (V : ℕ) (msg : Vector (Word (F P)) 3) : Prop :=
  (∀ j : Fin 3, msg[j].Ok ∧ msg[j].toU.toNat < P) ∧
    msg[1].toU = 0 ∧ msg[2].toU = 0 ∧ msg[0].toU.toNat < V

variable (nb V : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P)

def main (msg : Var (ProvableVector Word 3) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let _ ← DWord.circuit msg[0]
  let _ ← DWord.circuit msg[1]
  let _ ← DWord.circuit msg[2]
  let c0 ← DrawL msg[0]
  let c1 ← DrawL msg[1]
  let c2 ← DrawL msg[2]
  Payload nb V hV hbound hp ⟨c0, c1, c2⟩
  return ⟨c0, c1, c2⟩

instance elaborated : ElaboratedCircuit (F P) (ProvableVector Word 3) Ext (main nb V hV hbound hp) := by
  elaborate_circuit

theorem soundness : GeneralFormalCircuit.Soundness (Input := ProvableVector Word 3) (Output := Ext)
    (F P) (main nb V hV hbound hp) (fun _ _ => True) (fun m x _ => Spec V m x) := by
  circuit_proof_start [main, DWord.circuit, DWord.Spec, DrawL, DrawLSpec, Payload]
  obtain ⟨⟨n0, p0⟩, ⟨n1, p1⟩, ⟨n2, p2⟩, q0, q1, q2, hpay⟩ := h_holds
  have e : ∀ j (hj : j < 3), ProvableStruct.eval env input_var[j] = input[j] := fun j hj => by
    rw [← h_input, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [e 0 (by omega)] at p0 q0 hpay ⊢
  rw [e 1 (by omega)] at p1 q1 hpay ⊢
  rw [e 2 (by omega)] at p2 q2 hpay ⊢
  have o0 : input[0].Ok := p0 ▸ (packV_ok n0).1
  have o1 : input[1].Ok := p1 ▸ (packV_ok n1).1
  have o2 : input[2].Ok := p2 ▸ (packV_ok n2).1
  obtain ⟨l0, v0⟩ := q0 o0
  obtain ⟨l1, v1⟩ := q1 o1
  obtain ⟨l2, v2⟩ := q2 o2
  refine ⟨fun j => ?_, ?_, hpay⟩
  · fin_cases j
    · exact ⟨o0, l0⟩
    · exact ⟨o1, l1⟩
    · exact ⟨o2, l2⟩
  · simp only [extWordsOf, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat]; exact v0
    · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat]; exact v1
    · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat]; exact v2

theorem completeness : GeneralFormalCircuit.Completeness (Input := ProvableVector Word 3)
    (Output := Ext) (F P) (main nb V hV hbound hp) (fun m _ _ => Honest V m)
    (fun m x _ => Spec V m x) := by
  circuit_proof_start [main, DWord.circuit, DWord.Spec, DrawL, DrawLSpec, Payload]
  obtain ⟨hw, h1, h2, h0⟩ := h_assumptions
  obtain ⟨-, -, -, q0, q1, q2⟩ := h_env
  have e : ∀ j (hj : j < 3), ProvableStruct.eval env.toEnvironment input_var[j] = input[j] :=
    fun j hj => by rw [← h_input, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [e 0 (by omega)] at q0 ⊢
  rw [e 1 (by omega)] at q1 ⊢
  rw [e 2 (by omega)] at q2 ⊢
  obtain ⟨o0, l0⟩ := hw 0
  obtain ⟨o1, l1⟩ := hw 1
  obtain ⟨o2, l2⟩ := hw 2
  have v0 := (q0 ⟨o0, l0⟩).2.2
  have v1 := (q1 ⟨o1, l1⟩).2.2
  have v2 := (q2 ⟨o2, l2⟩).2.2
  have hpay : payloadSpec V ⟨input[0].lo + input[0].hi * 4294967296,
      input[1].lo + input[1].hi * 4294967296, input[2].lo + input[2].hi * 4294967296⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · apply (ZMod.val_eq_zero _).mp; rw [v1, h1]; rfl
    · apply (ZMod.val_eq_zero _).mp; rw [v2, h2]; rfl
    · show ZMod.val _ < V; rw [v0]; exact h0
  refine ⟨⟨o0, o1, o2, ⟨o0, l0⟩, ⟨o1, l1⟩, ⟨o2, l2⟩, hpay⟩, fun j => ?_, ?_, hpay⟩
  · fin_cases j
    · exact ⟨o0, l0⟩
    · exact ⟨o1, l1⟩
    · exact ⟨o2, l2⟩
  · simp only [extWordsOf, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat]; exact v0
    · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat]; exact v1
    · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat]; exact v2

/-- **The K7 row's gadget** (24 byte cells, 3 `DrawL` cells, the payload's `2 nb` bit cells). -/
def circuit : GeneralFormalCircuit (F P) (ProvableVector Word 3) Ext where
  main := main nb V hV hbound hp
  elaborated := elaborated nb V hV hbound hp
  Spec m x _ := Spec V m x
  ProverAssumptions m _ _ := Honest V m
  ProverSpec m x _ := Spec V m x
  soundness := soundness nb V hV hbound hp
  completeness := completeness nb V hV hbound hp

end Row

theorem toList3 {α : Type} (v : Vector α 3) : v.toList = [v[0], v[1], v[2]] := by
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [_, _, _], _ => rfl

/-- **The row's spec gives the real block's step**, on the view whose one item is the round's
message (its bytes are the round fact's words: `messageBytesOf` of the view's items is
`wordsBA` of the message, the form the contract's `RoundOK` hashes). -/
theorem row_step {V : ℕ} {msg : Vector (Narrow.Word (F P)) 3} {x : Ext (F P)} (h : Row.Spec V msg x)
    (ft link : ℕ) (s : S) (head : HeadOwn) (hhead : s.here = .head head)
    (hclosed : head.opened = false) (hempty : s.out.reply = none) :
    Contract.blockStep ft (Reply.blockAt link V) s ([viewOf x], []) = some (writeReply s (eOf x)) ∧
      eOf x = OnBytes.E.ofTriple (msg[0].toU, msg[1].toU, msg[2].toU) ∧
      Contract.messageBytesOf [.e (extWordsOf x)] =
        Transcript.Call.wordsBA (msg.toList.map Contract.wordOf) := by
  refine ⟨k7_step ft link V s head hhead hclosed hempty x h.2.2, by rw [eOf, h.2.1], ?_⟩
  rw [h.2.1, toList3]
  simp only [Contract.messageBytesOf, List.map_cons, List.map_nil, Fmt.spellGot, Fmt.cat,
    List.foldl_cons, List.foldl_nil, ByteArray.empty_append, Fmt.ext, Transcript.Call.wordsBA,
    ByteArray.append_assoc, ByteArray.append_empty]
  rfl


/-- **Cells of the K7 row: `27 + 2 nb`** (24 byte cells, three `DrawL` inverse cells, two `nb`-bit
range checks). At the stored files' vocabulary `V = 202048` (18 bits): 63 cells. -/
theorem row_localLength (nb V : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P)
    (m : Var (ProvableVector Narrow.Word 3) (F P)) :
    (Row.circuit nb V hV hbound hp).localLength m = 27 + 2 * nb := by
  simp only [Row.circuit, circuit_norm, Row.main, Payload, payloadMain, Narrow.DWord.circuit,
    Narrow.DWord.main, Transcript.Draws.DrawL, Transcript.Draws.drawLMain,
    Gadgets.ToBits.rangeCheck]
  omega

end FlashVerify.Pilot.K7
