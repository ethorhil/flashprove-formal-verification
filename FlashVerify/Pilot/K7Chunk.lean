import FlashVerify.Pilot.K7
import FlashVerify.Pilot.RoundFact
import FlashVerify.Pilot.CutHash
import FlashVerify.Compose.StateBytes
import FlashVerify.Contract.Compose

/-!
# Step 4.5 pilot: the K7 chunk at the part level (value level)

The chunk template on the smallest real case. The carried state is the part of the arm state the
K7 block reads and writes — whether the head's link is entered and unopened, the reply seat — plus
the chain value of the transcript. One position: the `REPLY` round (`Chain.queryW`, kind
`nothing`, no work, no draw) and the block's decision (`Pilot.K7.k7_step` at `First.S`: entered,
nothing heard, a token ⇒ the reply written).

* `K7P`, `q7 lab r V`: the part state and its one-step sequence (`Contract.SeqSpec`).
* `K7Cells` (13 cells), `R7`, `cuts7`, `sb7` (canonical bytes, `Compose.stateBytesFor`).
* **`chunk_of_facts`**: the chunk row's facts — the entry flags, the K7 row's spec, the round fact
  (`Contract.RoundOK`) and the two cut digests — give `Compose.ChunkSpec` for chunk 0 of 1, and so
  `ChunkSpecR` (`ChunkSpec.toR`). The chunk's ensemble soundness is that theorem behind CLean's
  table soundness.

The lift to the arm state: at any `First.S` whose head is entered and unopened and whose reply is
empty, the same round makes the real block step (`K7.k7_step`/`row_step`); the rest of `First.S`
is untouched (`K7.k7_frame`). A whole-state cut adds the rest of `First.S` to the carried state
through a log (`Pilot.Ser`, 4.7).
-/

namespace FlashVerify.Pilot.K7Chunk

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Draw (P_eq)

/-- The part of the state K7 touches, and the chain value. -/
structure K7P where
  ent : Bool
  reply : Option OnBytes.E
  rho : ByteArray

/-- The `REPLY` round's element from its three message words. -/
def elemOf (ws : List UInt64) : OnBytes.E := OnBytes.E.ofTriple (ws.getD 0 0, ws.getD 1 0, ws.getD 2 0)

/-- **The one-step part sequence**: the round's query on the chain value, then K7's decision. -/
def q7 (lab r V : ℕ) : SeqSpec where
  σ := K7P
  ω := fun _ => List UInt64 × ℕ
  step := fun k p w =>
    if k = 0 then
      match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, p.rho, r⟩ (wordsBA w.1) .nothing 0 w.2 0 with
      | some (c, _) =>
        if p.ent = true ∧ p.reply = none ∧ w.1.length = 3 ∧
            OnBytes.Desc.Reply.isToken V (elemOf w.1) = true then
          some ⟨true, some (elemOf w.1), c.rho⟩
        else none
      | none => none
    else none
  len := 1
  inh := fun _ => ⟨([], 0)⟩

/-- The carried cells: entered flag, reply-present flag, the reply, the chain value. -/
structure K7Cells (F : Type) where
  ent : F
  rp : F
  e : Ext F
  rho : Vector (Word F) 4
deriving ProvableStruct

theorem k7Cells_size : ProvableType.size K7Cells = 13 := rfl

def absP (x : K7Cells (F P)) : K7P :=
  ⟨decide (x.ent = 1), if x.rp = 1 then some (K7.eOf x.e) else none,
    wordsBA (x.rho.toList.map Word.toU)⟩

def R7 : StateRel K7P where
  Cells := K7Cells
  abs := absP

def cuts7 (lab r V : ℕ) : Cuts (q7 lab r V) 1 where
  pos i := i
  zero := rfl
  last := rfl
  mono _ _ := Nat.le_succ _

def sb7 : StateBytes R7.Cells (8 * ProvableType.size K7Cells) :=
  (Compose.stateBytesFor R7).toStateBytes

/-- The cells after the step: entered, reply present, the reply's cells, the next chain value. -/
def after (e : Ext (F P)) (nxt : Vector (Word (F P)) 4) : K7Cells (F P) := ⟨1, 1, e, nxt⟩

theorem one_ne_zero' : (1 : F P) ≠ 0 := by
  haveI : Fact (1 < P) := ⟨by rw [show P = Code.pGold from rfl, Code.pGold_eq]; norm_num⟩
  exact one_ne_zero

theorem elemOf_msg (msg : Vector (Word (F P)) 3) :
    elemOf (msg.toList.map Word.toU) = OnBytes.E.ofTriple (msg[0].toU, msg[1].toU, msg[2].toU) := by
  rw [K7.toList3]; rfl

/-- **The chunk row's facts give the chunk spec.** -/
theorem chunk_of_facts (lab r V : ℕ) (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48) {nP nO : ℕ}
    (pub : PubIn nP nO (F P)) (x : K7Cells (F P)) (msg : Vector (Word (F P)) 3) (nonce : Word (F P))
    (nxt : Vector (Word (F P)) 4) (e : Ext (F P)) (drawn : DrawnCells ⟨"REPLY", 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ false (F P))
    (hent : x.ent = 1) (hrp : x.rp = 0) (hrow : K7.Row.Spec V msg e)
    (hround : RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), x.rho, msg, nonce, nxt, drawn⟩ :
      RoundMsg 3 _ false (F P)))
    (dIn dOut : Digest32 (F P)) (hdIn : digestOf dIn = stateHash (sb7.enc x))
    (hdOut : digestOf dOut = stateHash (sb7.enc (after e nxt))) :
    ChunkSpec R7 (cuts7 lab r V) sb7 (fun _ _ => True) (fun _ _ => True) 0 ⟨pub, dIn, dOut⟩ := by
  refine ⟨x, after e nxt, hdIn, hdOut, ?_, fun _ => trivial, fun _ => trivial⟩
  obtain ⟨blocks, hq, -⟩ := hround
  have hP : ∀ y : ℕ, y < 2 ^ 48 → ((y : F P)).val = y := fun y hy =>
    ZMod.val_natCast_of_lt (lt_trans hy (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num))
  dsimp only at hq
  rw [hP lab hlab, hP r hr] at hq
  simp only [wordOf] at hq
  refine ⟨fun _ => (msg.toList.map Word.toU, nonce.toU.toNat), ?_⟩
  show ((q7 lab r V).step 0 (absP x) (msg.toList.map Word.toU, nonce.toU.toNat)).bind
    ((q7 lab r V).runFrom _ 1 0) = some (absP (after e nxt))
  have ht : OnBytes.Desc.Reply.isToken V (elemOf (msg.toList.map Word.toU)) = true := by
    rw [elemOf_msg, ← hrow.2.1]
    exact K7.isToken_of_payload hrow.2.2
  simp only [q7, ↓reduceIte, absP, hent, hrp]
  erw [hq]
  simp only [decide_true, show ((0 : F P) = 1) = False from propext ⟨fun h => one_ne_zero' h.symm,
    False.elim⟩, ↓reduceIte, List.length_map, Vector.length_toList, true_and]
  rw [if_pos ht]
  show some _ = some _
  simp only [after, absP, decide_true, ↓reduceIte, elemOf_msg, K7.eOf, hrow.2.1]
  rfl

/-! ## The chunk row -/

section Row

open FlashVerify.Narrow
open FlashVerify.Narrow.NVertex (dBytes)

/-- The `REPLY` round's plan entry. -/
def eR : Fmt.Entry := ⟨"REPLY", 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The chunk fact: the chunk's public cells, guaranteed to satisfy the chunk spec. -/
def chunkChannel (lab r V nP nO : ℕ) : Channel (F P) (ChunkPub nP nO) where
  name := "chunk"
  Guarantees c _ := ChunkSpecR R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (fun _ _ => True) 0 c

structure In (nP nO : ℕ) (F : Type) where
  pub : PubIn nP nO F
  x : K7Cells F
  msg : Vector (Word F) 3
  nonce : Word F
  nxt : Vector (Word F) 4
  mult : F
deriving ProvableStruct

/-- No draws, as cells. -/
def noDraws : Var (DrawnCells eR false) (F P) := ⟨#v[], #v[], #v[], #v[]⟩

theorem toElems_x (env : Environment (F P)) (a b c0 c1 c2 : Expression (F P))
    (rho : Vector (Word (Expression (F P))) 4) (x : K7Cells (F P)) (h1 : Expression.eval env a = x.ent)
    (h2 : Expression.eval env b = x.rp) (h3 : Expression.eval env c0 = x.e.c0)
    (h4 : Expression.eval env c1 = x.e.c1) (h5 : Expression.eval env c2 = x.e.c2)
    (h6 : eval env rho = x.rho) :
    Vector.map (Expression.eval env)
      (ProvableType.toElements (⟨a, b, ⟨c0, c1, c2⟩, rho⟩ : Var K7Cells (F P))) =
      ProvableType.toElements x := by
  rw [← ProvableType.toElements_eval]
  congr 1
  rcases x with ⟨xe, xr, ⟨x0, x1, x2⟩, xrho⟩
  simp only at h1 h2 h3 h4 h5 h6
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  simp only [circuit_norm, explicit_provable_type]

theorem toElems_after (env : Environment (F P)) (m : Vector (Word (Expression (F P))) 3)
    (nxt : Vector (Word (Expression (F P))) 4) (nv : Vector (Word (F P)) 4) (hn : eval env nxt = nv) :
    Vector.map (Expression.eval env)
      (ProvableType.toElements (⟨1, 1, ⟨m[0].lo + m[0].hi * 4294967296, m[1].lo + m[1].hi * 4294967296,
        m[2].lo + m[2].hi * 4294967296⟩, nxt⟩ : Var K7Cells (F P))) =
      ProvableType.toElements (after ⟨(ProvableStruct.eval env m[0]).lo +
          (ProvableStruct.eval env m[0]).hi * 4294967296,
        (ProvableStruct.eval env m[1]).lo + (ProvableStruct.eval env m[1]).hi * 4294967296,
        (ProvableStruct.eval env m[2]).lo + (ProvableStruct.eval env m[2]).hi * 4294967296⟩ nv) := by
  rw [← ProvableType.toElements_eval]
  congr 1
  rw [← hn]
  simp only [after, circuit_norm, explicit_provable_type]

variable (lab r nb V nP nO : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P)

def main (i : Var (In nP nO) (F P)) : Circuit (F P) Unit := do
  i.x.ent === 1
  i.x.rp === 0
  let e ← K7.Row.circuit nb V hV hbound hp i.msg
  (roundChannel 3 eR false .nothing 0 0).pull
    ⟨Expression.const (lab : F P), Expression.const (r : F P), i.x.rho, i.msg, i.nonce, i.nxt, noDraws⟩
  let dIn ← CutHash.circuit 13 (by omega) (by norm_num) (ProvableType.toElements i.x)
  let dOut ← CutHash.circuit 13 (by omega) (by norm_num)
    (ProvableType.toElements (⟨1, 1, e, i.nxt⟩ : Var K7Cells (F P)))
  let a0 ← DWord.circuit dIn[0]
  let a1 ← DWord.circuit dIn[1]
  let a2 ← DWord.circuit dIn[2]
  let a3 ← DWord.circuit dIn[3]
  let b0 ← DWord.circuit dOut[0]
  let b1 ← DWord.circuit dOut[1]
  let b2 ← DWord.circuit dOut[2]
  let b3 ← DWord.circuit dOut[3]
  (chunkChannel lab r V nP nO).emit i.mult ⟨i.pub, dBytes a0 a1 a2 a3, dBytes b0 b1 b2 b3⟩

set_option maxHeartbeats 4000000 in
instance elaborated : ElaboratedCircuit (F P) (In nP nO) unit (main lab r nb V nP nO hV hbound hp) := by
  elaborate_circuit

omit hV hbound hp in
/-- **The row's facts on values give the chunk fact's guarantee.** -/
theorem chunk_of_row (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48) (pub : PubIn nP nO (F P))
    (x : K7Cells (F P)) (msg : Vector (Word (F P)) 3) (nonce : Word (F P)) (nxt : Vector (Word (F P)) 4)
    (E : Ext (F P)) (hent : x.ent = 1) (hrp : x.rp = 0) (hrow : K7.Row.Spec V msg E)
    (hround : RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), x.rho, msg, nonce, nxt,
      ⟨#v[], #v[], #v[], #v[]⟩⟩ : RoundMsg 3 eR false (F P)))
    (DIN DOUT : Vector (Word (F P)) 4)
    (hin : CutHash.Spec (ProvableType.toElements x) DIN)
    (hout : CutHash.Spec (ProvableType.toElements (after E nxt)) DOUT)
    (a0 a1 a2 a3 b0 b1 b2 b3 : U64 (F P))
    (ha0 : DWord.Spec DIN[0] a0) (ha1 : DWord.Spec DIN[1] a1) (ha2 : DWord.Spec DIN[2] a2)
    (ha3 : DWord.Spec DIN[3] a3) (hb0 : DWord.Spec DOUT[0] b0) (hb1 : DWord.Spec DOUT[1] b1)
    (hb2 : DWord.Spec DOUT[2] b2) (hb3 : DWord.Spec DOUT[3] b3) :
    ChunkSpecR R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (fun _ _ => True) 0
      ⟨pub, dBytes a0 a1 a2 a3, dBytes b0 b1 b2 b3⟩ := by
  have hd : ∀ (D : Vector (Word (F P)) 4) (y : K7Cells (F P)) (c0 c1 c2 c3 : U64 (F P)),
      CutHash.Spec (ProvableType.toElements y) D → DWord.Spec D[0] c0 → DWord.Spec D[1] c1 →
      DWord.Spec D[2] c2 → DWord.Spec D[3] c3 →
      digestOf (dBytes c0 c1 c2 c3) = stateHash (sb7.enc y) := by
    intro D y c0 c1 c2 c3 hs h0 h1 h2 h3
    have t : ∀ (w : Word (F P)) (c : U64 (F P)), DWord.Spec w c → G.toU c = w.toU :=
      fun w c h => by rw [← (packV_ok h.1).2, h.2]
    unfold digestOf dBytes
    rw [← Bytes.bytes32_toBA h0.1 h1.1 h2.1 h3.1 0 0 0 0, Leaf.bytes32_eq]
    simp only [t _ _ h0, t _ _ h1, t _ _ h2, t _ _ h3]
    rw [show [D[0].toU, D[1].toU, D[2].toU, D[3].toU] = D.toList.map Word.toU by
      rw [Log.Absorb.toList4]; rfl, hs.2]
    show _ = stateHash (Ledger.stateBytesCanon R7 y)
    unfold Ledger.stateBytesCanon Log.cellBytes
    rw [List.map_map]
    rfl
  exact ChunkSpec.toR (chunk_of_facts lab r V hlab hr pub x msg nonce nxt E _ hent hrp hrow hround
    _ _ (hd DIN x a0 a1 a2 a3 hin ha0 ha1 ha2 ha3) (hd DOUT _ b0 b1 b2 b3 hout hb0 hb1 hb2 hb3))

omit hV hbound hp in
theorem drawn_nil (d : DrawnCells eR false (F P)) : d = ⟨#v[], #v[], #v[], #v[]⟩ := by
  rcases d with ⟨a, b, c, dd⟩
  have h1 : a = #v[] := Vector.ext fun i hi => by simp [eR] at hi
  have h2 : b = #v[] := Vector.ext fun i hi => by simp [eR] at hi
  have h3 : c = #v[] := Vector.ext fun i hi => by simp [eR] at hi
  have h4 : dd = #v[] := Vector.ext fun i hi => by simp [sealCount] at hi
  rw [h1, h2, h3, h4]

set_option maxHeartbeats 8000000 in
theorem soundness (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48) :
    GeneralFormalCircuit.Soundness (Input := In nP nO) (Output := unit) (F P)
      (main lab r nb V nP nO hV hbound hp) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, K7.Row.circuit, CutHash.circuit, DWord.circuit, DWord.Spec,
    roundChannel, chunkChannel]
  obtain ⟨-, ⟨e1, e2, ⟨e3, e4, e5⟩, e6⟩, em, ⟨en0, en1⟩, enx, -⟩ := h_input
  obtain ⟨hent, hrp, hrow, hround, hin, hout, ⟨n0, p0⟩, ⟨n1, p1⟩, ⟨n2, p2⟩, ⟨n3, p3⟩, ⟨n4, p4⟩,
    ⟨n5, p5⟩, ⟨n6, p6⟩, ⟨n7, p7⟩⟩ := h_holds
  intro _
  rw [drawn_nil (ProvableStruct.eval env noDraws)] at hround
  simp only [← ProvableStruct.eval_eq_eval, getElem_eval_vector] at p0 p1 p2 p3 p4 p5 p6 p7
  rw [NVertex.map_dBytes, NVertex.map_dBytes]
  rw [toElems_x env _ _ _ _ _ _ ⟨input_x_ent, input_x_rp, ⟨input_x_e_c0, input_x_e_c1, input_x_e_c2⟩,
    input_x_rho⟩ e1 e2 e3 e4 e5 e6] at hin
  rw [toElems_after env input_var_msg input_var_nxt input_nxt enx] at hout
  exact chunk_of_row lab r nb V nP nO hlab hr
    ⟨input_pub_commitment, input_pub_prompt, input_pub_output⟩
    ⟨input_x_ent, input_x_rp, ⟨input_x_e_c0, input_x_e_c1, input_x_e_c2⟩, input_x_rho⟩ input_msg
    ⟨input_nonce_lo, input_nonce_hi⟩ input_nxt _ hent hrp hrow hround _ _ hin hout _ _ _ _ _ _ _ _
    ⟨n0, p0⟩ ⟨n1, p1⟩ ⟨n2, p2⟩ ⟨n3, p3⟩ ⟨n4, p4⟩ ⟨n5, p5⟩ ⟨n6, p6⟩ ⟨n7, p7⟩

set_option maxHeartbeats 8000000 in
theorem completeness : GeneralFormalCircuit.Completeness (Input := In nP nO) (Output := unit) (F P)
    (main lab r nb V nP nO hV hbound hp)
    (fun i _ _ => i.x.ent = 1 ∧ i.x.rp = 0 ∧ K7.Row.Honest V i.msg ∧
      RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), i.x.rho, i.msg, i.nonce, i.nxt,
        ⟨#v[], #v[], #v[], #v[]⟩⟩ : RoundMsg 3 eR false (F P))) (fun _ _ _ => True) := by
  circuit_proof_start [main, K7.Row.circuit, CutHash.circuit, DWord.circuit, DWord.Spec,
    roundChannel, chunkChannel]
  obtain ⟨h1, h2, h3, h4⟩ := h_assumptions
  obtain ⟨-, hin, hout, -⟩ := h_env
  have hok := hin.1
  have hok' := hout.1
  clear hin hout
  simp only [Nat.zero_lt_succ, gt_iff_lt, ↓reduceIte] at hok hok' ⊢
  simp only [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
  refine ⟨h1, h2, h3, ?_, hok 0, hok 1, hok 2, hok 3, hok' 0, hok' 1, hok' 2, hok' 3⟩
  rw [drawn_nil (eval env.toEnvironment noDraws)]
  exact h4

end Row

end FlashVerify.Pilot.K7Chunk
