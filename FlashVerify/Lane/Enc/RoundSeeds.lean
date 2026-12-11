import FlashVerify.Pilot.RoundFactD
import FlashVerify.Transcript.DrawKinds

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A `seeds` round-fact row for any number of seeds

K1-C's `rowS` (`K1ChunkRound`) is `RoundFactD.main` at kind `seeds`: it serves a round with **one**
seed only, since `RoundFactD.main` puts the non-zero elements last, and with one seed the seed's
factor is the last element. A round of kind `seeds` with `s = e.drawNZ` seeds lays its `e.drawE`
elements out as (`Transcript.DrawKinds.drawRound_seeds`): seed `i` takes the `v + 1` elements
`(v + 1) i, …, (v + 1) i + v` (`v = seedV e` coordinates, then the factor, which must not be 0),
then `seedA e` plain elements follow. So the factors sit inside the list, at `fac e i = (v + 1) i + v`.

`row`: the round-fact row for this layout, with `s` a plan parameter (never unrolled):
* the counter as a cell and `QueryC` at the hashed index `r + 1` (as `RoundFactD.main`);
* `DrawE` on every element (`Circuit.map` over the `e.drawE` elements);
* `NonZero` on each seed's factor (`Circuit.forEach` over the `s` factors);
* the push of the round's message on `round:<name>` with the contract's `RoundOK .seeds`.

* `drawn_eq`: the pushed drawn cells are FlashProve's `drawRound .two e .seeds row` (any `s ≥ 1`).
* `roundOK_of`, `soundness`: sound against the round fact.
* `completeness`: an honest round (`Assumptions`: query at round `r`, every element's words below
  `P`, every factor not 0 on its first try) passes.
At `e.drawNZ = 1` this is K1-C's row up to the order of the gadgets (`fac e 0 = e.drawE - 1`).
-/

namespace FlashVerify.Lane.Enc.RoundSeeds

open FlashVerify.Contract (RoundMsg roundChannel RoundOK wordOf drawnOf extWordsOf DrawnCells sealCount)
open FlashVerify.Narrow
open FlashVerify.Transcript
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Transcript.Draws (DrawE DrawESpec NonZero W3 rowCall rowWord rowWord_lt msgBlocks
  elemAt Below)
open FlashVerify.Transcript.DrawKinds (seedV seedA seed_count factor_lt)
open FlashVerify.Pilot.RoundFactD (RowIn rowCall_lt rowAt_toU idx_toNat outV lab_val ext_of w3_facts
  w3At eval_outE drawE_localLength WordsOk toE_ne_zero_of)
open FlashVerify.Pilot.RoundFact (nextOf eval_nextOf nc nh half_nextOf)
open FlashVerify.Draw (P P_eq)
open FlashVerify.E3 (toE)

/-- Seed `i`'s factor: element `(v + 1) i + v`. -/
def fac (e : Fmt.Entry) (i : ℕ) : ℕ := (seedV e + 1) * i + seedV e

/-! ## The layout of a round of seeds -/

theorem drawnOf_plain {e : Fmt.Entry} (d : DrawnCells e false (F P)) (hp : e.poss = 0)
    (ht : e.trits = 0) : drawnOf d = ⟨d.elems.toList.map extWordsOf, [], [], none⟩ := by
  have h2 : d.poss.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hp])
  have h3 : d.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [ht])
  have h4 : d.digest.toList = [] := List.eq_nil_of_length_eq_zero (by simp [sealCount])
  unfold drawnOf
  rw [h2, h3, h4]
  rfl

theorem ofFn_range {α : Type} (g : ℕ → α) (n : ℕ) :
    List.ofFn (n := n) (fun i => g i.val) = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

theorem flat_range {α : Type} (g : ℕ → α) (b : ℕ) : ∀ a : ℕ,
    ((List.range a).map fun i => (List.range b).map fun j => g (b * i + j)).flatten =
      (List.range (b * a)).map g
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flat_range g b a, Nat.mul_succ,
      List.range_add, List.map_append, List.map_map]
    simp [Function.comp_def]

/-- **The seeds' layout is the plain order**: seed `i`'s `b` elements, `a` seeds, then `c` more. -/
theorem layout {α : Type} (g : ℕ → α) (b a c : ℕ) :
    (List.ofFn (n := a) fun i => List.ofFn (n := b) fun j => g (b * i.val + j.val)).flatten ++
      List.ofFn (n := c) (fun j => g (b * a + j.val)) = (List.range (b * a + c)).map g := by
  have h1 : (List.ofFn (n := a) fun i => List.ofFn (n := b) fun j => g (b * i.val + j.val)) =
      (List.range a).map fun i => (List.range b).map fun j => g (b * i + j) := by
    rw [← ofFn_range (fun i => (List.range b).map fun j => g (b * i + j)) a]
    congr 1
    funext i
    exact ofFn_range (fun j => g (b * i.val + j)) b
  rw [h1, flat_range, ofFn_range (fun j => g (b * a + j)) c, List.range_add, List.map_append,
    List.map_map]
  rfl

/-- **The drawn cells of a round of `s` seeds are FlashProve's draws** (no positions or trits):
element `i` a `DrawE` of row words `3 i …`, every seed's factor not 0. -/
theorem drawn_eq (e : Fmt.Entry) (row : Fmt.Row) (hp : e.poss = 0) (ht : e.trits = 0)
    (hle : e.drawNZ ≤ e.drawE)
    (xs : Fin e.drawE → W3 (F P)) (ys : Fin e.drawE → E3.Ext (F P))
    (hx : ∀ i : Fin e.drawE, (xs i).a.toU = row (3 * i) ∧
      (xs i).b.toU = row (3 * i + 1) ∧ (xs i).c.toU = row (3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i))
    (hz : ∀ (i : ℕ) (hi : i < e.drawNZ), toE (ys ⟨fac e i, factor_lt e hle i hi⟩) ≠ 0)
    (d : DrawnCells e false (F P)) (hd' : ∀ i : Fin e.drawE, d.elems[i] = ys i) :
    drawnOf d = Fmt.drawRound .two e .seeds row := by
  rw [DrawKinds.drawRound_seeds_of_specs e row hle xs ys
    (fun i => by simp only [hp, Nat.zero_add]; exact hx i) hy hz]
  rw [drawnOf_plain d hp ht]
  have hP : List.ofFn (n := e.poss) (fun i => (row i).toNat % 2 ^ e.logN) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [hp])
  have hT : Fmt.tritsOf (DrawKinds.tritWords e row) e.trits = [] := by
    simp [DrawKinds.tritWords, ht, Fmt.tritsOf]
  have hA : (List.ofFn (n := seedA e)
      (fun j => elemAt row (e.poss + 3 * ((seedV e + 1) * e.drawNZ) + 3 * j))) =
      List.ofFn (n := seedA e) (fun j => (fun k => elemAt row (e.poss + 3 * k))
        ((seedV e + 1) * e.drawNZ + j.val)) := by
    congr 1; funext j; simp only [Nat.mul_add, Nat.add_assoc]
  have hL := layout (fun k => elemAt row (e.poss + 3 * k)) (seedV e + 1) e.drawNZ (seedA e)
  rw [hP, hT, hA, hL, seed_count e hle]
  have hE : d.elems.toList.map extWordsOf = (List.range e.drawE).map fun k => elemAt row (e.poss + 3 * k) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < e.drawE := by simpa using h1
    simp only [List.getElem_map, Vector.getElem_toList, List.getElem_range]
    have := hd' ⟨j, hj⟩
    simp only [Fin.getElem_fin] at this
    rw [this, hp, Nat.zero_add]
    exact ext_of (hy _) (hx ⟨j, hj⟩)
  rw [hE]

/-- **The round guarantee from the row's facts** (kind `seeds`, any number of seeds). -/
theorem roundOK_of {n : ℕ} (lab : ℕ) (w K : ℕ) (e : Fmt.Entry)
    (hlab : lab < 2 ^ 48) (hp : e.poss = 0) (ht : e.trits = 0) (hle : e.drawNZ ≤ e.drawE)
    (hK : 3 * e.drawE ≤ 4 * K)
    (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (rv zv : F P)
    (rho : Vector (Word (F P)) 4) (msg : Vector (Word (F P)) n) (nonce : Word (F P))
    (hz : (rv + 1) * zv - 1 = 0)
    (HQ : QueryC.Spec lab .seeds w K ⟨⟨rv + 1, 0⟩, rho, msg, nonce⟩ CS)
    (X : ℕ → W3 (F P))
    (hX : ∀ i (h : 3 * i + 2 < 4 * K),
      (X i).a = (CS[rowCall w (3 * i)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i)]'
        (rowWord_lt w _) ∧
      (X i).b = (CS[rowCall w (3 * i + 1)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 1)]'
        (rowWord_lt w _) ∧
      (X i).c = (CS[rowCall w (3 * i + 2)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 2)]'
        (rowWord_lt w _))
    (HP : ∀ i : Fin e.drawE, (X i).a.Ok ∧ (X i).b.Ok ∧ (X i).c.Ok → DrawESpec (X i) (outV (X i)))
    (HN : ∀ i : Fin e.drawNZ, toE (outV (X (fac e i))) ≠ 0)
    (D : DrawnCells e false (F P)) (hD : ∀ i : Fin e.drawE, D.elems[i] = outV (X i)) :
    RoundOK .seeds w K (⟨((lab : ℕ) : F P), rv, rho, msg, nonce, nextOf w K CS, D⟩ :
      RoundMsg n e false (F P)) := by
  have hQ := HQ rv.val (idx_toNat hz)
  unfold Query.Spec at hQ
  obtain ⟨hq, hok⟩ := hQ
  refine ⟨msgBlocks w K CS, ?_, ?_⟩
  · show Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨((lab : ℕ) : F P).val, _, rv.val⟩
      _ .seeds w _ K = _
    rw [lab_val lab hlab]
    rw [show (wordsBA ((nextOf w K CS).toList.map wordOf)) =
      wordsBA (Query.half (Query.csW CS (nc w)) (nh w)) from congrArg wordsBA (half_nextOf w K CS)]
    exact hq
  · have wok : ∀ i : Fin e.drawE, (X i).a.Ok ∧ (X i).b.Ok ∧ (X i).c.Ok := by
      intro i
      have hi := i.isLt
      obtain ⟨a, b, c⟩ := hX i (by omega)
      rw [a, b, c]
      exact ⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩,
        hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩,
        hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩⟩
    have wrow : ∀ i : Fin e.drawE, (X i).a.toU = Fmt.rowOf (msgBlocks w K CS) (3 * i) ∧
        (X i).b.toU = Fmt.rowOf (msgBlocks w K CS) (3 * i + 1) ∧
        (X i).c.toU = Fmt.rowOf (msgBlocks w K CS) (3 * i + 2) := by
      intro i
      have hi := i.isLt
      obtain ⟨a, b, c⟩ := hX i (by omega)
      rw [a, b, c, rowAt_toU w K CS _ (by omega), rowAt_toU w K CS _ (by omega),
        rowAt_toU w K CS _ (by omega)]
      exact ⟨rfl, rfl, rfl⟩
    exact drawn_eq e _ hp ht hle (fun i => X i) (fun i => outV (X i)) wrow
      (fun i => HP i (wok i)) (fun i hi => HN ⟨i, hi⟩) D hD

/-! ## The row -/

/-- The honest prover's draws: every element's words below `P` and every factor not 0 on its first
try (Contract/Statement.lean's first-try exception, for a round of seeds). -/
def FirstTry (e : Fmt.Entry) (row : Fmt.Row) : Prop :=
  Below row 0 (3 * e.drawE) ∧ ∀ i, i < e.drawNZ → elemAt row (3 * fac e i) ≠ (0, 0, 0)

/-- **The honest draws' inputs, on values**: element `i`'s words are `Ok` and below `P`; a
factor's words are not all 0. -/
theorem words_of_firstTry {n : ℕ} (lab : ℕ) (w K : ℕ) (e : Fmt.Entry)
    (hK : 3 * e.drawE ≤ 4 * K) (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (rv : ℕ)
    (rho : Vector (Word (F P)) 4) (msg : Vector (Word (F P)) n) (nonce : Word (F P))
    (hQ : Query.Spec lab rv .seeds w K ⟨rho, msg, nonce⟩ CS)
    (hFT : ∀ c bs, Fmt.Chain.queryW (m := Id) Fmt.formatHash
      ⟨lab, wordsBA (rho.toList.map Word.toU), rv⟩ (wordsBA (msg.toList.map Word.toU)) .seeds
      w nonce.toU.toNat K = some (c, bs) → FirstTry e (Fmt.rowOf bs))
    (X : ℕ → W3 (F P))
    (hX : ∀ i (h : 3 * i + 2 < 4 * K),
      (X i).a = (CS[rowCall w (3 * i)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i)]'
        (rowWord_lt w _) ∧
      (X i).b = (CS[rowCall w (3 * i + 1)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 1)]'
        (rowWord_lt w _) ∧
      (X i).c = (CS[rowCall w (3 * i + 2)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 2)]'
        (rowWord_lt w _)) :
    (∀ i, i < e.drawE → WordsOk (X i)) ∧
      (∀ i, i < e.drawNZ → fac e i < e.drawE →
        ((X (fac e i)).a.toU, (X (fac e i)).b.toU, (X (fac e i)).c.toU) ≠ ((0, 0, 0) : Fmt.Ext)) := by
  unfold Query.Spec at hQ
  obtain ⟨hq, hok⟩ := hQ
  have ft := hFT _ _ hq
  change FirstTry e (Fmt.rowOf (msgBlocks w K CS)) at ft
  obtain ⟨fb, fz⟩ := ft
  refine ⟨fun i hi => ?_, fun i hi hf => ?_⟩
  · obtain ⟨a, b, c⟩ := hX i (by omega)
    have ra := rowAt_toU w K CS (3 * i) (by omega)
    have rb := rowAt_toU w K CS (3 * i + 1) (by omega)
    have rc := rowAt_toU w K CS (3 * i + 2) (by omega)
    have ba := fb (3 * i) (by omega)
    have bb := fb (3 * i + 1) (by omega)
    have bc := fb (3 * i + 2) (by omega)
    simp only [Nat.zero_add] at ba bb bc
    unfold WordsOk
    rw [a, b, c]
    exact ⟨⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩, by rw [ra]; exact ba⟩,
      ⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩, by rw [rb]; exact bb⟩,
      ⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩, by rw [rc]; exact bc⟩⟩
  · obtain ⟨a, b, c⟩ := hX (fac e i) (by omega)
    rw [a, b, c, rowAt_toU w K CS _ (by omega), rowAt_toU w K CS _ (by omega),
      rowAt_toU w K CS _ (by omega)]
    exact fz i hi

theorem elems_eval (w K : ℕ) (e : Fmt.Entry) (env : Environment (F P))
    (cs : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) (i : Fin e.drawE) :
    (eval env (Vector.mapIdx (fun _ x => (⟨x.a.lo + x.a.hi * 4294967296, x.b.lo + x.b.hi * 4294967296,
        x.c.lo + x.c.hi * 4294967296⟩ : Var E3.Ext (F P)))
        (Vector.ofFn fun j : Fin e.drawE => w3At w K cs j.val)) :
      ProvableVector E3.Ext e.drawE (F P))[i] = outV (ProvableStruct.eval env (w3At w K cs i)) := by
  rw [Fin.getElem_fin, ← getElem_eval_vector, Vector.getElem_mapIdx, Vector.getElem_ofFn, eval_outE]

theorem nonZero_localLength (x : Var W3 (F P)) (o : ℕ) :
    (NonZero (⟨x.a.lo + x.a.hi * 4294967296, x.b.lo + x.b.hi * 4294967296,
      x.c.lo + x.c.hi * 4294967296⟩ : Var E3.Ext (F P))).localLength o = 3 := by
  simp only [circuit_norm, NonZero]

variable (n lab : ℕ) (w K : ℕ) (e : Fmt.Entry)
  (hn : 8 * n + 32 < 2 ^ 64) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48)

def main (i : Var (RowIn n) (F P)) : Circuit (F P) Unit := do
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr (i.r + 1)) : field (Witgen.FExpr (F P)))
  assertZero ((i.r + 1) * z - 1)
  let cs ← QueryC.circuit n lab .seeds w K hn hw hlab (Or.inl (by decide))
    ⟨⟨i.r + 1, 0⟩, i.rho, i.msg, i.nonce⟩
  let ys ← Circuit.map (Vector.ofFn fun j : Fin e.drawE => w3At w K cs j.val)
    (fun x => DrawE x) ⟨_, fun x o => drawE_localLength x o⟩
  Circuit.forEach (Vector.ofFn fun j : Fin e.drawNZ => w3At w K cs (fac e j.val))
    (fun x => NonZero (⟨x.a.lo + x.a.hi * 4294967296, x.b.lo + x.b.hi * 4294967296,
      x.c.lo + x.c.hi * 4294967296⟩ : Var E3.Ext (F P))) ⟨_, fun x o => nonZero_localLength x o⟩
  (roundChannel n e false .seeds w K).emit i.mult
    ⟨Expression.const (lab : F P), i.r, i.rho, i.msg, i.nonce, nextOf w K cs,
      ⟨ys, Vector.replicate e.poss 0, Vector.replicate e.trits 0,
        Vector.replicate (sealCount false) (Vector.replicate 32 0)⟩⟩

instance elaborated : ElaboratedCircuit (F P) (RowIn n) unit (main n lab w K e hn hw hlab) := by
  elaborate_circuit

set_option maxHeartbeats 4000000 in
theorem soundness (hp : e.poss = 0) (ht : e.trits = 0) (hle : e.drawNZ ≤ e.drawE)
    (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit.Soundness (Input := RowIn n) (Output := unit) (F P)
      (main n lab w K e hn hw hlab) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, QueryC.circuit, roundChannel, DrawE, NonZero]
  intro _
  obtain ⟨hz, HQ, HP, HN⟩ := h_holds
  generalize (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) = csV at HQ HP HN ⊢
  rw [eval_nextOf]
  generalize hCS : (eval env csV : ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P))
    = CS at HQ ⊢
  exact roundOK_of lab w K e hlab hp ht hle hK CS _ _ _ _ _ hz HQ
    (fun i => ProvableStruct.eval env (w3At w K csV i))
    (fun i h => w3_facts w K env csV CS hCS i h) HP
    (fun i => HN i) _ (elems_eval w K e env csV)

/-- The honest prover's row: the counter is small (`r + 1 < 2^32`), `Query.Assumptions` hold at
round `r`, and the round's draws take their first try. -/
def Assumptions (i : RowIn n (F P)) : Prop :=
  i.r.val + 1 < 2 ^ 32 ∧ Query.Assumptions lab i.r.val .seeds w ⟨i.rho, i.msg, i.nonce⟩ ∧
  ∀ c bs, Fmt.Chain.queryW (m := Id) Fmt.formatHash
      ⟨lab, wordsBA (i.rho.toList.map Word.toU), i.r.val⟩ (wordsBA (i.msg.toList.map Word.toU)) .seeds
      w i.nonce.toU.toNat K = some (c, bs) → FirstTry e (Fmt.rowOf bs)

set_option maxHeartbeats 4000000 in
theorem completeness (hle : e.drawNZ ≤ e.drawE) (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit.Completeness (Input := RowIn n) (Output := unit)
    (F P) (main n lab w K e hn hw hlab)
    (fun i _ _ => Assumptions n lab w K e i) (fun _ _ _ => True) := by
  circuit_proof_start [main, QueryC.circuit, roundChannel, DrawE, NonZero]
  obtain ⟨hr, hQA, hFT⟩ := h_assumptions
  obtain ⟨hzv, HQ, HD⟩ := h_env
  have hP := P_eq
  have hrl := ZMod.val_lt input_r
  have hv : (input_r + 1).val = input_r.val + 1 := by
    rw [ZMod.val_add, ZMod.val_one]; exact Nat.mod_eq_of_lt (by omega)
  have hne : input_r + 1 ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at hv; omega
  have hidx : (⟨input_r + 1, 0⟩ : Word (F P)).toU.toNat = input_r.val + 1 := by
    simp only [Word.toU, Word.value, ZMod.val_zero, Nat.mul_zero, Nat.add_zero, hv,
      UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hA : QueryC.Assumptions lab .seeds w (⟨⟨input_r + 1, 0⟩, input_rho, input_msg,
      ⟨input_nonce_lo, input_nonce_hi⟩⟩ : CallC.Inputs n (F P)) :=
    ⟨⟨by rw [hv]; omega, by rw [ZMod.val_zero]; norm_num⟩, input_r.val, hidx, hQA⟩
  have hS := HQ hA
  refine ⟨by rw [hzv, mul_inv_cancel₀ hne, sub_self], hA, ?_⟩
  generalize (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) = csV at hS HD ⊢
  generalize hCS : (eval env.toEnvironment csV :
    ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P)) = CS at hS
  have core := words_of_firstTry lab w K e hK CS input_r.val _ _ _ (hS input_r.val hidx) hFT
    (fun i => ProvableStruct.eval env.toEnvironment (w3At w K csV i))
    (fun i h => w3_facts w K env.toEnvironment csV CS hCS i h)
  refine ⟨fun i => core.1 i.val i.isLt, fun i => ?_⟩
  have hf := factor_lt e hle i.val i.isLt
  have hd := (HD.1 ⟨fac e i.val, hf⟩ (core.1 _ hf)).2
  exact toE_ne_zero_of hd (core.2 i.val i.isLt hf)

/-- **The `seeds` round-fact row for `e.drawNZ` seeds**: `QueryC` at the hashed index `r + 1`,
`DrawE` on every element, `NonZero` on every seed's factor, then the push of the round's message
with the contract's `RoundOK .seeds`. For entries without positions or trits; `hK`: the drawn words
fit in the `K` verifier blocks. -/
def row (hp : e.poss = 0) (ht : e.trits = 0) (hle : e.drawNZ ≤ e.drawE) (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit (F P) (RowIn n) unit where
  name := "round:" ++ e.name
  main := main n lab w K e hn hw hlab
  elaborated := elaborated n lab w K e hn hw hlab
  Spec _ _ _ := True
  ProverAssumptions i _ _ := Assumptions n lab w K e i
  channelsWithRequirements := [(roundChannel n e false .seeds w K).toRaw]
  soundness := soundness n lab w K e hn hw hlab hp ht hle hK
  completeness := completeness n lab w K e hn hw hlab hle hK

/-- **Cells per row**: 1 (the counter's inverse) + the calls + 2 (the work gate) + 3 per element
+ 3 per seed (the factor's inverse). -/
theorem localLength_eq (i : Var (RowIn n) (F P)) (o : ℕ) :
    (main n lab w K e hn hw hlab i).localLength o =
      1 + (Query.calls w K * (8 + (Call.nf n + 1) * 16) + 2) + e.drawE * 3 + e.drawNZ * 3 := by
  simp only [main, circuit_norm, QueryC.circuit, DrawE, NonZero]
  ring

end FlashVerify.Lane.Enc.RoundSeeds
