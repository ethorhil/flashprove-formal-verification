import FlashVerify.Transcript.QueryC
import FlashVerify.Transcript.Draws
import FlashVerify.Pilot.RoundFact
import Johnson.Desc.Part.MaskedSum4
import OnBytes.Params.Names

/-!
# Step 4.5 pilot: a round-fact row with the counter as a cell and drawn field elements

As `Pilot.RoundFact`, but
* **the counter is a cell** (`RowIn.r`), so one table serves every round of a chain with the same
  shape. The hashed index (round `r + 1`) is the word `⟨r + 1, 0⟩` handed to `QueryC` (the counter
  as a cell inside the hash input). One witnessed cell `z` with `(r + 1) · z = 1` rules out
  `r + 1 = 0` in the field; then `(r + 1).val = r.val + 1`, so the word's value is `r.val + 1` and
  the pushed `RoundMsg.r = r` has `r.val` the round FlashProve's `queryW` starts from (`idx_toNat`).
  No range check on `r` is needed for soundness. (Honest provers: `r.val + 1 < 2^32`, so the index
  word is `Ok`, as `CallC`'s completeness needs.)
* **the round draws field elements** (no positions, no trits, no seal): element `i` of the round is
  `DrawE` of row words `3 i, 3 i + 1, 3 i + 2` of the verifier's message (`w3At`; read from the
  calls' words by `Draws.rowOf_msgBlocks`). The first `e.drawE - e.drawNZ` elements are plain
  (`DrawE`), the last `e.drawNZ` must not be 0 (`DrawNZE`: `DrawE` and `NonZero`). The pushed drawn
  cells are FlashProve's `Fmt.drawRound .two e k (Fmt.rowOf blocks)` (`drawn_eq`, from
  `Draws.drawRound_of_specs`).

Soundness has no first-try clause: a witness that passes the gadgets makes every try succeed, and
`drawRound_eq` is then FlashProve's value. Completeness assumes it (`FirstTry`: the drawn words are
below `P`, the non-zero elements are not 0), as in Contract/Statement.lean's first-try exception.

K3's masked-sumcheck rounds (`MaskedSum.entries`): "PSC epsilon", "PSC round" draw one element,
"PSC Y" one non-zero element, "PSC values" none. `rowPSC`: the row at `entry "PSC round" 2 1 0` (the
eq2 round: 2 coefficients, 6 message words).
-/

namespace FlashVerify.Pilot.RoundFactD

open FlashVerify.Contract (RoundMsg roundChannel RoundOK wordOf drawnOf extWordsOf u64OfF)
open FlashVerify.Narrow
open FlashVerify.Transcript
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Transcript.Draws (DrawE DrawESpec NonZero W3 rowCall rowWord rowWord_lt msgBlocks
  elemAt Below)
open FlashVerify.Pilot.RoundFact (nextOf eval_nextOf half_nextOf nc nh)
open FlashVerify.Draw (P P_eq)
open FlashVerify.E3 (toE)

/-! ## The non-zero draw -/

def drawNZMain (x : Var W3 (F P)) : Circuit (F P) (Var E3.Ext (F P)) := do
  let y ← DrawE x
  NonZero y
  return y

instance drawNZElaborated : ElaboratedCircuit (F P) W3 E3.Ext drawNZMain := by
  elaborate_circuit

/-- The words of an element that is drawn on its first try and is not 0. -/
def WordsOk (x : W3 (F P)) : Prop :=
  (x.a.Ok ∧ x.a.toU.toNat < P) ∧ (x.b.Ok ∧ x.b.toU.toNat < P) ∧ (x.c.Ok ∧ x.c.toU.toNat < P)

theorem toE_ne_zero_of {x : W3 (F P)} {y : E3.Ext (F P)} (hs : DrawESpec x y)
    (hz : (x.a.toU, x.b.toU, x.c.toU) ≠ ((0, 0, 0) : Fmt.Ext)) : toE y ≠ 0 := by
  obtain ⟨⟨-, ea⟩, ⟨-, eb⟩, ⟨-, ec⟩⟩ := hs
  intro h
  apply hz
  have h0 := congrArg Code.Cubic.c0 h
  have h1 := congrArg Code.Cubic.c1 h
  have h2 := congrArg Code.Cubic.c2 h
  simp only [toE, Code.Cubic.zero_c0, Code.Cubic.zero_c1, Code.Cubic.zero_c2] at h0 h1 h2
  rw [h0, ZMod.val_zero] at ea
  rw [h1, ZMod.val_zero] at eb
  rw [h2, ZMod.val_zero] at ec
  have za : x.a.toU = 0 := UInt64.toNat_inj.mp (by rw [← ea]; rfl)
  have zb : x.b.toU = 0 := UInt64.toNat_inj.mp (by rw [← eb]; rfl)
  have zc : x.c.toU = 0 := UInt64.toNat_inj.mp (by rw [← ec]; rfl)
  rw [za, zb, zc]

/-- **A non-zero element of E from three limb words**: `DrawE`, then `NonZero` (6 cells). -/
def DrawNZE : GeneralFormalCircuit (F P) W3 E3.Ext where
  main := drawNZMain
  elaborated := drawNZElaborated
  Assumptions x _ := x.a.Ok ∧ x.b.Ok ∧ x.c.Ok
  Spec x y _ := DrawESpec x y ∧ toE y ≠ 0
  ProverAssumptions x _ _ := WordsOk x ∧ (x.a.toU, x.b.toU, x.c.toU) ≠ ((0, 0, 0) : Fmt.Ext)
  ProverSpec x y _ := DrawESpec x y ∧ toE y ≠ 0
  soundness := by
    circuit_proof_start [drawNZMain, DrawE, NonZero]
    obtain ⟨hD, hN⟩ := h_holds
    exact ⟨hD h_assumptions, hN⟩
  completeness := by
    circuit_proof_start [drawNZMain, DrawE, NonZero]
    obtain ⟨hw, hz⟩ := h_assumptions
    have hD := (h_env hw).2
    exact ⟨⟨hw, toE_ne_zero_of hD hz⟩, hD, toE_ne_zero_of hD hz⟩

/-! ## Reading the row's words from the calls -/

/-- Row word `t` of the verifier's message, from the calls' words (`z` beyond the calls). -/
def rowAt (w K : ℕ) {α : Type} (z : α) (cs : Vector (Vector α 8) (Query.calls w K)) (t : ℕ) : α :=
  if h : rowCall w t < Query.calls w K then (cs[rowCall w t]'h)[rowWord w t]'(rowWord_lt w t) else z

/-- Element `i`'s three words: row words `3 i, 3 i + 1, 3 i + 2`. -/
def w3At (w K : ℕ) (cs : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) (i : ℕ) : Var W3 (F P) :=
  ⟨rowAt w K (constW 0) cs (3 * i), rowAt w K (constW 0) cs (3 * i + 1),
    rowAt w K (constW 0) cs (3 * i + 2)⟩

theorem rowCall_lt (w K t : ℕ) (ht : t < 4 * K) : rowCall w t < Query.calls w K := by
  unfold rowCall Query.calls
  omega

theorem eval_rowAt (w K : ℕ) (env : Environment (F P))
    (cs : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P))
    (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (hCS : eval env cs = CS) (t : ℕ)
    (ht : t < 4 * K) :
    ProvableStruct.eval env (rowAt w K (constW 0) cs t) =
      (CS[rowCall w t]'(rowCall_lt w K t ht))[rowWord w t]'(rowWord_lt w t) := by
  unfold rowAt
  rw [dif_pos (rowCall_lt w K t ht), ← ProvableStruct.eval_eq_eval, ← hCS, getElem_eval_vector,
    getElem_eval_vector]

theorem rowAt_toU (w K : ℕ) (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (t : ℕ) (ht : t < 4 * K) :
    ((CS[rowCall w t]'(rowCall_lt w K t ht))[rowWord w t]'(rowWord_lt w t)).toU =
      Fmt.rowOf (msgBlocks w K CS) t :=
  (Draws.rowOf_cs w K CS t ht _).symm

/-- The pushed elements: the plain ones, then the non-zero ones. -/
def elemsOf (d m : ℕ) {α : Type} (ysP : Vector α (d - m)) (ysN : Vector α m) : Vector α d :=
  Vector.ofFn fun i => if h : i.val < d - m then ysP[i.val]'h
    else ysN[i.val - (d - m)]'(by have := i.isLt; omega)

/-! ## Values: the counter and the draws -/

/-- **The counter word.** If `(r + 1) z = 1`, the word `⟨r + 1, 0⟩` has value `r.val + 1`. -/
theorem idx_toNat {r z : F P} (h : (r + 1) * z - 1 = 0) :
    (⟨r + 1, 0⟩ : Word (F P)).toU.toNat = r.val + 1 := by
  have hne : r + 1 ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_sub, neg_eq_zero] at h; exact one_ne_zero h
  have hP := P_eq
  have hrl := ZMod.val_lt r
  have hv : (r + 1).val = r.val + 1 := by
    rw [ZMod.val_add, ZMod.val_one]
    apply Nat.mod_eq_of_lt
    by_contra hc
    have he : r.val + 1 = P := by omega
    apply hne
    rw [← ZMod.natCast_zmod_val r, show ((r.val : ℕ) : F P) + 1 = ((r.val + 1 : ℕ) : F P) by
      push_cast; rfl, he, ZMod.natCast_self]
  simp only [Word.toU, Word.value, ZMod.val_zero, Nat.mul_zero, Nat.add_zero, hv,
    UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  omega

theorem ofFn_append_shift {α : Type} (g : ℕ → α) (a b : ℕ) :
    List.ofFn (n := a) (fun i => g i) ++ List.ofFn (n := b) (fun i => g (a + i)) =
      List.ofFn (n := a + b) (fun i => g i) := by
  simp only [List.ofFn_eq_map]
  rw [show (List.finRange (a + b)).map (fun i : Fin (a + b) => g i) = (List.range (a + b)).map g by
      rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl,
    show (List.finRange a).map (fun i : Fin a => g i) = (List.range a).map g by
      rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl,
    show (List.finRange b).map (fun i : Fin b => g (a + i)) = (List.range b).map (fun i => g (a + i))
      by rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl,
    List.range_add, List.map_append, List.map_map]
  rfl

theorem ext_of {x : W3 (F P)} {y : E3.Ext (F P)} {row : Fmt.Row} {c : ℕ} (hy : DrawESpec x y)
    (hx : x.a.toU = row c ∧ x.b.toU = row (c + 1) ∧ x.c.toU = row (c + 2)) :
    extWordsOf y = elemAt row c := by
  obtain ⟨⟨-, ea⟩, ⟨-, eb⟩, ⟨-, ec⟩⟩ := hy
  obtain ⟨a, b, c⟩ := hx
  simp only [extWordsOf, u64OfF, elemAt, ea, eb, ec, UInt64.ofNat_toNat, a, b, c]

/-- **The drawn cells are FlashProve's draws** (no positions, trits or seal), when element `i` is a
`DrawE` of row words `3 i …` and the last `e.drawNZ` are not 0. -/
theorem drawn_eq (e : Fmt.Entry) (k : Fmt.Kind) (row : Fmt.Row) (hp : e.poss = 0)
    (ht : e.trits = 0) (hs : k ≠ .seeds) (hd : k ≠ .sealed) (hle : e.drawNZ ≤ e.drawE)
    (xs : Fin e.drawE → W3 (F P)) (ys : Fin e.drawE → E3.Ext (F P))
    (hx : ∀ i : Fin e.drawE, (xs i).a.toU = row (3 * i) ∧
      (xs i).b.toU = row (3 * i + 1) ∧ (xs i).c.toU = row (3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i))
    (hz : ∀ i : Fin e.drawE, e.drawE - e.drawNZ ≤ i → toE (ys i) ≠ 0)
    (d : Contract.DrawnCells e false (F P)) (hd' : ∀ i : Fin e.drawE, d.elems[i] = ys i) :
    drawnOf d = Fmt.drawRound .two e k row := by
  rw [Draws.drawRound_of_specs e k row ht hs hd hle xs ys
    (fun i => by simp only [hp, Nat.zero_add]; exact hx i) hy hz]
  unfold drawnOf
  have h2 : d.poss.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hp])
  have h3 : d.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [ht])
  have h4 : d.digest.toList = [] := List.eq_nil_of_length_eq_zero (by simp [Contract.sealCount])
  have h5 : List.ofFn (n := e.poss) (fun i => (row i).toNat % 2 ^ e.logN) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [hp])
  have hL : d.elems.toList.map extWordsOf = List.ofFn (n := e.drawE) (fun i => elemAt row (3 * i)) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn]
    have := hd' ⟨j, by simpa using h2⟩
    simp only [Fin.getElem_fin] at this
    rw [this]
    have hx' := hx ⟨j, by simpa using h2⟩
    exact ext_of (hy _) hx'
  have hR : List.ofFn (n := e.drawE - e.drawNZ) (fun i => elemAt row (e.poss + 3 * i)) ++
      List.ofFn (n := e.drawNZ) (fun i => elemAt row (e.poss + 3 * (e.drawE - e.drawNZ) + 3 * i)) =
      List.ofFn (n := e.drawE) (fun i => elemAt row (3 * i)) := by
    have := ofFn_append_shift (fun i => elemAt row (3 * i)) (e.drawE - e.drawNZ) e.drawNZ
    simp only [Nat.mul_add] at this
    simp only [hp, Nat.zero_add]
    rw [this, Nat.sub_add_cancel hle]
  rw [h2, h3, h4, h5, hL, hR]
  rfl

/-- `DrawE`'s output on three words (the `DrawL` sums). -/
def outV (x : W3 (F P)) : E3.Ext (F P) :=
  ⟨x.a.lo + x.a.hi * 4294967296, x.b.lo + x.b.hi * 4294967296, x.c.lo + x.c.hi * 4294967296⟩

theorem lab_val (lab : ℕ) (hlab : lab < 2 ^ 48) : ((lab : ℕ) : F P).val = lab :=
  ZMod.val_natCast_of_lt (lt_trans hlab (by rw [P_eq]; norm_num))

/-- **The round guarantee from the row's facts, on values.** `X i`: element `i`'s three words
(row words `3 i …` of the calls `CS`); `HP`/`HN`: the plain and non-zero draw facts; `hD`: the
pushed elements are the draws' outputs. -/
theorem roundOK_of {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (e : Fmt.Entry)
    (hlab : lab < 2 ^ 48) (hp : e.poss = 0) (ht : e.trits = 0) (hs : kind ≠ .seeds)
    (hd : kind ≠ .sealed) (hle : e.drawNZ ≤ e.drawE) (hK : 3 * e.drawE ≤ 4 * K)
    (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (rv zv : F P)
    (rho : Vector (Word (F P)) 4) (msg : Vector (Word (F P)) n) (nonce : Word (F P))
    (hz : (rv + 1) * zv - 1 = 0)
    (HQ : QueryC.Spec lab kind w K ⟨⟨rv + 1, 0⟩, rho, msg, nonce⟩ CS)
    (X : ℕ → W3 (F P))
    (hX : ∀ i (h : 3 * i + 2 < 4 * K),
      (X i).a = (CS[rowCall w (3 * i)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i)]'
        (rowWord_lt w _) ∧
      (X i).b = (CS[rowCall w (3 * i + 1)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 1)]'
        (rowWord_lt w _) ∧
      (X i).c = (CS[rowCall w (3 * i + 2)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 2)]'
        (rowWord_lt w _))
    (HP : ∀ i : Fin (e.drawE - e.drawNZ), (X i).a.Ok ∧ (X i).b.Ok ∧ (X i).c.Ok →
      DrawESpec (X i) (outV (X i)))
    (HN : ∀ i : Fin e.drawNZ,
      (X (e.drawE - e.drawNZ + i)).a.Ok ∧ (X (e.drawE - e.drawNZ + i)).b.Ok ∧
        (X (e.drawE - e.drawNZ + i)).c.Ok →
      DrawESpec (X (e.drawE - e.drawNZ + i)) (outV (X (e.drawE - e.drawNZ + i))) ∧
        toE (outV (X (e.drawE - e.drawNZ + i))) ≠ 0)
    (D : Contract.DrawnCells e false (F P)) (hD : ∀ i : Fin e.drawE, D.elems[i] = outV (X i)) :
    RoundOK kind w K (⟨((lab : ℕ) : F P), rv, rho, msg, nonce, nextOf w K CS, D⟩ :
      RoundMsg n e false (F P)) := by
  have hQ := HQ rv.val (idx_toNat hz)
  unfold Query.Spec at hQ
  obtain ⟨hq, hok⟩ := hQ
  refine ⟨msgBlocks w K CS, ?_, ?_⟩
  · show Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨((lab : ℕ) : F P).val, _, rv.val⟩
      _ kind w _ K = _
    rw [lab_val lab hlab]
    rw [show (wordsBA ((nextOf w K CS).toList.map wordOf)) =
      wordsBA (Query.half (Query.csW CS (nc w)) (nh w)) from congrArg wordsBA (half_nextOf w K CS)]
    exact hq
  · -- element `i`'s words are `Ok` and are row words `3 i …`
    have wok : ∀ i : Fin e.drawE, (X i).a.Ok ∧ (X i).b.Ok ∧ (X i).c.Ok := by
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
    have hNZ : ∀ i : Fin e.drawE, e.drawE - e.drawNZ ≤ i →
        DrawESpec (X i) (outV (X i)) ∧ toE (outV (X i)) ≠ 0 := by
      intro i hi
      have hi2 := i.isLt
      have h := HN ⟨i.val - (e.drawE - e.drawNZ), by omega⟩
      have hh : e.drawE - e.drawNZ + (i.val - (e.drawE - e.drawNZ)) = i.val := by omega
      simp only [hh] at h
      exact h (wok i)
    apply drawn_eq e kind _ hp ht hs hd hle (fun i => X i) (fun i => outV (X i)) wrow
    · intro i
      by_cases h : i.val < e.drawE - e.drawNZ
      · exact HP ⟨i.val, h⟩ (wok i)
      · exact (hNZ i (by omega)).1
    · intro i hi
      exact (hNZ i hi).2
    · exact hD

theorem eval_w3 (env : Environment (F P)) (a b c : Word (Expression (F P))) :
    ProvableStruct.eval env (⟨a, b, c⟩ : Var W3 (F P)) =
      ⟨ProvableStruct.eval env a, ProvableStruct.eval env b, ProvableStruct.eval env c⟩ := by
  simp [circuit_norm, explicit_provable_type]

theorem eval_outE (env : Environment (F P)) (x : Var W3 (F P)) :
    (eval env (⟨x.a.lo + x.a.hi * 4294967296, x.b.lo + x.b.hi * 4294967296,
      x.c.lo + x.c.hi * 4294967296⟩ : Var E3.Ext (F P)) : E3.Ext (F P)) =
      outV (ProvableStruct.eval env x) := by
  obtain ⟨⟨al, ah⟩, ⟨bl, bh⟩, ⟨cl, ch⟩⟩ := x
  simp [circuit_norm, explicit_provable_type, outV]

theorem w3_facts (w K : ℕ) (env : Environment (F P))
    (cs : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P))
    (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (hCS : eval env cs = CS)
    (i : ℕ) (h : 3 * i + 2 < 4 * K) :
    (ProvableStruct.eval env (w3At w K cs i)).a =
      (CS[rowCall w (3 * i)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i)]'(rowWord_lt w _) ∧
    (ProvableStruct.eval env (w3At w K cs i)).b =
      (CS[rowCall w (3 * i + 1)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 1)]'
        (rowWord_lt w _) ∧
    (ProvableStruct.eval env (w3At w K cs i)).c =
      (CS[rowCall w (3 * i + 2)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 2)]'
        (rowWord_lt w _) := by
  unfold w3At
  rw [eval_w3, eval_rowAt w K env cs CS hCS _ (by omega), eval_rowAt w K env cs CS hCS _ (by omega),
    eval_rowAt w K env cs CS hCS _ (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-- The pushed elements, evaluated, are the draws' outputs. -/
theorem elems_eval (w K : ℕ) (d m : ℕ) (env : Environment (F P))
    (cs : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) (i : Fin d) :
    (eval env (elemsOf d m
      (Vector.mapIdx (fun _ x => (⟨x.a.lo + x.a.hi * 4294967296, x.b.lo + x.b.hi * 4294967296,
        x.c.lo + x.c.hi * 4294967296⟩ : Var E3.Ext (F P)))
        (Vector.ofFn fun j : Fin (d - m) => w3At w K cs j.val))
      (Vector.mapIdx (fun _ x => (⟨x.a.lo + x.a.hi * 4294967296, x.b.lo + x.b.hi * 4294967296,
        x.c.lo + x.c.hi * 4294967296⟩ : Var E3.Ext (F P)))
        (Vector.ofFn fun j : Fin m => w3At w K cs (d - m + j.val)))) :
      ProvableVector E3.Ext d (F P))[i] = outV (ProvableStruct.eval env (w3At w K cs i)) := by
  rw [Fin.getElem_fin, ← getElem_eval_vector]
  unfold elemsOf
  rw [Vector.getElem_ofFn]
  split
  · rw [Vector.getElem_mapIdx, Vector.getElem_ofFn, eval_outE]
  · rename_i hc
    change ¬ i.val < d - m at hc
    rw [Vector.getElem_mapIdx, Vector.getElem_ofFn, eval_outE]
    congr 3
    have := i.isLt
    show d - m + (i.val - (d - m)) = i.val
    omega

/-- **First try at a round** (Contract/Statement.lean's first-try exception, as our gadgets need
it): every word the round's elements are drawn from is below `P`, and every element that must not be
0 is not 0 on its first try. (`Draws.drawRound_eq`'s hypotheses.) -/
def FirstTry (e : Fmt.Entry) (row : Fmt.Row) : Prop :=
  Below row 0 (3 * e.drawE) ∧
    ∀ i, e.drawE - e.drawNZ ≤ i → i < e.drawE → elemAt row (3 * i) ≠ (0, 0, 0)

/-- **The honest draws' inputs, on values**: under `Query.Spec` and the first try, element `i`'s
words are `Ok` and below `P`, and the non-zero ones are not all 0. -/
theorem words_of_firstTry {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (e : Fmt.Entry)
    (hK : 3 * e.drawE ≤ 4 * K) (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (rv : ℕ)
    (rho : Vector (Word (F P)) 4) (msg : Vector (Word (F P)) n) (nonce : Word (F P))
    (hQ : Query.Spec lab rv kind w K ⟨rho, msg, nonce⟩ CS)
    (hFT : ∀ c bs, Fmt.Chain.queryW (m := Id) Fmt.formatHash
      ⟨lab, wordsBA (rho.toList.map Word.toU), rv⟩ (wordsBA (msg.toList.map Word.toU)) kind
      w nonce.toU.toNat K = some (c, bs) → FirstTry e (Fmt.rowOf bs))
    (X : ℕ → W3 (F P))
    (hX : ∀ i (h : 3 * i + 2 < 4 * K),
      (X i).a = (CS[rowCall w (3 * i)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i)]'
        (rowWord_lt w _) ∧
      (X i).b = (CS[rowCall w (3 * i + 1)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 1)]'
        (rowWord_lt w _) ∧
      (X i).c = (CS[rowCall w (3 * i + 2)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 2)]'
        (rowWord_lt w _))
    (i : ℕ) (hi : i < e.drawE) :
    WordsOk (X i) ∧
      (e.drawE - e.drawNZ ≤ i → ((X i).a.toU, (X i).b.toU, (X i).c.toU) ≠ ((0, 0, 0) : Fmt.Ext)) := by
  unfold Query.Spec at hQ
  obtain ⟨hq, hok⟩ := hQ
  have ft := hFT _ _ hq
  change FirstTry e (Fmt.rowOf (msgBlocks w K CS)) at ft
  obtain ⟨fb, fz⟩ := ft
  obtain ⟨a, b, c⟩ := hX i (by omega)
  have ra := rowAt_toU w K CS (3 * i) (by omega)
  have rb := rowAt_toU w K CS (3 * i + 1) (by omega)
  have rc := rowAt_toU w K CS (3 * i + 2) (by omega)
  have ba := fb (3 * i) (by omega)
  have bb := fb (3 * i + 1) (by omega)
  have bc := fb (3 * i + 2) (by omega)
  simp only [Nat.zero_add] at ba bb bc
  unfold WordsOk
  rw [a, b, c]
  refine ⟨⟨⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩, by rw [ra]; exact ba⟩,
    ⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩, by rw [rb]; exact bb⟩,
    ⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩, by rw [rc]; exact bc⟩⟩, ?_⟩
  intro h
  rw [ra, rb, rc]
  exact fz i h hi

/-! ## The row -/

/-- The row's cells: the counter `r` (the round the chain is at; the hashed index is `r + 1`), the
round's chain value, message words and nonce, and the multiplicity. The label is a constant of the
table; the next chain value and the drawn elements are computed by the row. -/
structure RowIn (n : ℕ) (F : Type) where
  r : F
  rho : Vector (Word F) 4
  msg : Vector (Word F) n
  nonce : Word F
  mult : F
deriving ProvableStruct

theorem drawE_localLength (x : Var W3 (F P)) (o : ℕ) : (DrawE x).localLength o = 3 := by
  simp only [circuit_norm, DrawE]

theorem drawNZE_localLength (x : Var W3 (F P)) (o : ℕ) : (DrawNZE x).localLength o = 6 := by
  simp only [circuit_norm, DrawNZE]

variable (n lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (e : Fmt.Entry)
  (hn : 8 * n + 32 < 2 ^ 64) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48)
  (hk : kind ≠ .nothing ∨ w = 0)

def main (i : Var (RowIn n) (F P)) : Circuit (F P) Unit := do
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr (i.r + 1)) : field (Witgen.FExpr (F P)))
  assertZero ((i.r + 1) * z - 1)
  let cs ← QueryC.circuit n lab kind w K hn hw hlab hk ⟨⟨i.r + 1, 0⟩, i.rho, i.msg, i.nonce⟩
  let ysP ← Circuit.map (Vector.ofFn fun j : Fin (e.drawE - e.drawNZ) => w3At w K cs j.val)
    (fun x => DrawE x) ⟨_, fun x o => drawE_localLength x o⟩
  let ysN ← Circuit.map (Vector.ofFn fun j : Fin e.drawNZ => w3At w K cs (e.drawE - e.drawNZ + j.val))
    (fun x => DrawNZE x) ⟨_, fun x o => drawNZE_localLength x o⟩
  (roundChannel n e false kind w K).emit i.mult
    ⟨Expression.const (lab : F P), i.r, i.rho, i.msg, i.nonce, nextOf w K cs,
      ⟨elemsOf e.drawE e.drawNZ ysP ysN, Vector.replicate e.poss 0, Vector.replicate e.trits 0,
        Vector.replicate (Contract.sealCount false) (Vector.replicate 32 0)⟩⟩

instance elaborated : ElaboratedCircuit (F P) (RowIn n) unit (main n lab kind w K e hn hw hlab hk) := by
  elaborate_circuit

set_option maxHeartbeats 4000000 in
theorem soundness (hp : e.poss = 0) (ht : e.trits = 0) (hs : kind ≠ .seeds) (hd : kind ≠ .sealed)
    (hle : e.drawNZ ≤ e.drawE) (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit.Soundness (Input := RowIn n) (Output := unit) (F P)
      (main n lab kind w K e hn hw hlab hk) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, QueryC.circuit, roundChannel, DrawE, DrawNZE]
  intro _
  obtain ⟨hz, HQ, HP, HN⟩ := h_holds
  generalize (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) = csV at HQ HP HN ⊢
  rw [eval_nextOf]
  generalize hCS : (eval env csV : ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P))
    = CS at HQ ⊢
  exact roundOK_of lab kind w K e hlab hp ht hs hd hle hK CS _ _ _ _ _ hz HQ
    (fun i => ProvableStruct.eval env (w3At w K csV i))
    (fun i h => w3_facts w K env csV CS hCS i h) HP HN _ (elems_eval w K _ _ env csV)

/-- The honest prover's row: the counter is small (`r + 1 < 2^32`, so the index word is `Ok`),
`Query.Assumptions` hold at round `r`, and the round's draws take their first try. -/
def Assumptions (i : RowIn n (F P)) : Prop :=
  i.r.val + 1 < 2 ^ 32 ∧ Query.Assumptions lab i.r.val kind w ⟨i.rho, i.msg, i.nonce⟩ ∧
  ∀ c bs, Fmt.Chain.queryW (m := Id) Fmt.formatHash
      ⟨lab, wordsBA (i.rho.toList.map Word.toU), i.r.val⟩ (wordsBA (i.msg.toList.map Word.toU)) kind
      w i.nonce.toU.toNat K = some (c, bs) → FirstTry e (Fmt.rowOf bs)

set_option maxHeartbeats 4000000 in
theorem completeness (hle : e.drawNZ ≤ e.drawE) (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit.Completeness (Input := RowIn n) (Output := unit)
    (F P) (main n lab kind w K e hn hw hlab hk)
    (fun i _ _ => Assumptions n lab kind w K e i) (fun _ _ _ => True) := by
  circuit_proof_start [main, QueryC.circuit, roundChannel, DrawE, DrawNZE]
  obtain ⟨hr, hQA, hFT⟩ := h_assumptions
  obtain ⟨hzv, HQ, -⟩ := h_env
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
  have hA : QueryC.Assumptions lab kind w (⟨⟨input_r + 1, 0⟩, input_rho, input_msg,
      ⟨input_nonce_lo, input_nonce_hi⟩⟩ : CallC.Inputs n (F P)) :=
    ⟨⟨by rw [hv]; omega, by rw [ZMod.val_zero]; norm_num⟩, input_r.val, hidx, hQA⟩
  have hS := HQ hA
  refine ⟨by rw [hzv, mul_inv_cancel₀ hne, sub_self], hA, ?_⟩
  generalize (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) = csV at hS ⊢
  generalize hCS : (eval env.toEnvironment csV :
    ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P)) = CS at hS
  have core := words_of_firstTry lab kind w K e hK CS input_r.val _ _ _ (hS input_r.val hidx) hFT
    (fun i => ProvableStruct.eval env.toEnvironment (w3At w K csV i))
    (fun i h => w3_facts w K env.toEnvironment csV CS hCS i h)
  refine ⟨fun i => (core i.val (by have := i.isLt; omega)).1, fun i => ?_⟩
  have c := core (e.drawE - e.drawNZ + i.val) (by have := i.isLt; omega)
  exact ⟨c.1, c.2 (Nat.le_add_right _ _)⟩

/-- **The round-fact row, counter as a cell, with drawn field elements**: `QueryC` at the hashed
index `r + 1`, the draws (`DrawE`, `DrawNZE`), then the push of the round's message with the
contract's `RoundOK`. For entries without positions, trits or seal; `hK`: the drawn words fit in
the `K` verifier blocks. -/
def row (hp : e.poss = 0) (ht : e.trits = 0) (hs : kind ≠ .seeds) (hd : kind ≠ .sealed)
    (hle : e.drawNZ ≤ e.drawE) (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit (F P) (RowIn n) unit where
  name := "round:" ++ e.name
  main := main n lab kind w K e hn hw hlab hk
  elaborated := elaborated n lab kind w K e hn hw hlab hk
  Spec _ _ _ := True
  ProverAssumptions i _ _ := Assumptions n lab kind w K e i
  channelsWithRequirements := [(roundChannel n e false kind w K).toRaw]
  soundness := soundness n lab kind w K e hn hw hlab hk hp ht hs hd hle hK
  completeness := completeness n lab kind w K e hn hw hlab hk hle hK

/-- **Cells per row**: 1 (the counter's inverse) + the calls (`8 + 16 (nf n + 1)` each) + 2 (the
work gate) + 3 per plain element + 6 per non-zero element. -/
theorem localLength_eq (i : Var (RowIn n) (F P)) (o : ℕ) :
    (main n lab kind w K e hn hw hlab hk i).localLength o =
      1 + (Query.calls w K * (8 + (Call.nf n + 1) * 16) + 2) + (e.drawE - e.drawNZ) * 3 +
        e.drawNZ * 6 := by
  simp only [main, circuit_norm, QueryC.circuit, DrawE, DrawNZE]
  ring

end FlashVerify.Pilot.RoundFactD

/-! ## K3's eq2 round -/

namespace FlashVerify.Pilot.RoundFactD.K3
open FlashVerify.Draw (P)

/-- K3's eq2 sumcheck round: "PSC round" with 2 coefficients sent (6 message words), 1 element
drawn, none required non-zero (`MaskedSum.entry`, upstream Johnson/Desc/Part/MaskedSum4.lean). -/
abbrev ePSC : Fmt.Entry := VerifiableInference.Desc.Part.MaskedSum.entry "PSC round" 2 1 0

theorem ePSC_facts : ePSC.msg = 8 * 6 ∧ ePSC.work = 0 ∧ ePSC.drawE = 1 ∧ ePSC.drawNZ = 0 ∧
    ePSC.poss = 0 ∧ ePSC.trits = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kind_PSC : OnBytes.Params.kindOf "PSC round" = some .elems := by decide

/-- The row for K3's eq2 rounds at label `lab`: kind `elems`, no work, one verifier block
(`3 · 1 ≤ 4`). One table of these serves every eq2 round of the chain. -/
def rowPSC (lab : ℕ) (hlab : lab < 2 ^ 48) : GeneralFormalCircuit (F P) (RowIn 6) unit :=
  row 6 lab .elems 0 1 ePSC (by norm_num) (Or.inl rfl) hlab (Or.inr rfl) rfl rfl (by decide)
    (by decide) (by decide) (by decide)

/-- **30 local cells per eq2 round row**: 1 (the counter's inverse) + 24 (one call, one
compression) + 2 (the work gate's bytes) + 3 (one `DrawE`). The row's inputs (`RowIn 6`) are 24
more cells (counter 1, chain value 8, message 12, nonce 2, multiplicity 1). -/
theorem rowPSC_localLength (lab : ℕ) (hlab : lab < 2 ^ 48) (i : Var (RowIn 6) (F P)) (o : ℕ) :
    ((rowPSC lab hlab).main i).localLength o = 30 := by
  simp only [rowPSC, row]
  rw [localLength_eq]
  decide

end FlashVerify.Pilot.RoundFactD.K3
