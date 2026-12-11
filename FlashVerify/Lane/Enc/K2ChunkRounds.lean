import FlashVerify.Lane.Enc.K2ChunkStep
import FlashVerify.Lane.Enc.SendCircuit
import FlashVerify.Lane.Enc.K2Common

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 5: chunk A's rounds chunk (position 0 of `K2ChunkSeq.seq`)

One step row for the whole rounds part of chunk A: from the cut cells of `pre s` (stage 0, the
record handle) to those of `opened s rs []` (stage 1, the record-and-rounds handle, the empty column
log). On the way it checks the K2 switch's guards that read only the record and the two rounds:

* the **record** is a record form (`K2ChunkCells.RecForm H S`, the carried-state layout's cells `bf`:
  core cells and blob handles, one to one up to a collision of `H`): the row
  holds its `Lr` cells, hashes them with the gadget `G1` and checks the digest is the cut's record
  handle (`encS bf = cellListBytes ∘ bf.cells`), so the record's cells are the record's, or the hash collides;
* the **rounds** are cells at the plan's shape (`RoundsC`: the seed round's drawn elements, the LOC
  round's answers and positions); `roundsOf` reads them back as the two round views (no sealed
  digest: what `decide` is shown). The opened handle is the hash (`G2`) of `0`, the rounds' cells and
  the record's cells; `encO` is its one-to-one form (`rForm`: canonical rounds as their cells, any
  other list of rounds as a unary code behind a `1`, so `encO` is one to one on every
  `S × List RoundView`, as `K2ChunkCells.rel` asks);
* **SEND seed / answer through `Send.circuit`** (K1-1e, own := false): input wired from the round
  cells (drawn = the seeds, answers = the first `need` LOC answers), the round numbers are plan
  constants, `roots` = the record's roots cell; `Send.sound` gives `Rest.send`'s `Send.Spec`;
* **S3** (`locRows`, a plan constant), **S4** (the record's settled cell is 1), **S5, S6**
  (`Tail.circuit`: `took = need ≤` the LOC answers, `roots' = roots + eSeed.roots`), **G35**
  (`Grp.circuit`: the record's group cell is the plan's `grp`).

Results: `stepOK` (`ChunkVm.StepOK` for the rounds chunk, `cuts.pos i = 0`, one row of one
position; `K2Chunk`'s `Std.kind` takes it), `guards` (the guard facts on the opened rounds, for the
close), `place_cap0` (chunk 0 of `capCuts` is the rounds chunk). The hash (`H : CutHashI`) and the
chunk cap stay parameters.
-/

namespace FlashVerify.Lane.Enc.K2ChunkRounds

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Contract.Ledger (cellListBytes cellListBytes_inj cellListBytes_size)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.Send (BetaC)
open FlashVerify.Narrow (Word)
open FlashVerify.Narrow.GPull (splitV splitV_ok)

/-- Two `Ok` words with the same `UInt64` are equal (as `Narrow.DWord.word_eq`). -/
theorem word_eq {w w' : Word (F P)} (h : w.Ok) (h' : w'.Ok) (e : w.toU = w'.toU) : w = w' := by
  obtain ⟨hl, hh⟩ := h
  obtain ⟨hl', hh'⟩ := h'
  have hv : w.value = w'.value := by
    have := congrArg UInt64.toNat e
    simp only [Word.toU, UInt64.toNat_ofNat'] at this
    unfold Word.value at this ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  unfold Word.value at hv
  have e1 : w.lo.val = w'.lo.val := by omega
  have e2 : w.hi.val = w'.hi.val := by omega
  cases w; cases w'
  simp only [Word.mk.injEq]
  exact ⟨ZMod.val_injective _ e1, ZMod.val_injective _ e2⟩

/-! ## The rounds' cells at the plan's shape -/

/-- **The two rounds' cells**: the seed round's `sd` drawn elements, the LOC round's answers (the
sending's `need` first, then `nr` more) and its `np` positions. -/
structure RoundsC (sd need nr np : ℕ) (F : Type) where
  seeds : Vector (BetaC F) sd
  ansS : Vector (BetaC F) need
  ansR : Vector (BetaC F) nr
  poss : Vector F np
deriving ProvableStruct

variable {sd need nr np : ℕ}

/-- The round views the cells spell: round 1 draws the seeds and sends no item (its roots are in no
view), round 2 sends the answers and draws the positions; no sealed digest. -/
def roundsOf (x : RoundsC sd need nr np (F P)) : List Fmt.RoundView :=
  [⟨[], ⟨x.seeds.toList.map (·.toE.triple), [], [], none⟩⟩,
   ⟨(x.ansS.toList ++ x.ansR.toList).map (fun b => .answer b.toE.triple),
     ⟨[], x.poss.toList.map (·.val), [], none⟩⟩]

/-- Every limb word of the cells is canonical (`< 2^32`). -/
def RoundsC.Ok (x : RoundsC sd need nr np (F P)) : Prop :=
  (∀ i : Fin sd, (x.seeds[i.val]).Ok) ∧ (∀ i : Fin need, (x.ansS[i.val]).Ok) ∧
    (∀ i : Fin nr, (x.ansR[i.val]).Ok)

/-- Every element of the cells is below the prime, word by word (`BetaC.Below`): round 1's
drawn elements (`wordsOK` conjunct (1)) and round 2's answers (conjunct (2)). The K2 close row
checks it (`Send.VecOkB`, `K2ChunkCloseCirc.CSpec.qbelow`). -/
def RoundsC.Below (x : RoundsC sd need nr np (F P)) : Prop :=
  (∀ i : Fin sd, (x.seeds[i.val]).Below) ∧ (∀ i : Fin need, (x.ansS[i.val]).Below) ∧
    (∀ i : Fin nr, (x.ansR[i.val]).Below)

/-- An element's limbs from its triple. -/
def betaOf (t : UInt64 × UInt64 × UInt64) : BetaC (F P) := ⟨splitV t.1, splitV t.2.1, splitV t.2.2⟩

/-- An answer item's triple (zero for another item). -/
def ansT : Fmt.ItemValue → UInt64 × UInt64 × UInt64
  | .answer x => x
  | _ => (0, 0, 0)

/-- The empty round. -/
def noRound : Fmt.RoundView := ⟨[], ⟨[], [], [], none⟩⟩

/-- **The cells a list of rounds is read into** at the plan's shape (missing entries zero). -/
def cellsOf (rs : List Fmt.RoundView) : RoundsC sd need nr np (F P) :=
  ⟨Vector.ofFn fun k => betaOf (((rs.getD 0 noRound).drawn.elems).getD k.val (0, 0, 0)),
   Vector.ofFn fun k => betaOf (ansT (((rs.getD 1 noRound).vals).getD k.val default)),
   Vector.ofFn fun k => betaOf (ansT (((rs.getD 1 noRound).vals).getD (need + k.val) default)),
   Vector.ofFn fun k => (((rs.getD 1 noRound).drawn.poss.getD k.val 0 : ℕ) : F P)⟩

theorem betaOf_toE (b : BetaC (F P)) (h : b.Ok) : betaOf b.toE.triple = b := by
  obtain ⟨h0, h1, h2⟩ := h
  have e : ∀ w : Word (F P), w.Ok → splitV w.toU = w := fun w hw =>
    word_eq (splitV_ok w.toU).1 hw (splitV_ok w.toU).2
  obtain ⟨c0, c1, c2⟩ := b
  change BetaC.mk (splitV c0.toU) (splitV c1.toU) (splitV c2.toU) = BetaC.mk c0 c1 c2
  rw [e _ h0, e _ h1, e _ h2]

/-- **Cells → rounds → cells** is the identity on canonical cells. -/
theorem cellsOf_roundsOf (x : RoundsC sd need nr np (F P)) (h : x.Ok) :
    cellsOf (sd := sd) (need := need) (nr := nr) (np := np) (roundsOf x) = x := by
  obtain ⟨h1, h2, h3⟩ := h
  cases x with
  | mk seeds ansS ansR poss =>
  simp only [cellsOf, roundsOf, List.getD_cons_zero, List.getD_cons_succ, RoundsC.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Vector.ext; intro k hk
    simp only [Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, Vector.getElem_toList]
    exact betaOf_toE _ (h1 ⟨k, hk⟩)
  · apply Vector.ext; intro k hk
    simp only [Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, ansT]
    rw [List.getElem_append_left (by simpa using hk)]
    simp only [Vector.getElem_toList]
    exact betaOf_toE _ (h2 ⟨k, hk⟩)
  · apply Vector.ext; intro k hk
    simp only [Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, ansT]
    rw [List.getElem_append_right (by simp)]
    simp only [Vector.getElem_toList, Vector.length_toList, Nat.add_sub_cancel_left]
    exact betaOf_toE _ (h3 ⟨k, hk⟩)
  · apply Vector.ext; intro k hk
    simp only [Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, Vector.getElem_toList, ZMod.natCast_val, ZMod.cast_id', id]

/-! ## A one-to-one cell form of any list of rounds -/

section Encodable

instance encU64 : Encodable UInt64 :=
  Encodable.ofLeftInjection UInt64.toNat (fun n => some (UInt64.ofNat n)) fun x => by simp

instance encU8 : Encodable UInt8 :=
  Encodable.ofLeftInjection UInt8.toNat (fun n => some (UInt8.ofNat n)) fun x => by simp

instance encBA : Encodable ByteArray :=
  Encodable.ofLeftInjection (fun b : ByteArray => b.data.toList) (fun l => some ⟨l.toArray⟩)
    fun b => by cases b; simp

/-- An item as a sum (one to one). -/
def itemSum : Fmt.ItemValue →
    UInt64 ⊕ (UInt64 × UInt64 × UInt64) ⊕ UInt64 ⊕ ByteArray ⊕ (UInt64 × UInt64 × UInt64)
  | .f x => .inl x
  | .e x => .inr (.inl x)
  | .word x => .inr (.inr (.inl x))
  | .root d => .inr (.inr (.inr (.inl d)))
  | .answer x => .inr (.inr (.inr (.inr x)))

/-- Its inverse. -/
def itemOfSum : UInt64 ⊕ (UInt64 × UInt64 × UInt64) ⊕ UInt64 ⊕ ByteArray ⊕ (UInt64 × UInt64 × UInt64) →
    Option Fmt.ItemValue
  | .inl x => some (.f x)
  | .inr (.inl x) => some (.e x)
  | .inr (.inr (.inl x)) => some (.word x)
  | .inr (.inr (.inr (.inl d))) => some (.root d)
  | .inr (.inr (.inr (.inr x))) => some (.answer x)

instance encItem : Encodable Fmt.ItemValue :=
  Encodable.ofLeftInjection itemSum itemOfSum fun x => by cases x <;> rfl

instance encDrawn : Encodable Fmt.Drawn :=
  Encodable.ofLeftInjection (fun d : Fmt.Drawn => (d.elems, d.poss, d.trits, d.digest))
    (fun t => some ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩) fun d => by cases d; rfl

instance encRound : Encodable Fmt.RoundView :=
  Encodable.ofLeftInjection (fun r : Fmt.RoundView => (r.vals, r.drawn)) (fun t => some ⟨t.1, t.2⟩)
    fun r => by cases r; rfl

end Encodable

deriving instance DecidableEq for Fmt.RoundView

/-- A one-to-one numbering of lists of rounds (computable: `Encodable`). -/
def ixR : List Fmt.RoundView → ℕ := Encodable.encode

theorem ixR_inj : Function.Injective ixR := Encodable.encode_injective

/-- The canonical cells of a list of rounds. -/
def rCells (rs : List Fmt.RoundView) : List (F P) :=
  (ProvableType.toElements (cellsOf (sd := sd) (need := need) (nr := nr) (np := np) rs)).toList

/-- A list of rounds is **canonical** at the shape if reading its cells back gives it. -/
abbrev Canon (rs : List Fmt.RoundView) : Prop :=
  roundsOf (cellsOf (sd := sd) (need := need) (nr := nr) (np := np) rs) = rs

/-- **The rounds' cell form**: `0` and the cells for a canonical list, `1`, a unary code of its
number and `1` for any other. Prefix free (`rForm_append_inj`). -/
def rForm (sd need nr np : ℕ) (rs : List Fmt.RoundView) : List (F P) :=
  if Canon (sd := sd) (need := need) (nr := nr) (np := np) rs then
    0 :: rCells (sd := sd) (need := need) (nr := nr) (np := np) rs
  else 1 :: (List.replicate (ixR rs) 0 ++ [1])

theorem rep_inj : ∀ (m n : ℕ) (X Y : List (F P)),
    List.replicate m 0 ++ 1 :: X = List.replicate n 0 ++ 1 :: Y → m = n ∧ X = Y
  | 0, 0, X, Y, h => by simpa using h
  | 0, n + 1, X, Y, h => by
    simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 two_ne.2.2
  | m + 1, 0, X, Y, h => by
    simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1.symm two_ne.2.2
  | m + 1, n + 1, X, Y, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨e1, e2⟩ := rep_inj m n X Y h
    exact ⟨by rw [e1], e2⟩

theorem rCells_length (rs : List Fmt.RoundView) :
    (rCells (sd := sd) (need := need) (nr := nr) (np := np) rs).length =
      ProvableType.size (RoundsC sd need nr np) := by
  simp [rCells]

theorem cellsOf_inj_canon {a b : List Fmt.RoundView}
    (ha : Canon (sd := sd) (need := need) (nr := nr) (np := np) a)
    (hb : Canon (sd := sd) (need := need) (nr := nr) (np := np) b)
    (h : rCells (sd := sd) (need := need) (nr := nr) (np := np) a =
      rCells (sd := sd) (need := need) (nr := nr) (np := np) b) : a = b := by
  have h1 : ProvableType.toElements (cellsOf (sd := sd) (need := need) (nr := nr) (np := np) a) =
      ProvableType.toElements (cellsOf (sd := sd) (need := need) (nr := nr) (np := np) b) :=
    Vector.toList_inj.1 h
  have h2 := congrArg ProvableType.fromElements h1
  simp only [ProvableType.fromElements_toElements] at h2
  unfold Canon at ha hb
  rw [← ha, ← hb, h2]

/-- **The rounds' form is prefix free**: it and what follows it are read back. -/
theorem rForm_append_inj {a b : List Fmt.RoundView} {X Y : List (F P)}
    (h : rForm sd need nr np a ++ X = rForm sd need nr np b ++ Y) : a = b ∧ X = Y := by
  obtain ⟨t2, t21, t10⟩ := two_ne
  unfold rForm at h
  by_cases ha : Canon (sd := sd) (need := need) (nr := nr) (np := np) a <;>
    by_cases hb : Canon (sd := sd) (need := need) (nr := nr) (np := np) b
  · rw [if_pos ha, if_pos hb] at h
    simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨e1, e2⟩ := List.append_inj h (by rw [rCells_length, rCells_length])
    exact ⟨cellsOf_inj_canon ha hb e1, e2⟩
  · rw [if_pos ha, if_neg hb] at h
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (Ne.symm t10)
  · rw [if_neg ha, if_pos hb] at h
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd h.1 t10
  · rw [if_neg ha, if_neg hb] at h
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc,
      List.singleton_append] at h
    obtain ⟨e1, e2⟩ := rep_inj _ _ _ _ h
    exact ⟨ixR_inj e1, e2⟩

/-- Canonical cells read back to a canonical list of rounds, whose form is `0` and the cells. -/
theorem rForm_roundsOf (x : RoundsC sd need nr np (F P)) (h : x.Ok) :
    rForm sd need nr np (roundsOf x) = 0 :: (ProvableType.toElements x).toList := by
  have hc := cellsOf_roundsOf x h
  have hC : Canon (sd := sd) (need := need) (nr := nr) (np := np) (roundsOf x) := by
    unfold Canon; rw [hc]
  unfold rForm rCells
  rw [if_pos hC, hc]

/-! ## The record and the opened handle -/

variable {H : CutHashI} {S : Type} (bf : RecForm H S)

/-- The record's form: its cells' canonical bytes (core cells and blob handles). -/
def encS (s : S) : ByteArray := cellListBytes (bf.cells s)

/-- **The opened state's form**: the rounds' form, then the record's cells. -/
def encO (sd need nr np : ℕ) (x : S × List Fmt.RoundView) : ByteArray :=
  cellListBytes (rForm sd need nr np x.2 ++ bf.cells x.1)

/-- **The record handle binds** (one to one up to a collision of `H`). -/
theorem encS_binds : Binds H (encS bf) := fun a b h => by
  by_cases e : encS bf a = encS bf b
  · exact bf.bind a b (cellListBytes_inj e)
  · exact Or.inr (H.collide _ _ e h)

/-- **The opened handle binds.** -/
theorem encO_binds : Binds H (encO bf sd need nr np) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h
  by_cases e : encO bf sd need nr np (s, a) = encO bf sd need nr np (t, b)
  · obtain ⟨e1, e2⟩ := rForm_append_inj (cellListBytes_inj e)
    rcases bf.bind s t e2 with rfl | c
    · exact Or.inl (Prod.ext rfl e1)
    · exact Or.inr c
  · exact Or.inr (H.collide _ _ e h)

/-! ## The record's forest roots (K2-Cr) -/

/-- **The record's root cells**: `T` roots of 32 cells each, from cell `iF` of the record's cells
(`getD`: a short record reads zeros). -/
def rcRoots (T iF : ℕ) (l : List (F P)) : ProvableVector (fields 32) T (F P) :=
  Vector.ofFn fun t => Vector.ofFn fun j => l.getD (iF + 32 * t.val + j.val) 0

/-- **The forest-roots handle of a record** (`K2ChunkCells.Rel`'s `fr`): the handle of its root
cells. -/
def frS (T iF : ℕ) (s : S) : ByteArray :=
  (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).handle H (rcRoots T iF (bf.cells s))

/-- The root cells as circuit variables of the record's cells. -/
def rootsV (T iF : ℕ) {Lr : ℕ} (rc : Vector (Expression (F P)) Lr) :
    Var (ProvableVector (fields 32) T) (F P) :=
  Vector.ofFn fun t => Vector.ofFn fun j =>
    if h : iF + 32 * t.val + j.val < Lr then rc[iF + 32 * t.val + j.val] else 0

theorem eval_rootsV (T iF : ℕ) {Lr : ℕ} (env : Environment (F P)) (rc : Vector (Expression (F P)) Lr) :
    eval env (rootsV T iF rc) = rcRoots T iF (rc.map (Expression.eval env)).toList := by
  rw [eval_vector]
  apply Vector.ext; intro t ht; apply Vector.ext; intro j hj
  simp only [rootsV, rcRoots, Vector.getElem_map, Vector.getElem_ofFn, ProvableType.eval_fields]
  by_cases h : iF + 32 * t + j < Lr
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD, Expression.eval]

/-! ## The empty column log as constants -/

/-- The empty log's digest as byte cells. -/
def emptyD (H : CutHashI) : Vector (F P) 32 :=
  Vector.ofFn fun j => (((H.hash ByteArray.empty).data.getD j.val 0).toNat : F P)

theorem digestOf_emptyD (H : CutHashI) : digestOf (emptyD H) = logOf H [] := by
  have hs := H.size ByteArray.empty
  show FlashVerify.Bytes.toBA _ = H.hash ByteArray.empty
  unfold FlashVerify.Bytes.toBA emptyD
  apply ByteArray.ext
  simp only
  apply Array.ext
  · simp only [Vector.size_toArray]
    exact hs.symm
  · intro j h1 h2
    simp only [Vector.toArray_map, Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
    have hj : j < (H.hash ByteArray.empty).data.size := h2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    have hb : ((H.hash ByteArray.empty).data[j]).toNat < 256 := UInt8.toNat_lt _
    have hv : ((((H.hash ByteArray.empty).data[j]).toNat : ℕ) : F P).val =
        ((H.hash ByteArray.empty).data[j]).toNat := ZMod.val_cast_of_lt (by have := p32; omega)
    apply UInt8.toNat_inj.1
    rw [FlashVerify.Bytes.u8_toNat (by rw [hv]; exact hb), hv]

/-! ## The rounds row -/

/-- The row's own cells: the record's cells, the rounds' cells, the roots after the sending. -/
structure RH (Lr sd need nr np : ℕ) (F : Type) where
  rc : Vector F Lr
  q : RoundsC sd need nr np F
  r' : F
deriving ProvableStruct

/-- The opened handle's input: a `0`, the rounds' cells, the record's cells. -/
structure OpenIn (Lr sd need nr np : ℕ) (F : Type) where
  z : F
  q : RoundsC sd need nr np F
  rc : Vector F Lr
deriving ProvableStruct

theorem cells_openIn {Lr : ℕ} (z : F P) (q : RoundsC sd need nr np (F P)) (r : Vector (F P) Lr) :
    (Ledger.BlobFor.ofProvable (OpenIn Lr sd need nr np)).cells ⟨z, q, r⟩ =
      z :: ((ProvableType.toElements q).toList ++ r.toList) := by
  simp [Ledger.BlobFor.ofProvable, explicit_provable_type, circuit_norm]

theorem cells_fields {Lr : ℕ} (r : Vector (F P) Lr) :
    (Ledger.BlobFor.ofProvable (fields Lr)).cells r = r.toList := by
  simp [Ledger.BlobFor.ofProvable, explicit_provable_type, circuit_norm]

open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepOK)

variable (Pl : Send.SendPlan) (nr np Lr : ℕ) (iR iS iG : Fin Lr) (grp eR : ℕ) (T iF : ℕ)

abbrev RI := KX Cut (RH Lr Pl.sd Pl.need nr np)

/-- The send circuit's input, wired: the round numbers are the plan's shape (constants), drawn =
the seeds, answers = the first `need` LOC answers, roots = the record's roots cell and the row's
`roots'`. -/
def sendInV (a : Var (RI Pl nr np Lr) (F P)) : Var (Send.SendIn Pl.sd Pl.need) (F P) :=
  ⟨⟨0, 0, 0, .const (Pl.sd : F P), .const ((Pl.need + nr : ℕ) : F P), 0, .const (np : F P), 0⟩,
    a.h.q.seeds, a.h.q.ansS, ⟨a.h.rc[iR.val], a.h.r'⟩⟩

/-- The same on values. -/
def sendInX (a : RI Pl nr np Lr (F P)) : Send.SendIn Pl.sd Pl.need (F P) :=
  ⟨⟨0, 0, 0, (Pl.sd : F P), ((Pl.need + nr : ℕ) : F P), 0, (np : F P), 0⟩,
    a.h.q.seeds, a.h.q.ansS, ⟨a.h.rc[iR.val], a.h.r'⟩⟩

/-- S5/S6's cells: took = `need`, the LOC answers, roots, roots', the entry's roots. -/
def tailX (a : RI Pl nr np Lr (F P)) : K2Step.TailC (F P) :=
  ⟨(Pl.need : F P), ((Pl.need + nr : ℕ) : F P), a.h.rc[iR.val], a.h.r', (eR : F P)⟩

variable (G1 : CutDigest.Gadget H (fields Lr))
  (G2 : CutDigest.Gadget H (OpenIn Lr Pl.sd Pl.need nr np))
  (Gr : CutDigest.Gadget H (ProvableVector (fields 32) T))

def stepMain (a : Var (RI Pl nr np Lr) (F P)) : Circuit (F P) (Var Cut (F P)) := do
  assertZero a.x.tag
  let d1 ← G1.circuit a.h.rc
  assertEquals (M := fields 32) d1 a.x.recH
  Send.circuit Pl (sendInV Pl nr np Lr iR a)
  Send.VecOk.circuit nr a.h.q.ansR
  Send.rc32 a.h.r'
  K2Step.Tail.circuit ⟨.const (Pl.need : F P), .const ((Pl.need + nr : ℕ) : F P), a.h.rc[iR.val],
    a.h.r', .const (eR : F P)⟩
  K2Common.Grp.circuit ⟨a.h.rc[iG.val], .const (grp : F P)⟩
  assertZero (a.h.rc[iS.val] - 1)
  let d2 ← G2.circuit ⟨0, a.h.q, a.h.rc⟩
  let dr ← Gr.circuit (rootsV T iF a.h.rc)
  return ⟨1, d2, (emptyD H).map Expression.const, dr⟩

instance stepElaborated : ElaboratedCircuit (F P) (RI Pl nr np Lr) Cut
    (stepMain Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr) := by
  elaborate_circuit

/-- **What the rounds row says.** -/
def Spec (a : RI Pl nr np Lr (F P)) (o : Cut (F P)) : Prop :=
  a.x.tag = 0 ∧
  digestOf a.x.recH = (Ledger.BlobFor.ofProvable (fields Lr)).handle H a.h.rc ∧
  Send.CellSpec Pl (sendInX Pl nr np Lr iR a) ∧
  (∀ i : Fin nr, (a.h.q.ansR[i.val]).Ok) ∧
  a.h.r'.val < 2 ^ 32 ∧
  (tailX Pl nr np Lr iR eR a).Ok ∧
  a.h.rc[iG.val] = (grp : F P) ∧
  a.h.rc[iS.val] = 1 ∧
  o.tag = 1 ∧
  digestOf o.recH = (Ledger.BlobFor.ofProvable (OpenIn Lr Pl.sd Pl.need nr np)).handle H
    ⟨0, a.h.q, a.h.rc⟩ ∧
  o.logH = emptyD H ∧
  digestOf o.frH = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).handle H
    (rcRoots T iF a.h.rc.toList)

/-- What the honest prover gives: the facts on the inputs, and the gadgets' own (`G1`'s honest
digest is the cut's record handle cells). -/
def ProverOk (a : RI Pl nr np Lr (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  a.x.tag = 0 ∧
  G1.circuit.ProverAssumptions a.h.rc data hint ∧
  (∀ o, G1.circuit.ProverSpec a.h.rc o hint → o = a.x.recH) ∧
  Send.CellSpec Pl (sendInX Pl nr np Lr iR a) ∧
  (∀ i : Fin nr, (a.h.q.ansR[i.val]).Ok) ∧
  a.h.r'.val < 2 ^ 32 ∧
  (tailX Pl nr np Lr iR eR a).Ok ∧
  a.h.rc[iG.val] = (grp : F P) ∧
  a.h.rc[iS.val] = 1 ∧
  G2.circuit.ProverAssumptions ⟨0, a.h.q, a.h.rc⟩ data hint ∧
  Gr.circuit.ProverAssumptions (rcRoots T iF a.h.rc.toList) data hint

set_option maxHeartbeats 4000000 in
theorem stepSoundness (hnr : Pl.need + nr < 2 ^ 32) (heR : eR < 2 ^ 32) :
    GeneralFormalCircuit.Soundness (Input := RI Pl nr np Lr) (Output := Cut) (F P)
      (stepMain Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr) (fun _ _ => True)
      (fun a o _ => Spec Pl nr np Lr iR iS iG grp eR T iF (H := H) a o) := by
  circuit_proof_start [stepMain, Spec, Send.circuit, Send.VecOk.circuit, Send.rc32,
    Gadgets.ToBits.rangeCheck, K2Step.Tail.circuit, K2Common.Grp.circuit]
  obtain ⟨hk, ⟨htg, hrh, hlh, hfr⟩, hrc, ⟨hs1, hs2, hs3, hs4⟩, hrr⟩ := h_input
  subst hk htg hrh hlh hfr hrc hs1 hs2 hs3 hs4 hrr
  obtain ⟨ht, hg1, heq, hsend, hvec, hr', htail, hgrp, hset, hg2, hgr⟩ := h_holds
  have hrs := hsend.2.2.2.1
  simp only [sendInV, circuit_norm, explicit_provable_type] at hrs
  have hta := htail ⟨by rw [Send.val_cast (by have := Pl.hneed; omega)]; have := Pl.hneed; omega,
    by rw [Send.val_cast hnr]; exact hnr, hrs, hr', by rw [Send.val_cast heR]; exact heR⟩
  refine ⟨⟨ht, ?_, ?_, hvec, hr', ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inr (G1.assume _ _), Or.inr (G2.assume _ _),
    Or.inr (Gr.assume _ _)⟩
  · rw [← heq]; exact G1.sound _ _ _ (hg1 (G1.assume _ _))
  · convert hsend using 2
    simp [sendInV, sendInX, circuit_norm, explicit_provable_type]
  · simpa [tailX] using hta
  · simpa using hgrp
  · simpa using sub_eq_zero.1 hset
  · convert G2.sound _ _ _ (hg2 (G2.assume _ _)) using 3
  · apply Vector.ext; intro j hj; simp [Expression.eval]
  · have := Gr.sound _ _ _ (hgr (Gr.assume _ _))
    rw [eval_rootsV] at this
    exact this

set_option maxHeartbeats 4000000 in
theorem stepCompleteness (hnr : Pl.need + nr < 2 ^ 32) (heR : eR < 2 ^ 32) :
    GeneralFormalCircuit.Completeness (Input := RI Pl nr np Lr) (Output := Cut) (F P)
      (stepMain Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr)
      (fun a d h => ProverOk Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr a d h) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, ProverOk, Send.circuit, Send.VecOk.circuit, Send.rc32,
    Gadgets.ToBits.rangeCheck, K2Step.Tail.circuit, K2Common.Grp.circuit]
  obtain ⟨hk, ⟨htg, hrh, hlh, hfr⟩, hrc, ⟨hs1, hs2, hs3, hs4⟩, hrr⟩ := h_input
  subst hk htg hrh hlh hfr hrc hs1 hs2 hs3 hs4 hrr
  obtain ⟨ht, ha1, hp1, hc, hvec, hr', htl, hg, hs, ha2, har⟩ := h_assumptions
  have hrs := hc.2.2.2.1
  simp only [sendInX] at hrs
  refine ⟨ht, ha1, hp1 _ ((h_env.1 ha1).2), ?_, hvec, hr', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · convert hc using 2
    simp [sendInV, sendInX, circuit_norm, explicit_provable_type]
  · refine ⟨by rw [Send.val_cast (by have := Pl.hneed; omega)]; have := Pl.hneed; omega,
      by rw [Send.val_cast hnr]; exact hnr, by simpa using hrs, hr', by rw [Send.val_cast heR]; exact heR⟩
  · simpa [tailX] using htl
  · simpa using hg
  · rw [sub_eq_zero]; simpa using hs
  · exact ha2
  · rw [eval_rootsV]; exact har

/-- **The rounds row** (one row for the whole rounds part of chunk A). -/
def step (hnr : Pl.need + nr < 2 ^ 32) (heR : eR < 2 ^ 32) :
    GeneralFormalCircuit (F P) (RI Pl nr np Lr) Cut where
  main := stepMain Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr
  elaborated := stepElaborated Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr
  Spec a o _ := Spec Pl nr np Lr iR iS iG grp eR T iF (H := H) a o
  ProverAssumptions a d h := ProverOk Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr a d h
  channelsWithRequirements := G1.circuit.channelsWithRequirements ++ G2.circuit.channelsWithRequirements ++
    Gr.circuit.channelsWithRequirements
  soundness := stepSoundness Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr hnr heR
  completeness := stepCompleteness Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr hnr heR

/-- The rounds row's guarantees are the two hash gadgets' (the send, tail and group rows use no
channel). -/
theorem step_guar (hnr : Pl.need + nr < 2 ^ 32) (heR : eR < 2 ^ 32) (ch : RawChannel (F P))
    (h : ch ∈ (step Pl nr np Lr iR iS iG grp eR T iF G1 G2 Gr hnr heR).channelsWithGuarantees) :
    ch ∈ G1.circuit.channelsWithGuarantees ∨ ch ∈ G2.circuit.channelsWithGuarantees ∨
      ch ∈ Gr.circuit.channelsWithGuarantees := by
  revert h
  simp only [step, stepElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

/-- **Chunk 0 of the cap schedule is the rounds chunk**: it starts the split block and holds one
position (`n = 1` row, `w = 1`), at any cap. -/
theorem place_cap0 {S Cl : Type} (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m cap c : ℕ)
    (hc : m ≤ c * cap) :
    (capCuts ft b lay m cap c hc).pos 0 = 0 ∧
      (capCuts ft b lay m cap c hc).pos (0 + 1) = (capCuts ft b lay m cap c hc).pos 0 + 1 * 1 := by
  refine ⟨rfl, ?_⟩
  show capPos m cap c 1 = capPos m cap c 0 + 1 * 1
  simp [capPos]

/-! ## The row's duty -/

theorem toList_getD {Lr : ℕ} (r : Vector (F P) Lr) (i : Fin Lr) : r.toList.getD i.val 0 = r[i.val] := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem handle_fields {Lr : ℕ} (r : Vector (F P) Lr) :
    (Ledger.BlobFor.ofProvable (fields Lr)).handle H r = H.hash (cellListBytes r.toList) := by
  unfold Ledger.BlobFor.handle Ledger.BlobFor.bytes
  rw [cells_fields]

variable (hH : H.InStatement)

/-- The rounds' cells of a passing row are canonical. -/
theorem q_ok (a : RI Pl nr np Lr (F P)) (hc : Send.CellSpec Pl (sendInX Pl nr np Lr iR a))
    (hr : ∀ i : Fin nr, (a.h.q.ansR[i.val]).Ok) : a.h.q.Ok :=
  ⟨hc.2.1.1, hc.2.2.1, hr⟩

include hH in
/-- **The record's cells are the record's, and the out cells stand for the opened state** (or the
hash collides): a passing row at the cut cells of `pre s`. -/
theorem open_of_spec (a : RI Pl nr np Lr (F P)) (o : Cut (F P))
    (h : Spec Pl nr np Lr iR iS iG grp eR T iF (H := H) a o) (s : S)
    (hs : Rel H (encS bf) (encO bf Pl.sd Pl.need nr np) (frS bf T iF) a.x (.pre s)) :
    (a.h.rc.toList = bf.cells s ∧
      Rel H (encS bf) (encO bf Pl.sd Pl.need nr np) (frS bf T iF) o (.opened s (roundsOf a.h.q) [])) ∨
      HashCollision := by
  obtain ⟨-, hd, hc, hr, -, -, -, -, ho1, ho2, ho3, ho4⟩ := h
  have e : H.hash (cellListBytes a.h.rc.toList) = H.hash (cellListBytes (bf.cells s)) := by
    rw [← handle_fields, ← hd]; exact hs.2
  rcases H.eq_or_collision (f := cellListBytes) (fun _ _ h => cellListBytes_inj h) e with e | c
  · refine Or.inl ⟨e, ho1, ?_, ?_, ?_⟩
    · rw [ho2]
      unfold Ledger.BlobFor.handle Ledger.BlobFor.bytes encO
      rw [cells_openIn, rForm_roundsOf _ (q_ok Pl nr np Lr iR a hc hr), e]
      rfl
    · rw [ho3]; exact digestOf_emptyD H
    · rw [ho4, frS, ← e]
  · exact Or.inr (hH c)

/-- Position 0 of the split block goes from `pre s` to `opened s rs []`, for any rounds. -/
theorem segment0 {Cl : Type} (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m : ℕ) (s : S)
    (rs : List Fmt.RoundView) : (seq ft b lay m).Segment 0 1 (.pre s) (.opened s rs []) := by
  refine ⟨fun _ => (rs, []), ?_⟩
  show ((seq ft b lay m).step 0 (.pre s) (rs, [])).bind _ = _
  show (stepAt ft b lay m 0 (.pre s) (rs, [])).bind _ = _
  simp [stepAt, SeqSpec.runFrom]

include hH in
/-- **The rounds row's duty** (`ChunkVm.StepOK`, one row of one position) for the chunk that starts
the split block (`cuts.pos i = 0`): every `pre s` the cells stand for goes, by position 0, to the
opened state with the rounds the row's cells spell, which the out cells stand for. -/
theorem stepOK {Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m N : ℕ}
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (h0 : cuts.pos i.val = 0) :
    ∀ a o (_ : ProverData (F P)), Spec Pl nr np Lr iR iS iG grp eR T iF (H := H) a o →
      StepOK cuts i (Rel H (encS bf) (encO bf Pl.sd Pl.need nr np) (frS bf T iF)) 1 1 a.k.val a.x o := by
  intro a o _ h hk1 hk2 s hs
  obtain ⟨t2, t21, t10⟩ := two_ne
  cases s with
  | opened s rs acc => exact absurd (h.1.symm.trans hs.1) (Ne.symm t10)
  | post s => exact absurd (h.1.symm.trans hs.1) (Ne.symm t2)
  | pre s =>
    rcases open_of_spec bf Pl nr np Lr iR iS iG grp eR T iF hH a o h s hs with ⟨-, hr⟩ | c
    · refine Or.inl ⟨_, hr, ?_⟩
      rw [h0, show a.k.val = 1 by omega]
      exact segment0 ft b lay m s _
    · exact Or.inr c

/-! ## The guards, on the opened rounds -/

open VerifiableInference.Desc.First.K2 (P2 rightGroup rightGroup_of)

include hH in
/-- **The guards the rounds row checks**, at a passing row on the cut cells of `pre s`, for the
rounds `[rS, rL]` it opens (or a collision). The record's layout gives the cells it reads: `iR` the
roots (`rootsOf`), `iS` the settled bit (`settledOf`, S4), `iG` the group G35 reads (`grpOf`).
* the out cells stand for `opened s [rS, rL] []`;
* S4: the record is settled; G35: its group is `grp`; S5: `need ≤ |rL.vals|`;
* the sending (own := false) at any state `dd` with the record's roots and any plan facts
  `PlanSend` for it: upstream's `Send.Spec` on `rS rL` with `out` read off the cells
  (`Rest.send`), and its roots after are the record's plus `eR` (S6, `Rest.trees`) and plus the
  trees laid. -/
theorem guards (a : RI Pl nr np Lr (F P)) (o : Cut (F P))
    (h : Spec Pl nr np Lr iR iS iG grp eR T iF (H := H) a o) (s : S)
    (hs : Rel H (encS bf) (encO bf Pl.sd Pl.need nr np) (frS bf T iF) a.x (.pre s))
    (rootsOf : S → ℕ) (settledOf : S → Bool) (grpOf : S → ℕ)
    (hRt : ∀ s, ((bf.cells s).getD iR.val 0).val = rootsOf s)
    (hSt : ∀ s, (bf.cells s).getD iS.val 0 = 1 → settledOf s = true)
    (hGt : ∀ s, ((bf.cells s).getD iG.val 0).val = grpOf s) (hgP : grp < P) (heR : eR < 2 ^ 32)
    (hnr : Pl.need + nr < 2 ^ 32) (hnp : np < 2 ^ 32) :
    (∃ rS rL, roundsOf a.h.q = [rS, rL] ∧
      Rel H (encS bf) (encO bf Pl.sd Pl.need nr np) (frS bf T iF) o (.opened s [rS, rL] []) ∧
      settledOf s = true ∧ grpOf s = grp ∧ Pl.need ≤ rL.vals.length ∧
      ∀ {L : Type} (gp : Desc.Plain.GPar) (dd : Desc.Plain.DState L) (sent : Array OnBytes.OracleNotice),
        dd.roots = rootsOf s → Pl.own = false → (pl : Send.PlanSend Pl gp dd sent) →
        ∃ d₂ : Desc.Plain.DState L, Nonempty (Send.Spec Desc.Plain.groundG gp false dd sent rS rL
          (pl.ids, Send.drawnE Pl (sendInX Pl nr np Lr iR a), Send.answersE Pl (sendInX Pl nr np Lr iR a),
            Pl.need, d₂)) ∧
          d₂.roots = rootsOf s + eR ∧ d₂.roots = rootsOf s + Pl.trees) ∨ HashCollision := by
  rcases open_of_spec bf Pl nr np Lr iR iS iG grp eR T iF hH a o h s hs with ⟨er, hr⟩ | c
  · left
    have hP := p32
    obtain ⟨-, -, hc, -, -, ht, hg, hset, -, -, -, -⟩ := h
    have eR' : a.h.rc[iR.val].val = rootsOf s := by rw [← hRt s, ← er, toList_getD]
    refine ⟨_, _, rfl, hr, ?_, ?_, ?_, ?_⟩
    · apply hSt; rw [← er, toList_getD]; exact hset
    · rw [← hGt s, ← er, toList_getD, hg, ZMod.val_cast_of_lt hgP]
    · simp
    · intro L gp dd sent hdr hown pl
      have tie : Send.Tie Pl (sendInX Pl nr np Lr iR a) dd
          ⟨[], ⟨a.h.q.seeds.toList.map (·.toE.triple), [], [], none⟩⟩
          ⟨(a.h.q.ansS.toList ++ a.h.q.ansR.toList).map (fun b => .answer b.toE.triple),
            ⟨[], a.h.q.poss.toList.map (·.val), [], none⟩⟩ :=
        { v1 := by simp [sendInX]
          p1 := by simp [sendInX]
          t1 := by simp [sendInX]
          sd := by
            simp only [sendInX, List.length_map, Vector.length_toList]
            exact Send.val_cast (lt_trans Pl.hsd (by norm_num))
          v2 := by
            simp only [sendInX, List.length_map, List.length_append, Vector.length_toList]
            exact Send.val_cast hnr
          e2 := by simp [sendInX]
          p2 := by
            simp only [sendInX, List.length_map, Vector.length_toList]
            exact Send.val_cast hnp
          t2 := by simp [sendInX]
          drawn := fun k hk => by simp [sendInX, hk]
          answers := fun k hk => by
            simp only [sendInX, List.getElem?_map]
            rw [List.getElem?_append_left (by simpa using hk)]
            simp [hk]
          roots := by simp only [sendInX]; rw [eR', hdr] }
      obtain ⟨d₂, hsp, hd₂⟩ := Send.sound Pl _ hc gp dd sent _ _ pl tie
      rw [hown] at hsp
      have e2 : ((eR : ℕ) : F P).val = eR := ZMod.val_cast_of_lt (by omega)
      refine ⟨d₂, hsp, ?_, ?_⟩
      · rw [hd₂]
        have := ht.2
        simp only [tailX] at this
        show a.h.r'.val = _
        rw [this, eR', e2]
      · rw [hd₂]
        have := hc.2.2.2.2
        simp only [sendInX] at this ⊢
        rw [this, eR']
  · exact Or.inr c

end FlashVerify.Lane.Enc.K2ChunkRounds
