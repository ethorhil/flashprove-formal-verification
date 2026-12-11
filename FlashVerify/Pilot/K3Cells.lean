import FlashVerify.Pilot.K3S

/-!
# Step 4.5 pilot: the K3 tie step's log codes as cells

A K3 chunk circuit appends the tie step's events to the side log; the log's stream is
`(ev.flatMap Ser.enc).map (fun n => (n : F P))` (`K3S.k3Stream`). This file gives those cells in
terms of the circuit's own `E3.Ext (F P)` cells, so a circuit that computes β², β³ and the row's
constant with `E3` gadgets can append exactly the stream upstream's values give.

* **Reading a word is its cell**: an upstream element's code, cast to the field, is the coordinates
  of `Round.tw` (`cells_E`), for every word (no canonical premise). So a cell list only needs
  `E3.toE x = tw e` (`cells_of`).
* `eOfExt_c0/c1/c2`, `canonE_eOfExt`, `tw_eOfExt`, and `eq_eOfExt` (canonical elements are fixed by
  their field reading); `canonE` of every `addE`/`subE`/`mulE` result and of `zeroE`/`oneE`;
  `mOne_c0/c1/c2`: the words of `subE zeroE oneE` are `(P − 1, 0, 0)`.
* `chal_cells`, `write_cells` (and their `eOfExt` forms); **`tieRow_cells`**: the tie's row, 23
  cells; **`tieWs_cells`**: the seven writes, 56 cells; **`tieEvs_cells`**: the tie step's events
  (`chal ε`, `chal β`, the writes, the row), **89 cells** (`tieCells_length`), and the stream
  after them (`k3Stream_tie`).
* `tieEvs_lt`: every number of those codes is below `P` (canonical ε, β, end values and a slot
  counter with `next + 6 < P`), what `K3S.k3Compact` asks of the log.
-/

namespace FlashVerify.Pilot.K3Cells

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork Ent)
open FlashVerify.Pilot.K3Tie
open FlashVerify.Pilot.K3Log
open FlashVerify.Pilot.K3S
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Draw (P P_eq)
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_zero tw_one)
open VerifiableInference.Desc.Part.MaskedSum (Var rowForm onSlots)

theorem P_num : P = 18446744069414584321 := Code.pGold_eq

/-! ## 1. Words, cells and the field reading -/

theorem tw_c0 (e : E) : (tw e).c0 = ((e.c0.toNat : ℕ) : F P) := rfl
theorem tw_c1 (e : E) : (tw e).c1 = ((e.c1.toNat : ℕ) : F P) := rfl
theorem tw_c2 (e : E) : (tw e).c2 = ((e.c2.toNat : ℕ) : F P) := rfl

theorem enc_E (e : E) : Ser.enc e = [e.c0.toNat, e.c1.toNat, e.c2.toNat] := rfl

/-- The stream's cast (`fun n => (n : F P)` on a `List ℕ` elaborates through the list monad, as in
`K3S.k3Stream`) is the plain map. -/
theorem castL (l : List ℕ) : (l.map fun n => (n : F P)) = l.map (fun (n : ℕ) => (n : F P)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [← ih]; simp

/-- **An element's code, as cells, is its field reading's coordinates** (any words). -/
theorem cells_E (e : E) :
    (Ser.enc e).map (fun (n : ℕ) => (n : F P)) = [(tw e).c0, (tw e).c1, (tw e).c2] := rfl

/-- The cells of an element whose field reading is the cell triple `x`. -/
theorem cells_of {e : E} {x : E3.Ext (F P)} (h : E3.toE x = tw e) :
    (Ser.enc e).map (fun (n : ℕ) => (n : F P)) = [x.c0, x.c1, x.c2] := by
  rw [cells_E, ← h]; rfl

theorem eOfExt_c0 (x : E3.Ext (F P)) : (eOfExt x).c0.toNat = x.c0.val := by
  show (UInt64.ofNat x.c0.val).toNat = _
  rw [UInt64.toNat_ofNat_of_lt' (lt_trans (ZMod.val_lt x.c0) (by rw [P_num]; norm_num))]

theorem eOfExt_c1 (x : E3.Ext (F P)) : (eOfExt x).c1.toNat = x.c1.val := by
  show (UInt64.ofNat x.c1.val).toNat = _
  rw [UInt64.toNat_ofNat_of_lt' (lt_trans (ZMod.val_lt x.c1) (by rw [P_num]; norm_num))]

theorem eOfExt_c2 (x : E3.Ext (F P)) : (eOfExt x).c2.toNat = x.c2.val := by
  show (UInt64.ofNat x.c2.val).toNat = _
  rw [UInt64.toNat_ofNat_of_lt' (lt_trans (ZMod.val_lt x.c2) (by rw [P_num]; norm_num))]

theorem canonE_eOfExt (x : E3.Ext (F P)) : canonE (eOfExt x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eOfExt_c0]; exact ZMod.val_lt _
  · rw [eOfExt_c1]; exact ZMod.val_lt _
  · rw [eOfExt_c2]; exact ZMod.val_lt _

theorem tw_eOfExt (x : E3.Ext (F P)) : tw (eOfExt x) = E3.toE x :=
  OnBytes.Slice.toE_ofE _

theorem word_eq {a : UInt64} {c : F P} (ha : a.toNat < P) (h : ((a.toNat : ℕ) : F P) = c) :
    a.toNat = c.val := by
  rw [← h, ZMod.val_natCast_of_lt ha]

/-- **A canonical element is fixed by its field reading.** -/
theorem eq_eOfExt {e : E} {x : E3.Ext (F P)} (he : canonE e) (h : tw e = E3.toE x) :
    e = eOfExt x := by
  apply OnBytes.E.ext3 <;> apply UInt64.toNat_inj.mp
  · rw [eOfExt_c0]; exact word_eq he.1 (congrArg Code.Cubic.c0 h)
  · rw [eOfExt_c1]; exact word_eq he.2.1 (congrArg Code.Cubic.c1 h)
  · rw [eOfExt_c2]; exact word_eq he.2.2 (congrArg Code.Cubic.c2 h)

/-- Two canonical elements with one field reading are equal. -/
theorem canon_inj {e e' : E} (he : canonE e) (he' : canonE e') (h : tw e = tw e') : e = e' := by
  have h1 := eq_eOfExt (x := ⟨(tw e).c0, (tw e).c1, (tw e).c2⟩) he rfl
  have h2 := eq_eOfExt (x := ⟨(tw e).c0, (tw e).c1, (tw e).c2⟩) he' (by rw [← h]; rfl)
  rw [h1, h2]

/-! ## 2. Upstream's arithmetic gives canonical words -/

theorem red_lt (n : ℕ) : (Fmt.Fld.two.red n).toNat < P := by
  rw [Fmt.Fld.toNat_red, OnBytes.Slice.two_p]; exact Nat.mod_lt _ Code.pGold_prime.pos

/-- An element whose words are reductions is canonical. -/
theorem canonE_of_triple {e : E} {x y z : ℕ}
    (h : e.triple = (Fmt.Fld.two.red x, Fmt.Fld.two.red y, Fmt.Fld.two.red z)) : canonE e := by
  obtain ⟨e0, e1, e2⟩ := e
  simp only [OnBytes.E.triple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨red_lt _, red_lt _, red_lt _⟩

/-- **Every sum is canonical** (any words in). -/
theorem canonE_addE (a b : E) : canonE (addE a b) := canonE_of_triple (OnBytes.addE_triple a b)

/-- **Every difference is canonical.** -/
theorem canonE_subE (a b : E) : canonE (subE a b) := canonE_of_triple (OnBytes.subE_triple a b)

/-- **Every product is canonical.** -/
theorem canonE_mulE (a b : E) : canonE (mulE a b) := canonE_of_triple (OnBytes.mulE_triple a b)

theorem canonE_zeroE : canonE zeroE := ⟨by decide, by decide, by decide⟩

theorem canonE_oneE : canonE oneE := ⟨by decide, by decide, by decide⟩

/-- An element made from words below `P` is canonical. -/
theorem canonE_ofTriple (t : UInt64 × UInt64 × UInt64) (h0 : t.1.toNat < P) (h1 : t.2.1.toNat < P)
    (h2 : t.2.2.toNat < P) : canonE (OnBytes.E.ofTriple t) := ⟨h0, h1, h2⟩

/-- The factor of the hiding writes, `−1`. -/
abbrev mOne : E := subE zeroE oneE

theorem mOne_c0 : mOne.c0.toNat = P - 1 := by rw [P_num]; decide
theorem mOne_c1 : mOne.c1.toNat = 0 := by decide
theorem mOne_c2 : mOne.c2.toNat = 0 := by decide

/-- The cells `(−1, 0, 0)`. -/
def negOne : E3.Ext (F P) := ⟨-1, 0, 0⟩
def zeroX : E3.Ext (F P) := ⟨0, 0, 0⟩

theorem cast_P_sub_one : (((P - 1 : ℕ) : ℕ) : F P) = -1 := by
  rw [Nat.cast_sub (by rw [P_num]; norm_num), ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem cells_mOne :
    (Ser.enc mOne).map (fun (n : ℕ) => (n : F P)) = [negOne.c0, negOne.c1, negOne.c2] := by
  rw [enc_E, mOne_c0, mOne_c1, mOne_c2]
  simp only [List.map_cons, List.map_nil, cast_P_sub_one, Nat.cast_zero, negOne]

theorem cells_zeroE :
    (Ser.enc zeroE).map (fun (n : ℕ) => (n : F P)) = [zeroX.c0, zeroX.c1, zeroX.c2] := by
  rw [enc_E]
  simp only [List.map_cons, List.map_nil, zeroX]
  rw [show zeroE.c0.toNat = 0 from rfl, show zeroE.c1.toNat = 0 from rfl,
    show zeroE.c2.toNat = 0 from rfl, Nat.cast_zero]

/-! ## 3. Event codes as cells -/

/-- The cells of a challenge event. -/
def chalCells (x : E3.Ext (F P)) : List (F P) := [1, 0, x.c0, x.c1, x.c2]

/-- The cells of a write event. -/
def wCells (j : F P) (y m : E3.Ext (F P)) : List (F P) := [0, j, y.c0, y.c1, y.c2, m.c0, m.c1, m.c2]

theorem enc_chal (r : E) : Ser.enc (Ev.chal r) = 1 :: 0 :: Ser.enc r := rfl

theorem enc_write (j : ℕ) (y m : E) : Ser.enc (Ev.write j y m) = 0 :: j :: (Ser.enc y ++ Ser.enc m) :=
  rfl

theorem enc_row (a : Aff) : Ser.enc (Ev.row a) = 1 :: 1 :: ((a.ents.toList.length ::
    a.ents.toList.flatMap Ser.enc) ++ ((a.slots.toList.length :: a.slots.toList.flatMap Ser.enc) ++
      Ser.enc a.const)) := rfl

theorem chal_cellsP {r : E} {x : E3.Ext (F P)} (h : E3.toE x = tw r) :
    (Ser.enc (Ev.chal r)).map (fun (n : ℕ) => (n : F P)) = chalCells x := by
  rw [enc_chal, List.map_cons, List.map_cons, cells_of h, Nat.cast_one, Nat.cast_zero]; rfl

/-- **A challenge's cells.** -/
theorem chal_cells {r : E} {x : E3.Ext (F P)} (h : E3.toE x = tw r) :
    (Ser.enc (Ev.chal r)).map (fun n => (n : F P)) = chalCells x := by
  rw [castL]; exact chal_cellsP h

theorem enc_chal_cells (x : E3.Ext (F P)) :
    (Ser.enc (Ev.chal (eOfExt x))).map (fun n => (n : F P)) = [1, 0, x.c0, x.c1, x.c2] :=
  chal_cells (tw_eOfExt x).symm

theorem write_cellsP' (j : ℕ) (y m : E) :
    (Ser.enc (Ev.write j y m)).map (fun (n : ℕ) => (n : F P)) =
      (0 : F P) :: (j : F P) :: ((Ser.enc y).map (fun (n : ℕ) => (n : F P)) ++
        (Ser.enc m).map (fun (n : ℕ) => (n : F P))) := by
  rw [enc_write, List.map_cons, List.map_cons, List.map_append, Nat.cast_zero]

theorem write_cellsP (j : ℕ) {y m : E} {cy cm : E3.Ext (F P)} (hy : E3.toE cy = tw y)
    (hm : E3.toE cm = tw m) :
    (Ser.enc (Ev.write j y m)).map (fun (n : ℕ) => (n : F P)) = wCells (j : F P) cy cm := by
  rw [write_cellsP', cells_of hy, cells_of hm]; rfl

/-- **A write's cells** (any slot number: the cell is the number read in the field). -/
theorem write_cells (j : ℕ) {y m : E} {cy cm : E3.Ext (F P)} (hy : E3.toE cy = tw y)
    (hm : E3.toE cm = tw m) :
    (Ser.enc (Ev.write j y m)).map (fun n => (n : F P)) = wCells (j : F P) cy cm := by
  rw [castL]; exact write_cellsP j hy hm

theorem enc_write_cells (j : ℕ) (y m : E3.Ext (F P)) :
    (Ser.enc (Ev.write j (eOfExt y) (eOfExt m))).map (fun n => (n : F P)) =
      [0, (j : F P), y.c0, y.c1, y.c2, m.c0, m.c1, m.c2] :=
  write_cells j (tw_eOfExt y).symm (tw_eOfExt m).symm

theorem hideW_cellsP (j : ℕ) :
    (Ser.enc (Ev.write j zeroE mOne)).map (fun (n : ℕ) => (n : F P)) =
      wCells (j : F P) zeroX negOne := by
  rw [write_cellsP', cells_zeroE, cells_mOne]; rfl

/-- A hiding write's cells: 0 shown, factor −1. -/
theorem hideW_cells (j : ℕ) :
    (Ser.enc (Ev.write j zeroE mOne)).map (fun n => (n : F P)) = wCells (j : F P) zeroX negOne := by
  rw [castL]; exact hideW_cellsP j

/-! ## 4. The tie's row -/

/-- The tie's row at the state `s` and the end values `v` (`K3S.tieStep`'s third step). -/
def tieRow (s : K3S) (v : List E) : Aff := rowForm (tieHeard s) (tieEnd s.fac [s.last] v) {}

/-- The hiding polynomial's coefficients at β. -/
def hidU (β : E) : List E := [oneE, mulE oneE β, mulE (mulE oneE β) β, mulE (mulE (mulE oneE β) β) β]

/-- The row's constant, as upstream builds it. -/
def rowConst (s : K3S) (v : List E) : E :=
  addE (addE (subE zeroE (subE s.claim (mulE s.eps (tieEnd s.fac [s.last] v))))
    (mulE (addE zeroE (mulE zeroE (subE zeroE oneE))) (mulE s.eps oneE))) (mulE zeroE s.eps)

theorem tieRow_eq (s : K3S) (v : List E) :
    tieRow s v = Aff.addMul (Aff.addMul (onSlots (Aff.ofConst (subE zeroE (subE s.claim
      (mulE s.eps (tieEnd s.fac [s.last] v))))) s.next (hidU s.last))
      (Aff.addMul (Aff.ofConst zeroE) (Aff.ofConst zeroE) (subE zeroE oneE)) (mulE s.eps oneE))
      {} s.eps := by
  unfold tieRow rowForm
  rw [show (tieHeard s).vars.zip (tieHeard s).r = [Var.point zeroE (3 + 1)].zip [s.last] from rfl,
    tie_hiding]
  rfl

/-- **The tie's row, exactly**: no entries; the slots `next … next+3` with `1·u_i`; the constant
`rowConst` (with `onSlots`' constant unchanged). -/
theorem tieRow_parts (s : K3S) (v : List E) :
    (tieRow s v).ents.toList = [] ∧ (tieRow s v).slots.toList = slotsOf s.next (hidU s.last) ∧
      tw (tieRow s v).const = -(tw s.claim - tw s.eps * (tw (v.getD 0 zeroE) -
        tw s.fac * (tw (v.getD 1 zeroE) * tw (v.getD 1 zeroE) * tw (v.getD 2 zeroE)))) := by
  obtain ⟨o1, o2, o3⟩ := onSlots_eq (hidU s.last) (Aff.ofConst (subE zeroE (subE s.claim
    (mulE s.eps (tieEnd s.fac [s.last] v))))) s.next
  rw [tieRow_eq]
  have e1 : (Aff.ofConst (subE zeroE (subE s.claim
      (mulE s.eps (tieEnd s.fac [s.last] v))))).slots.toList = [] := rfl
  have e2 : (Aff.addMul (Aff.ofConst zeroE) (Aff.ofConst zeroE) (subE zeroE oneE)).slots.toList = [] :=
    rfl
  have e3 : ({} : Aff).slots.toList = [] := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [addMul_ents, addMul_ents, o1]; rfl
  · rw [addMul_slots, addMul_slots, o2, e1, e2, e3]
    simp only [List.nil_append, List.map_nil, List.append_nil]
  · rw [addMul_const, addMul_const, o3, addMul_const]
    simp only [Aff.ofConst, tieEnd, tw_sub, tw_mul, tw_zero, tw_one]
    show _ + tw ({} : Aff).const * _ = _
    rw [show ({} : Aff).const = zeroE from rfl, tw_zero]
    ring

theorem slotsOf_tw (n : ℕ) (β : E) :
    (slotsOf n (hidU β)).map (fun x => (x.1, tw x.2)) =
      [(n, 1), (n + 1, tw β), (n + 2, tw β * tw β), (n + 3, tw β * tw β * tw β)] := by
  simp only [slotsOf, hidU, List.map_cons, List.map_nil, tw_mul, tw_one, one_mul, Nat.add_assoc,
    Nat.reduceAdd]

/-- The cells of a slot list depend only on the slot numbers and the field readings. -/
theorem slots_cells : ∀ (l : List (ℕ × E)),
    (l.flatMap Ser.enc).map (fun (n : ℕ) => (n : F P)) =
      (l.map (fun x => (x.1, tw x.2))).flatMap (fun p => [(p.1 : F P), p.2.c0, p.2.c1, p.2.c2])
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.map_append, slots_cells l, List.map_cons, List.flatMap_cons]
    rfl

/-- The cells of the tie's row: tags `1, 1`, no entries, four slots, the constant. -/
def rowCells (n : F P) (bt b2 b3 cst : E3.Ext (F P)) : List (F P) :=
  [1, 1, 0, 4, n, 1, 0, 0, n + 1, bt.c0, bt.c1, bt.c2, n + 2, b2.c0, b2.c1, b2.c2,
    n + 3, b3.c0, b3.c1, b3.c2, cst.c0, cst.c1, cst.c2]

theorem tieRow_cellsP (s : K3S) (v : List E) (bt b2 b3 cst : E3.Ext (F P))
    (hbt : E3.toE bt = tw s.last) (hb2 : E3.toE b2 = tw s.last * tw s.last)
    (hb3 : E3.toE b3 = tw s.last * tw s.last * tw s.last)
    (hc : E3.toE cst = -(tw s.claim - tw s.eps * (tw (v.getD 0 zeroE) -
      tw s.fac * (tw (v.getD 1 zeroE) * tw (v.getD 1 zeroE) * tw (v.getD 2 zeroE))))) :
    (Ser.enc (Ev.row (tieRow s v))).map (fun (n : ℕ) => (n : F P)) =
      rowCells (s.next : F P) bt b2 b3 cst := by
  obtain ⟨h1, h2, h3⟩ := tieRow_parts s v
  have hl : (tieRow s v).slots.toList.length = 4 := by rw [h2]; rfl
  rw [enc_row, h1, hl, List.map_cons, List.map_cons, List.map_append, List.map_cons,
    List.map_append, List.map_cons, slots_cells, h2, slotsOf_tw, cells_E, h3, ← hc, ← hb3, ← hb2,
    ← hbt]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, Nat.cast_one, Nat.cast_ofNat, Nat.cast_add,
    Code.Cubic.one_c0, Code.Cubic.one_c1, Code.Cubic.one_c2, rowCells]
  rfl

/-- **The tie's row as cells**: the cells `bt`, `b2`, `b3`, `cst` read as β, β², β³ and the
constant `−(c − ε(v₀ − a v₁² v₂))`. No canonical premise is needed. -/
theorem tieRow_cells (s : K3S) (v : List E) (bt b2 b3 cst : E3.Ext (F P))
    (hbt : E3.toE bt = tw s.last) (hb2 : E3.toE b2 = tw s.last * tw s.last)
    (hb3 : E3.toE b3 = tw s.last * tw s.last * tw s.last)
    (hc : E3.toE cst = -(tw s.claim - tw s.eps * (tw (v.getD 0 zeroE) -
      tw s.fac * (tw (v.getD 1 zeroE) * tw (v.getD 1 zeroE) * tw (v.getD 2 zeroE))))) :
    (Ser.enc (Ev.row (tieRow s v))).map (fun n => (n : F P)) =
      rowCells (s.next : F P) bt b2 b3 cst := by
  rw [castL]; exact tieRow_cellsP s v bt b2 b3 cst hbt hb2 hb3 hc

/-! ## 5. The tie's seven writes -/

theorem tieWs_eq3 (n : ℕ) (v0 v1 v2 β : E) :
    tieWs n [v0, v1, v2] β = [(n + 4, v0, β), (n + 5, v1, β), (n + 6, v2, β), (n, zeroE, mOne),
      (n + 1, zeroE, mOne), (n + 2, zeroE, mOne), (n + 3, zeroE, mOne)] := rfl

/-- The cells of the seven writes. -/
def wsCells (n : F P) (c0 c1 c2 bt : E3.Ext (F P)) : List (F P) :=
  wCells (n + 4) c0 bt ++ wCells (n + 5) c1 bt ++ wCells (n + 6) c2 bt ++ wCells n zeroX negOne ++
    wCells (n + 1) zeroX negOne ++ wCells (n + 2) zeroX negOne ++ wCells (n + 3) zeroX negOne

theorem tieWs_cellsP (n : ℕ) {v0 v1 v2 β : E} {c0 c1 c2 bt : E3.Ext (F P)}
    (h0 : E3.toE c0 = tw v0) (h1 : E3.toE c1 = tw v1) (h2 : E3.toE c2 = tw v2)
    (hb : E3.toE bt = tw β) :
    (((tieWs n [v0, v1, v2] β).map evOfW).flatMap Ser.enc).map (fun (n : ℕ) => (n : F P)) =
      wsCells (n : F P) c0 c1 c2 bt := by
  rw [tieWs_eq3]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    evOfW]
  simp only [List.map_append]
  rw [write_cellsP _ h0 hb, write_cellsP _ h1 hb, write_cellsP _ h2 hb, hideW_cellsP, hideW_cellsP,
    hideW_cellsP, hideW_cellsP]
  simp only [wsCells, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, List.append_assoc]

/-- **The tie's seven writes as cells**: the end values under `n+4 … n+6` with the factor β, then
`(0, −1)` under `n … n+3`. -/
theorem tieWs_cells (n : ℕ) {v0 v1 v2 β : E} {c0 c1 c2 bt : E3.Ext (F P)}
    (h0 : E3.toE c0 = tw v0) (h1 : E3.toE c1 = tw v1) (h2 : E3.toE c2 = tw v2)
    (hb : E3.toE bt = tw β) :
    (((tieWs n [v0, v1, v2] β).map evOfW).flatMap Ser.enc).map (fun n => (n : F P)) =
      wsCells (n : F P) c0 c1 c2 bt := by
  rw [castL]; exact tieWs_cellsP n h0 h1 h2 hb

/-! ## 6. The tie step's events, 89 cells -/

/-- The tie step's events at the state before its third round: `chal ε`, `chal β` (the first two
rounds), then the seven writes and the row (`K3S.tieStep` at 0, 1, 2). -/
def tieEvs (s : K3S) (v0 v1 v2 : E) : List Ev :=
  [Ev.chal s.eps, Ev.chal s.last] ++ (tieWs s.next [v0, v1, v2] s.last).map evOfW ++
    [Ev.row (tieRow s [v0, v1, v2])]

/-- The tie step's cells. -/
def tieCells (n : F P) (ce bt c0 c1 c2 b2 b3 cst : E3.Ext (F P)) : List (F P) :=
  chalCells ce ++ chalCells bt ++ wsCells n c0 c1 c2 bt ++ rowCells n bt b2 b3 cst

theorem tieCells_length (n : F P) (ce bt c0 c1 c2 b2 b3 cst : E3.Ext (F P)) :
    (tieCells n ce bt c0 c1 c2 b2 b3 cst).length = 89 := rfl

/-- **The tie step's events as cells.** -/
theorem tieEvs_cells (s : K3S) (v0 v1 v2 : E) (ce bt c0 c1 c2 b2 b3 cst : E3.Ext (F P))
    (he : E3.toE ce = tw s.eps) (hbt : E3.toE bt = tw s.last)
    (h0 : E3.toE c0 = tw v0) (h1 : E3.toE c1 = tw v1) (h2 : E3.toE c2 = tw v2)
    (hb2 : E3.toE b2 = tw s.last * tw s.last) (hb3 : E3.toE b3 = tw s.last * tw s.last * tw s.last)
    (hc : E3.toE cst = -(tw s.claim - tw s.eps * (tw v0 - tw s.fac * (tw v1 * tw v1 * tw v2)))) :
    ((tieEvs s v0 v1 v2).flatMap Ser.enc).map (fun n => (n : F P)) =
      tieCells (s.next : F P) ce bt c0 c1 c2 b2 b3 cst := by
  rw [castL]
  unfold tieEvs tieCells
  rw [List.flatMap_append, List.flatMap_append, List.map_append, List.map_append,
    tieWs_cellsP s.next h0 h1 h2 hbt]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  rw [chal_cellsP he, chal_cellsP hbt, tieRow_cellsP s [v0, v1, v2] bt b2 b3 cst hbt hb2 hb3 hc]

theorem k3Stream_append (s : K3S) (es : List Ev) :
    k3Stream { s with ev := s.ev ++ es } =
      k3Stream s ++ (es.flatMap Ser.enc).map fun n => (n : F P) := by
  simp [k3Stream, List.flatMap_append]

/-- **The stream after the tie step**: the old stream and the 89 cells. -/
theorem k3Stream_tie (s : K3S) (v0 v1 v2 : E) (ce bt c0 c1 c2 b2 b3 cst : E3.Ext (F P))
    (he : E3.toE ce = tw s.eps) (hbt : E3.toE bt = tw s.last)
    (h0 : E3.toE c0 = tw v0) (h1 : E3.toE c1 = tw v1) (h2 : E3.toE c2 = tw v2)
    (hb2 : E3.toE b2 = tw s.last * tw s.last) (hb3 : E3.toE b3 = tw s.last * tw s.last * tw s.last)
    (hc : E3.toE cst = -(tw s.claim - tw s.eps * (tw v0 - tw s.fac * (tw v1 * tw v1 * tw v2)))) :
    k3Stream { s with ev := s.ev ++ tieEvs s v0 v1 v2 } =
      k3Stream s ++ tieCells (s.next : F P) ce bt c0 c1 c2 b2 b3 cst := by
  rw [k3Stream_append, tieEvs_cells s v0 v1 v2 ce bt c0 c1 c2 b2 b3 cst he hbt h0 h1 h2 hb2 hb3 hc]

/-! ## 7. Every number of the tie step's codes fits a cell -/

theorem lt_E {e : E} (h : canonE e) : ∀ n ∈ Ser.enc e, n < P := by
  rw [enc_E]
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem small_lt {n : ℕ} (h : n ≤ 4) : n < P := by rw [P_num]; omega

theorem lt_chal {r : E} (h : canonE r) : ∀ n ∈ Ser.enc (Ev.chal r), n < P := by
  rw [enc_chal]
  intro n hn
  simp only [List.mem_cons] at hn
  rcases hn with rfl | rfl | hn
  · exact small_lt (by omega)
  · exact small_lt (by omega)
  · exact lt_E h n hn

theorem lt_write {j : ℕ} {y m : E} (hj : j < P) (hy : canonE y) (hm : canonE m) :
    ∀ n ∈ Ser.enc (Ev.write j y m), n < P := by
  rw [enc_write]
  intro n hn
  simp only [List.mem_cons, List.mem_append] at hn
  rcases hn with rfl | rfl | hn | hn
  · exact small_lt (by omega)
  · exact hj
  · exact lt_E hy n hn
  · exact lt_E hm n hn

theorem canonE_mOne : canonE mOne := canonE_subE _ _

theorem slotsOf_mem : ∀ (u : List E) (j : ℕ) (x : ℕ × E), x ∈ slotsOf j u →
    j ≤ x.1 ∧ x.1 < j + u.length ∧ canonE x.2
  | [], _, _, h => by simp [slotsOf] at h
  | y :: u, j, x, h => by
    simp only [slotsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨le_refl _, by simp, canonE_mulE _ _⟩
    · obtain ⟨a, b, c⟩ := slotsOf_mem u (j + 1) x h
      exact ⟨by omega, by simp only [List.length_cons]; omega, c⟩

theorem canonE_tieRow_const (s : K3S) (v : List E) : canonE (tieRow s v).const := by
  rw [tieRow_eq]
  exact canonE_addE _ _

theorem lt_row (s : K3S) (v : List E) (hn : s.next + 3 < P) :
    ∀ n ∈ Ser.enc (Ev.row (tieRow s v)), n < P := by
  obtain ⟨h1, h2, -⟩ := tieRow_parts s v
  have hl : (tieRow s v).slots.toList.length = 4 := by rw [h2]; rfl
  rw [enc_row, h1, hl, h2]
  intro n hn'
  simp only [List.mem_cons, List.mem_append, List.length_nil, List.flatMap_nil,
    List.not_mem_nil, or_false, List.mem_flatMap] at hn'
  rcases hn' with rfl | rfl | rfl | (rfl | ⟨x, hx, hnx⟩) | hn'
  · exact small_lt (by omega)
  · exact small_lt (by omega)
  · exact small_lt (by omega)
  · exact small_lt (by omega)
  · obtain ⟨a, b, c⟩ := slotsOf_mem _ _ x hx
    have hx' : Ser.enc x = x.1 :: Ser.enc x.2 := rfl
    rw [hx', List.mem_cons] at hnx
    rcases hnx with rfl | hnx
    · simp only [hidU, List.length_cons, List.length_nil] at b
      omega
    · exact lt_E c n hnx
  · exact lt_E (canonE_tieRow_const s v) n hn'

/-- **Every number of the tie step's codes is below `P`** (what `K3S.k3Compact` asks of the log),
for canonical ε, β and end values and a slot counter with `next + 6 < P`. -/
theorem tieEvs_lt (s : K3S) (v0 v1 v2 : E) (he : canonE s.eps) (hb : canonE s.last)
    (h0 : canonE v0) (h1 : canonE v1) (h2 : canonE v2) (hn : s.next + 6 < P) :
    ∀ n ∈ (tieEvs s v0 v1 v2).flatMap Ser.enc, n < P := by
  intro n hn'
  unfold tieEvs at hn'
  rw [List.mem_flatMap] at hn'
  obtain ⟨a, ha, hna⟩ := hn'
  rw [tieWs_eq3] at ha
  simp only [List.map_cons, List.map_nil, evOfW, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  · exact lt_chal he n hna
  · exact lt_chal hb n hna
  · exact lt_write (by omega) h0 hb n hna
  · exact lt_write (by omega) h1 hb n hna
  · exact lt_write (by omega) h2 hb n hna
  · exact lt_write (by omega) canonE_zeroE canonE_mOne n hna
  · exact lt_write (by omega) canonE_zeroE canonE_mOne n hna
  · exact lt_write (by omega) canonE_zeroE canonE_mOne n hna
  · exact lt_write (by omega) canonE_zeroE canonE_mOne n hna
  · exact lt_row s [v0, v1, v2] (by omega) n hna

end FlashVerify.Pilot.K3Cells
