import FlashVerify.Lane.Enc.K2RecordCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-A1: K2's record in stage-part form (option A, K2-CTQ1 §3A, lead-approved 13 Nov)

Today's K2 record (`K2RecordSplit.k2Parts`) is `d[0]` handle ++ rest handle ++ 657 row handles ++ core;
the rest handle hashes `Serial.cellsOf (erase s)`, which no circuit can write. Here the rest is split
by **switch stage** `j < nSt` (K2: `nSt = nSeg + 1`, one stage per group), so a K2 block re-hashes only
the parts its switch writes (docs/lane-notes/K2-A1.md lists them):

* `G_j = grpE j s`: group `j`, rows erased;
* `O_j = orcl e j s`: the oracles with ids in `[oB j, oB (j+1))` (plan-fixed boundaries);
* `T_j = trs e j s`: the trees `[tB j, tB (j+1))` with `lists` erased, and the place entries of
  `O_j`'s ids;
* `Tg_j = tgP e j s`: what the row recipe needs of group `j`'s rows (`rowsKey`: the generator
  targets; the blob is meant to be `FragB`'s target blob, so the handle is copied, not re-hashed);
* frozen parts: `d[0]` (`d0OfS`, Batch's `d0Blob`), `frame.rows` with `d[0]` erased (`frOf`), and
  `(codes, out, req)` (`fzOf`);
* the misc part `M = miscOf e s`: the state with all of the above erased plus every tree's `lists`
  (`eraseA s`, `listsOf s`), **or the whole state** where the parts do not give it back (`canonA`
  false: the escape of `K2RecordSplit.ofSplit`, so no lens law is needed for injectivity).

Every part is a `Ledger.BlobFor` (a field of `StageEnc`, so CT6 can swap in the fixed-width
encodings; `StageEnc.ofSer` uses `Serial.cellsOf` everywhere). The record (`RecParts`, generic):
`k` handles (8 limb cells each, part order `G_0 O_0 T_0 Tg_0 G_1 … Tg_{nSt-1} D0 FR FZ M`) then the
core `coreK ts s ++ piK w s`. Binding: `RecParts.bind` (record cells → state, or a collision of the
hash `H`); collision-tolerant relation (step-4 standing rule): `RecParts.split` is
`PartSplit.ofComponents`, `RecParts.rel` is `StateRelR.ofParts`, uniqueness `RecParts.rel_unique`,
typed reads `RecParts.read_typed`/`RecParts.rel_read`. The hash is a parameter (`H : CutHashI`).
-/

namespace FlashVerify.Lane.Enc.K2RecordStage

open FlashVerify.Contract
open FlashVerify.Contract.Ledger (cellListBytes cellListBytes_inj limbCells limbCells_inj
  limbCells_length)
open FlashVerify.Pilot (Ser)
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Enc.SwitchState (CanonD)
open FlashVerify.Lane.Enc.SwitchSizes (nSeg)
open FlashVerify.Lane.Enc.K2RecordSplit (coreK coreK_length d0OfS serBlob)
open FlashVerify.Lane.Enc.K2RecordCore (PiSz piK nPi piK_length)

/-! ## 1. A record of `k` part handles and core cells (generic) -/

/-- Take `c` after dropping `c · i` from a flattened family of length-`c` lists (and a tail). -/
theorem ofFn_flatten_take {c : ℕ} : ∀ {k : ℕ} (f : Fin k → List (F P)), (∀ i, (f i).length = c) →
    ∀ (i : Fin k) (l : List (F P)), (((List.ofFn f).flatten ++ l).drop (c * i.val)).take c = f i
  | 0, _, _, i, _ => i.elim0
  | k + 1, f, hf, i, l => by
    rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have h0 : c * ((0 : Fin (k + 1)) : ℕ) = 0 := by simp
      rw [h0, List.drop_zero]
      exact List.take_left' (hf 0)
    · have h1 : c * (j.succ : ℕ) = c + c * j.val := by rw [Fin.val_succ]; ring
      rw [h1, ← List.drop_drop, List.drop_left' (hf 0)]
      exact ofFn_flatten_take (c := c) (k := k) (fun j => f j.succ) (fun j => hf _) j l

/-- **A record of part handles and core cells**: part `i` is the cell list `part i s` (the part's
`BlobFor` cells), carried as the 8 limb cells of its hash; `inj`: the parts give the state. -/
structure RecParts (H : CutHashI) (T : Type) where
  k : ℕ
  part : Fin k → T → List (F P)
  coreOf : T → List (F P)
  inj : ∀ s s', (∀ i, part i s = part i s') → s = s'

namespace RecParts

variable {H : CutHashI} {T : Type} (p : RecParts H T)

/-- Part `i`'s handle: the hash of its cells' canonical bytes. -/
def handle (i : Fin p.k) (s : T) : ByteArray := H.hash (cellListBytes (p.part i s))

/-- A part laid by a typed blob has that blob's handle. -/
theorem handle_eq_blob {V : Type} (bf : Ledger.BlobFor V) (v : V) (i : Fin p.k) (s : T)
    (h : p.part i s = bf.cells v) : p.handle i s = bf.handle H v := by
  show H.hash (cellListBytes (p.part i s)) = H.hash (cellListBytes (bf.cells v))
  rw [h]

/-- Part `i`'s 8 handle cells. -/
def handleCells (i : Fin p.k) (s : T) : List (F P) := limbCells (p.handle i s)

theorem handleCells_length (i : Fin p.k) (s : T) : (p.handleCells i s).length = 8 :=
  limbCells_length (H.size _)

/-- **The record's cells**: the `k` handles, then the core. -/
def cells (s : T) : List (F P) := (List.ofFn fun i => p.handleCells i s).flatten ++ p.coreOf s

theorem cells_length (s : T) : (p.cells s).length = 8 * p.k + (p.coreOf s).length := by
  rw [cells, List.length_append, length_flatten_ofFn _ (fun i => p.handleCells_length i s)]
  omega

/-- **The record's cells bind**: equal cells give the same state, or a collision of `H`. -/
theorem bind : ∀ a b, p.cells a = p.cells b → a = b ∨ H.Collision := by
  intro a b h
  obtain ⟨hg, -⟩ := List.append_inj h (by
    rw [length_flatten_ofFn _ (fun i => p.handleCells_length i a),
      length_flatten_ofFn _ (fun i => p.handleCells_length i b)])
  have hf := flatten_ofFn_inj _ _ (fun i => p.handleCells_length i a)
    (fun i => p.handleCells_length i b) hg
  by_cases hcol : H.Collision
  · exact Or.inr hcol
  · left
    refine p.inj a b fun i => ?_
    have hi : limbCells (p.handle i a) = limbCells (p.handle i b) := congrFun hf i
    have hh : H.hash (cellListBytes (p.part i a)) = H.hash (cellListBytes (p.part i b)) :=
      limbCells_inj (H.size _) (H.size _) hi
    rcases H.eq_or_collision cellListBytes_inj hh with e | c
    · exact e
    · exact absurd c hcol

/-- **The record form.** -/
def form : RecForm H T := ⟨p.cells, p.bind⟩

theorem form_cells (s : T) : p.form.cells s = p.cells s := rfl

/-- The core sits after the `k` handles. -/
theorem cells_drop (s : T) : (p.cells s).drop (8 * p.k) = p.coreOf s := by
  unfold cells
  exact List.drop_left' (by rw [length_flatten_ofFn _ (fun i => p.handleCells_length i s)]; omega)

/-- Record cell `8k + n` is core cell `n`. -/
theorem cell_core (s : T) (n : ℕ) :
    (p.cells s).getD (8 * p.k + n) 0 = (p.coreOf s).getD n 0 := by
  rw [← p.cells_drop s]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **Part `i`'s handle cells sit at `8 i … 8 i + 7`.** -/
theorem cells_handle (s : T) (i : Fin p.k) :
    ((p.cells s).drop (8 * i.val)).take 8 = p.handleCells i s :=
  ofFn_flatten_take (fun i => p.handleCells i s) (fun i => p.handleCells_length i s) i (p.coreOf s)

/-- **A copied part** (the close's 8 equalities): an unchanged part has unchanged handle cells. -/
theorem handleCells_copy (i : Fin p.k) {s s' : T} (h : p.part i s' = p.part i s) :
    p.handleCells i s' = p.handleCells i s := by
  unfold handleCells handle
  rw [h]

/-- Equal handle cells give equal parts, or a collision. -/
theorem part_eq_of_handleCells (i : Fin p.k) {a b : T} (h : p.handleCells i a = p.handleCells i b) :
    p.part i a = p.part i b ∨ H.Collision := by
  have hh : H.hash (cellListBytes (p.part i a)) = H.hash (cellListBytes (p.part i b)) :=
    limbCells_inj (H.size _) (H.size _) h
  exact H.eq_or_collision cellListBytes_inj hh

/-- **Typed read**: a consumer's value `v` whose handle cells are part `i`'s is the state's
component, or a collision (`hi`: part `i` is `bf`'s cells of `comp`). -/
theorem read_typed {V : Type} (bf : Ledger.BlobFor V) (comp : T → V) (i : Fin p.k)
    (hi : ∀ s, p.part i s = bf.cells (comp s)) {s : T} {v : V}
    (h : limbCells (bf.handle H v) = p.handleCells i s) : v = comp s ∨ H.Collision := by
  have hb : bf.handle H v = p.handle i s := limbCells_inj (bf.handle_size H v) (H.size _) h
  rw [p.handle_eq_blob bf (comp s) i s (hi s)] at hb
  exact bf.eq_or_collision H hb

/-! ### The collision-tolerant relation (`Contract/Blob.lean`) -/

/-- **The split**: `PartSplit.ofComponents` with the core cells as core, no logs, part `i` as
blob `i` (its cells as a `cellList` blob, so blob `i`'s hash is `p.handle i s`). -/
def split : PartSplit T (List (F P)) 0 p.k :=
  PartSplit.ofComponents p.coreOf (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (V := fun _ => List (F P)) (fun _ => Ledger.BlobFor.cellList) p.part
    (fun s s' _ _ _ hb => p.inj s s' hb)

theorem split_blob (s : T) (i : Fin p.k) : H.hash (p.split.blob s i) = p.handle i s := rfl

/-- **The record relation with part handles**, at any cut/blob hash. -/
def rel (Cells : TypeMap) [ProvableType Cells] (hH : H.InStatement)
    (abs : Cells (F P) → List (F P)) (view : Cells (F P) → PartView 0 p.k) : StateRelR T :=
  StateRelR.ofParts Cells H hH abs view p.split

/-- **The parts determine the state** (collision-tolerant): two states the same cells represent
are equal, or there is a `HashCollision`. -/
theorem rel_unique (Cells : TypeMap) [ProvableType Cells] (hH : H.InStatement)
    (abs : Cells (F P) → List (F P)) (view : Cells (F P) → PartView 0 p.k) (x : Cells (F P))
    (s s' : T) (h : (p.rel Cells hH abs view).Rel x s) (h' : (p.rel Cells hH abs view).Rel x s') :
    s = s' ∨ HashCollision :=
  partRel_unique H hH abs view p.split x s s' h h'

/-- **Typed read through the relation**: a consumer's value whose handle is blob `i`'s is the
state's component, or a `HashCollision`. -/
theorem rel_read (Cells : TypeMap) [ProvableType Cells] (hH : H.InStatement)
    (abs : Cells (F P) → List (F P)) (view : Cells (F P) → PartView 0 p.k) {x : Cells (F P)}
    {s : T} (h : (p.rel Cells hH abs view).Rel x s) {V : Type} (bf : Ledger.BlobFor V)
    (comp : T → V) (i : Fin p.k) (hi : ∀ s, p.part i s = bf.cells (comp s)) {v : V}
    (hv : (view x).handle i = bf.handle H v) : v = comp s ∨ HashCollision := by
  rcases partRel_read H abs view p.split hH h i hv with e | c
  · left
    apply bf.bytes_inj
    have e' : cellListBytes (bf.cells v) = cellListBytes (p.part i s) := e
    rw [hi s] at e'
    exact e'
  · exact Or.inr c

end RecParts

/-! ## 2. K2's stage parts -/

/-- **The stage-part encoding**: stage count, the plan-fixed id boundaries of each stage's oracles
(`oB`) and trees (`tB`), the row recipe (`rowsKey`: what the record keeps of a group's rows, e.g. the
generator targets; `rowsBack`: the rows from it, `genAt`/`setTail`), and one `BlobFor` per part. -/
structure StageEnc where
  nSt : ℕ
  oB : ℕ → ℕ
  tB : ℕ → ℕ
  Tg : Type
  rowsKey : ℕ → Option (Array OnBytes.Row) → Tg
  rowsBack : ℕ → OnBytes.Group → Tg → Array OnBytes.Row
  bfG : Ledger.BlobFor (Option OnBytes.Group)
  bfO : Ledger.BlobFor (Array OnBytes.Oracle)
  bfT : Ledger.BlobFor (Array OnBytes.Tree × Array (ℕ × ℕ))
  bfTg : Ledger.BlobFor Tg
  d0Blob : Ledger.BlobFor CanonD
  bfR : Ledger.BlobFor OnBytes.SingleRows
  bfZ : Ledger.BlobFor (OnBytes.Codes × OnBytes.Proof.LinksResult × Array UInt32)
  bfM : Ledger.BlobFor ((S × List ℕ) ⊕ S)

/-- Every part by `Serial.cellsOf` (`d[0]` by Batch's `d0Blob`). -/
def StageEnc.ofSer (nSt : ℕ) (oB tB : ℕ → ℕ) (Tg : Type) [Ser Tg]
    (rowsKey : ℕ → Option (Array OnBytes.Row) → Tg)
    (rowsBack : ℕ → OnBytes.Group → Tg → Array OnBytes.Row) (d0Blob : Ledger.BlobFor CanonD) :
    StageEnc where
  nSt := nSt
  oB := oB
  tB := tB
  Tg := Tg
  rowsKey := rowsKey
  rowsBack := rowsBack
  bfG := serBlob _
  bfO := serBlob _
  bfT := serBlob _
  bfTg := serBlob _
  d0Blob := d0Blob
  bfR := serBlob _
  bfZ := serBlob _
  bfM := serBlob _

/-- K2's stage count: one stage per group (`nSeg` switches after group 0). -/
abbrev nStK : ℕ := nSeg + 1

section Comp

variable (e : StageEnc)

/-- `G_j`: group `j` with its rows erased (`none` before the switch that makes it). -/
def grpE (j : ℕ) (s : S) : Option OnBytes.Group :=
  (s.st.groups[j]?).map fun G => { G with rows := #[] }

/-- `O_j`: the oracles of stage `j`. -/
def orcl (j : ℕ) (s : S) : Array OnBytes.Oracle := s.st.oracles.extract (e.oB j) (e.oB (j + 1))

/-- `T_j`: stage `j`'s trees with `lists` erased, and the places of stage `j`'s oracles. -/
def trs (j : ℕ) (s : S) : Array OnBytes.Tree × Array (ℕ × ℕ) :=
  ((s.book.trees.extract (e.tB j) (e.tB (j + 1))).map fun t => { t with lists := 0 },
    s.book.place.extract (e.oB j) (e.oB (j + 1)))

/-- `Tg_j`: what the row recipe keeps of group `j`'s rows. -/
def tgP (j : ℕ) (s : S) : e.Tg := e.rowsKey j ((s.st.groups[j]?).map fun G => G.rows)

/-- `FR`: `frame.rows` with `d[0]` erased (frozen; K12 reads `c`, `d[1]` from it). -/
def frOf (s : S) : OnBytes.SingleRows :=
  { s.check.frame.rows with d := s.check.frame.rows.d.setIfInBounds 0 #[] }

/-- `FZ`: the codes, `out` and `req` (frozen). -/
def fzOf (s : S) : OnBytes.Codes × OnBytes.Proof.LinksResult × Array UInt32 :=
  (s.st.codes, s.out, s.req)

/-- Every tree's `lists` counter (K2 bumps the old opened trees'). -/
def listsOf (s : S) : List ℕ := s.book.trees.toList.map fun t => t.lists

/-- The state with `frame.rows` set. -/
def setFrameRows (s : S) (r : OnBytes.SingleRows) : S :=
  { s with check := { s.check with frame := { s.check.frame with rows := r } } }

/-- **The misc rest**: `st`, `book`, `out`, `req` and `frame.rows` erased (held by the other parts). -/
def eraseA (s : S) : S :=
  setFrameRows { s with st := {}, book := {}, out := {}, req := #[] } {}

/-- The values of all parts but the misc one, and the misc rest. -/
structure Comps where
  m : S × List ℕ
  d0 : CanonD
  fr : OnBytes.SingleRows
  fz : OnBytes.Codes × OnBytes.Proof.LinksResult × Array UInt32
  g : Fin e.nSt → Option OnBytes.Group
  o : Fin e.nSt → Array OnBytes.Oracle
  t : Fin e.nSt → Array OnBytes.Tree × Array (ℕ × ℕ)
  tg : Fin e.nSt → e.Tg

/-- A state's parts. -/
def compsOf (s : S) : Comps e :=
  ⟨(eraseA s, listsOf s), d0OfS s, frOf s, fzOf s, fun j => grpE j s, fun j => orcl e j s,
    fun j => trs e j s, fun j => tgP e j s⟩

/-- **Put back**: the groups with rows from the recipe, the oracles, trees (with `lists`) and
places stage after stage, the frozen parts, `d[0]`. -/
def rebuildA (c : Comps e) : S :=
  let js := List.finRange e.nSt
  let groups := (js.filterMap fun j =>
    (c.g j).map fun G => { G with rows := e.rowsBack j G (c.tg j) }).toArray
  let oracles := (js.flatMap fun j => (c.o j).toList).toArray
  let trees := ((js.flatMap fun j => (c.t j).1.toList).mapIdx fun i tr =>
    { tr with lists := c.m.2.getD i 0 }).toArray
  let place := (js.flatMap fun j => (c.t j).2.toList).toArray
  setFrameRows { c.m.1 with st := ⟨c.fz.1, oracles, groups⟩, book := ⟨trees, place⟩, out := c.fz.2.1, req := c.fz.2.2 }
    { c.fr with d := c.fr.d.setIfInBounds 0 c.d0.1 }

/-- The parts give the state back. -/
def canonA (s : S) : Bool := Ser.enc (rebuildA e (compsOf e s)) == Ser.enc s

theorem canonA_eq {s : S} (h : canonA e s = true) : rebuildA e (compsOf e s) = s :=
  Ser.enc_inj (beq_iff_eq.mp h)

/-- **`M`**: the erased rest and the trees' `lists`, or the whole state (escape). -/
def miscOf (s : S) : (S × List ℕ) ⊕ S :=
  if canonA e s then .inl (eraseA s, listsOf s) else .inr s

/-- Stage `j`'s part `c` (`0 G`, `1 O`, `2 T`, `3 Tg`) as cells. -/
def stageCells (j c : ℕ) (s : S) : List (F P) :=
  match c with
  | 0 => e.bfG.cells (grpE j s)
  | 1 => e.bfO.cells (orcl e j s)
  | 2 => e.bfT.cells (trs e j s)
  | _ => e.bfTg.cells (tgP e j s)

/-- Frozen/misc part `c` (`0 D0`, `1 FR`, `2 FZ`, `3 M`) as cells. -/
def frozenCells (c : ℕ) (s : S) : List (F P) :=
  match c with
  | 0 => e.d0Blob.cells (d0OfS s)
  | 1 => e.bfR.cells (frOf s)
  | 2 => e.bfZ.cells (fzOf s)
  | _ => e.bfM.cells (miscOf e s)

/-- **Part `i`**: stage parts `4 j + c`, then the four frozen/misc parts. -/
def partA (i : Fin (4 * e.nSt + 4)) (s : S) : List (F P) :=
  if i.val < 4 * e.nSt then stageCells e (i.val / 4) (i.val % 4) s
  else frozenCells e (i.val - 4 * e.nSt) s

theorem partA_stage (j : ℕ) (hj : j < e.nSt) (c : ℕ) (hc : c < 4) (s : S) :
    partA e ⟨4 * j + c, by omega⟩ s = stageCells e j c s := by
  have h1 : 4 * j + c < 4 * e.nSt := by omega
  have h2 : (4 * j + c) / 4 = j := by omega
  have h3 : (4 * j + c) % 4 = c := by omega
  simp only [partA, h1, h2, h3, ↓reduceIte]

theorem partA_frozen (c : ℕ) (hc : c < 4) (s : S) :
    partA e ⟨4 * e.nSt + c, by omega⟩ s = frozenCells e c s := by
  have h1 : ¬ (4 * e.nSt + c < 4 * e.nSt) := by omega
  have h2 : 4 * e.nSt + c - 4 * e.nSt = c := by omega
  simp only [partA, h1, h2, ↓reduceIte]

/-- **The parts give the state** (injectivity of the split: no lens law, the escape in `M`). -/
theorem partA_inj (s s' : S) (h : ∀ i, partA e i s = partA e i s') : s = s' := by
  have hst : ∀ (j : Fin e.nSt) (c : ℕ) (hc : c < 4), stageCells e j c s = stageCells e j c s' := by
    intro j c hc
    rw [← partA_stage e j j.isLt c hc s, ← partA_stage e j j.isLt c hc s']
    exact h _
  have hfz : ∀ (c : ℕ) (hc : c < 4), frozenCells e c s = frozenCells e c s' := by
    intro c hc
    rw [← partA_frozen e c hc s, ← partA_frozen e c hc s']
    exact h _
  have eG : ∀ j : Fin e.nSt, grpE j s = grpE j s' := fun j =>
    e.bfG.inj (hst j 0 (by omega) : e.bfG.cells (grpE j s) = e.bfG.cells (grpE j s'))
  have eO : ∀ j : Fin e.nSt, orcl e j s = orcl e j s' := fun j =>
    e.bfO.inj (hst j 1 (by omega) : e.bfO.cells (orcl e j s) = e.bfO.cells (orcl e j s'))
  have eT : ∀ j : Fin e.nSt, trs e j s = trs e j s' := fun j =>
    e.bfT.inj (hst j 2 (by omega) : e.bfT.cells (trs e j s) = e.bfT.cells (trs e j s'))
  have eTg : ∀ j : Fin e.nSt, tgP e j s = tgP e j s' := fun j =>
    e.bfTg.inj (hst j 3 (by omega) : e.bfTg.cells (tgP e j s) = e.bfTg.cells (tgP e j s'))
  have eD : d0OfS s = d0OfS s' :=
    e.d0Blob.inj (hfz 0 (by omega) : e.d0Blob.cells (d0OfS s) = e.d0Blob.cells (d0OfS s'))
  have eR : frOf s = frOf s' :=
    e.bfR.inj (hfz 1 (by omega) : e.bfR.cells (frOf s) = e.bfR.cells (frOf s'))
  have eZ : fzOf s = fzOf s' :=
    e.bfZ.inj (hfz 2 (by omega) : e.bfZ.cells (fzOf s) = e.bfZ.cells (fzOf s'))
  have eM : miscOf e s = miscOf e s' :=
    e.bfM.inj (hfz 3 (by omega) : e.bfM.cells (miscOf e s) = e.bfM.cells (miscOf e s'))
  unfold miscOf at eM
  by_cases ha : canonA e s = true <;> by_cases hb : canonA e s' = true
  · rw [if_pos ha, if_pos hb] at eM
    have em := Sum.inl.inj eM
    have hc : compsOf e s = compsOf e s' := by
      simp only [compsOf, Comps.mk.injEq]
      exact ⟨em, eD, eR, eZ, funext eG, funext eO, funext eT, funext eTg⟩
    calc s = rebuildA e (compsOf e s) := (canonA_eq e ha).symm
      _ = rebuildA e (compsOf e s') := by rw [hc]
      _ = s' := canonA_eq e hb
  · rw [if_pos ha, if_neg hb] at eM
    exact absurd eM (by simp)
  · rw [if_neg ha, if_pos hb] at eM
    exact absurd eM (by simp)
  · rw [if_neg ha, if_neg hb] at eM
    exact Sum.inr.inj eM

/-- **A canonical state is its parts put back** (the erased state `eraseA s` with the parts). -/
theorem eq_rebuild {s : S} (h : canonA e s = true) : s = rebuildA e (compsOf e s) :=
  (canonA_eq e h).symm

theorem miscOf_canon {s : S} (h : canonA e s = true) : miscOf e s = .inl (eraseA s, listsOf s) := by
  unfold miscOf
  rw [if_pos h]

end Comp

/-! ## 3. The record form `k2PartsA` and its offsets -/

section Rec

variable (H : CutHashI) (e : StageEnc) (w : PiSz) (ts : Fin 3 → ℕ)

/-- The core: `K2Record.get`'s six fields, the 96 root cells, then `π`. -/
def coreA (s : S) : List (F P) := coreK ts s ++ piK w s

theorem coreA_length (s : S) : (coreA w ts s).length = 102 + nPi w := by
  rw [coreA, List.length_append, coreK_length, piK_length]

/-- **K2's record, option A**: the `4 nSt` stage-part handles, the `D0 FR FZ M` handles, the core
with `π`. -/
def k2PartsA : RecParts H S where
  k := 4 * e.nSt + 4
  part := partA e
  coreOf := coreA w ts
  inj := partA_inj e

theorem k_A : (k2PartsA H e w ts).k = 4 * e.nSt + 4 := rfl

/-- The record's cell count. -/
abbrev LrA : ℕ := 8 * (4 * e.nSt + 4) + 102 + nPi w

theorem cells_lengthA (s : S) : ((k2PartsA H e w ts).cells s).length = LrA e w := by
  rw [RecParts.cells_length]
  show 8 * (4 * e.nSt + 4) + (coreA w ts s).length = 8 * (4 * e.nSt + 4) + 102 + nPi w
  rw [coreA_length]
  omega

/-- The core's first cell. -/
abbrev offA : ℕ := 8 * (4 * e.nSt + 4)

/-- `π`'s first cell. -/
abbrev offPiA : ℕ := offA e + 102

theorem cells_dropA (s : S) : ((k2PartsA H e w ts).cells s).drop (offA e) = coreK ts s ++ piK w s :=
  (k2PartsA H e w ts).cells_drop s

/-- Record cell `offA + n` is core cell `n` (`n < 102`: `coreK`'s cell; so `iRK/iSK/iGK/iFK` move to
`offA + 0/1/2/6`). -/
theorem cell_coreA (s : S) (n : ℕ) :
    ((k2PartsA H e w ts).cells s).getD (offA e + n) 0 = (coreA w ts s).getD n 0 :=
  (k2PartsA H e w ts).cell_core s n

theorem cell_coreKA (s : S) (n : ℕ) (hn : n < 102) :
    ((k2PartsA H e w ts).cells s).getD (offA e + n) 0 = (coreK ts s).getD n 0 := by
  have hl : n < (coreK ts s).length := by rw [coreK_length]; exact hn
  rw [cell_coreA]
  simp only [coreA, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hl]

/-- **Record cell `offPiA + n` is `π` cell `n`.** -/
theorem cell_piA (s : S) (n : ℕ) :
    ((k2PartsA H e w ts).cells s).getD (offPiA e + n) 0 = (piK w s).getD n 0 := by
  have hl : (coreK ts s).length ≤ 102 + n := by rw [coreK_length]; omega
  have hx : offPiA e + n = offA e + (102 + n) := Nat.add_assoc _ _ _
  rw [hx, cell_coreA]
  simp only [coreA, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hl, coreK_length, show 102 + n - 102 = n by omega]

/-- **Stage `j`'s part `c` handle cells sit at `8 (4 j + c)`.** -/
theorem cells_stage (s : S) (j : ℕ) (hj : j < e.nSt) (c : ℕ) (hc : c < 4) :
    (((k2PartsA H e w ts).cells s).drop (8 * (4 * j + c))).take 8 =
      limbCells (H.hash (cellListBytes (stageCells e j c s))) := by
  have hi : 4 * j + c < (k2PartsA H e w ts).k := by show 4 * j + c < 4 * e.nSt + 4; omega
  have h := (k2PartsA H e w ts).cells_handle s ⟨4 * j + c, hi⟩
  have hp : (k2PartsA H e w ts).part ⟨4 * j + c, hi⟩ s = stageCells e j c s :=
    partA_stage e j hj c hc s
  rw [RecParts.handleCells, RecParts.handle, hp] at h
  exact h

/-- **Frozen/misc part `c`'s handle cells sit at `8 (4 nSt + c)`.** -/
theorem cells_frozen (s : S) (c : ℕ) (hc : c < 4) :
    (((k2PartsA H e w ts).cells s).drop (8 * (4 * e.nSt + c))).take 8 =
      limbCells (H.hash (cellListBytes (frozenCells e c s))) := by
  have hi : 4 * e.nSt + c < (k2PartsA H e w ts).k := by show 4 * e.nSt + c < 4 * e.nSt + 4; omega
  have h := (k2PartsA H e w ts).cells_handle s ⟨4 * e.nSt + c, hi⟩
  have hp : (k2PartsA H e w ts).part ⟨4 * e.nSt + c, hi⟩ s = frozenCells e c s :=
    partA_frozen e c hc s
  rw [RecParts.handleCells, RecParts.handle, hp] at h
  exact h

/-! Each part's handle is its typed blob's handle (so a `FragB` target handle, Batch's `d0Blob`
handle, … is the same 32 bytes). -/

theorem stage_G (j : ℕ) (s : S) :
    H.hash (cellListBytes (stageCells e j 0 s)) = e.bfG.handle H (grpE j s) := rfl
theorem stage_O (j : ℕ) (s : S) :
    H.hash (cellListBytes (stageCells e j 1 s)) = e.bfO.handle H (orcl e j s) := rfl
theorem stage_T (j : ℕ) (s : S) :
    H.hash (cellListBytes (stageCells e j 2 s)) = e.bfT.handle H (trs e j s) := rfl
theorem stage_Tg (j : ℕ) (s : S) :
    H.hash (cellListBytes (stageCells e j 3 s)) = e.bfTg.handle H (tgP e j s) := rfl
theorem frozen_D0 (s : S) :
    H.hash (cellListBytes (frozenCells e 0 s)) = e.d0Blob.handle H (d0OfS s) := rfl
theorem frozen_FR (s : S) :
    H.hash (cellListBytes (frozenCells e 1 s)) = e.bfR.handle H (frOf s) := rfl
theorem frozen_FZ (s : S) :
    H.hash (cellListBytes (frozenCells e 2 s)) = e.bfZ.handle H (fzOf s) := rfl
theorem frozen_M (s : S) :
    H.hash (cellListBytes (frozenCells e 3 s)) = e.bfM.handle H (miscOf e s) := rfl

/-- **Copy rule for the close** (an unchanged stage part keeps its 8 handle cells). -/
theorem stage_copy {s s' : S} (j c : ℕ) (h : stageCells e j c s' = stageCells e j c s) :
    limbCells (H.hash (cellListBytes (stageCells e j c s'))) =
      limbCells (H.hash (cellListBytes (stageCells e j c s))) := by
  rw [h]

theorem frozen_copy {s s' : S} (c : ℕ) (h : frozenCells e c s' = frozenCells e c s) :
    limbCells (H.hash (cellListBytes (frozenCells e c s'))) =
      limbCells (H.hash (cellListBytes (frozenCells e c s))) := by
  rw [h]

/-- **The key lemma**: equal records give equal states, or a collision of the hash. -/
theorem k2A_bind (a b : S) (h : (k2PartsA H e w ts).cells a = (k2PartsA H e w ts).cells b) :
    a = b ∨ H.Collision :=
  (k2PartsA H e w ts).bind a b h

end Rec

end FlashVerify.Lane.Enc.K2RecordStage

section AxCheck  -- axiom listing for the card check (K2-A1)
open FlashVerify.Lane.Enc.K2RecordStage
#print axioms ofFn_flatten_take
#print axioms RecParts.handle_eq_blob
#print axioms RecParts.cells_length
#print axioms RecParts.bind
#print axioms RecParts.cells_drop
#print axioms RecParts.cell_core
#print axioms RecParts.cells_handle
#print axioms RecParts.handleCells_copy
#print axioms RecParts.part_eq_of_handleCells
#print axioms RecParts.read_typed
#print axioms RecParts.split_blob
#print axioms RecParts.rel_unique
#print axioms RecParts.rel_read
#print axioms canonA_eq
#print axioms partA_stage
#print axioms partA_frozen
#print axioms partA_inj
#print axioms eq_rebuild
#print axioms miscOf_canon
#print axioms coreA_length
#print axioms cells_lengthA
#print axioms cells_dropA
#print axioms cell_coreA
#print axioms cell_coreKA
#print axioms cell_piA
#print axioms cells_stage
#print axioms cells_frozen
#print axioms stage_G
#print axioms stage_Tg
#print axioms frozen_D0
#print axioms frozen_M
#print axioms stage_copy
#print axioms frozen_copy
#print axioms k2A_bind
end AxCheck
