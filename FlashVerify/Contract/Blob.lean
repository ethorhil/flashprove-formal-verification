import FlashVerify.Compose.StateBytes

/-!
# Step 4.1 contract: blobs and the swappable cut/blob hash (contract.md 16.2 rule 2, 16.6 item 1)

A **blob** is a frozen component of the carried state (complete inside one chunk, read whole
later: K10's `d[0]`, the door row, a `vp` prefix, a K12 stage's `SingleRows`): it is hashed flat
and only its handle (the 32-byte hash) is carried in the core. Equal handles give equal components
or a collision, by `eq_or_collision` on the component's own one-to-one byte form.

* **`CutHashI`**: the hash for cut digests and blobs behind one interface (PLAN decision 12): the
  function, its 32-byte size law, its collision disjunct. **`stateHashI`** is the statement's
  instance (`stateHash`, disjunct `HashCollision`); `CutHashI.InStatement H` says `H`'s collision
  gives `HashCollision` (`id` for `stateHashI`; another hash such as Poseidon2 needs the
  statement's disjunct widened, which needs the owner's OK).
* **`Ledger.BlobFor V`**: a component's canonical cells, one to one; `BlobFor.bytes` (8
  little-endian bytes per cell, as `Ledger.stateBytesCanon`), `BlobFor.handle`,
  **`BlobFor.eq_or_collision`**. `BlobFor.ofProvable` for any fixed cell type, `BlobFor.cellList`
  for a cell list of any length.
* **`PartSplit S C m k`**: `LogSplit` with `k` blobs beside the `m` logs; `PartView` (the logs'
  view and the `k` handles); `partRel`, **`partRel_unique`**, **`StateRelR.ofParts`**.
  `LogSplit.toParts` and **`ofParts_toParts`**: with no blobs, `ofParts` is `ofLogs` (same `Rel`).
  `PartSplit.ofBlobs`: a core and blobs, no logs.
* One component at a time (4.1 review): `partRel_iff` (core, `PartSplit.LogOk` per log,
  `PartSplit.BlobOk`/`blobRel` per blob), **`partRel_frame`** (untouched logs and blobs carry over),
  **`partRel_read`** (bytes hashing to a handle are the blob's, or a collision);
  `PartSplit.ofComponents` (blobs from typed components, `inj` assembled) and
  **`ofComponents_read`** (a consumer's witness is the state's component, or a collision).
* **`Ledger.BlobStateFor`**: `Ledger.LogStateFor` with blobs and the hash as fields (default
  `stateHashI`), and its `rel`.

`Compose.lean`, `Statement.lean`, `MainStatementB`, `HashCollision` and `ChunkSpecR` are unchanged:
cut digests and logs stay `stateHash` = `stateHashI.hash` (`stateHashI_hash`).
-/

namespace FlashVerify.Contract

/-! ## 1. The swappable cut/blob hash -/

/-- **A hash for cut digests and blobs** (PLAN decision 12): 32 bytes out, and the disjunct that a
collision of it gives. -/
structure CutHashI where
  hash : ByteArray → ByteArray
  size : ∀ b, (hash b).size = 32
  Collision : Prop
  collide : ∀ a b, a ≠ b → hash a = hash b → Collision

/-- **The statement's instance**: the cut hash `stateHash` (BLAKE2b), its collisions
`HashCollision`. -/
def stateHashI : CutHashI where
  hash := stateHash
  size := size_stateHash
  Collision := HashCollision
  collide a b h e := ⟨a, b, h, e⟩

theorem stateHashI_hash : stateHashI.hash = stateHash := rfl

theorem stateHashI_collision : stateHashI.Collision = HashCollision := rfl

/-- `H` fits the statement: its collision is a `HashCollision`. -/
def CutHashI.InStatement (H : CutHashI) : Prop := H.Collision → HashCollision

theorem stateHashI_inStatement : stateHashI.InStatement := id

/-- **The glue for any hash**: equal hashes of a one-to-one byte form give equal values or a
collision of the hash. -/
theorem CutHashI.eq_or_collision (H : CutHashI) {α : Type} {f : α → ByteArray}
    (hf : Function.Injective f) {a b : α} (h : H.hash (f a) = H.hash (f b)) : a = b ∨ H.Collision := by
  by_cases he : f a = f b
  · exact Or.inl (hf he)
  · exact Or.inr (H.collide _ _ he h)

/-! ## 2. A frozen component's canonical bytes -/

namespace Ledger

/-- A list of cells as bytes: each cell's `ZMod.val` in 8 little-endian bytes (as
`stateBytesCanon`). -/
def cellListBytes (l : List (F P)) : ByteArray := Fmt.cat (l.map fun c => Fmt.u64n c.val)

theorem cellListBytes_size (l : List (F P)) : (cellListBytes l).size = 8 * l.length := by
  unfold cellListBytes
  rw [Compose.map_val_u64n, Compose.size_cat_u64n, List.length_map]

/-- **One to one on lists of any length** (the length is the size over 8). -/
theorem cellListBytes_inj : Function.Injective cellListBytes := by
  intro l₁ l₂ h
  have hl : l₁.length = l₂.length := by
    have := congrArg ByteArray.size h
    rw [cellListBytes_size, cellListBytes_size] at this
    omega
  unfold cellListBytes at h
  rw [Compose.map_val_u64n, Compose.map_val_u64n] at h
  have hv := Compose.cat_u64n_inj _ _ (by simpa using hl)
    (fun v hv => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
      exact lt_trans (ZMod.val_lt c) Compose.P_lt)
    (fun v hv => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
      exact lt_trans (ZMod.val_lt c) Compose.P_lt) h
  exact List.map_injective_iff.2 (ZMod.val_injective P) hv

/-- [4.1/4.3] **A frozen component** (contract.md 16.2 rule 2): its canonical cells, one to one.
The blob's bytes are the cells' canonical bytes; its handle is their hash. -/
structure BlobFor (V : Type) where
  cells : V → List (F P)
  inj : Function.Injective cells

namespace BlobFor

variable {V : Type} (bf : BlobFor V)

/-- The blob's canonical bytes. -/
def bytes (v : V) : ByteArray := cellListBytes (bf.cells v)

theorem bytes_size (v : V) : (bf.bytes v).size = 8 * (bf.cells v).length :=
  cellListBytes_size _

theorem bytes_inj : Function.Injective bf.bytes :=
  fun _ _ h => bf.inj (cellListBytes_inj h)

/-- The handle carried in the core: the hash of the blob's bytes. **The writer's gadget** is a
flat multi-block `Fmt.formatHash` over these bytes, any length (BLAKE2b's padding and length
counter in the last block; spec `Blake2b.FormatChain.formatHash_chain`), not the 112-byte log
absorb row (`logStep`). -/
def handle (H : CutHashI) (v : V) : ByteArray := H.hash (bf.bytes v)

theorem handle_size (H : CutHashI) (v : V) : (bf.handle H v).size = 32 := H.size _

/-- **Equal handles give equal components, or a collision of the hash.** -/
theorem eq_or_collision (H : CutHashI) {a b : V} (h : bf.handle H a = bf.handle H b) :
    a = b ∨ H.Collision :=
  H.eq_or_collision bf.bytes_inj h

/-- At the statement's hash: equal handles give equal components or a `HashCollision`. -/
theorem eq_or_hashCollision {a b : V} (h : bf.handle stateHashI a = bf.handle stateHashI b) :
    a = b ∨ HashCollision :=
  bf.eq_or_collision stateHashI h

end BlobFor

/-- Any fixed cell type as a blob (its elements in `toElements` order). -/
def BlobFor.ofProvable (V : TypeMap) [ProvableType V] : BlobFor (V (F P)) where
  cells x := (ProvableType.toElements x).toList
  inj x y h := by
    have hx : ProvableType.toElements x = ProvableType.toElements y := Vector.toList_inj.1 h
    have := congrArg ProvableType.fromElements hx
    simpa [ProvableType.fromElements_toElements] using this

/-- A list of cells of any length as a blob. -/
def BlobFor.cellList : BlobFor (List (F P)) where
  cells l := l
  inj _ _ h := h

end Ledger

/-! ## 3. Blob components beside the logs -/

/-- What a cell state says about its `m` logs and `k` blobs: the logs' view and each blob's
handle. -/
structure PartView (m k : ℕ) extends LogView m where
  handle : Fin k → ByteArray

/-- **An upstream state split into a core, `m` logs and `k` blobs** (each blob as its canonical
bytes, `Ledger.BlobFor.bytes`), one to one **up to `E`** (`Eq` by default; contract.md section 18). -/
structure PartSplit (S C : Type) (m k : ℕ) (E : S → S → Prop := Eq) where
  core : S → C
  closed : S → Fin m → List ByteArray
  tail : S → Fin m → List (F P)
  blob : S → Fin k → ByteArray
  inj : ∀ s s', core s = core s' → closed s = closed s' → tail s = tail s' → blob s = blob s' →
    E s s'

/-- A log split is a part split with no blobs. -/
def LogSplit.toParts {S C : Type} {m : ℕ} (sp : LogSplit S C m) : PartSplit S C m 0 where
  core := sp.core
  closed := sp.closed
  tail := sp.tail
  blob _ := Fin.elim0
  inj s s' hc hcl ht _ := sp.inj s s' hc hcl ht

/-- A core and blobs, no logs. -/
def PartSplit.ofBlobs {S C : Type} {k : ℕ} (core : S → C) (blob : S → Fin k → ByteArray)
    (hinj : ∀ s s', core s = core s' → blob s = blob s' → s = s') : PartSplit S C 0 k where
  core := core
  closed _ := Fin.elim0
  tail _ := Fin.elim0
  blob := blob
  inj s s' hc _ _ hb := hinj s s' hc hb

/-- **Cells with logs and blobs represent a state**: the core abstracts, every log's digest,
length and open tail agree (as `logRel`), every blob's handle is the hash of its bytes. -/
def partRel (H : CutHashI) {Cells : TypeMap} {S C : Type} {m k : ℕ} {E : S → S → Prop}
    (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k) (sp : PartSplit S C m k E)
    (x : Cells (F P)) (s : S) :
    Prop :=
  sp.core s = abs x ∧ (∀ j,
    (view x).dig j = logDigest (sp.closed s j) ∧ (sp.closed s j).length = (view x).cnt j ∧
    sp.tail s j = (view x).tail j) ∧
  ∀ i, (view x).handle i = H.hash (sp.blob s i)

theorem partRel_unique (H : CutHashI) (hH : H.InStatement) {Cells : TypeMap} {S C : Type}
    {m k : ℕ} {E : S → S → Prop} (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k)
    (sp : PartSplit S C m k E)
    (x : Cells (F P)) (s s' : S) (h : partRel H abs view sp x s) (h' : partRel H abs view sp x s') :
    E s s' ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  · left
    refine sp.inj s s' (h.1.trans h'.1.symm) (funext fun j => ?_) (funext fun j => ?_)
      (funext fun i => ?_)
    · rcases logDigest_inj_or_collision ((h.2.1 j).2.1.trans (h'.2.1 j).2.1.symm)
        ((h.2.1 j).1.symm.trans (h'.2.1 j).1) with he | hcol
      · exact he
      · exact absurd hcol hc
    · exact (h.2.1 j).2.2.trans (h'.2.1 j).2.2.symm
    · rcases H.eq_or_collision (f := id) Function.injective_id
        ((h.2.2 i).symm.trans (h'.2.2 i)) with he | hcol
      · exact he
      · exact absurd (hH hcol) hc

/-- **The state relation with logs and blobs.** -/
def StateRelR.ofParts (Cells : TypeMap) [ProvableType Cells] (H : CutHashI) (hH : H.InStatement)
    {S C : Type} {m k : ℕ} {E : S → S → Prop} (abs : Cells (F P) → C)
    (view : Cells (F P) → PartView m k) (sp : PartSplit S C m k E) : StateRelR S E where
  Cells := Cells
  Rel := partRel H abs view sp
  unique := partRel_unique H hH abs view sp

/-- **With no blobs, `ofParts` is `ofLogs`**: the same relation, at any hash. -/
theorem ofParts_toParts (Cells : TypeMap) [ProvableType Cells] (H : CutHashI) (hH : H.InStatement)
    {S C : Type} {m : ℕ} (abs : Cells (F P) → C) (view : Cells (F P) → LogView m)
    (sp : LogSplit S C m) (x : Cells (F P)) (s : S) :
    (StateRelR.ofParts Cells H hH abs (fun x => ⟨view x, Fin.elim0⟩) sp.toParts).Rel x s ↔
      (StateRelR.ofLogs Cells abs view sp).Rel x s := by
  simp only [StateRelR.ofParts, StateRelR.ofLogs, partRel, logRel]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun i => i.elim0⟩⟩

/-! ## 4. One component at a time: per-part predicates, frame, read, typed blobs -/

section Parts

variable (H : CutHashI) {Cells : TypeMap} {S C : Type} {m k : ℕ} {E : S → S → Prop}
  (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k) (sp : PartSplit S C m k E)

/-- A blob's handle cells are the hash of its bytes. -/
def blobRel (handle bytes : ByteArray) : Prop := handle = H.hash bytes

/-- Log `j` of `x` is the log of `s`: digest, length, open tail. -/
def PartSplit.LogOk (x : Cells (F P)) (s : S) (j : Fin m) : Prop :=
  (view x).dig j = logDigest (sp.closed s j) ∧ (sp.closed s j).length = (view x).cnt j ∧
    sp.tail s j = (view x).tail j

/-- Blob `i` of `x` is the blob of `s`. -/
def PartSplit.BlobOk (x : Cells (F P)) (s : S) (i : Fin k) : Prop :=
  blobRel H ((view x).handle i) (sp.blob s i)

/-- **`partRel` is one predicate per component**: the core, each log, each blob. -/
theorem partRel_iff (x : Cells (F P)) (s : S) :
    partRel H abs view sp x s ↔
      sp.core s = abs x ∧ (∀ j, sp.LogOk view x s j) ∧ ∀ i, sp.BlobOk H view x s i :=
  Iff.rfl

/-- **The frame lemma.** From `x` representing `s`: for the next cells `x'` and state `s'`, if the
core abstracts, the logs in `TL` and the blobs in `TB` (the touched ones) are proved afresh, and
every other log keeps its view and contents and every other blob its handle cells and bytes, then
`x'` represents `s'`. -/
theorem partRel_frame {x x' : Cells (F P)} {s s' : S} (TL : Fin m → Prop) (TB : Fin k → Prop)
    (h : partRel H abs view sp x s) (hc : sp.core s' = abs x')
    (hlT : ∀ j, TL j → sp.LogOk view x' s' j)
    (hlU : ∀ j, ¬ TL j → (view x').dig j = (view x).dig j ∧ (view x').cnt j = (view x).cnt j ∧
      (view x').tail j = (view x).tail j ∧ sp.closed s' j = sp.closed s j ∧ sp.tail s' j = sp.tail s j)
    (hbT : ∀ i, TB i → sp.BlobOk H view x' s' i)
    (hbU : ∀ i, ¬ TB i → (view x').handle i = (view x).handle i ∧ sp.blob s' i = sp.blob s i) :
    partRel H abs view sp x' s' := by
  refine ⟨hc, fun j => ?_, fun i => ?_⟩
  · by_cases ht : TL j
    · exact hlT j ht
    · obtain ⟨e1, e2, e3, e4, e5⟩ := hlU j ht
      obtain ⟨d, c, t⟩ := h.2.1 j
      exact ⟨by rw [e1, e4, d], by rw [e2, e4, c], by rw [e3, e5, t]⟩
  · by_cases ht : TB i
    · exact hbT i ht
    · obtain ⟨e1, e2⟩ := hbU i ht
      show (view x').handle i = H.hash (sp.blob s' i)
      rw [e1, e2]; exact h.2.2 i

/-- **The read lemma.** A consumer holding bytes `b` whose hash is blob `i`'s handle cells has the
blob's bytes, or a collision. -/
theorem partRel_read (hH : H.InStatement) {x : Cells (F P)} {s : S} (h : partRel H abs view sp x s)
    (i : Fin k) {b : ByteArray} (hb : (view x).handle i = H.hash b) :
    b = sp.blob s i ∨ HashCollision := by
  rcases H.eq_or_collision (f := id) Function.injective_id (hb.symm.trans (h.2.2 i)) with e | c
  · exact Or.inl e
  · exact Or.inr (hH c)

end Parts

/-- **A split from typed components**: core, logs, and blob `i` the canonical bytes of the
component `comp i s : V i` (`Ledger.BlobFor`); one to one when the core, the logs and the
components together are. -/
def PartSplit.ofComponents {S C : Type} {m k : ℕ} (core : S → C)
    (closed : S → Fin m → List ByteArray) (tail : S → Fin m → List (F P)) {V : Fin k → Type}
    (bf : ∀ i, Ledger.BlobFor (V i)) (comp : ∀ i, S → V i)
    (hinj : ∀ s s', core s = core s' → closed s = closed s' → tail s = tail s' →
      (∀ i, comp i s = comp i s') → s = s') : PartSplit S C m k where
  core := core
  closed := closed
  tail := tail
  blob s i := (bf i).bytes (comp i s)
  inj s s' hc hcl ht hb := hinj s s' hc hcl ht fun i => (bf i).bytes_inj (congrFun hb i)

/-- **The read lemma for a typed component**: a consumer's witness `v` with `v`'s handle in blob
`i`'s cells is the state's component, or a collision. -/
theorem ofComponents_read (H : CutHashI) (hH : H.InStatement) {Cells : TypeMap} {S C : Type}
    {m k : ℕ} (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k) (core : S → C)
    (closed : S → Fin m → List ByteArray) (tail : S → Fin m → List (F P)) {V : Fin k → Type}
    (bf : ∀ i, Ledger.BlobFor (V i)) (comp : ∀ i, S → V i) hinj {x : Cells (F P)} {s : S}
    (h : partRel H abs view (PartSplit.ofComponents core closed tail bf comp hinj) x s)
    (i : Fin k) {v : V i} (hv : (view x).handle i = (bf i).handle H v) :
    v = comp i s ∨ HashCollision := by
  rcases (bf i).eq_or_collision H (hv.symm.trans (h.2.2 i)) with e | c
  · exact Or.inl e
  · exact Or.inr (hH c)

/-! ## 5. The Ledger entry -/

namespace Ledger

/-- [4.3] **The state relation with logs and blobs** for an exported carried state (contract.md
16.2 rule 2): `LogStateFor` plus `k` blobs, and the cut/blob hash (default the statement's
`stateHashI`; another needs `InStatement`, which for a hash other than `stateHash` needs the
statement widened). **Layout rule:** where `view` reads a handle from limb cells (8 × 32-bit, or
4 `Word`s), the circuit must range-check every limb to its width (4.3's `CellWord` discipline), so
that one digest has one cell spelling and the handle `view` reads is the digest the hash gadget
computed (4.1 review, 8 Nov 2026). -/
structure BlobStateFor (S C : Type) (m k : ℕ) (E : S → S → Prop := Eq) where
  Cells : TypeMap
  [inst : ProvableType Cells]
  abs : Cells (F P) → C
  view : Cells (F P) → PartView m k
  split : PartSplit S C m k E
  hash : CutHashI := stateHashI
  inStmt : hash.InStatement := by exact id

attribute [instance] BlobStateFor.inst

/-- The `StateRelR` of a state with logs and blobs. -/
def BlobStateFor.rel {S C : Type} {m k : ℕ} {E : S → S → Prop} (bs : BlobStateFor S C m k E) :
    StateRelR S E :=
  StateRelR.ofParts bs.Cells bs.hash bs.inStmt bs.abs bs.view bs.split

/-- A logged state as one with no blobs: the same relation. -/
def LogStateFor.toBlobs {S C : Type} {m : ℕ} (ls : LogStateFor S C m) : BlobStateFor S C m 0 where
  Cells := ls.Cells
  abs := ls.abs
  view x := ⟨ls.view x, Fin.elim0⟩
  split := ls.split.toParts

theorem LogStateFor.toBlobs_rel {S C : Type} {m : ℕ} (ls : LogStateFor S C m)
    (x : ls.Cells (F P)) (s : S) : ls.toBlobs.rel.Rel x s ↔ ls.rel.Rel x s :=
  ofParts_toParts ls.Cells stateHashI stateHashI_inStatement ls.abs ls.view ls.split x s

end Ledger

end FlashVerify.Contract
