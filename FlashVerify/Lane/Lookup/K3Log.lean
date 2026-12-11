import FlashVerify.Pilot.K3S
import FlashVerify.Pilot.CutHash
import FlashVerify.Contract.Blob
import FlashVerify.Lane.Lookup.K3Place

/-!
# Lane Lookup, card K3-10: a cut inside a key-file K3 place, with blobs

Contract 16.2 "Other arms": the key file's two K3 lookups (9581 and 9220 rounds) are cut inside the
place, and what crosses the cut whole is frozen data: the values shown so far (the ledger's `vp`
prefix, `Fork.vp`, Hide.lean:205) and the challenges so far (`Psc.r`, pushed one per round by
`pscRound`, Model/Psc.lean:135). Rule 2: frozen vectors are **blobs**, not logs: each is hashed
flat and only its handle rides in the core. The pilot's streaming log (`Pilot/K3Log.lean`, `KCut`)
stays the other option.

* `HandleGadget H n`: a blob-handle circuit for **any** cut hash `H : CutHashI` over `n` cells, its
  output four words spelling `BlobFor.cellList.handle H` (PLAN decision 12). `HandleGadget.blake2b`
  is today's instance, the only place the BLAKE2b circuit (`Pilot.CutHash.circuit`) is named.
* `KB`: the part state at the cut (slot counter, running claim, chain value and counter, the `vp`
  prefix, the challenges). `kbSplit : PartSplit KB _ 0 2` (core, no log, two blobs) through
  `blobSplitOf`, one to one on all states (non-canonical states keep the whole state as core, as
  `Log.splitOf`).
* **`KBCut`: 29 cells per cut** (`kbCut_size`), whatever the prefixes' lengths; `kbRel H hH` is
  `StateRelR.ofParts KBCut H hH`. `kbRel_iff`: core and the two handles.
* Reading a blob (the next chunk's entry): `vp_read`, `r_read`, and with the gadget `vp_read_gadget`,
  `r_read_gadget`: the witness cells are the state's prefix, or `HashCollision`.
* Writing them (this chunk's exit): `rel_exit`: the core and the two gadgets' outputs give `Rel`.
* Ties to upstream: `vpOf F first` (the shown values from `first` to `F.next`), `vpOf_setW`: a write
  under the next slot and the counter moved on appends the value; `rOf_push`: `pscRound`'s
  `r.push` appends the challenge's three cells.
* Census: `key_blobs` (decide at the two written lookups): the largest prefixes are 3·slots and
  3·(elements drawn) cells: (53451, 27324) and (51348, 26280); `key_cutCost`: at most
  3341 + 1708 and 3210 + 1643 compressions to hash both blobs at one cut (16 cells each).
-/

namespace FlashVerify.Lane.Lookup.K3Log

open OnBytes (E zeroE)
open OnBytes.Model (Fork)
open FlashVerify.Contract
open FlashVerify.Log (canonE cellsE cellsE_flat_inj eOfExt)
open FlashVerify.Narrow (Word)
open FlashVerify.Transcript.Call (wordsBA)

/-! ## The blob-handle gadget, for any cut hash -/

/-- Four digest words as the handle's 32 bytes. -/
def wordsOf (d : Vector (Word (F P)) 4) : ByteArray := wordsBA (d.toList.map Word.toU)

/-- **A blob-handle gadget for the hash `H`** on `n` cells: its four output words spell
`H`'s hash of the cells' canonical bytes (`BlobFor.cellList.handle`). -/
structure HandleGadget (H : CutHashI) (n : ℕ) where
  circuit : GeneralFormalCircuit (F P) (fields n) (ProvableVector Word 4)
  assume : ∀ x data, circuit.Assumptions x data
  sound : ∀ x d data, circuit.Spec x d data →
    wordsOf d = Ledger.BlobFor.cellList.handle H x.toList

/-- **Today's instance**: the cut-hash circuit (BLAKE2b, `stateHashI`). -/
def HandleGadget.blake2b (n : ℕ) [NeZero n] (h2 : 2 ≤ n) (hL : 8 * (n + 2) < 2 ^ 64) :
    HandleGadget stateHashI n where
  circuit := Pilot.CutHash.circuit n h2 hL
  assume _ _ := trivial
  sound x d _ h := by
    show wordsBA (d.toList.map Word.toU) = stateHash (Ledger.cellListBytes x.toList)
    rw [h.2]
    unfold Log.cellBytes Ledger.cellListBytes
    rw [List.map_map]
    rfl

/-! ## A part split with blobs and no log -/

/-- **A one-to-one split from a compact core and `k` blobs of cells** (as `Log.splitOf` for logs):
the core is the compact core where it exists, the whole state otherwise. -/
def coreOr {S C : Type} (compact : S → Option C) (s : S) : C ⊕ S :=
  match compact s with
  | some c => .inl c
  | none => .inr s

def blobSplitOf {S C : Type} {k : ℕ} (compact : S → Option C) (cells : S → Fin k → List (F P))
    (hinj : ∀ s s' c, compact s = some c → compact s' = some c → cells s = cells s' → s = s') :
    PartSplit S (C ⊕ S) 0 k :=
  PartSplit.ofBlobs (coreOr compact) (fun s i => Ledger.BlobFor.cellList.bytes (cells s i)) (by
      intro s s' hc hb
      have hcl : cells s = cells s' :=
        funext fun i => Ledger.BlobFor.cellList.bytes_inj (congrFun hb i)
      cases h : compact s <;> cases h' : compact s' <;>
        simp only [coreOr, h, h', Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at hc
      · exact hc
      · subst hc; exact hinj s s' _ h h' hcl)

/-! ## The part state at a cut inside a key K3 place -/

/-- **The key-K3 part state at a cut inside the place.** -/
structure KB where
  /-- the ledger's slot counter -/
  next : ℕ
  /-- the running claim of the sumcheck under way -/
  claim : E
  /-- the chain value and counter -/
  rho : ByteArray
  rc : ℕ
  /-- the values shown so far, from the place's first slot (the `vp` prefix) -/
  vp : List E
  /-- the challenges drawn so far in the place (the `Psc.r` prefixes) -/
  r : List E

/-- The core: everything but the two prefixes. -/
abbrev Core := ℕ × E × Array UInt8 × ℕ

def coreOf (s : KB) : Core := (s.next, s.claim, s.rho.data, s.rc)

/-- The blobs' cells: three per element. -/
def vpCells (s : KB) : List (F P) := s.vp.flatMap cellsE
def rCells (s : KB) : List (F P) := s.r.flatMap cellsE

open Classical in
/-- The compact core, where every number fits a cell. -/
noncomputable def kbCompact (s : KB) : Option Core :=
  if s.next < P ∧ s.rc < P ∧ canonE s.claim ∧ s.rho.size = 32 ∧ (∀ e ∈ s.vp, canonE e) ∧
      ∀ e ∈ s.r, canonE e then some (coreOf s) else none

theorem kbCompact_inj (s s' : KB) (c : Core) (h : kbCompact s = some c)
    (h' : kbCompact s' = some c) (hv : vpCells s = vpCells s') (hr : rCells s = rCells s') :
    s = s' := by
  unfold kbCompact at h h'
  split_ifs at h h' with c1 c2
  have e := (Option.some.inj h).trans (Option.some.inj h').symm
  obtain ⟨n, cl, rh, rc, vp, r⟩ := s
  obtain ⟨n', cl', rh', rc', vp', r'⟩ := s'
  simp only [coreOf, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, e3, rfl⟩ := e
  rw [Pilot.K3S.rho_inj e3, cellsE_flat_inj vp vp' c1.2.2.2.2.1 c2.2.2.2.2.1 hv,
    cellsE_flat_inj r r' c1.2.2.2.2.2 c2.2.2.2.2.2 hr]

/-- The two blobs: 0 the `vp` prefix, 1 the challenges. -/
def kbBlobs (s : KB) : Fin 2 → List (F P) := ![vpCells s, rCells s]

/-- **The split**: core, no log, two blobs. -/
noncomputable def kbSplit : PartSplit KB (Core ⊕ KB) 0 2 :=
  blobSplitOf kbCompact kbBlobs fun s s' c h h' hb =>
    kbCompact_inj s s' c h h' (congrFun hb 0) (congrFun hb 1)

/-- **The cells a cut inside a key K3 place carries**: the slot counter, the claim, the chain value
and counter, and the two blobs' handles (four words each). -/
structure KBCut (F : Type) where
  next : F
  claim : E3.Ext F
  rho : Vector (Word F) 4
  rc : F
  hvp : Vector (Word F) 4
  hr : Vector (Word F) 4
deriving ProvableStruct

/-- **29 cells per cut inside a key K3 place**, whatever the prefixes hold. -/
theorem kbCut_size : ProvableType.size KBCut = 29 := rfl

/-- What the cells say: the core, and the two handles. -/
def kbAbs (x : KBCut (F P)) : Core ⊕ KB :=
  .inl (x.next.val, eOfExt x.claim, (wordsOf x.rho).data, x.rc.val)

def kbView (x : KBCut (F P)) : PartView 0 2 :=
  ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0⟩, ![wordsOf x.hvp, wordsOf x.hr]⟩

/-- **The cut relation at the hash `H`.** -/
noncomputable def kbRel (H : CutHashI) (hH : H.InStatement) : StateRelR KB :=
  StateRelR.ofParts KBCut H hH kbAbs kbView kbSplit

variable (H : CutHashI) (hH : H.InStatement)

/-- **The relation is the core and the two handles.** -/
theorem kbRel_iff (x : KBCut (F P)) (s : KB) :
    (kbRel H hH).Rel x s ↔ kbSplit.core s = kbAbs x ∧
      wordsOf x.hvp = Ledger.BlobFor.cellList.handle H (vpCells s) ∧
      wordsOf x.hr = Ledger.BlobFor.cellList.handle H (rCells s) := by
  show partRel H kbAbs kbView kbSplit x s ↔ _
  unfold partRel
  constructor
  · rintro ⟨hc, -, hb⟩
    exact ⟨hc, hb 0, hb 1⟩
  · rintro ⟨hc, h0, h1⟩
    refine ⟨hc, fun j => j.elim0, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1

/-- A compact state's core is what the cells say iff the compact core is. -/
theorem core_eq (x : KBCut (F P)) (s : KB) (c : Core) (hc : kbCompact s = some c)
    (hx : kbAbs x = .inl c) : kbSplit.core s = kbAbs x := by
  show coreOr kbCompact s = _
  rw [hx]; unfold coreOr; rw [hc]

/-! ## Reading a blob (the next chunk's entry) -/

/-- **The `vp` prefix read whole**: cells whose handle is the cut's are the state's prefix, or a
collision. -/
theorem vp_read {x : KBCut (F P)} {s : KB} (h : (kbRel H hH).Rel x s) (cs : List (F P))
    (hc : Ledger.BlobFor.cellList.handle H cs = wordsOf x.hvp) : cs = vpCells s ∨ HashCollision := by
  rcases Ledger.BlobFor.cellList.eq_or_collision H (hc.trans ((kbRel_iff H hH x s).1 h).2.1) with
    e | e
  · exact Or.inl e
  · exact Or.inr (hH e)

/-- **The challenges read whole.** -/
theorem r_read {x : KBCut (F P)} {s : KB} (h : (kbRel H hH).Rel x s) (cs : List (F P))
    (hc : Ledger.BlobFor.cellList.handle H cs = wordsOf x.hr) : cs = rCells s ∨ HashCollision := by
  rcases Ledger.BlobFor.cellList.eq_or_collision H (hc.trans ((kbRel_iff H hH x s).1 h).2.2) with
    e | e
  · exact Or.inl e
  · exact Or.inr (hH e)

/-- The same through the gadget: a witness vector whose handle the gadget computes as the cut's. -/
theorem vp_read_gadget {n : ℕ} (G : HandleGadget H n) {x : KBCut (F P)} {s : KB}
    (h : (kbRel H hH).Rel x s) (v : Vector (F P) n) (data : ProverData (F P))
    (hs : G.circuit.Spec v x.hvp data) : v.toList = vpCells s ∨ HashCollision :=
  vp_read H hH h v.toList (G.sound v x.hvp data hs).symm

theorem r_read_gadget {n : ℕ} (G : HandleGadget H n) {x : KBCut (F P)} {s : KB}
    (h : (kbRel H hH).Rel x s) (v : Vector (F P) n) (data : ProverData (F P))
    (hs : G.circuit.Spec v x.hr data) : v.toList = rCells s ∨ HashCollision :=
  r_read H hH h v.toList (G.sound v x.hr data hs).symm

/-! ## Writing the blobs (this chunk's exit) -/

/-- **The exit's duty**: the core cells as the state's, and the two gadgets' outputs over the
state's prefixes, give the cut relation. -/
theorem rel_exit {n1 n2 : ℕ} (G1 : HandleGadget H n1) (G2 : HandleGadget H n2) (x : KBCut (F P))
    (s : KB) (hc : kbSplit.core s = kbAbs x) (v1 : Vector (F P) n1) (v2 : Vector (F P) n2)
    (d1 d2 : ProverData (F P)) (h1 : G1.circuit.Spec v1 x.hvp d1) (hv1 : v1.toList = vpCells s)
    (h2 : G2.circuit.Spec v2 x.hr d2) (hv2 : v2.toList = rCells s) : (kbRel H hH).Rel x s := by
  refine (kbRel_iff H hH x s).2 ⟨hc, ?_, ?_⟩
  · rw [G1.sound v1 x.hvp d1 h1, hv1]
  · rw [G2.sound v2 x.hr d2 h2, hv2]

/-! ## Inside the chunk: rounds and writes move the parts -/

/-- A round: the claim moves on, the chain value and counter are the round's, the challenge is
appended. The `vp` prefix is untouched. -/
def KB.round (s : KB) (claim' : E) (c : Fmt.Chain) (ρ : E) : KB :=
  { s with claim := claim', rho := c.rho, rc := c.round, r := s.r ++ [ρ] }

/-- A write under the next slot: the value is appended, the counter moves on. -/
def KB.write (s : KB) (y : E) : KB := { s with next := s.next + 1, vp := s.vp ++ [y] }

theorem rCells_round (s : KB) (claim' : E) (c : Fmt.Chain) (ρ : E) :
    rCells (s.round claim' c ρ) = rCells s ++ cellsE ρ ∧ vpCells (s.round claim' c ρ) = vpCells s := by
  simp [rCells, vpCells, KB.round, List.flatMap_append]

theorem vpCells_write (s : KB) (y : E) :
    vpCells (s.write y) = vpCells s ++ cellsE y ∧ rCells (s.write y) = rCells s := by
  simp [rCells, vpCells, KB.write, List.flatMap_append]

/-! ## Ties to upstream's ledger and sumcheck -/

/-- The values shown under the slots from `first` up to the ledger's counter. -/
def vpOf (F : Fork) (first : ℕ) : List E :=
  (List.range (F.next - first)).map fun j => F.vp.getD (first + j) zeroE

/-- **A write under the next slot, the counter moved on, appends the value** (`K3Tie.setW`). -/
theorem vpOf_setW (F : Fork) (first : ℕ) (y m : E) (h1 : first ≤ F.next) (h2 : F.next < F.vp.size) :
    vpOf { Pilot.K3Tie.setW F (F.next, y, m) with next := F.next + 1 } first = vpOf F first ++ [y] := by
  unfold vpOf Pilot.K3Tie.setW
  simp only
  rw [show F.next + 1 - first = (F.next - first) + 1 by omega, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj' : first + j ≠ F.next := by simp at hj; omega
    simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_ne (Ne.symm hj')]
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [show first + (F.next - first) = F.next by omega]
    simp [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, h2]

/-- **`pscRound`'s push appends the challenge's cells** (Model/Psc.lean:135). -/
theorem rOf_push (r : Array E) (ρ : E) :
    (r.push ρ).toList.flatMap cellsE = r.toList.flatMap cellsE ++ cellsE ρ := by
  simp [List.flatMap_append]

/-! ## The census: the largest blobs at the two key places -/

open VerifiableInference.Desc.K3 (faceOfLkp entriesV)
open FlashVerify.Lane.Lookup.K3Place (keyLk)

/-- Compressions to hash `c` cells flat (16 cells per compression, contract 16.2 rule 2). -/
def blobComp (c : ℕ) : ℕ := (c + 15) / 16

/-- The largest prefixes, in cells: every slot shown (`3 · slots`), every element drawn
(`3 · Σ drawE`). -/
def keyBlobCells (l : OnBytes.Params.WfLookup) : ℕ × ℕ :=
  let f := faceOfLkp (OnBytes.Wf.lookupOf 0 ⟨18, 0⟩ l)
  (3 * f.slots, 3 * ((entriesV f).map (·.drawE)).sum)

set_option maxRecDepth 1000000 in
/-- **The two key places' largest blobs** (decide at the written lookups). -/
theorem key_blobs : keyLk.map keyBlobCells = [(53451, 27324), (51348, 26280)] := by
  decide +kernel

/-- **What one cut costs at most** (both blobs hashed once): 5049 and 4853 compressions. -/
theorem key_cutCost : keyLk.map (fun l => (blobComp (keyBlobCells l).1, blobComp (keyBlobCells l).2)) =
    [(3341, 1708), (3210, 1643)] := by
  have h := congrArg (List.map fun p : ℕ × ℕ => (blobComp p.1, blobComp p.2)) key_blobs
  rw [List.map_map] at h
  exact h

end FlashVerify.Lane.Lookup.K3Log
