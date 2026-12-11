import FlashVerify.Lane.Prox.K12Settle
import FlashVerify.Pilot.CutDigest

/-!
The authenticated, fixed-layout Delta reader. Lengths and indices are plan constants;
all scalar, pair and slice words are native field cells. Checking the layout proves
successful canonical decoding, rather than assuming a decoded Delta or a partial claim.
The hash gadget is parameterized by CutHashI. No collision-freedom assumption is used.
-/

namespace FlashVerify.Lane.Prox.K12DeltaRead

open FlashVerify.Contract hiding P
open FlashVerify.Lane.Batch
open FlashVerify.Lane.Batch.K13Pile
open FlashVerify.Lane.Batch.K10Delta
open FlashVerify.E3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- None is a value word; Some is a structural constant, checked in the circuit. -/
def Fits (pat : List (Option (F P))) (xs : List (F P)) : Prop :=
  List.Forall₂ (fun p x => ∀ v, p = some v → x = v) pat xs

theorem fits_split {p q : List (Option (F P))} {xs : List (F P)}
    (h : Fits (p ++ q) xs) :
    ∃ a b, xs = a ++ b ∧ Fits p a ∧ Fits q b := by
  induction p generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons p ps ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      obtain ⟨hp, ht⟩ := List.forall₂_cons.1 h
      obtain ⟨a, b, rfl, ha, hb⟩ := ih ht
      exact ⟨x :: a, b, rfl, .cons hp ha, hb⟩

/-- A codec layout whose structural checks suffice to decode every accepted cell vector. -/
structure Layout {α : Type} (c : Codec α) where
  pattern : List (Option (F P))
  sound : ∀ xs, Fits pattern xs → ∃ a, c.canon a ∧ xs = c.enc a

namespace Layout

def elem : Layout Codec.e where
  pattern := [none, none, none]
  sound xs h := by
    cases xs with
    | nil => cases h
    | cons a xs =>
      cases xs with
      | nil => cases (List.forall₂_cons.1 h).2
      | cons b xs =>
        cases xs with
        | nil => cases (List.forall₂_cons.1 (List.forall₂_cons.1 h).2).2
        | cons c xs =>
          have hz := h.length_eq
          simp only [List.length_cons, List.length_nil] at hz
          have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst xs
          obtain ⟨hc, he⟩ := rdE_dec (l := [a, b, c]) (r := []) rfl
          exact ⟨_, hc, by simpa only [List.append_nil] using he⟩

def nat (n : Nat) (hn : n < P) : Layout natC where
  pattern := [some (n : F P)]
  sound xs h := by
    cases xs with
    | nil => cases h
    | cons x xs =>
      have hx : x = (n : F P) := (List.forall₂_cons.1 h).1 _ rfl
      have hz := (List.forall₂_cons.1 h).2.length_eq
      have : xs = [] := List.eq_nil_of_length_eq_zero hz.symm
      subst xs
      exact ⟨n, hn, by rw [hx]; rfl⟩

/-- A runtime index is a native field cell, hence its decoded natural is below P. -/
def anyNat : Layout natC where
  pattern := [none]
  sound xs h := by
    cases xs with
    | nil => cases h
    | cons x xs =>
      have hz := (List.forall₂_cons.1 h).2.length_eq
      have : xs = [] := List.eq_nil_of_length_eq_zero hz.symm
      subst xs
      exact ⟨x.val, ZMod.val_lt x, by simp [natC]⟩

def prod {α β : Type} {a : Codec α} {b : Codec β}
    (A : Layout a) (B : Layout b) : Layout (prodC a b) where
  pattern := A.pattern ++ B.pattern
  sound xs h := by
    obtain ⟨u, v, rfl, hu, hv⟩ := fits_split h
    obtain ⟨x, hx, rfl⟩ := A.sound u hu
    obtain ⟨y, hy, rfl⟩ := B.sound v hv
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

def iso {α β : Type} {a : Codec α} (A : Layout a)
    (f : β → α) (g : α → β) (hgf : ∀ b, g (f b) = b) (hfg : ∀ x, f (g x) = x) :
    Layout (isoC a f g hgf hfg) where
  pattern := A.pattern
  sound xs h := by
    obtain ⟨x, hx, rfl⟩ := A.sound xs h
    refine ⟨g x, ?_, ?_⟩
    · change a.canon (f (g x))
      rwa [hfg]
    · change _ = a.enc (f (g x))
      rw [hfg]

def listPattern {α : Type} {c : Codec α} (ls : List (Layout c)) : List (Option (F P)) :=
  ls.flatMap (·.pattern)

theorem list_sound {α : Type} {c : Codec α} (ls : List (Layout c))
    (xs : List (F P)) (h : Fits (listPattern ls) xs) :
    ∃ as, as.length = ls.length ∧ c.canonL as ∧ xs = c.encL as := by
  induction ls generalizing xs with
  | nil =>
    have hz := h.length_eq
    have : xs = [] := List.eq_nil_of_length_eq_zero hz.symm
    subst xs
    refine ⟨[], rfl, ?_, rfl⟩
    intro a ha
    exact (List.not_mem_nil ha).elim
  | cons l ls ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := fits_split h
    obtain ⟨a, ha, rfl⟩ := l.sound u hu
    obtain ⟨as, hn, hc, rfl⟩ := ih v hv
    refine ⟨a :: as, by simp [hn], ?_, rfl⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact hc x hx

def list {α : Type} {c : Codec α} (ls : List (Layout c)) (hn : ls.length < P) :
    Layout (listC c) where
  pattern := some (ls.length : F P) :: listPattern ls
  sound xs h := by
    cases xs with
    | nil => cases h
    | cons n xs =>
      have hn' := (List.forall₂_cons.1 h).1 _ rfl
      obtain ⟨as, hlen, hc, rfl⟩ := list_sound ls xs (List.forall₂_cons.1 h).2
      refine ⟨as, ⟨by rwa [hlen], hc⟩, ?_⟩
      change _ = (as.length : F P) :: _
      rw [hlen, hn']

end Layout

/-- The exact public structure of a tensor. The dense positions and slice length
are shape data. No scalar, pair coefficient, or slice value is fixed by the layout. -/
structure TensorShape where
  pairs : Nat
  dense : List Nat
  slice : Nat
  pairs_lt : pairs < P
  dense_lt : dense.length < P
  positions_lt : ∀ j ∈ dense, j < P
  slice_lt : slice < P

def tensorLayout (s : TensorShape) : Layout deltaTC :=
  Layout.iso
    (Layout.prod Layout.elem
      (Layout.prod
        (Layout.list (List.replicate s.pairs (Layout.prod Layout.elem Layout.elem))
          (by simpa using s.pairs_lt))
        (Layout.prod
          (Layout.list (s.dense.attach.map fun j => Layout.nat j.val (s.positions_lt j.val j.property))
            (by simpa using s.dense_lt))
          (Layout.list (List.replicate s.slice Layout.elem) (by simpa using s.slice_lt)))))
    (fun d : DeltaT => (d.scalar, d.pairs, d.dense, d.slice))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- One section's shape (the `c` section or one kept section). -/
structure DeltaShape where
  tensors : List TensorShape
  entries : Nat
  tensors_lt : tensors.length < P
  entries_lt : entries < P

def deltaLayout (s : DeltaShape) : Layout deltaRawC :=
  Layout.iso
    (Layout.prod
      (Layout.list (s.tensors.map tensorLayout) (by simpa using s.tensors_lt))
      (Layout.list
        (List.replicate s.entries (Layout.prod Layout.anyNat Layout.elem))
        (by simpa using s.entries_lt)))
    (fun d : DeltaRaw => (d.tensors, d.entries)) (fun x => ⟨x.1, x.2⟩)
    (fun _ => rfl) (fun _ => rfl)

def secLength (s : DeltaShape) : Nat := (deltaLayout s).pattern.length

theorem tensorLayout_length (s : TensorShape) : (tensorLayout s).pattern.length =
    6 + 6 * s.pairs + s.dense.length + 3 * s.slice := by
  simp [tensorLayout, Layout.iso, Layout.prod, Layout.list, Layout.listPattern,
    Layout.elem, Layout.nat, List.length_flatMap]
  ring

theorem secLength_eq (s : DeltaShape) : secLength s =
    2 + (s.tensors.map fun t => 6 + 6 * t.pairs + t.dense.length + 3 * t.slice).sum +
      4 * s.entries := by
  simp [secLength, deltaLayout, Layout.iso, Layout.prod, Layout.list,
    Layout.listPattern, Layout.elem, Layout.anyNat, List.length_flatMap,
    Function.comp_def, tensorLayout_length]
  ring

/-- The shape of the whole Δ_i blob (Batch's c7a3779 layout): the `c` section, then the kept
section, one sub-section per kept form. With Batch's plan-fixed padding (`DeltaPlan`,
`DeltaRaw.pad`) every count here is a plan constant. -/
structure BlobShape where
  main : DeltaShape
  kept : List DeltaShape
  kept_lt : kept.length < P

def blobLayout (s : BlobShape) : Layout (prodC deltaRawC (listC deltaRawC)) :=
  Layout.prod (deltaLayout s.main)
    (Layout.list (s.kept.map deltaLayout) (by simpa using s.kept_lt))

def blobLength (s : BlobShape) : Nat := (blobLayout s).pattern.length

theorem blobLength_eq (s : BlobShape) : blobLength s =
    secLength s.main + (1 + (s.kept.map secLength).sum) := by
  simp [blobLength, blobLayout, Layout.prod, Layout.list, Layout.listPattern,
    List.length_flatMap, Function.comp_def, secLength]
  rw [Nat.add_comm]; rfl

theorem blobLength_ge_two (s : BlobShape) : 2 ≤ blobLength s := by
  rw [blobLength_eq, secLength_eq]
  omega

/-- Every accepted cell vector is the complete canonical serialization of a Delta, kept
section included. There is no unconstrained suffix or assumed decoder success. -/
theorem decode (s : BlobShape) (xs : Vector (F P) (blobLength s))
    (h : Fits (blobLayout s).pattern xs.toList) :
    ∃ d : DeltaI, DeltaI.blob.cells d = xs.toList := by
  obtain ⟨⟨r, ks⟩, ⟨hr, hk⟩, he⟩ := (blobLayout s).sound xs.toList h
  exact ⟨⟨r, ks, hr, hk⟩, he.symm⟩

theorem decoded_size (s : BlobShape) (xs : Vector (F P) (blobLength s)) (d : DeltaI)
    (h : DeltaI.blob.cells d = xs.toList) :
    deltaCells d.raw + keptCells d.kept = blobLength s := by
  have := congrArg List.length h
  simpa only [blob_cells, Vector.length_toList] using this

/-- The two-word domain label is part of the hash, including at block boundaries.
This is the compression count of CutHash's actual WHash call. -/
def hashCalls (b : Nat) : Nat := FlashVerify.Transcript.Call.nf (b + 2 - 4) + 1

theorem hashCalls_eq (b : Nat) (hb : 2 ≤ b) : hashCalls b = (b + 17) / 16 := by
  unfold hashCalls FlashVerify.Transcript.Call.nf
  omega

theorem hashCalls_boundary : hashCalls 16 = 2 := by decide +kernel

/-- A fixed vector of metadata, one assertion per cell. This loop is elaborated once. -/
def checkMain (s : BlobShape) (xs : Var (fields (blobLength s)) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach (Vector.ofFn fun j : Fin (blobLength s) =>
    xs[j] - match (blobLayout s).pattern[j.val]'j.isLt with
      | none => xs[j]
      | some v => (v : Expression (F P))) fun x => x === 0

instance checkElaborated (s : BlobShape) :
    ElaboratedCircuit (F P) (fields (blobLength s)) unit (checkMain s) := by
  elaborate_circuit

def Check (s : BlobShape) (xs : Vector (F P) (blobLength s)) : Prop :=
  ∀ j : Fin (blobLength s), ∀ v,
    (blobLayout s).pattern[j.val]'j.isLt = some v → xs[j] = v

theorem check_fits (s : BlobShape) (xs : Vector (F P) (blobLength s)) (h : Check s xs) :
    Fits (blobLayout s).pattern xs.toList := by
  apply List.forall₂_iff_get.2
  refine ⟨by simp [blobLength], ?_⟩
  intro j hj hj'
  simpa only [List.get_eq_getElem, Vector.getElem_toList] using h ⟨j, hj⟩

theorem check_soundness (s : BlobShape) :
    FormalAssertion.Soundness (F P) (checkMain s) (fun _ => True) (Check s) := by
  circuit_proof_start [checkMain]
  intro j v hv
  have h := h_holds j
  simp only [hv, circuit_norm] at h
  have he := congrArg (fun xs : Vector (F P) (blobLength s) => xs[j.val]) h_input
  simp only [Vector.getElem_map] at he
  exact he.symm.trans (sub_eq_zero.mp h)

theorem check_completeness (s : BlobShape) :
    FormalAssertion.Completeness (F P) (checkMain s) (fun _ => True) (Check s) := by
  circuit_proof_start [checkMain]
  intro j
  have he := congrArg (fun xs : Vector (F P) (blobLength s) => xs[j.val]) h_input
  simp only [Vector.getElem_map] at he
  cases hv : (blobLayout s).pattern[j.val]'j.isLt with
  | none => simp only [sub_self]
  | some v =>
    simp only [circuit_norm]
    rw [he]
    apply sub_eq_zero.mpr
    simpa only [Fin.getElem_fin] using h_spec j v hv

def check (s : BlobShape) : FormalAssertion (F P) (fields (blobLength s)) where
  main := checkMain s
  Spec := Check s
  soundness := check_soundness s
  completeness := check_completeness s

structure ReadIn (b : Nat) (F : Type) where
  payload : Vector F b
  handle : Digest32 F
deriving ProvableStruct

variable (s : BlobShape) {H : CutHashI}
  (G : Pilot.CutDigest.Gadget H (fields (blobLength s)))

def main (x : Var (ReadIn (blobLength s)) (F P)) :
    Circuit (F P) (Var (fields (blobLength s)) (F P)) := do
  check s x.payload
  let d ← G.circuit x.payload
  assertEquals (M := Digest32) d x.handle
  return x.payload

instance elaborated : ElaboratedCircuit (F P) (ReadIn (blobLength s))
    (fields (blobLength s)) (main s G) := by
  elaborate_circuit

def Spec (x : ReadIn (blobLength s) (F P))
    (o : Vector (F P) (blobLength s)) (data : ProverData (F P)) : Prop :=
  Check s x.payload ∧ G.circuit.Spec x.payload x.handle data ∧ o = x.payload

theorem soundness : GeneralFormalCircuit.Soundness (F P) (main s G)
    (fun _ _ => True) (Spec s G) := by
  circuit_proof_start [main, check]
  obtain ⟨hc, hg, he⟩ := h_holds
  have hg' := hg (G.assume _ _)
  rw [he] at hg'
  exact ⟨⟨hc, hg'⟩, Or.inr (G.assume _ _)⟩

/-- Complete payload hashing and structural checks; hash assumptions are discharged
by the gadget. The honest prover must supply its handle, as for every blob read. -/
def circuit : GeneralFormalCircuit (F P) (ReadIn (blobLength s)) (fields (blobLength s)) where
  main := main s G
  elaborated := elaborated s G
  Spec := Spec s G
  ProverAssumptions x data hint := Check s x.payload ∧
    G.circuit.ProverAssumptions x.payload data hint ∧
    ∀ o, G.circuit.ProverSpec x.payload o hint → o = x.handle
  ProverSpec x o hint := G.circuit.ProverSpec x.payload x.handle hint ∧ o = x.payload
  channelsWithRequirements := G.circuit.channelsWithRequirements
  soundness := soundness s G
  completeness := by
    circuit_proof_start [main, check]
    obtain ⟨hc, hg, he⟩ := h_assumptions
    have hg' := h_env hg
    exact ⟨⟨hc, hg, he _ hg'.2⟩, by rw [← he _ hg'.2]; exact hg'.2⟩

/-- The reader produces a canonical Delta whose bytes are authenticated by the
input handle, and the arithmetic sees exactly those same cells. -/
theorem decoded (x : ReadIn (blobLength s) (F P))
    (o : Vector (F P) (blobLength s)) (data : ProverData (F P))
    (h : (circuit s G).Spec x o data) :
    ∃ d : DeltaI, DeltaI.blob.cells d = o.toList ∧
      digestOf x.handle = DeltaI.blob.handle H d := by
  obtain ⟨hc, hg, rfl⟩ := h
  obtain ⟨d, hd⟩ := decode s x.payload (check_fits s x.payload hc)
  refine ⟨d, hd, ?_⟩
  rw [G.sound _ _ _ hg]
  change H.hash (Ledger.cellListBytes x.payload.toList) =
    H.hash (Ledger.cellListBytes (DeltaI.blob.cells d))
  rw [hd]

/-- Authenticated core handle → actual Delta component, or an explicit collision.
This calls the contract's ofComponents_read through K12Settle.delta_read. -/
theorem read_component (k n : Nat) {Cells : TypeMap} [ProvableType Cells]
    (hH : H.InStatement) (abs : Cells (F P) → K12Settle.Core k n)
    (view : Cells (F P) → PartView 0 k) (x : Cells (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n Cells H hH abs view).Rel x st) (p : Fin k)
    (a : ReadIn (blobLength s) (F P)) (o : Vector (F P) (blobLength s))
    (data : ProverData (F P)) (h : (circuit s G).Spec a o data)
    (handle : digestOf a.handle = (view x).handle p) :
    DeltaI.blob.cells (st.delta p) = o.toList ∨ HashCollision := by
  obtain ⟨d, hd, hh⟩ := decoded s G a o data h
  rcases K12Settle.delta_read k n H hH abs view hr p d (handle.symm.trans hh) with he | col
  · exact Or.inl (by rw [← he]; exact hd)
  · exact Or.inr col

/-! ## Handles are actual core cells -/

structure Carry (k n g : Nat) (F : Type) where
  cursor : F
  sum : Vector (Ext F) n
  history : Vector F g
  handles : Vector (Digest32 F) k
deriving ProvableStruct

def core {k n g : Nat} (schedules : Vector (F P) g → Fin k → K12Settle.Schedule)
    (x : Carry k n g (F P)) : K12Settle.Core k n :=
  (x.cursor.val, fun j => toE x.sum[j], schedules x.history)

def view {k n g : Nat} (x : Carry k n g (F P)) : PartView 0 k :=
  { dig := Fin.elim0, cnt := Fin.elim0, tail := Fin.elim0,
    handle := fun p => digestOf x.handles[p] }

def input {k n g : Nat} (x : Carry k n g (F P)) (p : Fin k)
    (payload : Vector (F P) (blobLength s)) : ReadIn (blobLength s) (F P) :=
  ⟨payload, x.handles[p]⟩

/-- The handle equality is wiring, not an extra premise about an abstract view. -/
theorem read_core (k n g : Nat) (hH : H.InStatement)
    (schedules : Vector (F P) g → Fin k → K12Settle.Schedule)
    (x : Carry k n g (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n (Carry k n g) H hH (core schedules) view).Rel x st)
    (p : Fin k) (payload o : Vector (F P) (blobLength s))
    (data : ProverData (F P)) (h : (circuit s G).Spec (input s x p payload) o data) :
    DeltaI.blob.cells (st.delta p) = o.toList ∨ HashCollision :=
  read_component s G k n hH (core schedules) view x st hr p _ o data h rfl

theorem core_unique (k n g : Nat) (hH : H.InStatement)
    (schedules : Vector (F P) g → Fin k → K12Settle.Schedule)
    (x : Carry k n g (F P)) (a b : K12Settle.State k n)
    (ha : (K12Settle.relation k n (Carry k n g) H hH (core schedules) view).Rel x a)
    (hb : (K12Settle.relation k n (Carry k n g) H hH (core schedules) view).Rel x b) :
    a = b ∨ HashCollision :=
  K12Settle.relation_unique k n H hH (core schedules) view x a b ha hb

end FlashVerify.Lane.Prox.K12DeltaRead
