import FlashVerify.Lane.Prox.K12Boundary
import FlashVerify.Lane.Prox.K12ChunkSeq
import FlashVerify.Lane.Prox.K12Fold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option Elab.async false

/-! K12's semantic record split. No complete-record abstraction is required
to be injective through a blob handle. Only the core and the typed component
together determine a record. The relation to the executable whole-part state
forgets the canonicality proof and keeps the collision alternative.

The cell decoder is deliberately separate: this module supplies the concrete
semantic split, not yet the per-shape cell decoder or its producer proofs. -/
namespace FlashVerify.Lane.Prox.K12ChunkCarry

open FlashVerify.Contract
open VerifiableInference.Desc VerifiableInference.Desc.K12
open K12Boundary (CutState CutAbs CanonArr)

local instance : Nonempty OnBytes.E := ⟨OnBytes.zeroE⟩

/-- The one frozen component is canonical at the single-row boundary. Other
pass forms have no frozen d[0]; their live data remains in the core. -/
def Canonical (s : K12ChunkSeq.State) : Prop :=
  match s.test.pass with
  | .single rows _ => ∀ e ∈ (rows.d.getD 0 #[]).toList, FlashVerify.Log.canonE e
  | _ => True

abbrev State := {s : K12ChunkSeq.State // Canonical s}

/-- A passing tag and all non-blob data; single rows use K12-11's actual core. -/
inductive PassingCore where
  | nothing
  | claim (row : OnBytes.GroupRow) (layout : OnBytes.GroupLayout)
  | single (core : CutAbs)
  | switched (out : OnBytes.Switched) (theta : OnBytes.E) (dest : Nat)

structure Core where
  st : OnBytes.Statement
  book : OnBytes.TreeBook
  roots : Nat
  g : Nat
  mask : Option Nat
  pass : PassingCore
  chain : ChainCarry

def cut (s : State) (rows : OnBytes.SingleRows) (dest : Nat)
    (hp : s.val.test.pass = .single rows dest) : CutState :=
  ⟨⟨s.val.test.g, dest, s.val.test.mask, s.val.test.roots, rows⟩, by
    have h := s.property
    simpa only [Canonical, hp, K12Boundary.CutView.d0] using h⟩

def singleCore (t : T12) (rows : OnBytes.SingleRows) (dest : Nat) : CutAbs :=
  ⟨t.g, dest, t.mask, t.roots, rows.code, rows.maskCode, rows.layout, rows.gamma,
    rows.masks, rows.fresh, rows.c, rows.kept, rows.d.size,
    rows.d.extract 1 rows.d.size, rows.target, rows.keptRows⟩

def passingCore (s : State) : PassingCore :=
  match s.val.test.pass with
  | .nothing => .nothing
  | .claim row layout => .claim row layout
  | .single rows dest => .single (singleCore s.val.test rows dest)
  | .switched out theta dest => .switched out theta dest

def coreOf (s : State) : Core :=
  ⟨s.val.test.st, s.val.test.book, s.val.test.roots, s.val.test.g,
    s.val.test.mask, passingCore s, s.val.chain⟩

def d0Data (s : K12ChunkSeq.State) : Array OnBytes.E :=
  match s.test.pass with
  | .single rows _ => rows.d.getD 0 #[]
  | _ => #[]

def d0Of (s : State) : CanonArr :=
  ⟨d0Data s.val, by
    have hc := s.property
    cases hp : s.val.test.pass <;> simpa [d0Data, hp, Canonical] using hc⟩

/-- This is strict injectivity of the core *and component*, never of their
hashes. In particular no base-record substitute is stored at a stage cut. -/
theorem split_inj (s t : State) (hc : coreOf s = coreOf t) (hb : d0Of s = d0Of t) : s = t := by
  have hst := congrArg Core.st hc
  have hbook := congrArg Core.book hc
  have hroots := congrArg Core.roots hc
  have hg := congrArg Core.g hc
  have hmask := congrArg Core.mask hc
  have hpass := congrArg Core.pass hc
  have hchain := congrArg Core.chain hc
  have hp : s.val.test.pass = t.val.test.pass := by
    cases hs : s.val.test.pass <;> cases ht : t.val.test.pass <;>
      simp only [coreOf, passingCore, hs, ht] at hpass
    all_goals try contradiction
    · rfl
    · obtain ⟨rfl, rfl⟩ := PassingCore.claim.inj hpass
      rfl
    · have he := K12Boundary.split_inj (cut s _ _ hs) (cut t _ _ ht)
        (PassingCore.single.inj hpass)
        (Subtype.ext (by simpa only [d0Of, d0Data, hs, ht] using congrArg Subtype.val hb))
      have hv := congrArg (fun c : CutState => (c.val.rows, c.val.dest)) he
      obtain ⟨hr, hd⟩ := Prod.mk.inj hv
      dsimp only [cut] at hr hd
      rw [hr, hd]
    · obtain ⟨rfl, rfl, rfl⟩ := PassingCore.switched.inj hpass
      rfl
  apply Subtype.ext
  have htest : s.val.test = t.val.test := by
    cases hts : s.val.test
    cases htt : t.val.test
    simp only [coreOf, hts, htt] at hst hbook hroots hg hmask
    simp only [hts, htt] at hp
    congr
  cases hss : s.val
  cases htt : t.val
  simp only [hss, htt] at htest
  simp only [coreOf, hss, htt] at hchain
  simp_all

def split : PartSplit State Core 0 1 :=
  PartSplit.ofComponents coreOf (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (V := fun _ => CanonArr) (fun _ => Batch.MaskCarry.d0Blob) (fun _ => d0Of)
    (fun s t hc _ _ hb => split_inj s t hc (hb 0))

section Relation
variable (Cells : TypeMap) [ProvableType Cells] (H : CutHashI) (hH : H.InStatement)
  (decode : Cells (F P) → Core) (view : Cells (F P) → PartView 0 1)

def typedRel : StateRelR State := StateRelR.ofParts Cells H hH decode view split

/-- The VM relation has the original executable State as its codomain.
Canonicality is a property of a represented record, not an extra VM premise. -/
def rel : StateRelR K12ChunkSeq.State where
  Cells := Cells
  Rel x s := ∃ hs : Canonical s, (typedRel Cells H hH decode view).Rel x ⟨s, hs⟩
  unique x s t hs ht := by
    obtain ⟨hs, hr⟩ := hs
    obtain ⟨ht, hr'⟩ := ht
    rcases (typedRel Cells H hH decode view).unique x ⟨s, hs⟩ ⟨t, ht⟩ hr hr' with he | hc
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr hc

/-- A producer establishes the core from its computed record, and writes the
one component's handle. No injectivity of that handle is a premise. -/
theorem rel_of_core_handle (x : Cells (F P)) (s : State)
    (hc : coreOf s = decode x)
    (hb : (view x).handle 0 = Batch.MaskCarry.d0Blob.handle H (d0Of s)) :
    (rel Cells H hH decode view).Rel x s.val := by
  refine ⟨s.property, hc, (fun j => j.elim0), ?_⟩
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  exact hb

/-- The fold's concrete output satisfies the representation's canonicality
condition by Batch's proved writer law, including k=0 and an empty mask. -/
theorem canonical_afterJoin (t : T12) (d : _root_.Desc.Plain.DState Unit)
    (S : OnBytes.Statement) (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow)
    (fresh group : Nat) (eps claim : OnBytes.E) (gamma : List OnBytes.E) (c : ChainCarry) :
    Canonical ⟨K12Fold.afterJoin t d
      (OnBytes.foldOutput S shape row fresh eps gamma claim) group, c⟩ := by
  exact Batch.MaskCarry.d0_canon S shape row fresh eps gamma claim

theorem rel_core (x : Cells (F P)) (s : K12ChunkSeq.State)
    (hs : (rel Cells H hH decode view).Rel x s) :
    ∃ hc : Canonical s, coreOf ⟨s, hc⟩ = decode x := by
  obtain ⟨hc, hr⟩ := hs
  exact ⟨hc, hr.1⟩

theorem rel_read (x : Cells (F P)) (s : K12ChunkSeq.State)
    (hs : (rel Cells H hH decode view).Rel x s) (v : CanonArr)
    (hv : (view x).handle 0 = Batch.MaskCarry.d0Blob.handle H v) :
    ∃ hc : Canonical s, v = d0Of ⟨s, hc⟩ ∨ HashCollision := by
  obtain ⟨hc, hr⟩ := hs
  exact ⟨hc, ofComponents_read H hH decode view coreOf
    (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (fun _ => Batch.MaskCarry.d0Blob) (fun _ => d0Of)
    (fun s t hc _ _ hb => split_inj s t hc (hb 0)) hr 0 hv⟩

end Relation

end FlashVerify.Lane.Prox.K12ChunkCarry
