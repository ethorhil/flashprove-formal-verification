import FlashVerify.Field.E3
import Johnson.Desc.K14.Text

/-!
# K14-6: the one-round shared SPLIT

The circuit copies the sent scalar to the omega target and computes the U target.
`split_of_circuit` refines the named upstream `Desc.K14.split`, including the exact
mask-ledger consumption and both row appends. `FoldData` and `Guards` expose the
remaining tensor/record checks; they are not checks performed by this scalar circuit.
The round binding must be authenticated by the enclosing round channel.
-/

namespace FlashVerify.Lane.Prox.K14Split

open FlashVerify.E3
open Desc.K14 (St Lin)
open Desc.Plain (Par)
open OnBytes (Row Tensor E)
open VerifiableInference.Desc.Ground (ok)

abbrev MaskLedger := OnBytes.Ledger

set_option autoImplicit false

def tw (e : E) : Cb.Gl.E := OnBytes.Slice.toE e.triple

theorem tw_sub (a b : E) : tw (OnBytes.subE a b) = tw a - tw b := by
  simp only [tw, OnBytes.subE_triple, OnBytes.Slice.toE_subE]

theorem tw_zero : tw OnBytes.zeroE = 0 := by
  exact OnBytes.Slice.toE_zeroE

/-- Targets of the two new rows. There is no test that mu equals a secret value:
upstream records mu as a claim for the later proximity tests. -/
def main (i : Var Ext (F P)) : Circuit (F P) (Var Pair (F P)) := do
  let u ← witnessEq (subV ⟨0, 0, 0⟩ i)
  return ⟨i, u⟩

instance elaborated : ElaboratedCircuit (F P) Ext Pair main := by
  elaborate_circuit

def Spec (i : Ext (F P)) (o : Pair (F P)) : Prop :=
  toE o.a = toE i ∧ toE o.b = -toE i

theorem soundness : Soundness (F P) main (fun _ => True) Spec := by
  circuit_proof_start [main, witnessEq, subV, Spec]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext <;> simp_all [toE]

theorem completeness : Completeness (F P) main (fun _ => True) := by
  circuit_proof_start [main, witnessEq, subV]
  simp_all

def circuit : FormalCircuit (F P) Ext Pair where
  main
  Spec
  soundness
  completeness

theorem localLength (i : Var Ext (F P)) : (main i).localLength = 3 := rfl

theorem targets_sum (i : Ext (F P)) (o : Pair (F P)) (h : Spec i o) :
    toE o.a + toE o.b = 0 := by
  rw [h.1, h.2, add_neg_cancel]

/-- A successful fold is built from these two *actual* tensorBelow calls, not
from arbitrary supplied rows. Their construction remains an integration premise. -/
structure FoldData (p : Par) (d : St) where
  omega : List Tensor
  u : List Tensor
  pointLength : d.loc.psiSh.length = p.S.kCol
  zetaLength : d.loc.zFd.length = p.S.kRow
  omega_eq : OnBytes.tensorBelow (Tensor.eq d.loc.zFd) 0 p.S.kRow p.S.matrixRows = some omega
  u_eq : OnBytes.tensorBelow
    (Tensor.eq (d.loc.psiSh.take p.S.kLo ++ d.loc.zFd) (OnBytes.negE OnBytes.oneE))
    p.S.kLo p.S.kRow p.S.matrixRows = some u

def foldRow (p : Par) (d : St) (f : FoldData p d) : Row :=
  d.loc.oU.addAll
    (OnBytes.addLaid {} d.loc.oOmega (OnBytes.linLayOmega d.st.codes p.S) f.omega) f.u

theorem fold_eq (p : Par) (d : St) (f : FoldData p d) :
    Desc.K14.fold p.S d.loc (OnBytes.linLayOmega d.st.codes p.S) = some (foldRow p d f) := by
  have hg : ok (Desc.K14.foldL p.S d.loc) = true := by
    simp [ok, Desc.K14.foldL, f.pointLength, f.zetaLength]
  simp [Desc.K14.fold, hg, f.omega_eq, f.u_eq, foldRow]

theorem addLaid_target (row : Row) (o : Nat) (lay : OnBytes.VectorLay) (ts : List Tensor) :
    (OnBytes.addLaid row o lay ts).target = row.target := by
  induction ts generalizing row with
  | nil => rfl
  | cons t ts ih =>
    exact ih (row.add o .main (lay.onTable t))

theorem foldRow_target (p : Par) (d : St) (f : FoldData p d) :
    (foldRow p d f).target = OnBytes.zeroE := by
  simp only [foldRow, OnBytes.FoldedRow.addAll, addLaid_target]

/-- Exact rows passed to the two upstream addRowP calls, preserving all four
filtered term collections and adding opposite coefficients on the same mask entry. -/
def omegaRow (d : St) (row : Row) (members : Array Nat) (k : Nat) (mu : E) : Row :=
  { (Desc.K14.part row members true).addUnit d.loc.oSp .mask k OnBytes.oneE with target := mu }

def uRow (d : St) (row : Row) (members : Array Nat) (k : Nat) (mu : E) : Row :=
  { (Desc.K14.part row members false).addUnit d.loc.oSp .mask k
      (OnBytes.negE OnBytes.oneE) with target := OnBytes.subE row.target mu }

def maskIndex (l : MaskLedger) : Nat :=
  OnBytes.Blk.nextRealRow l.rows l.logRows (2 ^ l.logRows) l.next

def spent (d : St) (l : MaskLedger) : St :=
  { d with st := { d.st with oracles := d.st.oracles.modify d.loc.oSp fun x =>
      { x with ledger := some { l with next := maskIndex l + 1, left := l.left - 1 } } } }

def afterOmega (d : St) (row : Row) (members : Array Nat) (l : MaskLedger) (mu : E) : St :=
  { spent d l with st := OnBytes.Slice.withRow (spent d l).st d.loc.gOmega (omegaRow d row members (maskIndex l) mu) }

def next (d : St) (row : Row) (members : Array Nat) (l : MaskLedger) (mu : E) : St :=
  { afterOmega d row members l mu with
    st := OnBytes.Slice.withRow (afterOmega d row members l mu).st d.loc.gU
      (uRow d row members (maskIndex l) mu) }

/-- Explicit record checks at their actual intermediate states. In particular,
the second row is checked after spending the mask and appending the first row.
These hypotheses are not upstream split/takeMask/addRow success assumptions. -/
structure Guards (d : St) (row : Row) (members : Array Nat) (l : MaskLedger) (mu : E) : Prop where
  members_eq : ((d.st.groups[d.loc.gOmega]?).map (·.members)) = some members
  split_ok : ok (Desc.K14.splitL d row) = true
  ledger_eq : ((d.st.oracles[d.loc.oSp]?).bind (·.ledger)) = some l
  mask_ok : ok (VerifiableInference.Desc.Ground.takeMaskL d.st d.loc.oSp) = true
  omega_ok : ok (VerifiableInference.Desc.Ground.rowL (spent d l).st d.loc.gOmega
    (omegaRow d row members (maskIndex l) mu)) = true
  u_ok : ok (VerifiableInference.Desc.Ground.rowL (afterOmega d row members l mu).st d.loc.gU
    (uRow d row members (maskIndex l) mu)) = true

theorem takeMask_eq (d : St) (l : MaskLedger)
    (hl : ((d.st.oracles[d.loc.oSp]?).bind (·.ledger)) = some l)
    (hg : ok (VerifiableInference.Desc.Ground.takeMaskL d.st d.loc.oSp) = true) :
    VerifiableInference.Desc.Ground.takeMaskP d d.loc.oSp = some (maskIndex l, spent d l) := by
  simp [VerifiableInference.Desc.Ground.takeMaskP, hg, hl, maskIndex, spent]

/-- Exact executable transition on the branch used by the stored shared chain. -/
theorem split_eq (p : Par) (d : St) (f : FoldData p d) (members : Array Nat)
    (l : MaskLedger) (r : Fmt.RoundView) (x : Fmt.Ext3)
    (hs : p.S.sharedSplitNeeded = true) (hr : r.vals = [.e x])
    (hg : Guards d (foldRow p d f) members l (E.ofTriple x)) :
    Desc.K14.split p d [r] = some (next d (foldRow p d f) members l (E.ofTriple x)) := by
  obtain ⟨g, hget, hm⟩ := Option.map_eq_some_iff.mp hg.members_eq
  have ht := takeMask_eq d l hg.ledger_eq hg.mask_ok
  have ho : VerifiableInference.Desc.Ground.addRowP (spent d l) d.loc.gOmega
      (omegaRow d (foldRow p d f) members (maskIndex l) (E.ofTriple x)) =
        some (afterOmega d (foldRow p d f) members l (E.ofTriple x)) := by
    simp only [VerifiableInference.Desc.Ground.addRowP, hg.omega_ok, if_true, afterOmega]
  have hu : VerifiableInference.Desc.Ground.addRowP
      (afterOmega d (foldRow p d f) members l (E.ofTriple x)) d.loc.gU
      (uRow d (foldRow p d f) members (maskIndex l) (E.ofTriple x)) =
        some (next d (foldRow p d f) members l (E.ofTriple x)) := by
    simp only [VerifiableInference.Desc.Ground.addRowP, hg.u_ok, if_true, next]
  simp only [Desc.K14.split, fold_eq p d f, bind, Option.bind_some, hs, hr, hget,
    hm, hg.split_ok, guard, pure, if_true, ht]
  change (VerifiableInference.Desc.Ground.addRowP (spent d l) d.loc.gOmega
    (omegaRow d (foldRow p d f) members (maskIndex l) (E.ofTriple x))).bind _ = _
  rw [ho]
  exact hu

theorem next_frame (d : St) (row : Row) (members : Array Nat) (l : MaskLedger) (mu : E) :
    (next d row members l mu).loc = d.loc ∧
    (next d row members l mu).book = d.book ∧
    (next d row members l mu).roots = d.roots ∧
    (next d row members l mu).opened = d.opened ∧
    (next d row members l mu).st.codes = d.st.codes := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Successful SPLIT on this branch has exactly one round, even before the
enclosing Block.step checks the transcript's planned shape. -/
theorem split_round_count (p : Par) (d d' : St) (rs : List Fmt.RoundView)
    (hs : p.S.sharedSplitNeeded = true) (h : Desc.K14.split p d rs = some d') :
    rs.length = 1 := by
  cases hf : Desc.K14.fold p.S d.loc (OnBytes.linLayOmega d.st.codes p.S) with
  | none => simp [Desc.K14.split, hf] at h
  | some row =>
    cases rs with
    | nil => simp [Desc.K14.split, hf, hs] at h
    | cons r rs =>
      cases rs with
      | nil => rfl
      | cons s rs => simp [Desc.K14.split, hf, hs] at h

/-- Any payload other than exactly one element is refused. -/
theorem split_bad_message (p : Par) (d : St) (r : Fmt.RoundView)
    (hs : p.S.sharedSplitNeeded = true) (hr : ∀ x : Fmt.Ext3, r.vals ≠ [.e x]) :
    Desc.K14.split p d [r] = none := by
  cases hf : Desc.K14.fold p.S d.loc (OnBytes.linLayOmega d.st.codes p.S) with
  | none => simp [Desc.K14.split, hf]
  | some row =>
    cases hv : r.vals with
    | nil => simp [Desc.K14.split, hf, hs, hv]
    | cons v vs =>
      cases vs with
      | cons w vs => cases v <;> simp [Desc.K14.split, hf, hs, hv]
      | nil =>
        cases v <;> simp_all [Desc.K14.split]

/-- The other branch has no round and appends the whole fold row without
consuming a mask. It is not the branch used by the stored shared chain. -/
theorem split_unsplit (p : Par) (d : St) (f : FoldData p d)
    (hs : p.S.sharedSplitNeeded = false)
    (hg : ok (VerifiableInference.Desc.Ground.rowL d.st d.loc.gU (foldRow p d f)) = true) :
    Desc.K14.split p d [] =
      some { d with st := OnBytes.Slice.withRow d.st d.loc.gU (foldRow p d f) } := by
  simp [Desc.K14.split, fold_eq p d f, hs, VerifiableInference.Desc.Ground.addRowP, hg]

def Represents (o : Pair (F P)) (a b : Row) : Prop :=
  toE o.a = tw a.target ∧ toE o.b = tw b.target

theorem targets_of_spec (p : Par) (d : St) (f : FoldData p d) (members : Array Nat)
    (k : Nat) (mu : E) (i : Ext (F P)) (o : Pair (F P))
    (hb : toE i = tw mu) (h : Spec i o) :
    Represents o (omegaRow d (foldRow p d f) members k mu)
      (uRow d (foldRow p d f) members k mu) := by
  rcases h with ⟨ha, hu⟩
  refine ⟨ha.trans hb, ?_⟩
  change toE o.b = tw (OnBytes.subE (foldRow p d f).target mu)
  rw [foldRow_target, tw_sub, tw_zero, zero_sub, hu, hb]

/-- The one scalar and its field value are bound to the same decoded round. -/
def RoundBinding (i : Ext (F P)) (r : Fmt.RoundView) (x : Fmt.Ext3) : Prop :=
  r.vals = [.e x] ∧ toE i = tw (E.ofTriple x)

theorem split_of_spec (p : Par) (d : St) (f : FoldData p d) (members : Array Nat)
    (l : MaskLedger) (r : Fmt.RoundView) (x : Fmt.Ext3)
    (hs : p.S.sharedSplitNeeded = true)
    (hg : Guards d (foldRow p d f) members l (E.ofTriple x))
    (i : Ext (F P)) (o : Pair (F P)) (hb : RoundBinding i r x) (h : Spec i o) :
    Desc.K14.split p d [r] = some (next d (foldRow p d f) members l (E.ofTriple x)) ∧
    Represents o (omegaRow d (foldRow p d f) members (maskIndex l) (E.ofTriple x))
      (uRow d (foldRow p d f) members (maskIndex l) (E.ofTriple x)) := by
  exact ⟨split_eq p d f members l r x hs hb.1 hg,
    targets_of_spec p d f members (maskIndex l) (E.ofTriple x) i o hb.2 h⟩

/-- Circuit acceptance refines upstream SPLIT, under the stated tensor, record,
and round bindings. It does not claim the enclosing Block.step checks. -/
theorem split_of_circuit (p : Par) (d : St) (f : FoldData p d) (members : Array Nat)
    (l : MaskLedger) (r : Fmt.RoundView) (x : Fmt.Ext3)
    (hs : p.S.sharedSplitNeeded = true)
    (hg : Guards d (foldRow p d f) members l (E.ofTriple x)) :
    Soundness (F P) main (fun i => RoundBinding i r x)
      (fun _ o =>
        Desc.K14.split p d [r] = some (next d (foldRow p d f) members l (E.ofTriple x)) ∧
        Represents o (omegaRow d (foldRow p d f) members (maskIndex l) (E.ofTriple x))
          (uRow d (foldRow p d f) members (maskIndex l) (E.ofTriple x))) := by
  intro offset env input_var input hi hb hh
  obtain ⟨h, hr⟩ := soundness offset env input_var input hi trivial hh
  exact ⟨split_of_spec p d f members l r x hs hg input _ hb h, hr⟩

end FlashVerify.Lane.Prox.K14Split
