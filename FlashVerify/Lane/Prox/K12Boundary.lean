import FlashVerify.Contract.Blob
import FlashVerify.Lane.Batch.MaskCarry
import FlashVerify.Log.Split
import Johnson.Desc.K12.Join

/-!
# K12-11 / K12-C: the K12 stage-boundary relation component

**Builds since 15 Nov (Prox 7)**: it never had been on main, and failed to parse at `to : Nat` (`to` is
a token here). The field is now `dest` (k12c-land's name; main briefly had `toIdx`, `850e4b4f`).
K12-C builds the original K12-11 sketch, uses Batch's canonical blob and proves
the split's injectivity (ported onto main under Lead 5 ruling 191). Design: `docs/lane-notes/K12-11.md`;
integration status: `docs/lane-notes/K12-C.md`.

**Where the cut is.** `F_j`: after stage `j`'s fold, before its switch (upstream: between
`X.fold` and `X.switch` inside `stagesFrom`, `Johnson/Desc/K12/Frame.lean:125`). There the record's
`pass` is `.single rows to` (`Johnson/Desc/K12/Join.lean:49`). The dense `GroupRow.d` was consumed
by the fold inside the chunk; `rows.d[0]` (the folded old mask, `3 · ell` cells) is the one blob.

**What crosses** (`CutView`, the K12 part of `T12`; `st` and `book` ride in the arm's base relation):
* core: `g`, `dest` (upstream `to`; renamed, `to` is a token here), `mask`, `roots`, and of `rows`: `code`, `maskCode`, `layout`, `masks`, `fresh`,
  the kept members' ids, `keptRows`, `target`, plus the stage history `hist` (witness cells, not an
  upstream field: the recipes' input);
* blob 0: `rows.d[0]` (`d0Blob`, 3 cells per element, canonical words);
* recipes (no cells; `absOf` computes them from the core): `rows.c`, `rows.kept` (FV-1/FV-2 replay,
  `Recipe`), `rows.d[1] = foldMaskWeights k h ell gamma`, `rows.gamma` (the last stage's in `hist`).

The cut/blob hash is a parameter `H : CutHashI` (lane-template rule 0); no BLAKE2b here.
`split_inj` proves the one-to-one law of the split. The recipe's replay law and
the concrete decoder's correctness still belong to the chunk integration.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12Boundary

open FlashVerify.Contract
open FlashVerify.Log (canonE)
open OnBytes (E)

/-! ## 1. The blob: `d[0]` as canonical cells -/

/-- An array of canonical elements (every word below `P`). Upstream's field operations return
canonical words (`Lane.Batch.canonE_mulE` etc.), and `foldMaskForm` ends in `mulE`. -/
abbrev CanonArr : Type := Batch.MaskCarry.CanonArr

/-! ## 2. The K12 part of the record at `F_j` -/

/-- **The K12 part of the record at a stage cut**: `T12`'s own fields (not `st`, `book`) and the
finished single rows. -/
structure CutView where
  g : Nat
  dest : Nat
  mask : Option Nat
  roots : Nat
  rows : OnBytes.SingleRows

/-- The cut view of a record, if it stands at a stage cut (`pass = .single rows to`). -/
def CutView.ofT12 (t : VerifiableInference.Desc.K12.T12) : Option CutView :=
  match t.pass with
  | .single rows dest => some ⟨t.g, dest, t.mask, t.roots, rows⟩
  | _ => none

/-- `d[0]` of the view (empty if there is none). -/
def CutView.d0 (v : CutView) : Array E := v.rows.d.getD 0 #[]

/-- **The part state at a stage cut**: a view whose `d[0]` is canonical. -/
abbrev CutState : Type := {v : CutView // ∀ e ∈ v.d0.toList, canonE e}

/-- The blob component of a state. -/
def d0Of (s : CutState) : CanonArr := ⟨s.1.d0, s.2⟩

/-! ## 3. The core and the recipes -/

/-- **One completed stage's public history**: the batch draw (stage 0: the BAT draw `χ`; stage
`j ≥ 1`: `θ_{j-1}`, the CS draw that `csTest` batches with, `Johnson/Desc/Test/Cs.lean:104`), the
positions of the switch in front of the stage (none at stage 0), FOLD `ε` and the `k` fold
challenges `γ`. Every value is public coin. -/
structure StageHist where
  x : E
  positions : List Nat
  eps : E
  gamma : List E

/-- **The core of a stage cut**, as the cells decode (K12-C fixes the cell layout per instance). -/
structure CutCore where
  g : Nat
  dest : Nat
  mask : Option Nat
  roots : Nat
  code : Nat
  maskCode : Nat
  layout : OnBytes.GroupLayout
  masks : Nat
  fresh : Nat
  keptIds : List Nat
  keptRows : Nat
  target : E
  hist : List StageHist

/-- The last stage's fold challenges (`SingleRows.gamma`). -/
def CutCore.gamma (k : CutCore) : List E := (k.hist.getLast?.map (·.gamma)).getD []

/-- **The recipes**: the main form and the kept forms after the stages in the history, as
upstream's own functions compute them (FV-1's replay: `Own.batch`'s forms, `foldOutput`'s
`fixLow`/`scale`, the switch's `switchLift`/`insertChoice`, the generator tensors at the positions),
and the stage's mask code length. At the arm level a `Recipe` is a function of the base (the
test's entry forms, the sample rows' forms). -/
structure Recipe where
  c : List StageHist → OnBytes.Form
  kept : List Nat → List StageHist → Array OnBytes.KeptForm
  ell : Nat

/-- **What the core says about the state**: every field of `SingleRows` except `d[0]`, and the
record's own fields. -/
structure CutAbs where
  g : Nat
  dest : Nat
  mask : Option Nat
  roots : Nat
  code : Nat
  maskCode : Nat
  layout : OnBytes.GroupLayout
  gamma : List E
  masks : Nat
  fresh : Nat
  c : OnBytes.Form
  kept : Array OnBytes.KeptForm
  dSize : Nat
  dRest : Array (Array E)
  target : E
  keptRows : Nat

/-- The state's side of the core. -/
def coreOf (s : CutState) : CutAbs where
  g := s.1.g
  dest := s.1.dest
  mask := s.1.mask
  roots := s.1.roots
  code := s.1.rows.code
  maskCode := s.1.rows.maskCode
  layout := s.1.rows.layout
  gamma := s.1.rows.gamma
  masks := s.1.rows.masks
  fresh := s.1.rows.fresh
  c := s.1.rows.c
  kept := s.1.rows.kept
  dSize := s.1.rows.d.size
  dRest := s.1.rows.d.extract 1 s.1.rows.d.size
  target := s.1.rows.target
  keptRows := s.1.rows.keptRows

/-- The cells' side of the core: the decoded fields, the recipes evaluated (rule 3: `c`, `kept`,
`d[1]` carry no cells). -/
def absOf (R : Recipe) (k : CutCore) : CutAbs where
  g := k.g
  dest := k.dest
  mask := k.mask
  roots := k.roots
  code := k.code
  maskCode := k.maskCode
  layout := k.layout
  gamma := k.gamma
  masks := k.masks
  fresh := k.fresh
  c := R.c k.hist
  kept := R.kept k.keptIds k.hist
  dSize := 2
  dRest := #[OnBytes.foldMaskWeights k.layout.k k.layout.h R.ell k.gamma.toArray]
  target := k.target
  keptRows := k.keptRows

/-! ## 4. The split and the relation -/

/-- **The split is one to one** (K12-C's proof: `coreOf` holds every field of `SingleRows` but
`d[0]`, and `d = #[d[0]] ++ dRest` when `dSize ≥ 1`). -/
def SplitInj : Prop := ∀ s s' : CutState, coreOf s = coreOf s' → d0Of s = d0Of s' → s = s'

/-- The first component, the remaining components and the size determine an array,
including the empty-array case (where `getD` alone loses information). -/
theorem array_head_rest {α : Type} (fallback : α) (a b : Array α)
    (hs : a.size = b.size) (hh : a.getD 0 fallback = b.getD 0 fallback)
    (ht : a.extract 1 a.size = b.extract 1 b.size) : a = b := by
  apply Array.ext hs
  intro i hi hj
  by_cases hz : i = 0
  · subst i
    simpa [Array.getD, hi, hj] using hh
  · have h := congrArg (fun v : Array α => v[i - 1]?) ht
    have hia : i - 1 < a.size - 1 := by omega
    have hib : i - 1 < b.size - 1 := by omega
    have he : 1 + (i - 1) = i := by omega
    simpa [Array.getElem?_extract, hia, hib, he, hi, hj] using h

/-- O1 of K12-11: the cut core and Batch's one blob determine the entire cut state.
This is proved for every CutState, without a recipe or reachable-state assumption. -/
theorem split_inj : SplitInj := by
  intro s s' hc hd
  apply Subtype.ext
  have hdata : s.val.rows.d = s'.val.rows.d :=
    array_head_rest #[] _ _ (congrArg CutAbs.dSize hc)
      (congrArg Subtype.val hd) (congrArg CutAbs.dRest hc)
  have hg := congrArg CutAbs.g hc
  have hto := congrArg CutAbs.dest hc
  have hm := congrArg CutAbs.mask hc
  have hr := congrArg CutAbs.roots hc
  have hcode := congrArg CutAbs.code hc
  have hmask := congrArg CutAbs.maskCode hc
  have hl := congrArg CutAbs.layout hc
  have hgamma := congrArg CutAbs.gamma hc
  have hmasks := congrArg CutAbs.masks hc
  have hf := congrArg CutAbs.fresh hc
  have hform := congrArg CutAbs.c hc
  have hk := congrArg CutAbs.kept hc
  have htarget := congrArg CutAbs.target hc
  have hkr := congrArg CutAbs.keptRows hc
  cases s with | mk s hs =>
    cases s' with | mk s' hs' =>
      cases s with | mk g dest mask roots rows =>
        cases s' with | mk g' dest' mask' roots' rows' =>
          cases rows
          cases rows'
          simp only [coreOf] at hg hto hm hr hcode hmask hl hgamma hmasks hf hform hk htarget hkr
          simp_all

/-- **The stage-cut split**: a core, no log, one blob (`d[0]`). -/
def split : PartSplit CutState CutAbs 0 1 :=
  PartSplit.ofComponents coreOf (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (V := fun _ => CanonArr) (fun _ => Batch.MaskCarry.d0Blob) (fun _ => d0Of)
    (fun s s' hc _ _ hb => split_inj s s' hc (hb 0))

/-- **The relation at a stage cut**, at any cut/blob hash `H` (today `stateHashI`). `decode` reads
the core cells; `view` reads the blob handle (range-checked limbs, `Ledger.BlobStateFor`'s layout
rule). The consumer (the next chunk's switch) reads `d[0]` by `ofComponents_read`. -/
def rel (Cells : TypeMap) [ProvableType Cells] (H : CutHashI) (hH : H.InStatement) (R : Recipe)
    (decode : Cells (F P) → CutCore) (view : Cells (F P) → PartView 0 1) :
    StateRelR CutState :=
  StateRelR.ofParts Cells H hH (fun x => absOf R (decode x)) view split

/-- A read of the one canonical blob gives the actual old mask or a statement collision. -/
theorem rel_read (Cells : TypeMap) [ProvableType Cells] (H : CutHashI) (hH : H.InStatement)
    (R : Recipe) (decode : Cells (F P) → CutCore) (view : Cells (F P) → PartView 0 1)
    (x : Cells (F P)) (s : CutState) (v : CanonArr)
    (hs : (rel Cells H hH R decode view).Rel x s)
    (hv : (view x).handle 0 = Batch.MaskCarry.d0Blob.handle H v) :
    v = d0Of s ∨ HashCollision := by
  exact Batch.MaskCarry.d0_read H hH (hv.symm.trans (hs.2.2 0))

end FlashVerify.Lane.Prox.K12Boundary
