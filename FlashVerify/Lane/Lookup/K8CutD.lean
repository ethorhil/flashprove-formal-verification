import FlashVerify.Lane.Batch.K10DoorOrder
import FlashVerify.Lane.Batch.K10RowVals
import FlashVerify.Lane.Lookup.K3Log

/-!
# K8-C: chunk C's exit cut into chunk D (the two producer duties)

Chunk C (the door chunk: K1, K3b, K9's θ and claims with the K8 matrix recomputed, `settle`)
cuts into chunk D (K10's closing). Batch's chunk D reads its entry through
`K10RowVals.relRV CC absCore n Q ft K` (lane/batch dd0b31a, read-only here): the old chunk-D
relation (4.4's `FirstBlockRel` and the phase cell) plus

* the **shape view** `ShapeCells n` (36 + 17 n cells), read at phase 0 as `shapeV (recOf s)`
  (`K10CoreView.entry_of_view`'s premise `hv`), and
* the **run-row handle** `RowHandle` (8 cells), read at phase 0 as `rowHandleV K s`
  (`K10RowVals.entry_of_rowsV`'s premise `hh`).

This file lays those cells and discharges both premises from what C knows at its exit.

**The cut** (`layCut`): `((((core, handle), view), rest), phase)` from C's old exit cells
`((core, rest), phase)`. `exit_rel`: the old relation, `hv` and `hh` give `relRV`.
`cut_size`: `size CC + 65 + 17 n`; `cut_extra`: 44 + 17 n cells over the old chunk-D cut.

**The handle: the constant route (lead decision), proved.** `rowHandleV K s` is the cut hash of
`1 :: bits` where `bits` are the run-row tensors' pair bits (one per dense variable). If the run
rows at the frame's group are in order (`DoorOrder s`: upstream's `OrderRow`, each dense variable
named once and with the pair (1, 1)), every bit is 1 (`bitsS_true`), so under `Gate K s`
`rowHandleV K s = rowConst K` (**`rowHandleV_const`**). C then writes the constant: **0
compressions, 0 local cells, 0 constraints** (`constC`, `const_length`).
* `K10RowRead.WF s` alone does **not** give this: it bounds the stream's numbers, counts one bit per
  dense variable and asks `FoldFree`, but says nothing about the bits' values.
* `DoorOrder` is exactly the order part of chunk D's own entry check `closeOrdB`
  (`doorOrder_of_closeOrdB`), and upstream proves it at every state reached in front of a closing,
  whoever plays (`Johnson.AtFull.Shape.closeInOrdB_at_closing`, under the head `P5J.AtMgA`;
  `closeInOrdB` is `DoorOrder` as a Bool test). So it is a fact of the verifier's reached states,
  not an honest-prover assumption, but we may not use `AtMgA`.
* **13 Nov (lead): order is no longer a C exit premise** (`DoorExit` has no `order`). What the
  constant handle needs is only `DoorBits s` (every pair bit 1; `rowHandleV_of_bits`), and
  `bits_of_const` shows no weaker C-side duty exists. `exit_const`/`exit_copy` take `hb : DoorBits s`
  as an open premise. D-side forms: `bits_of_closeOrdB`, `rowHandleV_of_closeOrdB`,
  `kOk_of_closeOrdB`. D's own `closeOrdB` is read through this handle, so it cannot discharge `hb`
  (circular); the routes that can are in `docs/lane-notes/K8-C-door.md` §1.
* `ConstOk H K kc`: the 8 constant cells spell `H`'s digest of `1 :: 1…1`; a build-time equation on
  the plan constant `K` (with `H = stateHashI` it is `absHandle kc = rowConst K`), shared with chunk
  D's comparison against the same constant.
* Fallback (`handle_of_hash`, any `K3Log.HandleGadget`): hash value cells `v` with
  `v.toList = valCells s`. It needs C to hold the pair bits, which C has no way to know without
  reading the run rows; under `DoorOrder` they are the constant anyway. Cost if ever used:
  `⌈8 (nb K + 1 + 2) / 128⌉` compressions (the `CutHash` circuit's blocks).

**The view.** `shapeV (recOf s)` reads the record's frame and the statement's shape (no prover
value). Two ways to write it, both 0 local cells:
* **plan constant** (`exit_const`): the link's view `V` laid as constants (`cellsOfView n V`,
  `absShape_cellsOfView` under `ViewFits n V`: `n` members and tables, every number below `P`,
  decidable on the constant); the hypothesis is `shapeV (recOf s) = V` (`DoorExit.view`), the
  plan law at the door (the statement shape at entry is the plan's: same family as `Gate K s`).
* **copied** (`exit_copy`): C's own door cells `w` with `absShape w = shapeV (recOf s)`.
`absShape_cellsOfView` is also the honest prover's side: `cellsOfView n (shapeV r)` read at the door
record `r` reads back as `shapeV r` whenever it fits.

**Not here** (named hypotheses, `DoorExit`): C's normal exit (`old`, from C's chunk kind, which
needs K8-7's equation circuit), the plan laws `view` and `gate`; beside `DoorExit`, the bits `hb : DoorBits s`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Lookup.K8CutD

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Narrow (Word)
open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Batch
open FlashVerify.Lane.Batch.K10Cells (ShapeV MemV TabV ShapeCells absShape absMem absTab shapeV)
open FlashVerify.Lane.Batch.K10RowCheck (ItemV itemsOf rowV tenV formItems)
open FlashVerify.Lane.Batch.K10RowVals (bitsI bitsS Gate nb rowHandleV rowConst rowBytesV valCells
  RowK nb_eq)
open FlashVerify.Lane.Batch.K10RowRead (itemsS b2n)
open FlashVerify.Lane.Batch.K10DoorOrder (DoorOrder bits_tenV bits_place bits_run row_bits bitsS_true
  bitsS_ones rowHandleV_const doorOrder_of_closeOrdB)
open Air.Flat

/-! ## 1. The handle: every pair bit is 1 at an in-order door -/

/-- **Every run-row pair bit at the door is 1** (`DoorBits`). This, beside `Gate K s`, is all the
constant handle needs (`rowHandleV_of_bits`), and with the gate it is exactly the handle law
(`bits_of_const`). It is weaker than `DoorOrder` (`doorBits_of_order`): no `Nodup`, no lengths. -/
def DoorBits (s : S) : Prop := ∀ b ∈ bitsS s, b = true

theorem doorBits_of_order {s : S} (ho : DoorOrder s) : DoorBits s := bitsS_true ho

/-- Under the gate, all-one bits are `nb K` ones. -/
theorem bitsS_ones_of_bits {K : RowK} {s : S} (hg : Gate K s) (hb : DoorBits s) :
    bitsS s = List.replicate (nb K) true :=
  List.eq_replicate_iff.2 ⟨(nb_eq hg).symm, hb⟩

/-- **The handle law from the bits**: where the skeleton is `K` and every pair bit is 1, the
state's run-row handle is `rowConst K` (the digest of `1 :: 1…1`). -/
theorem rowHandleV_of_bits {K : RowK} {s : S} (hg : Gate K s) (hb : DoorBits s) :
    rowHandleV K s = rowConst K := by
  unfold rowHandleV rowBytesV rowConst
  rw [if_pos hg]
  unfold valCells
  have h1 : ((b2n true : ℕ) : F P) = 1 := by simp [b2n]
  rw [bitsS_ones_of_bits hg hb, List.map_replicate, h1]

/-- **The handle law is exactly gate and bits** (converse of `rowHandleV_of_bits`): a run-row handle
equal to the reader's constant means the skeleton is `K` and every pair bit is 1, or there is a
collision. So the constant route's C-side duty can be no weaker than `Gate K s ∧ DoorBits s`. -/
theorem bits_of_const {K : RowK} {s : S} (h : rowHandleV K s = rowConst K) :
    (Gate K s ∧ DoorBits s) ∨ HashCollision := by
  rcases K10RowVals.gate_of_const h.symm with ⟨hg, hb⟩ | hc
  · exact Or.inl ⟨hg, fun b hm => by rw [hb] at hm; exact List.eq_of_mem_replicate hm⟩
  · exact Or.inr hc

/-! ### D-side forms of the order lemmas (lead decision 13 Nov: order is not a C exit premise)

Each takes chunk D's own check `closeOrdB s = true` (class (a), D's circuit: `K10Chunk.BeforeD.ord`,
proved in `K10ChunkSound.stepS` by `K10Wire.ord_of_items`) in place of `DoorOrder s`. **Caveat**
(`docs/lane-notes/K8-C-door.md` §1): in today's chunk D, `ord_of_items` reads the run rows through
the cut's handle conjunct (`runRowsRead` ← `read_at_cut` ← `relRV`'s `hh`), so D's `closeOrdB`
cannot in turn discharge C's handle duty; these lemmas are for D's own use. -/

/-- D-side: D's order check gives all-one bits. -/
theorem bits_of_closeOrdB {s : S} (h : ProofFile.Honest.K10.YesFree.closeOrdB s = true) :
    DoorBits s :=
  doorBits_of_order (doorOrder_of_closeOrdB h)

/-- D-side `rowHandleV_const`: under the gate, D's order check makes the handle the constant. -/
theorem rowHandleV_of_closeOrdB {K : RowK} {s : S} (hg : Gate K s)
    (h : ProofFile.Honest.K10.YesFree.closeOrdB s = true) : rowHandleV K s = rowConst K :=
  rowHandleV_of_bits hg (bits_of_closeOrdB h)

/-! ### The bits from the forms' order alone (fallback route, 13 Nov)

The real-value handle does not fit chunk C (`docs/lane-notes/K8-C-door.md` §0: C holds only the
bits of the door tensors it writes itself; the carried door tensors' bits sit in earlier links'
Δ blobs, ~1.4k compressions per earlier link to reopen). Upstream puts every dense-variable tensor
of the run rows into a **form**: the door tensors (`laidTensor`, `ReqRows.lean:174`) into the door
row's forms, carried on in the carried row's form; generator-row terms (`switchOnBox`) and
sample-row terms (`Tensor.eq`) have no dense variable. So `DoorBits` needs the forms in order
(4.4's `OrderAll`, through `formAt`) and the terms dense-free (`TermsFree`), not term order. -/

/-- The run rows' forms are in order (the forms half of `DoorOrder`). -/
def FormsOrder (s : S) : Prop :=
  ∀ G, s.st.groups[(K9.recOf s).frame.group]? = some G →
    ∀ row ∈ (OnBytes.Slice.runRows s.st G).toList, ∀ f ∈ row.forms.toList,
      OnBytes.Slice.ProxRun.OrderForm f.c

/-- The run rows' terms have no dense variable. -/
def TermsFree (s : S) : Prop :=
  ∀ G, s.st.groups[(K9.recOf s).frame.group]? = some G →
    ∀ row ∈ (OnBytes.Slice.runRows s.st G).toList, ∀ t ∈ row.terms.toList, t.v.denseVars = []

/-- A tensor without dense variables has no pair bit. -/
theorem bits_free {v : OnBytes.Tensor} (h : v.denseVars = []) :
    ∀ b ∈ bitsI (.ten (tenV v)), b = true := by
  intro b hb
  change b ∈ v.denseVars.map (fun d => v.pairs[d]? == some (OnBytes.oneE, OnBytes.oneE)) at hb
  rw [h, List.map_nil] at hb
  exact absurd hb List.not_mem_nil

/-- **A row's bits** from its terms' bits and its forms' order. -/
theorem row_bits_gen {row : OnBytes.Row}
    (ht : ∀ t ∈ row.terms.toList, ∀ b ∈ bitsI (.ten (tenV t.v)), b = true)
    (hf : ∀ f ∈ row.forms.toList, OnBytes.Slice.ProxRun.OrderForm f.c) :
    ∀ it ∈ itemsOf (rowV row), ∀ b ∈ bitsI it, b = true := by
  intro it hit b hb
  unfold itemsOf at hit
  rcases List.mem_append.1 hit with h1 | h4
  · rcases List.mem_append.1 h1 with h2 | h3
    · rcases List.mem_append.1 h2 with h21 | h22
      · obtain ⟨t, ht1, hit'⟩ := List.mem_flatMap.1 h21
        have ht' : t ∈ row.terms.toList.map
            (fun t => (⟨t.oracle, K10RowIn.partN t.part, tenV t.v⟩ : K10RowCheck.TermV)) := ht1
        obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht'
        rcases List.mem_cons.1 hit' with rfl | hit''
        · rw [bits_place] at hb
          exact absurd hb List.not_mem_nil
        · rw [List.mem_singleton.1 hit''] at hb
          exact ht t0 ht0 b hb
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h22
        rw [bits_place] at hb
        exact absurd hb List.not_mem_nil
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 h3
      rw [bits_run] at hb
      exact absurd hb List.not_mem_nil
  · obtain ⟨f, hf1, hit'⟩ := List.mem_flatMap.1 h4
    have hf' : f ∈ row.forms.toList.map
        (fun f => (⟨f.oracle, f.c.tensors.map tenV, f.c.entries.map (·.1)⟩ : K10RowCheck.FormV)) :=
      hf1
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf'
    unfold formItems at hit'
    rcases List.mem_cons.1 hit' with rfl | hit''
    · rw [bits_place] at hb
      exact absurd hb List.not_mem_nil
    rcases List.mem_append.1 hit'' with h5 | h6
    · obtain ⟨t, ht2, hit3⟩ := List.mem_flatMap.1 h5
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht2
      rcases List.mem_cons.1 hit3 with rfl | hit4
      · rw [bits_place] at hb
        exact absurd hb List.not_mem_nil
      · rw [List.mem_singleton.1 hit4] at hb
        exact bits_tenV (hf f0 hf0 v hv) b hb
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h6
      rw [bits_place] at hb
      exact absurd hb List.not_mem_nil

/-- **`DoorBits` from the forms' order and dense-free terms** (no term order). -/
theorem doorBits_of_forms {s : S} (hf : FormsOrder s) (ht : TermsFree s) : DoorBits s := by
  intro b hb
  unfold bitsS itemsS at hb
  cases hG : s.st.groups[(K9.recOf s).frame.group]? with
  | none =>
    simp only [hG] at hb
    simp at hb
  | some G =>
    simp only [hG] at hb
    obtain ⟨it, hit, hbi⟩ := List.mem_flatMap.1 hb
    obtain ⟨row, hrow, hit'⟩ := List.mem_flatMap.1 hit
    exact row_bits_gen (fun t h => bits_free (ht G hG row hrow t h)) (hf G hG row hrow) it hit' b hbi

/-- The handle law on the fallback route: gate, forms in order, terms dense-free. -/
theorem rowHandleV_of_forms {K : RowK} {s : S} (hg : Gate K s) (hf : FormsOrder s)
    (ht : TermsFree s) : rowHandleV K s = rowConst K :=
  rowHandleV_of_bits hg (doorBits_of_forms hf ht)

/-! ## 1b. Batch's `KOk` and the plan constant `K`

`KOk K` (every skeleton tensor names its dense variables once) needs **no decide**: it holds for
the skeleton of any in-order door (`kOk_of_gate`). `K.items` is a function of the plan's row makes
(`itemsK`, upstream `runRowsS` on `formsOf`; `items_gate`); `gate_of_plan` reduces `Gate` to the
plan laws `formsOf s.st = Fp` (the door statement's row makes are the plan's) and
`foldK s = fold`. Computing `Fp` for chain 1 and proving those laws is open (see the K8-C note). -/

/-- A tensor item of a row in order comes from a tensor in order. -/
theorem row_tens {row : OnBytes.Row} (h : OnBytes.Slice.ProxRun.OrderRow row) :
    ∀ it ∈ itemsOf (rowV row), ∀ t, it = .ten t → ∃ v : OnBytes.Tensor, t = tenV v ∧ v.InOrder := by
  intro it hit t' het
  subst het
  unfold itemsOf at hit
  rcases List.mem_append.1 hit with h1 | h4
  · rcases List.mem_append.1 h1 with h2 | h3
    · rcases List.mem_append.1 h2 with h21 | h22
      · obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.1 h21
        have ht' : t ∈ row.terms.toList.map
            (fun t => (⟨t.oracle, K10RowIn.partN t.part, tenV t.v⟩ : K10RowCheck.TermV)) := ht
        obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht'
        rcases List.mem_cons.1 hit' with he | hit''
        · cases he
        · cases List.mem_singleton.1 hit''
          exact ⟨t0.v, rfl, h.1 t0 ht0⟩
      · obtain ⟨u, -, he⟩ := List.mem_map.1 h22
        cases he
    · obtain ⟨w, -, he⟩ := List.mem_map.1 h3
      cases he
  · obtain ⟨f, hf, hit'⟩ := List.mem_flatMap.1 h4
    have hf' : f ∈ row.forms.toList.map
        (fun f => (⟨f.oracle, f.c.tensors.map tenV, f.c.entries.map (·.1)⟩ : K10RowCheck.FormV)) :=
      hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf'
    unfold formItems at hit'
    rcases List.mem_cons.1 hit' with he | hit''
    · cases he
    rcases List.mem_append.1 hit'' with h5 | h6
    · obtain ⟨t, ht, hit3⟩ := List.mem_flatMap.1 h5
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      rcases List.mem_cons.1 hit3 with he | hit4
      · cases he
      · cases List.mem_singleton.1 hit4
        exact ⟨v, rfl, h.2 f0 hf0 v hv⟩
    · obtain ⟨e, -, he⟩ := List.mem_map.1 h6
      cases he

/-- **Batch's `KOk` with no decide**: the skeleton of an in-order door names each tensor's dense
variables once. So `KOk K` holds for the plan constant `K` as soon as one reached door has
skeleton `K`. -/
theorem kOk_of_gate {K : RowK} {s : S} (hg : Gate K s) (ho : DoorOrder s) : K10RowVals.KOk K := by
  intro t ht
  rw [← hg.1] at ht
  obtain ⟨it, hit, hsk⟩ := List.mem_map.1 ht
  unfold itemsS at hit
  cases hG : s.st.groups[(K9.recOf s).frame.group]? with
  | none =>
    simp only [hG] at hit
    simp at hit
  | some G =>
    simp only [hG] at hit
    obtain ⟨row, hrow, hit'⟩ := List.mem_flatMap.1 hit
    cases it with
    | place o p vars i => cases hsk
    | run w => cases hsk
    | ten t0 =>
      obtain ⟨v, rfl, hv⟩ := row_tens (ho G hG row hrow) _ hit' t0 rfl
      cases hsk
      exact hv.1

/-- The run-row skeleton from the plan's row makes `Fp`, the frame's group `g` and its members. -/
def itemsK (Fp : First.Shape.FormsSh) (g : ℕ) (ms : List ℕ) : List ItemV :=
  K10RowVals.itemsSk (First.Shape.runRowsS Fp g ms)

/-- The door's skeleton is `itemsK` of its own row makes (Batch's `skel_of_forms`). -/
theorem items_gate {s : S} {G : OnBytes.Group}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G) :
    (itemsS s).map K10RowVals.skelI =
      itemsK (First.Shape.formsOf s.st) (K9.recOf s).frame.group G.members.toList :=
  K10RowVals.skel_of_forms s hG

/-- **`Gate` from the plan laws**: if the door statement's row makes are the plan's `Fp`, the
frame's group is `g` with members `ms`, and the fold recipe is `fold`, then the door's skeleton is
`⟨itemsK Fp g ms, fold⟩`. -/
theorem gate_of_plan {s : S} {G : OnBytes.Group} {Fp : First.Shape.FormsSh} {g : ℕ}
    {ms : List ℕ} {fold : K10Vals.Tests}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G) (hF : First.Shape.formsOf s.st = Fp)
    (hg : (K9.recOf s).frame.group = g) (hm : G.members.toList = ms)
    (hfold : K10RowVals.foldK s = fold) : Gate ⟨itemsK Fp g ms, fold⟩ s :=
  ⟨by rw [items_gate hG, hF, hg, hm], hfold⟩

/-- D-side `kOk_of_gate`: under the gate, D's order check gives `KOk K`. (D's `stepS` needs `KOk K`
before it derives `closeOrdB`, so D takes `KOk K` from a decide on the plan constant, not from
this.) -/
theorem kOk_of_closeOrdB {K : RowK} {s : S} (hg : Gate K s)
    (h : ProofFile.Honest.K10.YesFree.closeOrdB s = true) : K10RowVals.KOk K :=
  kOk_of_gate hg (doorOrder_of_closeOrdB h)

/-! ## 2. The fallback: hash the value cells (not used under `DoorOrder`) -/

/-- **Fallback**: a blob-handle gadget for `stateHashI` over the value cells `valCells s` writes
`rowHandleV K s` (where `Gate K s`). C would need to hold the pair bits to use it. -/
theorem handle_of_hash {m : ℕ} (G : K3Log.HandleGadget stateHashI m) {K : RowK} {s : S}
    (v : Vector (F P) m) (d : Vector (Word (F P)) 4) (data : ProverData (F P))
    (hs : G.circuit.Spec v d data) (hg : Gate K s) (hv : v.toList = valCells s) :
    K10RowCut.absHandle ⟨d⟩ = rowHandleV K s := by
  have h := G.sound v d data hs
  change K3Log.wordsOf d = _
  rw [h, hv]
  unfold rowHandleV rowBytesV
  rw [if_pos hg]
  rfl

/-! ## 3. Constant cells: the gadget -/

section Gadget
variable {M : TypeMap} [ProvableType M]

/-- Lay constant cells (no witness, no constraint). -/
def constMain (c : M (F P)) (_ : Var unit (F P)) : Circuit (F P) (Var M (F P)) :=
  pure (ProvableType.const c)

instance constElaborated (c : M (F P)) : ElaboratedCircuit (F P) unit M (constMain c) where
  localLength _ := 0

theorem const_soundness (c : M (F P)) :
    GeneralFormalCircuit.Soundness (F P) (constMain c) (fun _ _ => True)
      (fun _ o _ => o = c) := by
  circuit_proof_start [constMain]

theorem const_completeness (c : M (F P)) :
    GeneralFormalCircuit.Completeness (F P) (constMain c) (fun _ _ _ => True)
      (fun _ o _ => o = c) := by
  circuit_proof_start [constMain]

/-- **The constant-cells gadget**: its output is `c`. -/
def constC (c : M (F P)) : GeneralFormalCircuit (F P) unit M where
  main := constMain c
  elaborated := constElaborated c
  Spec _ o _ := o = c
  ProverSpec _ o _ := o = c
  soundness := const_soundness c
  completeness := const_completeness c

/-- **0 local cells** (and no constraint). -/
theorem const_length (c : M (F P)) (i : Var unit (F P)) : (constC c).localLength i = 0 := rfl

end Gadget

/-- The build-time side condition on the handle constant: the 8 cells spell `H`'s digest of
`1 :: 1…1` (`nb K` ones). At `stateHashI` this is `absHandle kc = rowConst K`. -/
def ConstOk (H : CutHashI) (K : RowK) (kc : K10RowCut.RowHandle (F P)) : Prop :=
  K10RowCut.absHandle kc =
    H.hash (Ledger.cellListBytes ((1 : F P) :: List.replicate (nb K) (1 : F P)))

theorem constOk_state {K : RowK} {kc : K10RowCut.RowHandle (F P)} (h : ConstOk stateHashI K kc) :
    K10RowCut.absHandle kc = rowConst K := h

/-! ## 4. The view as constant cells -/

/-- A number as a cell. -/
def nc (k : ℕ) : F P := (k : F P)

theorem val_nc {k : ℕ} (h : k < P) : (nc k).val = k := ZMod.val_cast_of_lt h

def memZ : MemV := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def tabZ : TabV := ⟨0, 0, 0, 0, 0, 0⟩

/-- Member `i` of the view (`memZ` past the end). -/
def memAt (V : ShapeV) (i : ℕ) : MemV := V.mems.getD i memZ
/-- Table `i` of the view (`tabZ` past the end). -/
def tabAt (V : ShapeV) (i : ℕ) : TabV := V.tabs.getD i tabZ

/-- **The view laid as cells** (each number cast to a cell). -/
def cellsOfView (n : ℕ) (V : ShapeV) : ShapeCells n (F P) where
  fr := ⟨nc V.owedNone, nc V.next, nc V.linkThere, nc V.moment, nc V.reqMom, nc V.gqThere,
    nc V.gk, nc V.gh, nc V.maskThere, nc V.m, nc V.code, nc V.maskCode⟩
  st := ⟨nc V.grpThere, nc V.inRun, nc V.nOrc, nc V.runCount, nc V.lk, nc V.lh, nc V.cThere,
    nc V.cLogN, nc V.zkThere, nc V.zkLogN, nc V.zkEll, nc V.nMem, nc V.keptSize, nc V.mfSize,
    nc V.kfSize⟩
  mems := ⟨Vector.ofFn fun i => nc (memAt V i).id, Vector.ofFn fun i => nc (memAt V i).there,
    Vector.ofFn fun i => nc (memAt V i).mainRows, Vector.ofFn fun i => nc (memAt V i).maskRows,
    Vector.ofFn fun i => nc (memAt V i).code, Vector.ofFn fun i => nc (memAt V i).maskCode,
    Vector.ofFn fun i => nc (memAt V i).kept, Vector.ofFn fun i => nc (memAt V i).mfThere,
    Vector.ofFn fun i => nc (memAt V i).mf, Vector.ofFn fun i => nc (memAt V i).kfThere,
    Vector.ofFn fun i => nc (memAt V i).kf⟩
  ms := ⟨nc V.mThere, nc V.mMain, nc V.mMask, nc V.mMaskCode, nc V.mAnswers, nc V.mSampled,
    nc V.mSpent⟩
  tb := ⟨Vector.ofFn fun i => nc (tabAt V i).hasMain, Vector.ofFn fun i => nc (tabAt V i).hasMask,
    Vector.ofFn fun i => nc (tabAt V i).tbMain, Vector.ofFn fun i => nc (tabAt V i).tbMask,
    Vector.ofFn fun i => nc (tabAt V i).pwMain, Vector.ofFn fun i => nc (tabAt V i).pwMask,
    nc V.gCode, nc V.gMaskCode⟩

def memNats (m : MemV) : List ℕ :=
  [m.id, m.there, m.mainRows, m.maskRows, m.code, m.maskCode, m.kept, m.mfThere, m.mf, m.kfThere,
    m.kf]

def tabNats (t : TabV) : List ℕ := [t.hasMain, t.hasMask, t.tbMain, t.tbMask, t.pwMain, t.pwMask]

def scalarNats (V : ShapeV) : List ℕ :=
  [V.owedNone, V.next, V.linkThere, V.moment, V.reqMom, V.gqThere, V.gk, V.gh, V.maskThere, V.m,
    V.code, V.maskCode, V.grpThere, V.inRun, V.nOrc, V.runCount, V.lk, V.lh, V.cThere, V.cLogN,
    V.zkThere, V.zkLogN, V.zkEll, V.nMem, V.keptSize, V.mfSize, V.kfSize, V.mThere, V.mMain,
    V.mMask, V.mMaskCode, V.mAnswers, V.mSampled, V.mSpent, V.gCode, V.gMaskCode]

/-- **The view fits `n` member cells**: `n` members and tables, every number below `P`
(decidable on a constant view). -/
structure ViewFits (n : ℕ) (V : ShapeV) : Prop where
  mems : V.mems.length = n
  tabs : V.tabs.length = n
  scalars : ∀ k ∈ scalarNats V, k < P
  memSmall : ∀ m ∈ V.mems, ∀ k ∈ memNats m, k < P
  tabSmall : ∀ t ∈ V.tabs, ∀ k ∈ tabNats t, k < P

theorem absMem_cells {n : ℕ} {V : ShapeV} (h : ViewFits n V) (i : Fin n) :
    absMem (cellsOfView n V).mems i = memAt V i.val := by
  have hi : i.val < V.mems.length := h.mems ▸ i.isLt
  have hb : ∀ k ∈ memNats (memAt V i.val), k < P := by
    have hat : memAt V i.val = V.mems[i.val] := by
      unfold memAt
      rw [List.getD_eq_getElem _ _ hi]
    rw [hat]
    exact h.memSmall _ (List.getElem_mem hi)
  simp only [absMem, cellsOfView, Fin.getElem_fin, Vector.getElem_ofFn]
  generalize memAt V i.val = m at hb ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := m
  simp only [memNats, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb
  simp only [val_nc b1, val_nc b2, val_nc b3, val_nc b4, val_nc b5, val_nc b6, val_nc b7,
    val_nc b8, val_nc b9, val_nc b10, val_nc b11]

theorem absTab_cells {n : ℕ} {V : ShapeV} (h : ViewFits n V) (i : Fin n) :
    absTab (cellsOfView n V).tb i = tabAt V i.val := by
  have hi : i.val < V.tabs.length := h.tabs ▸ i.isLt
  have hb : ∀ k ∈ tabNats (tabAt V i.val), k < P := by
    have hat : tabAt V i.val = V.tabs[i.val] := by
      unfold tabAt
      rw [List.getD_eq_getElem _ _ hi]
    rw [hat]
    exact h.tabSmall _ (List.getElem_mem hi)
  simp only [absTab, cellsOfView, Fin.getElem_fin, Vector.getElem_ofFn]
  generalize tabAt V i.val = t at hb ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := t
  simp only [tabNats, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hb
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  simp only [val_nc b1, val_nc b2, val_nc b3, val_nc b4, val_nc b5, val_nc b6]

theorem mems_cells {n : ℕ} {V : ShapeV} (h : ViewFits n V) :
    (List.finRange n).map (absMem (cellsOfView n V).mems) = V.mems := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, h.mems]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_finRange, absMem_cells h]
    unfold memAt
    show V.mems.getD i memZ = _
    rw [List.getD_eq_getElem _ _ h2]

theorem tabs_cells {n : ℕ} {V : ShapeV} (h : ViewFits n V) :
    (List.finRange n).map (absTab (cellsOfView n V).tb) = V.tabs := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, h.tabs]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_finRange, absTab_cells h]
    unfold tabAt
    show V.tabs.getD i tabZ = _
    rw [List.getD_eq_getElem _ _ h2]

/-- **The constant view cells read as the view.** -/
theorem absShape_cellsOfView {n : ℕ} {V : ShapeV} (h : ViewFits n V) :
    absShape (cellsOfView n V) = V := by
  have e : ∀ k, k ∈ scalarNats V → (nc k).val = k := fun k hk => val_nc (h.scalars k hk)
  unfold absShape
  rw [mems_cells h, tabs_cells h]
  simp (disch := simp [scalarNats]) only [cellsOfView, e]

/-! ## 5. The exit cut -/

section Cut
variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → Serial.FirstCore) (n : ℕ)
  (Q : First.Close.Par) (ft : ℕ) (K : RowK)

/-- C's old exit cells: its core, the 20-cell rest handle, the phase cell. -/
abbrev OldCells : TypeMap := ProvablePair (ProvablePair CC Serial.RestCut) field

/-- Chunk D's entry cells (`relRV`'s). -/
abbrev CutCells : TypeMap :=
  ProvablePair (ProvablePair (K10CoreView.CoreCells (K10RowCut.CoreH CC) n) Serial.RestCut) field

/-- **The cut laid**: C's core, the run-row handle, the shape view, C's rest handle, the phase. A
pure rearrangement (also on expressions): no local cell. -/
def layCut {T : Type} (o : OldCells CC T) (v : ShapeCells n T) (hd : K10RowCut.RowHandle T) :
    CutCells CC n T :=
  ((((o.1.1, hd), v), o.1.2), o.2)

omit [ProvableType CC] in
theorem view_layCut {o : OldCells CC (F P)} {v : ShapeCells n (F P)}
    {hd : K10RowCut.RowHandle (F P)} :
    K10CoreView.viewCells (K10RowCut.CoreH CC) n (layCut CC n o v hd) = v := rfl

omit [ProvableType CC] in
theorem handle_layCut {o : OldCells CC (F P)} {v : ShapeCells n (F P)}
    {hd : K10RowCut.RowHandle (F P)} : K10RowCut.handleCells CC n (layCut CC n o v hd) = hd := rfl

omit [ProvableType CC] in
theorem phase_layCut {o : OldCells CC (F P)} {v : ShapeCells n (F P)}
    {hd : K10RowCut.RowHandle (F P)} : (layCut CC n o v hd).2 = o.2 := rfl

/-- The old relation does not see the handle cells (`absCoreH` reads past them). -/
theorem old_handle (o : OldCells CC (F P)) (hd : K10RowCut.RowHandle (F P)) {s : S} :
    (K10Chunk.relD Q ft (K10RowCut.CoreH CC) (K10RowCut.absCoreH CC absCore)).Rel
        (((o.1.1, hd), o.1.2), o.2) s ↔ (K10Chunk.relD Q ft CC absCore).Rel o s := Iff.rfl

/-- **Both duties at once**: C's old exit, the view premise `hv` and the handle premise `hh` give
chunk D's entry relation `relRV` on the laid cut (`entry_of_view`, then `entry_of_rowsV`). -/
theorem exit_rel {o : OldCells CC (F P)} {v : ShapeCells n (F P)}
    {hd : K10RowCut.RowHandle (F P)} {s : S}
    (hold : (K10Chunk.relD Q ft CC absCore).Rel o s)
    (hv : absShape v = shapeV (K9.recOf s))
    (hh : K10RowCut.absHandle hd = rowHandleV K s) :
    (K10RowVals.relRV CC absCore n Q ft K).Rel (layCut CC n o v hd) s :=
  K10RowVals.entry_of_rowsV CC absCore n Q ft K
    (K10CoreView.entry_of_view (K10RowCut.CoreH CC) (K10RowCut.absCoreH CC absCore) n Q ft
      ((old_handle CC absCore Q ft o hd).2 hold) hv) hh

/-- **What chunk C knows at its exit** (named hypotheses, established elsewhere):
* `old`: C's normal exit, the old chunk-D relation (4.4's `FirstBlockRel` and the phase cell);
  C's chunk kind owes it (K8-7's equation circuit and the door rows);
* `view`: the record's shape view is the link's plan view `V` (plan law at the door);
* `gate`: the run-row skeleton is the plan's `K` (Batch's open plan law, K10-rowvals note 6).
The order invariant is no longer a field (lead decision 13 Nov). The constant handle still needs
`DoorBits s` (`bits_of_const`: no weaker C-side duty exists); `exit_const`/`exit_copy` take it as a
separate premise `hb`, open (`docs/lane-notes/K8-C-door.md` §1). -/
structure DoorExit (V : ShapeV) (o : OldCells CC (F P)) (s : S) : Prop where
  old : (K10Chunk.relD Q ft CC absCore).Rel o s
  view : shapeV (K9.recOf s) = V
  gate : Gate K s

/-- **The constant route for both duties**: the view and the handle laid as constants by
`constC` (0 local cells, 0 constraints, 0 compressions). Discharges `entry_of_view`'s and
`entry_of_rowsV`'s premises from C's door state. -/
theorem exit_const {V : ShapeV} {o : OldCells CC (F P)} {s : S}
    {kc : K10RowCut.RowHandle (F P)} (hD : DoorExit CC absCore Q ft K V o s) (hb : DoorBits s)
    (hfit : ViewFits n V) (hk : ConstOk stateHashI K kc)
    {v : ShapeCells n (F P)} {hd : K10RowCut.RowHandle (F P)} {u1 u2 : unit (F P)}
    {d1 d2 : ProverData (F P)}
    (hvC : (constC (cellsOfView n V)).Spec u1 v d1) (hhC : (constC kc).Spec u2 hd d2) :
    (K10RowVals.relRV CC absCore n Q ft K).Rel (layCut CC n o v hd) s := by
  have hv : v = cellsOfView n V := hvC
  have hh : hd = kc := hhC
  subst hv hh
  refine exit_rel CC absCore n Q ft K hD.old ?_ ?_
  · rw [absShape_cellsOfView hfit, hD.view]
  · rw [constOk_state hk, rowHandleV_of_bits hD.gate hb]

/-- **The copy route for the view**: C's own door cells `w` reading the record's view, the handle
constant as before. -/
theorem exit_copy {o : OldCells CC (F P)} {w : ShapeCells n (F P)} {s : S}
    {kc hd : K10RowCut.RowHandle (F P)} {u : unit (F P)} {d : ProverData (F P)}
    (hold : (K10Chunk.relD Q ft CC absCore).Rel o s)
    (hw : absShape w = shapeV (K9.recOf s)) (hg : Gate K s) (hb : DoorBits s)
    (hk : ConstOk stateHashI K kc) (hhC : (constC kc).Spec u hd d) :
    (K10RowVals.relRV CC absCore n Q ft K).Rel (layCut CC n o w hd) s := by
  have hh : hd = kc := hhC
  subst hh
  exact exit_rel CC absCore n Q ft K hold hw (by rw [constOk_state hk, rowHandleV_of_bits hg hb])

/-- **The cut's width**: `size CC + 65 + 17 n` cells. -/
theorem cut_size : ProvableType.size (K10RowVals.relRV CC absCore n Q ft K).Cells =
    ProvableType.size CC + 65 + 17 * n :=
  K10RowVals.relRV_size CC absCore n Q ft K

/-- **Over C's old exit cut**: 44 + 17 n cells (the view 36 + 17 n, the handle 8). -/
theorem cut_extra : ProvableType.size (K10RowVals.relRV CC absCore n Q ft K).Cells =
    ProvableType.size (K10Chunk.relD Q ft CC absCore).Cells + (44 + 17 * n) := by
  rw [cut_size, K10Chunk.relD_size]
  omega

end Cut

end FlashVerify.Lane.Lookup.K8CutD
