import FlashVerify.Lane.Head.HeadFront
import FlashVerify.Field.E3

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Place 348, half A: link 24's tests behind the adding and `K8.lsTail` (a Head chunk kind)

Design: `docs/lanes/head/frame348-survey.md`, cuts `docs/lanes/head/frame348-cuts.md`. Upstream:
`Link.runBehind` (`Johnson/Desc/Block.lean:441`) at link 24 runs `k9Tests Z 24`
(`Desc/ProofFile/Lot/K9.lean:75`) and then the after runs `[(5,"K8.lsTail"),(5,"K8.tests")]`. Half A
is `k9Tests 24` and `K8.lsTail`; half B (`K8.tests` = `testsP`) is not here. Nothing hashes.

* `BAP n`: the part of the record half A reads and writes: `ls` (the first `n` slot coefficients
  `F.LS`, as field elements), `merge` (`mergeOf`), `hd` (the head is open), `nc` (`F.nClaim`),
  `fd` (`tl.foldDrawn`), `gr` (`tl.groupsRun`), `th` (`tablesHeld`), `lt` (the tail is laid:
  `tl.lsTail = F.LS.extract tl.slotA tl.slotB`). The lens onto `First.S` is in `Behind348Tie.lean`.
* `Pl`: the plan's numbers (`n` = `X.H.nMsg`, `m` the merge slot, `nLin` = `X.H.nLin`).
* `qBA pl`: one roundless position: a ready part gets `lt := true`.
* `slotT`: one slot's test, `toE a = 0 ↔ e = 1` (`e` the plan's 0/1 mark of the merge's slot): a
  witnessed `c` with `a · c = 1 - e` and `e · a = 0`. As Batch's `ZeroTest`/`NonzeroTest`
  (`Lane/Batch/K9Sums.lean`), in one uniform row so the slots loop with `forEach`.
* `step`: `n` slot tests, the merge cells, five `assertZero`s; `kind`, `ensemble`, `chunkSoundR`
  as `HeadFront`.
-/

namespace FlashVerify.Lane.Head.Behind348

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK)
open FlashVerify.Lane.Head.K7Chunk (ver_guar ver_req tables_guar tables_req std_entry_guar
  std_exit_guar)
open FlashVerify.E3 (Ext toE mulExpr adjExpr nrmExpr)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## The part and the plan -/

/-- Half A's part of the record. -/
structure BAP (n : ℕ) where
  ls : Fin n → Cb.Gl.E
  merge : Option ℕ
  hd : Bool
  nc : ℕ
  fd : ℕ
  gr : ℕ
  th : Bool
  lt : Bool

/-- The plan's numbers at the head's segment. -/
structure Pl where
  n : ℕ
  m : Option ℕ
  nLin : ℕ

/-- The numbers fit the field. -/
def Pl.Fits (pl : Pl) : Prop := pl.nLin < P ∧ ∀ k, pl.m = some k → k < P

/-- The step's test on the part: the free-slot test, the merge, the head open, the four counts. -/
def BAP.ready (pl : Pl) (p : BAP pl.n) : Prop :=
  (∀ j : Fin pl.n, (p.ls j = 0 ↔ pl.m = some j.val)) ∧ p.merge = pl.m ∧ p.hd = true ∧
    p.nc = pl.nLin ∧ p.fd = 1 ∧ p.gr = 1 ∧ p.th = true

/-- The part behind the step: the tail is laid. -/
def BAP.front {n : ℕ} (p : BAP n) : BAP n := { p with lt := true }

open Classical in
/-- **The local sequence**: one roundless position. -/
noncomputable def qBA (pl : Pl) : SeqSpec where
  σ := BAP pl.n
  ω _ := Unit
  step k p _ := if k = 0 ∧ p.ready pl then some p.front else none
  len := 1
  inh _ := ⟨()⟩

theorem segment_ready {pl : Pl} {p : BAP pl.n} (h : p.ready pl) :
    (qBA pl).Segment 0 1 p p.front :=
  ⟨fun _ => (), by simp [SeqSpec.runFrom, qBA, h]⟩

/-! ## One slot's test -/

/-- A slot cell and the plan's mark (1 at the merge's slot, else 0). -/
structure SlotIn (F : Type) where
  a : Ext F
  e : F
deriving ProvableStruct

/-- Witness `adj(a)/nrm(a)` (as `E3.invMain`), then `a · c = 1 - e` and `e · a = 0`. -/
def slotMain (i : Var SlotIn (F P)) : Circuit (F P) Unit := do
  let nr : Witgen.FExpr (F P) := .inv (.expr (nrmExpr i.a))
  let c ← witness (⟨.mul (.expr (adjExpr i.a).c0) nr, .mul (.expr (adjExpr i.a).c1) nr,
    .mul (.expr (adjExpr i.a).c2) nr⟩ : Ext (Witgen.FExpr (F P)))
  let p := mulExpr i.a c
  p.c0 === 1 - i.e
  p.c1 === 0
  p.c2 === 0
  i.e * i.a.c0 === 0
  i.e * i.a.c1 === 0
  i.e * i.a.c2 === 0

instance slotElaborated : ElaboratedCircuit (F P) SlotIn unit slotMain := by
  elaborate_circuit

def SlotSpec (i : SlotIn (F P)) : Prop := toE i.a = 0 ↔ i.e = 1

theorem slot_soundness :
    FormalAssertion.Soundness (F P) slotMain (fun _ => True) SlotSpec := by
  circuit_proof_start [slotMain, mulExpr, SlotSpec]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h_holds
  constructor
  · intro hz
    have e0 := congrArg Code.Cubic.c0 hz
    simp only [toE, Code.Cubic.zero_c0] at e0
    have e1 := congrArg Code.Cubic.c1 hz
    simp only [toE, Code.Cubic.zero_c1] at e1
    have e2 := congrArg Code.Cubic.c2 hz
    simp only [toE, Code.Cubic.zero_c2] at e2
    rw [e0, e1, e2] at h0
    have : (1 : F P) - input_e = 0 := by rw [← h0]; ring
    exact (sub_eq_zero.mp this).symm
  · intro he
    rw [he, one_mul] at h3 h4 h5
    apply Code.Cubic.ext
    · simpa [toE] using h3
    · simpa [toE] using h4
    · simpa [toE] using h5

theorem slot_completeness :
    FormalAssertion.Completeness (F P) slotMain (fun i => i.e = 0 ∨ i.e = 1) SlotSpec := by
  circuit_proof_start [slotMain, mulExpr, adjExpr, nrmExpr, SlotSpec]
  obtain ⟨h0, h1, h2⟩ := h_env
  rcases h_assumptions with he | he
  · have hnz : toE ⟨input_a_c0, input_a_c1, input_a_c2⟩ ≠ 0 := by
      intro hz; rw [h_spec.mp hz] at he; exact one_ne_zero he
    set x := toE ⟨input_a_c0, input_a_c1, input_a_c2⟩ with hx
    have hm : x * x⁻¹ = 1 := mul_inv_cancel₀ hnz
    have e0 : (x⁻¹).c0 = env.get i₀ := by
      rw [h0]; show (Code.Cubic.adj x).c0 * (Code.Cubic.nrm x)⁻¹ = _
      simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
    have e1 : (x⁻¹).c1 = env.get (i₀ + 1) := by
      rw [h1]; show (Code.Cubic.adj x).c1 * (Code.Cubic.nrm x)⁻¹ = _
      simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
    have e2 : (x⁻¹).c2 = env.get (i₀ + 1 + 1) := by
      rw [h2]; show (Code.Cubic.adj x).c2 * (Code.Cubic.nrm x)⁻¹ = _
      simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
    have m0 := congrArg Code.Cubic.c0 hm
    have m1 := congrArg Code.Cubic.c1 hm
    have m2 := congrArg Code.Cubic.c2 hm
    simp only [Code.Cubic.mul_c0, Code.Cubic.mul_c1, Code.Cubic.mul_c2, Code.Cubic.one_c0,
      Code.Cubic.one_c1, Code.Cubic.one_c2] at m0 m1 m2
    rw [e0, e1, e2] at m0 m1 m2
    simp only [he, sub_zero, zero_mul, and_true]
    exact ⟨m0, m1, m2⟩
  · have hz := h_spec.mpr he
    have a0 := congrArg Code.Cubic.c0 hz
    have a1 := congrArg Code.Cubic.c1 hz
    have a2 := congrArg Code.Cubic.c2 hz
    simp only [toE, Code.Cubic.zero_c0, Code.Cubic.zero_c1, Code.Cubic.zero_c2] at a0 a1 a2
    simp [he, a0, a1, a2]

/-- **One slot's test**: the cell reads 0 just where the mark is 1. -/
def slotT : FormalAssertion (F P) SlotIn where
  main := slotMain
  Assumptions i := i.e = 0 ∨ i.e = 1
  Spec := SlotSpec
  soundness := fun i₀ env iv i h _ hh => slot_soundness i₀ env iv i h trivial hh
  completeness := slot_completeness

/-! ## The cut cells and the step circuit -/

/-- The cut cells: `n` slot cells, the merge (`mh` 1 for `some`, `mv` its slot), the head open,
the four counts' cells, the tail-laid bit. -/
structure BACells (n : ℕ) (F : Type) where
  ls : Vector (Ext F) n
  mh : F
  mv : F
  hd : F
  nc : F
  fd : F
  gr : F
  th : F
  lt : F
deriving ProvableStruct

/-- What the cells stand for. -/
def absP {n : ℕ} (x : BACells n (F P)) : BAP n :=
  ⟨fun j => toE x.ls[j], if x.mh = 1 then some x.mv.val else none, decide (x.hd = 1), x.nc.val,
    x.fd.val, x.gr.val, decide (x.th = 1), decide (x.lt = 1)⟩

def RBA (n : ℕ) : StateRel (BAP n) := ⟨BACells n, absP⟩

/-- One chunk over the one position. -/
noncomputable def cutsBA (pl : Pl) : Cuts (qBA pl) 1 where
  pos i := i
  zero := rfl
  last := rfl
  mono _ _ := Nat.le_succ _

def sbBA (n : ℕ) : StateBytes (RBA n).Cells (8 * ProvableType.size (BACells n)) :=
  (Compose.stateBytesFor (RBA n)).toStateBytes

variable (pl : Pl)

/-- The plan's mark at slot `j`. -/
def eOf (j : ℕ) : F P := if pl.m = some j then 1 else 0

def mhOf : F P := if pl.m.isSome then 1 else 0
def mvOf : F P := ((pl.m.getD 0 : ℕ) : F P)

/-- **`ProverReq`**: the prover-side condition for the step row (the cells pass the test). -/
def ProverReq (x : BACells pl.n (F P)) : Prop :=
  (∀ j : Fin pl.n, (toE x.ls[j] = 0 ↔ pl.m = some j.val)) ∧ x.mh = mhOf pl ∧ x.mv = mvOf pl ∧
    x.hd = 1 ∧ x.nc = (pl.nLin : F P) ∧ x.fd = 1 ∧ x.gr = 1 ∧ x.th = 1

def outOf (x : BACells pl.n (F P)) : BACells pl.n (F P) := { x with lt := 1 }

def stepMain (a : Var (KX (BACells pl.n) unit) (F P)) :
    Circuit (F P) (Var (BACells pl.n) (F P)) := do
  Circuit.forEach (Vector.ofFn fun j : Fin pl.n =>
    (⟨a.x.ls[j], Expression.const (eOf pl j.val)⟩ : Var SlotIn (F P))) fun r => slotT r
  assertZero (a.x.mh - Expression.const (mhOf pl))
  assertZero (a.x.mv - Expression.const (mvOf pl))
  assertZero (a.x.hd - 1)
  assertZero (a.x.nc - Expression.const (pl.nLin : F P))
  assertZero (a.x.fd - 1)
  assertZero (a.x.gr - 1)
  assertZero (a.x.th - 1)
  return { a.x with lt := 1 }

instance stepElaborated : ElaboratedCircuit (F P) (KX (BACells pl.n) unit) (BACells pl.n)
    (stepMain pl) := by
  elaborate_circuit

theorem eval_ls {n : ℕ} (env : Environment (F P))
    (v : Var (ProvableVector Ext n) (F P)) (x : ProvableVector Ext n (F P))
    (h : eval env v = x) (k : Fin n) : ProvableStruct.eval env v[k.val] = x[k.val] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem eOf_cases (j : ℕ) : eOf pl j = 0 ∨ eOf pl j = 1 := by
  unfold eOf; split_ifs <;> simp

theorem eOf_one (j : ℕ) : eOf pl j = 1 ↔ pl.m = some j := by
  unfold eOf; split_ifs with h <;> simp [h]

def step : GeneralFormalCircuit (F P) (KX (BACells pl.n) unit) (BACells pl.n) where
  main := stepMain pl
  elaborated := stepElaborated pl
  Spec a o _ := ProverReq pl a.x ∧ o = outOf pl a.x
  ProverAssumptions a _ _ := ProverReq pl a.x
  soundness := by
    circuit_proof_start [stepMain, ProverReq, outOf, slotT]
    obtain ⟨-, hls, -⟩ := h_input
    obtain ⟨hs, h1, h2, h3, h4, h5, h6, h7⟩ := h_holds
    refine ⟨fun j => ?_, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3,
      sub_eq_zero.mp h4, sub_eq_zero.mp h5, sub_eq_zero.mp h6, sub_eq_zero.mp h7⟩
    have h := hs j (eOf_cases pl j)
    rw [eval_ls env _ _ hls j] at h
    exact h.trans (eOf_one pl j)
  completeness := by
    circuit_proof_start [stepMain, ProverReq, slotT]
    obtain ⟨-, hls, -⟩ := h_input
    obtain ⟨hs, h1, h2, h3, h4, h5, h6, h7⟩ := h_assumptions
    refine ⟨fun j => ⟨eOf_cases pl j, ?_⟩, sub_eq_zero.mpr h1, sub_eq_zero.mpr h2,
      sub_eq_zero.mpr h3, sub_eq_zero.mpr h4, sub_eq_zero.mpr h5, sub_eq_zero.mpr h6,
      sub_eq_zero.mpr h7⟩
    show SlotSpec _
    rw [SlotSpec, eval_ls env.toEnvironment _ _ hls j]
    exact (hs j).trans (eOf_one pl j).symm

theorem one_ne_zero' : (1 : F P) ≠ 0 := one_ne_zero

theorem val_one' : (1 : F P).val = 1 := by
  rw [show (1 : F P) = ((1 : ℕ) : F P) by simp]
  exact ZMod.val_cast_of_lt (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num)

theorem merge_of_req {x : BACells pl.n (F P)} (hpl : pl.Fits) (h1 : x.mh = mhOf pl)
    (h2 : x.mv = mvOf pl) : (if x.mh = 1 then some x.mv.val else none) = pl.m := by
  rcases hm : pl.m with _ | k
  · have : x.mh = 0 := by rw [h1, mhOf, hm]; simp
    rw [this, if_neg one_ne_zero'.symm]
  · have : x.mh = 1 := by rw [h1, mhOf, hm]; simp
    rw [this, if_pos rfl, h2, mvOf, hm]
    simp only [Option.getD_some, Option.some.injEq]
    exact ZMod.val_cast_of_lt (hpl.2 k hm)

/-- The cells pass the step's test: their part is ready, and the output stands for its front. -/
theorem ready_of_req (hpl : pl.Fits) {x : BACells pl.n (F P)} (h : ProverReq pl x) :
    (absP x).ready pl ∧ absP (outOf pl x) = (absP x).front := by
  obtain ⟨hs, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨⟨fun j => hs j, merge_of_req pl hpl h1 h2, by simp [absP, h3], ?_, ?_, ?_,
    by simp [absP, h7]⟩, ?_⟩
  · simp only [absP, h4]; exact ZMod.val_cast_of_lt hpl.1
  · simp only [absP, h5]; exact val_one'
  · simp only [absP, h6]; exact val_one'
  · simp [absP, outOf, BAP.front]

/-- **The step's duty**: the one position of `qBA pl`. -/
theorem stepOK (hpl : pl.Fits) :
    ∀ a o d, (step pl).Spec a o d →
      StepOK (cutsBA pl) 0 (RBA pl.n).toR.Rel 1 1 a.k.val a.x o := by
  rintro a o d ⟨hr, rfl⟩ hk1 hk2 s hs
  have hk : a.k.val = 1 := by omega
  obtain ⟨hready, hout⟩ := ready_of_req pl hpl hr
  refine Or.inl ⟨(absP a.x).front, hout.symm, ?_⟩
  change s = absP a.x at hs
  subst hs
  rw [hk]
  exact segment_ready hready

/-- The step circuit uses no channel. -/
theorem step_guar (ch : RawChannel (F P)) (h : ch ∈ (step pl).channelsWithGuarantees) : False := by
  simp only [step, stepElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm, slotT, slotElaborated] at h

/-! ## The kind -/

theorem size_ba (n : ℕ) : ProvableType.size (BACells n) = 3 * n + 8 := by
  show ProvableStruct.combinedSize' _ = _
  simp only [ProvableStruct.combinedSize']
  have h1 : size (ProvableVector Ext n) = n * 3 := rfl
  have h2 : size field = 1 := rfl
  rw [h1, h2]
  omega

instance (n : ℕ) : NeZero (ProvableType.size (BACells n)) := ⟨by rw [size_ba]; omega⟩

/-- The slot count is small (the cut's bytes fit a 64-bit length). -/
def Pl.Small (pl : Pl) : Prop := pl.n < 2 ^ 32

theorem size2 (n : ℕ) : 2 ≤ ProvableType.size (BACells n) := by rw [size_ba]; omega
theorem sizeL {n : ℕ} (hn : n < 2 ^ 32) : 8 * (ProvableType.size (BACells n) + 2) < 2 ^ 64 := by
  rw [size_ba]; omega

/-- The cut-digest gadget on the cut cells, today's hash. -/
def gadget {n : ℕ} (hn : n < 2 ^ 32) : CutDigest.Gadget stateHashI (BACells n) :=
  CutDigest.blake2b (BACells n) (size2 n) (sizeL hn)

theorem hsb (n : ℕ) : ∀ y, (sbBA n).enc y = Ledger.stateBytesCanon (CutDigest.rel (RBA n).toR.Cells) y :=
  fun _ => rfl

def chainName : String := "chain:behind348a"

/-- Hint cell `k` of the entry (hint table `b348a`, `3n+8` cells). -/
def hc (n k : ℕ) : Cell (F P) :=
  .witness (.hintGet "b348a" (3 * n + 8) (.const 0) ⟨k % (3 * n + 8), Nat.mod_lt _ (by omega)⟩)

/-- The entry's hint cells. -/
def entryHint {n : ℕ} (_ : Var (Msg (BACells n)) (F P)) : BACells n (Cell (F P)) :=
  ⟨Vector.ofFn fun j : Fin n => ⟨hc n (3 * j), hc n (3 * j + 1), hc n (3 * j + 2)⟩,
    hc n (3 * n), hc n (3 * n + 1), hc n (3 * n + 2), hc n (3 * n + 3), hc n (3 * n + 4),
    hc n (3 * n + 5), hc n (3 * n + 6), hc n (3 * n + 7)⟩

/-- Padding cells: they pass the step's test. -/
def padCells : BACells pl.n (F P) :=
  ⟨Vector.ofFn fun j : Fin pl.n => if pl.m = some j.val then ⟨0, 0, 0⟩ else ⟨1, 0, 0⟩,
    mhOf pl, mvOf pl, 1, (pl.nLin : F P), 1, 1, 1, 0⟩

def stepPad : StepIn (BACells pl.n) unit (F P) := ⟨0, 0, padCells pl, ()⟩
def entryPad : EnIn (BACells pl.n) (F P) := ⟨0, padCells pl⟩
def exitPad : ExIn (BACells pl.n) unit (F P) := ⟨0, padCells pl, ()⟩

/-- The exit's view is the cells themselves (`Finish` is `True`). -/
def view {n : ℕ} (x : Var (BACells n) (F P)) : Var (BACells n) (F P) := x
def viewV {n : ℕ} (x : BACells n (F P)) : BACells n (F P) := x
theorem hview {n : ℕ} (env : Environment (F P)) (x : Var (BACells n) (F P)) :
    eval env (view x) = viewV (eval env x) := rfl

def FinZ {n : ℕ} (_ _ : BACells n (F P)) : Prop := True

variable (nP nO : ℕ)

def pv {n : ℕ} (_ : Var (ChunkPub nP nO) (F P)) : Var (BACells n) (F P) :=
  ⟨Vector.replicate n ⟨0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem gChans {n : ℕ} (hn : n < 2 ^ 32) {ch : RawChannel (F P)}
    (h : ch ∈ (gadget hn).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadget, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem gadget_names {n : ℕ} (hn : n < 2 ^ 32) : ∀ ch ∈ (gadget hn).circuit.channelsWithGuarantees ++
    (gadget hn).circuit.channelsWithRequirements, ch.name ≠ chainName := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChans hn h with rfl | rfl | rfl <;>
      simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-- **Half A's chunk kind**: chunk 0 of `cutsBA pl`, one step of one position. -/
noncomputable def kind (hpl : pl.Fits) (hn : pl.n < 2 ^ 32) :
    ChunkVmPub.Kind nP nO (RBA pl.n).toR (cutsBA pl) (sbBA pl.n) (fun _ _ => True)
      (fun _ _ => True) (0 : Fin 1) (BACells pl.n) (RBA pl.n).toR.Rel FinZ 1 1 chainName :=
  ChunkVmPub.Std.kind (RBA pl.n).toR (gadget hn) view viewV (cutsBA pl) (sbBA pl.n)
    (fun _ _ => True) (fun _ _ => True) FinZ 0 hview (hsb pl.n) rfl
    (fun _ _ x => ⟨_, trivial, rfl⟩) (fun _ _ => trivial) (pv nP nO) (fun _ _ _ _ => trivial) 1 1
    chainName (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num) rfl (step pl)
    (fun _ _ => trivial) (stepOK pl hpl)
    (by
      intro ch hch
      rcases List.mem_append.mp hch with h | h
      · exact (step_guar pl ch h).elim
      · simp [step] at h)
    (gadget_names hn) (fun _ => ()) entryHint (stepPad pl) (entryPad pl) (exitPad pl)

/-! ## The ensemble: the hash chips and the kind's VM -/

open FlashVerify.Pilot.ChunkVmPub (Kind entryComp stepComp exitComp entryRow stepRow exitRow chain)

variable (hpl : pl.Fits) (hn : pl.n < 2 ^ 32) (balance : Balance (F P))

theorem fresh : (kind pl nP nO hpl hn).vm.channel.name ∉
    (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels, Kind.vm, chain]
  simp [chainName, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel, fChannel, gChannel]

theorem notFin : (kind pl nP nO hpl hn).vm.channel.toRaw ∉
    (ChipBase.base (ChunkPub nP nO) balance).finished :=
  fun h => fresh pl nP nO hpl hn balance
    (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw) :
    ch ∈ (ChipBase.base (ChunkPub nP nO) balance).finished := by
  rw [ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem tables_eq : (kind pl nP nO hpl hn).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables =
    [(kind pl nP nO hpl hn).entryC, (kind pl nP nO hpl hn).stepC, (kind pl nP nO hpl hn).exitC, fComponent,
      xComponent, gComponent, byteXor.component, bytes.component] := rfl

noncomputable def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addVm (kind pl nP nO hpl hn).vm (fresh pl nP nO hpl hn balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · have h2 : ch ∈ (ChunkVm.Std.entry (Q := qBA pl) (RBA pl.n).toR (gadget hn)).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin nP nO balance (gChans hn (std_entry_guar (Q := qBA pl) (RBA pl.n).toR (gadget hn) ch h2)))
        · exact (step_guar pl ch h).elim
        · have h2 : ch ∈ (ChunkVmPub.Std.exit (Q := qBA pl) (RBA pl.n).toR (gadget hn) view viewV
              hview).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _ (gFin nP nO balance
            (gChans hn (std_exit_guar (Q := qBA pl) (RBA pl.n).toR (gadget hn) view viewV hview ch h2))))
    (by
      have key : ∀ ch, ch = (kind pl nP nO hpl hn).vm.channel.toRaw →
          ch ∈ (kind pl nP nO hpl hn).vm.channel.toRaw ::
            (ChipBase.base (ChunkPub nP nO) balance).channels ∧
          ch ∉ (ChipBase.base (ChunkPub nP nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin pl nP nO hpl hn balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      all_goals exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm,
        chainName])

/-- **Ensemble soundness** at every balance check: each public tuple `(pub, digIn, digOut)` meets
`ChunkSpecR` for half A's part, chunk 0 of `cutsBA pl`. -/
theorem ensemble_soundness :
    (ensemble pl nP nO hpl hn balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (RBA pl.n).toR (cutsBA pl) (sbBA pl.n) (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) :=
  (kind pl nP nO hpl hn).soundness _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (kind pl nP nO hpl hn).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble pl nP nO hpl hn b).ensemble = (ensemble pl nP nO hpl hn b').ensemble := rfl

/-- **Half A's `ChunkSoundR`** on the VM ensemble (built for any balance `b`). -/
theorem chunkSoundR (b : Balance (F P)) :
    Ledger.ChunkSoundR (RBA pl.n).toR (fun _ => (ensemble pl nP nO hpl hn b).ensemble) (cutsBA pl) (sbBA pl.n)
      (fun _ _ => True) (fun _ _ => True) := by
  intro i balance'
  rw [Subsingleton.elim i 0, ensemble_indep pl nP nO hpl hn b balance']
  exact ensemble_soundness pl nP nO hpl hn balance'

end FlashVerify.Lane.Head.Behind348
