import FlashVerify.Lane.Layers.K4LayerPlan
import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Pilot.RoundFactD

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-C (whole layer step): the step row of each round shape, and its position duty

Carried cells `LC`: the chain value (4 words). A step row of shape `sh` (one table per shape, MS-1):
* asserts `en (en - 1) = 0` (a gated pull inside a sub-circuit, MS-1 r2 item 6);
* pulls, gated by `en`, the round fact on the shape's round channel (`roundChannel` at the shape's
  entry `entS tag sh`, renamed `nm#tag` so that two shapes with one upstream name, e.g. "PSC Y" with
  2 or 1 coefficients, have two channels; the kind `kdOf nm`, work 0, `kOf` blocks), at counter
  `r0 + k - 1` (the row's chain counter `k`, so one table serves every position of the shape);
* the "coin-zero" shape also asserts its drawn element is not 0 (`Draws.NonZero`, 3 cells);
* outputs the next chain value.

`drawRound_congr`: the draws do not read the entry's name or rows (MS-1 Q3: the rename is sound).
**`seg_core`**: such a row's facts at a position where the plan puts its shape give the step of
`lq` there. `plainDuty`, `coinDuty`: the shapes' `PosDuty` (MS-1).
-/

namespace FlashVerify.Lane.Layers.K4L

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext toE)
open FlashVerify.Pilot.ChunkVmM (StepA PosDuty tableAt PlanE auxOf)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Draw (P_eq)
open OnBytes.Desc.First.K4 (Rd entryOf)

/-! ## 1. Cells, entries, channels -/

/-- **The carried cells**: the chain value. -/
structure LC (F : Type) where
  rho : Vector (Word F) 4
deriving ProvableStruct

/-- The chain value the cells mean. -/
def rhoOf (x : LC (F P)) : ByteArray := wordsBA (x.rho.toList.map Word.toU)

/-- A shape's entry for its round channel: the upstream entry's counts, the name tagged. -/
def entS (tag : String) (sh : Sh) : Fmt.Entry :=
  { name := sh.nm ++ "#" ++ tag, msg := 24 * sh.sent, drawE := sh.drawn, drawNZ := sh.nz }

def kdS (sh : Sh) : Fmt.Kind := kdOf sh.nm

def kS (tag : String) (sh : Sh) : ℕ := kOf (entS tag sh) (kdS sh)

/-- A step's own hint cells: the round's message words, nonce, next chain value and draws. -/
structure SH (n : ℕ) (e : Fmt.Entry) (F : Type) where
  msg : Vector (Word F) n
  nonce : Word F
  nx : Vector (Word F) 4
  d : DrawnCells e false F
deriving ProvableStruct

abbrev HS (tag : String) (sh : Sh) : TypeMap := SH (3 * sh.sent) (entS tag sh)

abbrev SA (tag : String) (sh : Sh) : TypeMap := StepA LC (HS tag sh) 0

/-- The shape's round channel. -/
def chS (tag : String) (sh : Sh) : Channel (F P) (RoundMsg (3 * sh.sent) (entS tag sh) false) :=
  roundChannel (3 * sh.sent) (entS tag sh) false (kdS sh) 0 (kS tag sh)

/-! ## 2. The draws do not read the entry's name or rows -/

theorem drawRound_congr (f : Fmt.Fld) (e e' : Fmt.Entry) (k : Fmt.Kind) (row : Fmt.Row)
    (h1 : e.logN = e'.logN) (h2 : e.poss = e'.poss) (h3 : e.drawE = e'.drawE)
    (h4 : e.drawNZ = e'.drawNZ) (h5 : e.trits = e'.trits) :
    Fmt.drawRound f e k row = Fmt.drawRound f e' k row := by
  simp only [Fmt.drawRound, Fmt.drawRoundD, Fmt.drawElems, h1, h2, h3, h4, h5]

theorem kOf_congr (e e' : Fmt.Entry) (k : Fmt.Kind) (h2 : e.poss = e'.poss) (h3 : e.drawE = e'.drawE)
    (h4 : e.drawNZ = e'.drawNZ) (h5 : e.trits = e'.trits) : kOf e k = kOf e' k := by
  simp only [kOf, Fmt.wordsAtMost, h2, h3, h4, h5]

/-- A drawn element that is not 0 in `E` is not zero as upstream tests it. -/
theorem isZeroE_false (y : Ext (F P)) (h : toE y ≠ 0) :
    OnBytes.isZeroE (OnBytes.E.ofTriple (extWordsOf y)) = false := by
  have key : ∀ c : F P, u64OfF c = 0 → c = 0 := by
    intro c hc
    have hv : c.val < 2 ^ 64 := lt_trans (ZMod.val_lt c)
      (by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num)
    have h0 : (UInt64.ofNat c.val).toNat = 0 := by rw [show UInt64.ofNat c.val = u64OfF c from rfl, hc]; rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at h0
    exact (ZMod.val_eq_zero c).mp h0
  by_contra hz
  apply h
  simp only [OnBytes.isZeroE, OnBytes.E.ofTriple, OnBytes.E.mk3, extWordsOf, Bool.not_eq_false,
    Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨a, b⟩, c⟩ := hz
  have ha := key _ a
  have hb := key _ b
  have hc := key _ c
  apply Code.Cubic.ext <;> simp [toE, ha, hb, hc]

/-! ## 3. The step circuits -/

variable (lab r0 : ℕ) (tag : String) (sh : Sh)

/-- The round message the row pulls, as expressions. -/
def rmOf (a : Var (SA tag sh) (F P)) : Var (RoundMsg (3 * sh.sent) (entS tag sh) false) (F P) :=
  ⟨Expression.const (lab : F P), Expression.const (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce,
    a.h.nx, a.h.d⟩

/-- The round message the row pulls, on values. -/
def rmVal (a : SA tag sh (F P)) : RoundMsg (3 * sh.sent) (entS tag sh) false (F P) :=
  ⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩

def plainMain (a : Var (SA tag sh) (F P)) : Circuit (F P) (Var LC (F P)) := do
  assertZero (a.en * (a.en - 1))
  (chS tag sh).pullIf a.en (rmOf lab r0 tag sh a)
  return ⟨a.h.nx⟩

instance plainElab : ElaboratedCircuit (F P) (SA tag sh) LC (plainMain lab r0 tag sh) := by
  elaborate_circuit

/-- The plain step's spec: on an enabled row the round fact holds; the output is the next value. -/
def PlainSpec (a : SA tag sh (F P)) (o : LC (F P)) : Prop :=
  (a.en = 1 → RoundOK (kdS sh) 0 (kS tag sh) (rmVal lab r0 tag sh a)) ∧ o.rho = a.h.nx

/-- **The step row of a shape without "coin-zero".** -/
def plainStep : GeneralFormalCircuit (F P) (SA tag sh) LC where
  main := plainMain lab r0 tag sh
  elaborated := plainElab lab r0 tag sh
  Spec a o _ := PlainSpec lab r0 tag sh a o
  ProverAssumptions a _ _ :=
    (a.en = 0 ∨ a.en = 1) ∧ (a.en = 1 → RoundOK (kdS sh) 0 (kS tag sh) (rmVal lab r0 tag sh a))
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, plainMain]
    intro _ _ h
    exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp
  soundness := by
    circuit_proof_start [plainMain, chS, roundChannel, rmOf]
    obtain ⟨hb, hg⟩ := h_holds
    refine ⟨⟨hg, rfl⟩, ?_⟩
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  completeness := by
    circuit_proof_start [plainMain, chS, roundChannel, rmOf]
    obtain ⟨hen, hc⟩ := h_assumptions
    refine ⟨?_, hc⟩
    rcases hen with h | h <;> simp [h]

variable (h1 : 0 < sh.drawn)

def coinMain (a : Var (SA tag sh) (F P)) : Circuit (F P) (Var LC (F P)) := do
  assertZero (a.en * (a.en - 1))
  (chS tag sh).pullIf a.en (rmOf lab r0 tag sh a)
  FlashVerify.Transcript.Draws.NonZero (a.h.d.elems[0]'h1)
  return ⟨a.h.nx⟩

instance coinElab : ElaboratedCircuit (F P) (SA tag sh) LC (coinMain lab r0 tag sh h1) := by
  elaborate_circuit

/-- The coin step's spec: the plain spec, and the drawn element is not 0. -/
def CoinSpec (a : SA tag sh (F P)) (o : LC (F P)) : Prop :=
  PlainSpec lab r0 tag sh a o ∧ toE (a.h.d.elems[0]'h1) ≠ 0

/-- **The step row of the "coin-zero" shape.** -/
def coinStep : GeneralFormalCircuit (F P) (SA tag sh) LC where
  main := coinMain lab r0 tag sh h1
  elaborated := coinElab lab r0 tag sh h1
  Spec a o _ := CoinSpec lab r0 tag sh h1 a o
  ProverAssumptions a _ _ :=
    (a.en = 0 ∨ a.en = 1) ∧ (a.en = 1 → RoundOK (kdS sh) 0 (kS tag sh) (rmVal lab r0 tag sh a)) ∧
      toE (a.h.d.elems[0]'h1) ≠ 0
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, coinMain, FlashVerify.Transcript.Draws.NonZero]
    intro _ _ h
    exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp
  soundness := by
    circuit_proof_start [coinMain, chS, roundChannel, rmOf, FlashVerify.Transcript.Draws.NonZero]
    obtain ⟨_, _, _, ⟨_, _, _, he, _⟩, _⟩ := h_input
    obtain ⟨hb, hg, hz⟩ := h_holds
    refine ⟨⟨⟨hg, rfl⟩, ?_⟩, ?_⟩
    · first
        | exact hz
        | (rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, he] at hz; exact hz)
        | (rw [getElem_eval_vector, he] at hz; exact hz)
    · rcases mul_eq_zero.mp hb with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
  completeness := by
    circuit_proof_start [coinMain, chS, roundChannel, rmOf, FlashVerify.Transcript.Draws.NonZero]
    obtain ⟨_, _, _, ⟨_, _, _, he, _⟩, _⟩ := h_input
    obtain ⟨hen, hc, hz⟩ := h_assumptions
    refine ⟨?_, hc, ?_⟩
    · rcases hen with h | h <;> simp [h]
    · first
        | exact hz
        | (rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, he]; exact hz)
        | (rw [getElem_eval_vector, he]; exact hz)

/-! ## 4. The duty -/

theorem rOf_val (r0 : ℕ) (k : F P) (hk1 : 1 ≤ k.val) (hr : r0 + k.val < P) :
    ((r0 : F P) + k - 1).val = r0 + (k.val - 1) := by
  have e : (r0 : F P) + k - 1 = ((r0 + (k.val - 1) : ℕ) : F P) := by
    rw [Nat.cast_add, Nat.cast_sub hk1, ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem vec0_toList {α : Type} {k : ℕ} (v : Vector α k) (hk : k = 0) : v.toList = [] := by
  subst hk
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [], _ => rfl

/-- **The core of a step's duty**: a round fact on the shape's channel at counter `r0 + p` (`p` a
position where the table's shape is the row's), the coin fact where the shape tests it, give the
step of `lq` at `p`, from the value the input cells mean to the next value. -/
theorem seg_core (hlab : lab < 2 ^ 48) {ds : List Rd} {p : ℕ} {d : Rd} (hd : ds[p]? = some d)
    (hsh : shOf 49 p d = sh) (x : LC (F P)) (h : HS tag sh (F P)) (k : F P) (hk1 : 1 ≤ k.val)
    (hkp : k.val = p + 1) (hr : r0 + k.val < P)
    (hR : RoundOK (kdS sh) 0 (kS tag sh)
      (⟨(lab : F P), (r0 : F P) + k - 1, x.rho, h.msg, h.nonce, h.nx, h.d⟩ :
        RoundMsg (3 * sh.sent) (entS tag sh) false (F P)))
    (hc : sh.coin = true → ∀ y ∈ h.d.elems.toList, toE y ≠ 0) :
    (lq lab r0 49 ds).step p (rhoOf x) (h.msg.toList.map Word.toU, h.nonce.toU.toNat) =
      some (wordsBA (h.nx.toList.map Word.toU)) := by
  subst hsh
  obtain ⟨blocks, hq, hdr⟩ := hR
  dsimp only at hq hdr
  rw [FlashVerify.Pilot.RoundFactD.lab_val lab hlab, rOf_val r0 k hk1 hr] at hq
  simp only [wordOf] at hq
  have hpk : r0 + (k.val - 1) = r0 + p := by omega
  rw [hpk] at hq
  have hK : kOf (entryOf d) (kdOf d.name.name) = kS tag (shOf 49 p d) :=
    kOf_congr _ _ _ rfl rfl rfl rfl
  have hD : Fmt.drawRound .two (entryOf d) (kdOf d.name.name) (Fmt.rowOf blocks) =
      drawnOf h.d := by
    rw [hdr]
    exact drawRound_congr _ _ _ _ _ rfl rfl rfl rfl rfl
  show (lview lab r0 49 ds p (rhoOf x) _).map (·.1) = _
  unfold lview
  rw [hd]
  simp only
  rw [if_pos (by simp [shOf])]
  rw [hK]
  erw [hq]
  simp only
  rw [hD]
  have hok : (drawnOk d (drawnOf h.d) && coinOk 49 p (drawnOf h.d)) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · simp only [drawnOk, drawnOf, List.length_map, Vector.length_toList, Bool.and_eq_true,
        beq_iff_eq, List.isEmpty_iff, List.map_eq_nil_iff]
      exact ⟨⟨rfl, vec0_toList _ rfl⟩, vec0_toList _ rfl⟩
    · unfold coinOk
      by_cases hp : p = 49
      · have hcn : (shOf 49 p d).coin = true := by simp [shOf, hp]
        simp only [hp, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.not_eq_true']
        intro z hz
        simp only [drawnOf, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact isZeroE_false y (hc hcn y hy)
      · simp [hp]
  rw [if_pos hok]
  rfl

/-! ## 5. The position duties -/

/-- The plan as MS-1 plan rows (no plan constants). -/
def planE : List (PlanE mS 0) := planF.map fun s => (s, #v[])

theorem planE_length : planE.length = 170 := by simp [planE, planF_length]

theorem planE_at {s : Fin mS} {p : ℕ} {aux : Vector (F P) 0} (h : tableAt 0 planE s p aux) :
    planF[p]? = some s := by
  obtain ⟨-, a, hg, -⟩ := h
  simp only [Nat.sub_zero, planE, List.getElem?_map] at hg
  cases hp : planF[p]? with
  | none => simp [hp] at hg
  | some t =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
    rw [hg.1]

/-- A shape's tag: `a` … `u`. -/
def tagF (s : Fin mS) : String := String.singleton (Char.ofNat (97 + s.val))

theorem vec1_mem {α : Type} {k : ℕ} (v : Vector α k) (hk : k = 1) (h0 : 0 < k) (y : α)
    (hy : y ∈ v.toList) : y = v[0]'h0 := by
  subst hk
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [a], _ => simpa using hy

variable {lab r0} (ds : List Rd) (hs : shapesFrom 49 0 ds = planF.map shapeF) (hlab : lab < 2 ^ 48)
  (hr : r0 + 171 < P)

include hs in
theorem ds_get {p : ℕ} {s : Fin mS} (hp : planF[p]? = some s) : ∃ d, ds[p]? = some d := by
  have hl : ds.length = planF.length := by
    rw [← shapesFrom_length 49 0 ds, hs, List.length_map]
  have hlt : p < planF.length := (List.getElem?_eq_some_iff.mp hp).1
  exact ⟨ds[p]'(by omega), List.getElem?_eq_getElem _⟩

include hs hlab hr in
/-- The duty's common part: an enabled row `k` at a position the plan gives shape `s`, with the
round fact and the coin fact, carries the value by one position of `lq`. -/
theorem duty_core (s : Fin mS) (a : SA (tagF s) (shapeF s) (F P)) (o : LC (F P))
    (hR : RoundOK (kdS (shapeF s)) 0 (kS (tagF s) (shapeF s)) (rmVal lab r0 (tagF s) (shapeF s) a))
    (ho : o.rho = a.h.nx) (hk1 : 1 ≤ a.k.val) (hkn : a.k.val ≤ 170)
    (hat : tableAt 0 planE s (0 + (a.k.val - 1)) a.aux)
    (hc : (shapeF s).coin = true → ∀ y ∈ a.h.d.elems.toList, toE y ≠ 0) (rho : ByteArray)
    (hx : rho = rhoOf a.x) :
    (∃ rho', rho' = rhoOf o ∧ (lq lab r0 49 ds).Segment ((fun j => j) (a.k.val - 1))
      ((fun j => j) a.k.val) rho rho') ∨ HashCollision := by
  have hp := planE_at hat
  rw [Nat.zero_add] at hp
  obtain ⟨d, hd⟩ := ds_get ds hs hp
  have hsh := shape_at hs hd hp
  have hstep := seg_core lab r0 (tagF s) (shapeF s) hlab hd hsh a.x a.h a.k hk1 (by omega)
    (by omega) hR hc
  refine Or.inl ⟨rhoOf o, rfl, fun _ => (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat), ?_⟩
  show (lq lab r0 49 ds).runFrom _ (a.k.val - 1) (a.k.val - (a.k.val - 1)) rho = _
  rw [show a.k.val - (a.k.val - 1) = 1 by omega, hx]
  show ((lq lab r0 49 ds).step (a.k.val - 1) (rhoOf a.x) _).bind (fun y => some y) = _
  rw [hstep]
  simp only [rhoOf, ho]
  rfl

include hs hlab hr in
/-- **The duty of a shape without "coin-zero"** (MS-1 `PosDuty`). -/
theorem plainDuty (s : Fin mS) (hc : (shapeF s).coin = false) :
    PosDuty (lq lab r0 49 ds) (fun x rho => rho = rhoOf x) (tableAt 0 planE s) 0 (fun j => j) 170
      (plainStep lab r0 (tagF s) (shapeF s)) := by
  rintro a o d ⟨hR, ho⟩ hen hk1 hkn hat rho hx
  exact duty_core ds hs hlab hr s a o (hR hen) ho hk1 hkn hat (fun h => by rw [hc] at h; cases h)
    rho hx

include hs hlab hr in
/-- **The duty of the "coin-zero" shape.** -/
theorem coinDuty (s : Fin mS) (h1 : 0 < (shapeF s).drawn) (hd1 : (shapeF s).drawn = 1) :
    PosDuty (lq lab r0 49 ds) (fun x rho => rho = rhoOf x) (tableAt 0 planE s) 0 (fun j => j) 170
      (coinStep lab r0 (tagF s) (shapeF s) h1) := by
  rintro a o d ⟨⟨hR, ho⟩, hz⟩ hen hk1 hkn hat rho hx
  refine duty_core ds hs hlab hr s a o (hR hen) ho hk1 hkn hat (fun _ y hy => ?_) rho hx
  have e := vec1_mem a.h.d.elems hd1 h1 y hy
  subst e
  exact hz

end FlashVerify.Lane.Layers.K4L
