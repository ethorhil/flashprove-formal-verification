import FlashVerify.Compose.Laws
import FlashVerify.Contract.State
import Johnson.Desc.First.Batch.Kind

/-!
# K9-1: the batching draw (chi) of K9's `batch` block

Upstream (read-only): `Johnson/Desc/First/Batch/Kind.lean` `drawAlone` / `batch`, whose decision is
`chiOf` then `drawnClean` (= `drawn`'s five tests, then `K9.ledger-empty`, `K9.no-claim-yet`,
`K9.a-coefficient-a-slot`), `Johnson/Desc/First/Batch/Text.lean`. One round, "BAT-sigma": the
prover sends nothing, one element chi is drawn.

Lane-level proof (D-L): no chunk cuts, no channel. In a chunk (K9-C, with K8-C's door chunk), chi
comes from the round fact's drawn cells (`Pilot.RoundFactD`); here it is an input.

* **Cells** `DrawCells`: the scalars of K9's `Part` that the draw reads or writes, 16 cells. Numbers
  are canonical cells (`val`); flags are `0`/`1` (`bitOf`); `owed` is `0` for `none`, `n + 1` for
  `some n`. `momentsOk` and `ledgerEmpty` are flags standing for upstream's tests on the record
  (`L.moments == L.check.momentsOf L.link`, `K9.ledgerEmpty F`): whoever carries these cells must
  keep them (the relation `Rel` says what they mean; K9-C's job). `kapMapF` (a function of
  `planClaimsF`) and `t2FillL`'s new trees are recipes, not cells.
* **`circuit rows`**: 11 tests as constraints (one witnessed inverse for `planClaimsF ≠ 0`), output
  the written cells: `owed := rows + 1`, `listUsed := used`, `handed := 1`, `thetaDrawn := 1`,
  `theta := chi`. Sound and complete (`soundness`, `completeness`).
* **`guards_iff`**: at cells that stand for the part, the circuit's tests hold iff upstream's tests
  pass (`DrawOk`).
* **`decide_ok_iff`**: `drawAlone`'s decision on a round that drew `[w]` returns `t'` iff `DrawOk`
  and `t'` is the record with `drawPart` laid in (upstream's update, written out).
* **`draw_sound`** (the main theorem): circuit spec + `Rel` ⇒ upstream's `drawAlone.decide` returns
  `drawPart … (eOf chi)` and the output cells stand for it (`Rel`). **`draw_complete`**: upstream
  accepts ⇒ the cells pass (the circuit's prover assumption).
* **`draw_step`**: the same as a `Contract.blockStep` on the round view `viewOf chi` (no item, one
  drawn element, no column).
* **`batch_decide`** / **`batch_step`**: `batch` = the draw, then `adds` at the drawn record (for
  K9-2, which reads the claims through CL-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9Batch

open VerifiableInference.Desc
open FlashVerify.Contract (extWordsOf roundViewOf u64OfF P)
open FlashVerify.E3 (Ext)

abbrev Part := VerifiableInference.Desc.K9.Part

/-! ## 1. Cells and their meaning -/

/-- The scalars of K9's part that the draw reads or writes. -/
structure DrawCells (F : Type) where
  /-- `0` for `none`, `n + 1` for `some n` -/
  owed : F
  /-- `Part.used` -/
  used : F
  /-- `F.ns` -/
  ns : F
  /-- `L.list.used` -/
  listUsed : F
  planned : F
  link : F
  handed : F
  /-- flag: `L.moments == L.check.momentsOf L.link` -/
  momentsOk : F
  thetaDrawn : F
  planClaims : F
  nClaim : F
  /-- `F.LS.size` -/
  lsSize : F
  /-- flag: `K9.ledgerEmpty F` -/
  ledgerEmpty : F
  /-- `F.theta` -/
  theta : Ext F
deriving ProvableStruct

/-- The draw's input: the part's cells and the drawn element. -/
structure DrawIn (F : Type) where
  st : DrawCells F
  chi : Ext F
deriving ProvableStruct

/-- A flag as a cell. -/
def bitOf (b : Bool) : F P := if b then 1 else 0

/-- The element the cells spell, as upstream's element. -/
def eOf (x : Ext (F P)) : OnBytes.E := OnBytes.E.ofTriple (extWordsOf x)

/-- The upstream moments test, as one flag. -/
def momentsOk (L : OnBytes.Model.LinkCtx) : Bool := L.moments == L.check.momentsOf L.link

/-- **The cells stand for the part.** -/
def Rel (c : DrawCells (F P)) (s : Part) : Prop :=
  c.owed.val = (s.owed.map (· + 1)).getD 0 ∧ c.used.val = s.used ∧ c.ns.val = s.F.ns ∧
    c.listUsed.val = s.L.list.used ∧ c.planned = bitOf s.L.list.planned ∧
    c.link = bitOf s.L.list.link ∧ c.handed = bitOf s.L.handed ∧
    c.momentsOk = bitOf (momentsOk s.L) ∧ c.thetaDrawn = bitOf s.F.thetaDrawnF ∧
    c.planClaims.val = s.F.planClaimsF ∧ c.nClaim.val = s.F.nClaim ∧ c.lsSize.val = s.F.LS.size ∧
    c.ledgerEmpty = bitOf (K9.ledgerEmpty s.F) ∧ eOf c.theta = s.F.theta

/-! ## 2. Upstream's draw, written out -/

/-- Upstream's tests of `drawnClean` (in order), on the part. -/
def DrawOk (s : Part) : Prop :=
  s.owed = none ∧ s.L.list.planned = true ∧ s.used = s.F.ns ∧ s.L.list.link = true ∧
    s.L.handed = false ∧ momentsOk s.L = true ∧ s.F.thetaDrawnF = false ∧ s.F.planClaimsF ≠ 0 ∧
    K9.ledgerEmpty s.F = true ∧ s.F.nClaim = 0 ∧ s.F.LS.size = s.F.ns

/-- **The part behind the draw**: `drawnClean`'s output (`owed`, `L`, `F`) laid into the part, as
`drawAlone` does. -/
def drawPart (rows : ℕ) (chi : OnBytes.E) (s : Part) : Part :=
  { s with
    owed := some rows
    L := { s.L with list := { s.L.list with used := s.used }, handed := true }
    F := { OnBytes.Model.t2FillL s.F s.L.list with
      theta := chi, thetaDrawnF := true, kapMapF := Array.replicate s.F.planClaimsF false } }

theorem bind_ok_iff {α β : Type} (a : Except String α) (f : α → Except String β) (y : β) :
    (a >>= f) = .ok y ↔ ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a <;> simp [bind, Except.bind]

theorem need_ok_iff (n : String) (b : Bool) (u : Unit) : K9.need n b = .ok u ↔ b = true := by
  cases b <;> simp [K9.need]

theorem pure_ok_iff {α : Type} (a b : α) : (pure a : Except String α) = .ok b ↔ b = a := by
  simp [pure, Except.pure, eq_comm]

/-- **`drawnClean` passes iff `DrawOk`**, and then returns the written-out update. -/
theorem drawnClean_ok_iff (rows : ℕ) (chi : OnBytes.E) (s : Part) (o : K9.Drawn) :
    K9.drawnClean rows chi s.owed s.used s.L s.F = .ok o ↔
      DrawOk s ∧ o = ⟨(drawPart rows chi s).owed, (drawPart rows chi s).L, (drawPart rows chi s).F⟩ := by
  unfold K9.drawnClean K9.drawn DrawOk drawPart momentsOk
  simp only [bind_ok_iff, need_ok_iff, pure_ok_iff, exists_const, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨x, ⟨h1, ⟨h2, h3⟩, ⟨⟨h4, h5⟩, h6⟩, h7, h8, rfl⟩, h9, h10, h11, rfl⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, rfl⟩
    exact ⟨_, ⟨h1, ⟨h2, h3⟩, ⟨⟨h4, h5⟩, h6⟩, h7, h8, rfl⟩, h9, h10, h11, rfl⟩

variable {T Cl : Type}

/-- **`drawAlone`'s decision**, on a round that drew the one element `w`: it returns `t'` iff the
part passes upstream's tests and `t'` is the record with `drawPart` laid in. -/
theorem decide_ok_iff (X : K9.Lens T) (p : K9.Where) {t t' : T} {s : Part} (hs : X.get? t = some s)
    {r : Fmt.RoundView} {w : Fmt.Ext} (hr : r.drawn.elems = [w])
    (gs : List (List (Nat × List UInt64))) :
    (K9.drawAlone (Cl := Cl) X p).decide t [r] gs = .ok t' ↔
      DrawOk s ∧ t' = X.set t (drawPart p.rows (OnBytes.E.ofTriple w) s) := by
  show (do
      let s ← X.part t
      let chi ← K9.chiOf r
      let o ← K9.drawnClean p.rows chi s.owed s.used s.L s.F
      pure (X.set t { s with owed := o.owed, L := o.L, F := o.F })) = Except.ok t' ↔ _
  simp only [K9.Lens.part, hs, K9.there, K9.chiOf, hr, bind_ok_iff, pure_ok_iff, Except.ok.injEq,
    exists_eq_left', drawnClean_ok_iff]
  constructor
  · rintro ⟨o, ⟨hok, rfl⟩, rfl⟩
    exact ⟨hok, rfl⟩
  · rintro ⟨hok, rfl⟩
    exact ⟨_, ⟨hok, rfl⟩, rfl⟩

/-! ## 3. The ledger stays empty under `t2FillL` -/

/-- All column weights of all trees are 0. -/
def TreesZero (ts : Array OnBytes.Model.HTree) : Prop :=
  (ts.all fun X => X.rows.all fun r => r.L.all OnBytes.isZeroE) = true

theorem treesZero_modify (ts : Array OnBytes.Model.HTree) (ti : ℕ)
    (f : OnBytes.Model.HTree → OnBytes.Model.HTree)
    (hf : ∀ X, (X.rows.all fun r => r.L.all OnBytes.isZeroE) = true →
      ((f X).rows.all fun r => r.L.all OnBytes.isZeroE) = true)
    (h : TreesZero ts) : TreesZero (ts.modify ti f) := by
  unfold TreesZero at *
  rw [Array.all_eq_true] at *
  intro i hi
  rw [Array.getElem_modify]
  have hi' : i < ts.size := by simpa using hi
  split
  · exact hf _ (h i hi')
  · exact h i hi'

/-- `t2FillL`'s `fill`. -/
def fillTree (X : OnBytes.Model.HTree) : OnBytes.Model.HTree :=
  { X with rows := X.rows.map fun r =>
      if r.L.size != X.K then { r with L := Array.replicate X.K OnBytes.zeroE } else r }

theorem fill_zero (X : OnBytes.Model.HTree)
    (h : (X.rows.all fun r => r.L.all OnBytes.isZeroE) = true) :
    ((fillTree X).rows.all fun r => r.L.all OnBytes.isZeroE) = true := by
  unfold fillTree
  rw [Array.all_map, Array.all_eq_true]
  rw [Array.all_eq_true] at h
  intro i hi
  have := h i hi
  simp only [Function.comp_apply]
  split
  · show (Array.replicate X.K OnBytes.zeroE).all OnBytes.isZeroE = true
    rw [Array.all_eq_true]
    intro j hj
    simp [OnBytes.isZeroE, OnBytes.zeroE, OnBytes.E.mk3]
  · exact this

theorem treesZero_fill (F : OnBytes.Model.Fork) (T2 : OnBytes.Model.Tail2) (h : TreesZero F.trees) :
    TreesZero (OnBytes.Model.t2FillL F T2).trees := by
  unfold OnBytes.Model.t2FillL
  dsimp only
  generalize List.range T2.nt.size = l
  induction l generalizing F with
  | nil => exact h
  | cons ti l ih =>
    simp only [List.foldl_cons]
    exact ih { F with trees := F.trees.modify ti fillTree }
      (treesZero_modify F.trees ti fillTree (fun X hX => fill_zero X hX) h)

/-- **The ledger is still empty behind the draw.** -/
theorem ledgerEmpty_drawPart (rows : ℕ) (chi : OnBytes.E) (s : Part)
    (h : K9.ledgerEmpty s.F = true) : K9.ledgerEmpty (drawPart rows chi s).F = true := by
  unfold K9.ledgerEmpty at *
  simp only [Bool.and_eq_true] at *
  obtain ⟨⟨ht, hl⟩, hc⟩ := h
  exact ⟨⟨treesZero_fill s.F s.L.list ht, hl⟩, hc⟩

/-! ## 4. The circuit -/

/-- The circuit's tests, on cells. -/
def Guards (c : DrawCells (F P)) : Prop :=
  c.owed = 0 ∧ c.planned = 1 ∧ c.used = c.ns ∧ c.link = 1 ∧ c.handed = 0 ∧ c.momentsOk = 1 ∧
    c.thetaDrawn = 0 ∧ c.planClaims ≠ 0 ∧ c.ledgerEmpty = 1 ∧ c.nClaim = 0 ∧ c.lsSize = c.ns

/-- The cells the draw writes. -/
def post (rows : ℕ) (c : DrawCells (F P)) (chi : Ext (F P)) : DrawCells (F P) :=
  { c with owed := ((rows + 1 : ℕ) : F P), listUsed := c.used, handed := 1, thetaDrawn := 1,
           theta := chi }

/-- The circuit's spec: the tests pass and the output is the written cells. -/
def Spec (rows : ℕ) (i : DrawIn (F P)) (o : DrawCells (F P)) : Prop :=
  Guards i.st ∧ o = post rows i.st i.chi

def main (rows : ℕ) (i : Var DrawIn (F P)) : Circuit (F P) (Var DrawCells (F P)) := do
  let c := i.st
  c.owed === 0
  c.planned === 1
  c.used === c.ns
  c.link === 1
  c.handed === 0
  c.momentsOk === 1
  c.thetaDrawn === 0
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr c.planClaims) : field (Witgen.FExpr (F P)))
  assertZero (c.planClaims * z - 1)
  c.ledgerEmpty === 1
  c.nClaim === 0
  c.lsSize === c.ns
  return { c with owed := Expression.const ((rows + 1 : ℕ) : F P), listUsed := c.used, handed := 1,
                  thetaDrawn := 1, theta := i.chi }

instance elaborated (rows : ℕ) : ElaboratedCircuit (F P) DrawIn DrawCells (main rows) := by
  elaborate_circuit

theorem soundness (rows : ℕ) :
    GeneralFormalCircuit.Soundness (Input := DrawIn) (Output := DrawCells) (F P) (main rows)
      (fun _ _ => True) (fun i o _ => Spec rows i o) := by
  circuit_proof_start [main, Spec, Guards, post]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h_holds
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11⟩
  intro hz
  rw [hz, zero_mul, zero_sub, neg_eq_zero] at h8
  exact one_ne_zero h8

theorem completeness (rows : ℕ) :
    GeneralFormalCircuit.Completeness (Input := DrawIn) (Output := DrawCells) (F P) (main rows)
      (fun i _ _ => Guards i.st) (fun i o _ => Spec rows i o) := by
  circuit_proof_start [main, Spec, Guards, post]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h_assumptions
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11⟩, ?_⟩
  · rw [h_env, mul_inv_cancel₀ h8, sub_self]
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩


/-- **The batching draw's circuit** (one witnessed cell: the inverse of `planClaims`). -/
def circuit (rows : ℕ) : GeneralFormalCircuit (F P) DrawIn DrawCells where
  main := main rows
  elaborated := elaborated rows
  Spec i o _ := Spec rows i o
  ProverAssumptions i _ _ := Guards i.st
  ProverSpec i o _ := Spec rows i o
  soundness := soundness rows
  completeness := completeness rows

/-- **One cell** per draw row (beside the 19 input cells). -/
theorem localLength_eq (rows : ℕ) (i : Var DrawIn (F P)) :
    (circuit rows).localLength i = 1 := by
  simp [circuit, circuit_norm]

/-! ## 5. Cells against upstream -/

theorem bit_one_iff (b : Bool) : bitOf b = 1 ↔ b = true := by
  cases b <;> simp [bitOf]

theorem bit_zero_iff (b : Bool) : bitOf b = 0 ↔ b = false := by
  cases b <;> simp [bitOf]

theorem val_eq_iff (x y : F P) : x = y ↔ x.val = y.val :=
  ⟨congrArg _, fun h => ZMod.val_injective _ h⟩

theorem zero_iff (x : F P) : x = 0 ↔ x.val = 0 := (ZMod.val_eq_zero x).symm

theorem owed_iff (o : Option ℕ) : (o.map (· + 1)).getD 0 = 0 ↔ o = none := by
  cases o <;> simp

/-- **At cells that stand for the part, the circuit's tests are upstream's.** -/
theorem guards_iff {c : DrawCells (F P)} {s : Part} (hR : Rel c s) : Guards c ↔ DrawOk s := by
  obtain ⟨r1, r2, r3, -, r5, r6, r7, r8, r9, r10, r11, r12, r13, -⟩ := hR
  unfold Guards DrawOk
  simp only [ne_eq]
  rw [zero_iff c.owed, r1, owed_iff, val_eq_iff c.used c.ns, r2, r3, zero_iff c.planClaims, r10,
    zero_iff c.nClaim, r11, val_eq_iff c.lsSize c.ns, r12, r3, r5, r6, r7, r8, r9, r13]
  simp only [bit_one_iff, bit_zero_iff]

/-- The written cells stand for the written part. -/
theorem rel_post {rows : ℕ} (hrows : rows + 1 < P) {c : DrawCells (F P)} {s : Part}
    (hR : Rel c s) (hok : DrawOk s) (chi : Ext (F P)) :
    Rel (post rows c chi) (drawPart rows (eOf chi) s) := by
  have hl := ledgerEmpty_drawPart rows (eOf chi) s hok.2.2.2.2.2.2.2.2.1
  have hc : c.ledgerEmpty = 1 := by
    rw [hR.2.2.2.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.1]; rfl
  obtain ⟨-, r2, r3, -, r5, r6, -, r8, -, r10, r11, r12, -, -⟩ := hR
  refine ⟨?_, r2, r3, r2, r5, r6, rfl, r8, rfl, r10, r11, r12, ?_, rfl⟩
  · show (((rows + 1 : ℕ) : F P)).val = rows + 1
    exact ZMod.val_natCast_of_lt hrows
  · show c.ledgerEmpty = bitOf (K9.ledgerEmpty (drawPart rows (eOf chi) s).F)
    rw [hl, hc]; rfl

/-! ## 6. The main theorems -/

/-- **Soundness of the batching draw.** Cells that stand for the part, the circuit's spec at
`rows = p.rows`, and a round that drew the input's element: upstream's `drawAlone` returns the
record with `drawPart` laid in, and the output cells stand for the new part. -/
theorem draw_sound (X : K9.Lens T) (p : K9.Where) (hrows : p.rows + 1 < P) {t : T} {s : Part}
    (hs : X.get? t = some s) {i : DrawIn (F P)} {o : DrawCells (F P)} (hR : Rel i.st s)
    (hS : Spec p.rows i o) {r : Fmt.RoundView} (hr : r.drawn.elems = [extWordsOf i.chi])
    (gs : List (List (Nat × List UInt64))) :
    (K9.drawAlone (Cl := Cl) X p).decide t [r] gs = .ok (X.set t (drawPart p.rows (eOf i.chi) s)) ∧
      Rel o (drawPart p.rows (eOf i.chi) s) := by
  have hok := (guards_iff hR).1 hS.1
  refine ⟨(decide_ok_iff X p hs hr gs).2 ⟨hok, rfl⟩, ?_⟩
  rw [hS.2]
  exact rel_post hrows hR hok i.chi

/-- **Completeness of the batching draw**: where upstream's `drawAlone` accepts, cells that stand
for the part pass the circuit's tests (its prover assumption). -/
theorem draw_complete (X : K9.Lens T) (p : K9.Where) {t t' : T} {s : Part}
    (hs : X.get? t = some s) {c : DrawCells (F P)} (hR : Rel c s) {r : Fmt.RoundView} {w : Fmt.Ext}
    (hr : r.drawn.elems = [w]) (gs : List (List (Nat × List UInt64)))
    (h : (K9.drawAlone (Cl := Cl) X p).decide t [r] gs = .ok t') : Guards c :=
  (guards_iff hR).2 ((decide_ok_iff X p hs hr gs).1 h).1

/-- The round view of the batching round that drew `chi`: no item, one element. -/
def viewOf (chi : Ext (F P)) : Fmt.RoundView := roundViewOf [] ⟨[extWordsOf chi], [], [], none⟩

theorem kind_batSigma : Fmt.kindOf "BAT-sigma" = some .elems := by decide

/-- The batching round fits its declared round. -/
theorem fits (X : K9.Lens T) (p : K9.Where) (chi : Ext (F P)) :
    roundsFit (K9.drawAlone (T := T) (Cl := Cl) X p).rounds [viewOf chi] = true := by
  simp [K9.drawAlone, K9.entry, roundsFit, viewOf, roundViewOf, Fmt.DeclaredRound.items,
    Fmt.Entry.cut, drawsMarkedNonzeroHaveNonzeroWords, kind_batSigma, Fmt.dsElems]

/-- **The batching draw as a block step** (`Contract.blockStep`, no column): the circuit's spec
gives upstream's step on the round view of the drawn element. -/
theorem draw_step (X : K9.Lens T) (p : K9.Where) (hrows : p.rows + 1 < P) (ft : ℕ) {t : T}
    {s : Part} (hs : X.get? t = some s) {i : DrawIn (F P)} {o : DrawCells (F P)} (hR : Rel i.st s)
    (hS : Spec p.rows i o) :
    Contract.blockStep ft (K9.drawAlone (Cl := Cl) X p) t ([viewOf i.chi], []) =
        some (X.set t (drawPart p.rows (eOf i.chi) s)) ∧
      Rel o (drawPart p.rows (eOf i.chi) s) := by
  refine ⟨?_, (draw_sound (Cl := Cl) X p hrows hs hR hS (r := viewOf i.chi) rfl []).2⟩
  rw [Compose.blockStep_eq_some, Block.step_ok]
  refine ⟨fits X p i.chi, rfl, ?_, rfl⟩
  exact (draw_sound X p hrows hs hR hS (r := noDigest (viewOf i.chi)) rfl _).1

/-- **`batch` is the draw, then `adds`** at the drawn record (for K9-2). -/
theorem batch_decide (X : K9.Lens T) (p : K9.Where) {t : T} {s : Part} (hs : X.get? t = some s)
    (hok : DrawOk s) (claims : T → Except String (List Claim × T)) {r : Fmt.RoundView}
    {w : Fmt.Ext} (hr : r.drawn.elems = [w]) (gs : List (List (Nat × List UInt64))) :
    (K9.batch X p claims).decide t [r] gs =
      (K9.adds (Cl := Claim) X p p.piece "the segment's" claims).decide
        (X.set t (drawPart p.rows (OnBytes.E.ofTriple w) s)) [] [] := by
  show ((K9.drawAlone (Cl := Claim) X p).decide t [r] gs).bind
      (fun t₁ => (K9.adds (Cl := Claim) X p p.piece "the segment's" claims).decide t₁ [] []) = _
  rw [(decide_ok_iff X p hs hr gs).2 ⟨hok, rfl⟩]
  rfl

/-- **`batch` as a block step**: it steps to `t''` iff `adds` does from the drawn record. -/
theorem batch_step (X : K9.Lens T) (p : K9.Where) (ft : ℕ) {t t'' : T}
    {s : Part} (hs : X.get? t = some s) {i : DrawIn (F P)} {o : DrawCells (F P)} (hR : Rel i.st s)
    (hS : Spec p.rows i o) (claims : T → Except String (List Claim × T)) :
    Contract.blockStep ft (K9.batch X p claims) t ([viewOf i.chi], []) = some t'' ↔
      (K9.adds (Cl := Claim) X p p.piece "the segment's" claims).decide
        (X.set t (drawPart p.rows (eOf i.chi) s)) [] [] = .ok t'' := by
  have hok := (guards_iff hR).1 hS.1
  have hd := batch_decide X p hs hok claims (r := noDigest (viewOf i.chi)) rfl
  rw [Compose.blockStep_eq_some, Block.step_ok]
  constructor
  · rintro ⟨-, -, h, -⟩
    exact (hd _).symm.trans h
  · intro h
    exact ⟨fits (Cl := Claim) X p i.chi, rfl, (hd _).trans h, rfl⟩

end FlashVerify.Lane.Batch.K9Batch
