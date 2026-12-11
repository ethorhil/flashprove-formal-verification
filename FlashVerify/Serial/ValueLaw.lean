import FlashVerify.Serial.Erase
import FlashVerify.Lane.Batch.K10Delta

/-!
# The value law's definitions (value law r2/r2b §2–§3; 4.4, draft)

**Definitions only.** What each stored form's values are: a history of per-link blobs (`Hist`)
pins them through `valueOf`, at the slot `slotOf` gives each form position (`FPos`,
`Serial/Erase.lean`). Design: `docs/lane-notes/value-law-r2.md` §2, §3 and r2b.

- `LinkH` holds the positions and seeds as upstream's closing step reads them
  (`OnBytes.Positions`, `List E`), not `DeltaI` (decided; as Prox's `DeltaX`).
- The value operations and the recipe parts are parameters (`ValOps`, `Parts`): Batch owns
  `recipeV`'s batch/closing part, `lowV`, the kept forms; Enc-SW the switch and sample cases
  (`openRowV`, `sampleRowV`); Prox the stages (`StageH` is a type parameter here).
- `NoFormsLaw` is chains 2/3's law (Prox audit, lane/prox 562f2b2): no stored forms, `Hist := Unit`,
  `Tie := True`.

Proved here: `carriedOf_zero`, `carriedOf_close`, `closedAt_close_self`, `closedAt_close_ne`,
`valueOf_close_keep` (closing link `n` leaves every slot of an earlier closing unchanged).

Checked 12 Nov (single-file `lean` on fresh oleans, no source change needed): no errors, no `sorry`,
axioms `propext` only. Not yet imported by any other file or `FlashVerify.Axioms`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.ValueLaw

open OnBytes
open VerifiableInference.Desc.First (S Here)
open FlashVerify.Lane.Batch.K10Delta (DeltaRaw)

/-! ## 1. The hist -/

/-- **Blob `n`: what closing link `n` binds** (contract 17's Δ_n plus the coins): the χ/ε/γ draws,
the positions and seeds as upstream's closing step reads them, Δ and the kept members' Δs. -/
structure LinkH where
  chi : E
  eps : E
  gamma : List E
  pos : OnBytes.Positions
  seeds : List E
  delta : DeltaRaw
  deltaKept : List (Nat × DeltaRaw) := []

/-- The open link's part: positions and seeds drawn so far, and the door rows' Δs once written. -/
structure CurH where
  pos : Option OnBytes.Positions := none
  seeds : List E := []
  door : Option (List DeltaRaw) := none

/-- **The hist**: one blob per closed link (`NL` links), the open link's part, and the stages
(`StageH`, Prox's). -/
structure Hist (NL : Nat) (StageH : Type) where
  closed : Fin NL → Option LinkH
  cur : CurH
  stages : List StageH := []

namespace Hist

variable {NL : Nat} {StageH : Type}

/-- Blob `n`, `none` past `NL`. -/
def closedAt (h : Hist NL StageH) (n : Nat) : Option LinkH :=
  if hn : n < NL then h.closed ⟨n, hn⟩ else none

/-- **Closing link `n`**: write blob `n`, reset the open part. -/
def close (h : Hist NL StageH) (n : Fin NL) (l : LinkH) : Hist NL StageH :=
  { h with closed := Function.update h.closed n (some l), cur := {} }

theorem closedAt_close_self (h : Hist NL StageH) (n : Fin NL) (l : LinkH) :
    (h.close n l).closedAt n = some l := by
  simp [closedAt, close, n.isLt]

theorem closedAt_close_ne (h : Hist NL StageH) (n : Fin NL) (l : LinkH) {m : Nat}
    (hm : m ≠ n.val) : (h.close n l).closedAt m = h.closedAt m := by
  unfold closedAt close
  split
  · rename_i hlt
    have : (⟨m, hlt⟩ : Fin NL) ≠ n := fun e => hm (by rw [← e])
    simp [Function.update_of_ne this]
  · rfl

end Hist

/-! ## 2. Slots -/

/-- A form position's slot: the closing that wrote a frame copy's rows (main form, kept member `k`),
an open row of group `g`, a sample row of oracle `o`, or blank. -/
inductive FSlot
  | closingC (n : Nat)
  | closingKept (n k : Nat)
  | openRow (g r m : Nat)
  | sampleRow (o r m : Nat)
  | blank
  deriving DecidableEq, Repr

/-- **The slot of a position**, on the erased state (skeleton). A frame copy is indexed by its
`frame.link`: `ReqFrame.close` (`Req.lean:368`) is `rows`' only writer and sets `link := link + 1`, so
the rows of a copy with `link = n` are what closing `n - 1` carried (`carriedOf … n`; `n = 0`: none).
The finish's open row (paths 15–16) is `.blank`: it stays `default` at every `First.S` cut (K12 runs
inside `atFinish`). Open/sample rows are refined by `rowSrc` inside `openRowV`/`sampleRowV`. -/
def slotOf (e : S) : FPos → FSlot
  | .sample o r m => .sampleRow o r m
  | .open g r m => .openRow g r m
  | .rowsC cp => match frameAt e cp with
    | some f => .closingC f.link
    | none => .blank
  | .rowsKept cp k => match frameAt e cp with
    | some f => .closingKept f.link k
    | none => .blank
  | .finRowC => .blank
  | .finRowKept _ => .blank

/-! ## 3. Values -/

/-- **The value operations** (Batch's): a value domain with zero, `lowV` (`Form.fixLow_val`, Batch
`lowK`), `scaleV`, the kept fold factor, and `deltaV δ` (`gl.val (δ.toForm.entry ·)`). -/
structure ValOps where
  V : Type
  zero : V
  add : V → V → V
  lowV : List E → E → V → V
  scaleV : E → V → V
  foldKeptFactor : E → List E → E
  deltaV : DeltaRaw → V

/-- **The recipe parts** (parameters; Batch and Enc-SW own them). `recipeV pl h n l carried` is the
χ-batch of link `n`'s group in `beginRun`'s order over the recipe summands only (main, kept `k`);
`openRowV`/`sampleRowV` read `rowSrc pl g r` and `h.cur`. -/
structure Parts (Pl : Type) (NL : Nat) (StageH : Type) (ops : ValOps) where
  recipeV : Pl → Hist NL StageH → Nat → LinkH → ops.V × (Nat → ops.V) → ops.V × (Nat → ops.V)
  openRowV : Pl → Hist NL StageH → Nat → Nat → Nat → ops.V
  sampleRowV : Pl → Hist NL StageH → Nat → Nat → Nat → ops.V

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}

/-- Kept member `k`'s Δ in blob `l` (zero if absent). -/
def deltaKeptV (ops : ValOps) (l : LinkH) (k : Nat) : ops.V :=
  match l.deltaKept.lookup k with
  | some d => ops.deltaV d
  | none => ops.zero

/-- **The carried row after closing `n - 1`** (main value, kept values): `carriedOf … 0` is zero (no
closing yet); closing `n` folds the recipe batch at `ε`/`γ` and adds Δ_n. -/
def carriedOf (P : Parts Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH) :
    Nat → ops.V × (Nat → ops.V)
  | 0 => (ops.zero, fun _ => ops.zero)
  | n + 1 => match h.closedAt n with
    | none => (ops.zero, fun _ => ops.zero)
    | some l =>
      let B := P.recipeV pl h n l (carriedOf P pl h n)
      (ops.add (ops.lowV l.gamma l.eps B.1) (ops.deltaV l.delta),
        fun k => ops.add (ops.scaleV (ops.foldKeptFactor l.eps l.gamma) (B.2 k)) (deltaKeptV ops l k))

/-- **A slot's values under a hist.** -/
def valueOf (P : Parts Pl NL StageH ops) (pl : Pl) : FSlot → Hist NL StageH → ops.V
  | .closingC n, h => (carriedOf P pl h n).1
  | .closingKept n k, h => (carriedOf P pl h n).2 k
  | .openRow g r m, h => P.openRowV pl h g r m
  | .sampleRow o r m, h => P.sampleRowV pl h o r m
  | .blank, _ => ops.zero

theorem carriedOf_zero (P : Parts Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH) :
    carriedOf P pl h 0 = (ops.zero, fun _ => ops.zero) := rfl

/-- **`carriedOf_close`** (by definition): after closing link `n` with blob `l`, the carried row at
`n + 1` is the fold of `l`'s recipe batch plus Δ_n, the batch read under the closed hist. -/
theorem carriedOf_close (P : Parts Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH) (n : Fin NL)
    (l : LinkH) :
    carriedOf P pl (h.close n l) (n.val + 1) =
      let h' := h.close n l
      let B := P.recipeV pl h' n l (carriedOf P pl h' n)
      (ops.add (ops.lowV l.gamma l.eps B.1) (ops.deltaV l.delta),
        fun k => ops.add (ops.scaleV (ops.foldKeptFactor l.eps l.gamma) (B.2 k)) (deltaKeptV ops l k)) := by
  show (match (h.close n l).closedAt n.val with
    | none => _
    | some l => _) = _
  rw [Hist.closedAt_close_self]

/-- `recipeV` reads only the blobs before its link (Batch's obligation; stated, not assumed here). -/
def Parts.RecipeLocal (P : Parts Pl NL StageH ops) : Prop :=
  ∀ pl (h h' : Hist NL StageH) n l c,
    (∀ m, m < n → h.closedAt m = h'.closedAt m) → P.recipeV pl h n l c = P.recipeV pl h' n l c

/-- Earlier carried rows agree on hists that agree on the blobs before them. -/
theorem carriedOf_congr (P : Parts Pl NL StageH ops) (hP : P.RecipeLocal) (pl : Pl)
    {h h' : Hist NL StageH} :
    ∀ (n : Nat), (∀ m, m < n → h.closedAt m = h'.closedAt m) →
      carriedOf P pl h n = carriedOf P pl h' n
  | 0, _ => rfl
  | n + 1, he => by
    have ih := carriedOf_congr P hP pl n (fun m hm => he m (Nat.lt_succ_of_lt hm))
    have hn := he n (Nat.lt_succ_self n)
    unfold carriedOf
    rw [hn]
    cases h'.closedAt n with
    | none => rfl
    | some l =>
      simp only
      rw [ih, hP pl h h' n l _ (fun m hm => he m (Nat.lt_succ_of_lt hm))]

/-- **`valueOf_close_keep`**: closing link `n` keeps the value of every closing slot at or before
`n` (`recipeV` local). -/
theorem valueOf_close_keep (P : Parts Pl NL StageH ops) (hP : P.RecipeLocal) (pl : Pl)
    (h : Hist NL StageH) (n : Fin NL) (l : LinkH) {j : Nat} (hj : j ≤ n.val) :
    carriedOf P pl (h.close n l) j = carriedOf P pl h j :=
  carriedOf_congr P hP pl j fun m hm =>
    Hist.closedAt_close_ne h n l (Nat.ne_of_lt (Nat.lt_of_lt_of_le hm hj))

/-! ## 4. Tie and invariant (chain 1) -/

/-- **The tie**: every stored form's values are its slot's values under the hist. `formVals` reads a
form's values (Batch's). -/
def FormTie (formVals : Form → ops.V) (P : Parts Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH)
    (s : S) : Prop :=
  ∀ p c, formAt s p = some c → formVals c = valueOf P pl (slotOf (eraseForms s) p) h

/-- Every stored form's tensors are in order. -/
def OrderAll (s : S) : Prop := ∀ p c, formAt s p = some c → OnBytes.Slice.ProxRun.OrderForm c

/-- **The form invariant**: order, shape validity (`ShapeOk s p c`: K12Shape's
`FormOk (widthAt (eraseForms s) p) (shape c)`, a parameter here) and row validity on the erased
state (`RowsValid`: `Means.rowInB` on every open and out-of-run sample row, a parameter here). -/
def InvF (ShapeOk : S → FPos → Form → Prop) (RowsValid : S → Prop) (s : S) : Prop :=
  OrderAll s ∧ (∀ p c, formAt s p = some c → ShapeOk s p c) ∧ RowsValid (eraseForms s)

/-! ## 5. Chains 2 and 3: no forms -/

/-- A Statement holds no form (paths 1–2 empty). -/
def StNoForms (st : Statement) : Prop := ∀ p c, stFormAt st p = some c → c = {}

/-- **The law of a form-free chain** (Prox audit, lane/prox 562f2b2): for `FirstEnd₃`, `K14.St` and
`S₃`, each state's statement holds no form, so the hist is `Unit` and the tie is `True`; `NoForms`
goes into `Inv`. `stOf` is `(·.st)` for each of the three. -/
structure NoFormsLaw (σ : Type) where
  stOf : σ → Statement

namespace NoFormsLaw

variable {σ : Type}

abbrev Hist (_ : NoFormsLaw σ) : Type := Unit
def Tie (_ : NoFormsLaw σ) (_ : Unit) (_ : σ) : Prop := True
def NoForms (L : NoFormsLaw σ) (s : σ) : Prop := StNoForms (L.stOf s)

theorem tie (L : NoFormsLaw σ) (s : σ) : L.Tie () s := trivial

end NoFormsLaw

end FlashVerify.Serial.ValueLaw
