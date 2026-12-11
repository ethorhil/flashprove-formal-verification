import FlashVerify.Serial.ValueLaw

/-!
# The claim's linear layer: Ψ, `claimRun`, the pending door term (Batch, 13 Nov)

Design: `docs/reviews/fable52-delta-format.md` §2 and §5 (lead decision 13 Nov, "Δ FORMAT DECIDED").
The cut carries `decl` (declared coins) and `T` (BASE's running claim); each chunk that lays rows
adds their share Ψ to `T`; the chunk that draws a coin checks it against `decl`. 4.4 owns
`ClaimTie`; this file is the generic layer it reads. Notes: `docs/lane-notes/claim-psi.md`.

Generic over `ValOps`; nothing here reads a form or a cell.

- §1 `Lin ops`: the linear laws of the value operations. `W ops` = a carried row (main, kept).
- §2 `Coins`, `DeclC`, `Lay` (the carried row's recipe map `M` and the linear `finish`),
  `AffineRecipe` (`recipeV = M (coins) carried + own`), `laidOf` (a link's laid rows at the
  closing's output), `carriedOf_split`.
- §3 `runFrom`, `post`, `psi`, `claimRunAt` (open link `n`, carried row `x`, laid value `d`);
  `lay_adds`, `psi_congr`, `close_step`, `claim_end`, `claim_start`; the hist-level `claimRun`
  through an `OpenRead`.
- §4 `pendingDoor`, `TieP` (`T + pending = claim`) and its moves.
- §5 a small concrete instance (`V := Int`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.ClaimPsi

open OnBytes
open FlashVerify.Serial.ValueLaw

/-! ## 1. Linear laws -/

/-- **The linear laws of `ValOps`** (minimal): `add` commutative, associative, `zero` neutral;
`lowV g e` and `scaleV x` additive and `zero ↦ zero`. -/
structure Lin (ops : ValOps) : Prop where
  add_comm : ∀ a b : ops.V, ops.add a b = ops.add b a
  add_assoc : ∀ a b c : ops.V, ops.add (ops.add a b) c = ops.add a (ops.add b c)
  zero_add : ∀ a : ops.V, ops.add ops.zero a = a
  lowV_add : ∀ (g : List E) (e : E) (a b : ops.V),
    ops.lowV g e (ops.add a b) = ops.add (ops.lowV g e a) (ops.lowV g e b)
  lowV_zero : ∀ (g : List E) (e : E), ops.lowV g e ops.zero = ops.zero
  scaleV_add : ∀ (x : E) (a b : ops.V),
    ops.scaleV x (ops.add a b) = ops.add (ops.scaleV x a) (ops.scaleV x b)
  scaleV_zero : ∀ x : E, ops.scaleV x ops.zero = ops.zero

namespace Lin

variable {ops : ValOps} (hL : Lin ops)
include hL

theorem add_zero (a : ops.V) : ops.add a ops.zero = a := by
  rw [hL.add_comm, hL.zero_add]

theorem add4 (a b c d : ops.V) :
    ops.add (ops.add a b) (ops.add c d) = ops.add (ops.add a c) (ops.add b d) := by
  rw [hL.add_assoc a b, ← hL.add_assoc b c d, hL.add_comm b c, hL.add_assoc c b d,
    ← hL.add_assoc a c]

end Lin

/-- A carried row's values: main, kept members (`carriedOf`'s type). -/
abbrev W (ops : ValOps) : Type := ops.V × (Nat → ops.V)

/-- Sum of carried rows, entrywise. -/
def addW (ops : ValOps) (a b : W ops) : W ops :=
  (ops.add a.1 b.1, fun k => ops.add (a.2 k) (b.2 k))

/-- The zero carried row (`carriedOf … 0`). -/
def zeroW (ops : ValOps) : W ops := (ops.zero, fun _ => ops.zero)

section WLaws

variable {ops : ValOps} (hL : Lin ops)
include hL

theorem zeroW_addW (a : W ops) : addW ops (zeroW ops) a = a := by
  unfold addW zeroW
  rw [hL.zero_add]
  exact Prod.ext rfl (funext fun k => hL.zero_add (a.2 k))

theorem addW_zeroW (a : W ops) : addW ops a (zeroW ops) = a := by
  unfold addW zeroW
  rw [hL.add_zero]
  exact Prod.ext rfl (funext fun k => hL.add_zero (a.2 k))

theorem addW_assoc (a b c : W ops) :
    addW ops (addW ops a b) c = addW ops a (addW ops b c) := by
  unfold addW
  rw [hL.add_assoc]
  exact Prod.ext rfl (funext fun k => hL.add_assoc _ _ _)

end WLaws

/-! ## 2. Coins, the layer data, the affine recipe -/

/-- **One link's coins**, as `carriedOf` reads them from a `LinkH`: χ (the batch weight), ε, γ. -/
structure Coins where
  chi : E
  eps : E
  gamma : List E

/-- A blob's coins. -/
def coinsOf (l : LinkH) : Coins := ⟨l.chi, l.eps, l.gamma⟩

/-- **The declared coins** (`decl`): per link (indexed by `Nat`; entries at `n ≥ NL` are never
read), and K12's stage coins (`SC`, Prox's, abstract). -/
structure DeclC (SC : Type) where
  link : Nat → Coins
  stage : SC

/-- **The layer data.** `M pl n c x`: link `n`'s recipe batch restricted to the carried row `x`
(main and kept summands, weighted by `c.chi`'s powers at plan-fixed indices). `finish sc x`: the K12
stages with stage coins `sc` and the write-out, applied to the last carried row. -/
structure Lay (Pl SC : Type) (ops : ValOps) where
  M : Pl → Nat → Coins → W ops → W ops
  finish : SC → W ops → ops.V

/-- **The layer's laws**: `ops` linear, `M` and `finish` linear. -/
structure Lay.Ok {Pl SC : Type} {ops : ValOps} (L : Lay Pl SC ops) : Prop where
  lin : Lin ops
  M_add : ∀ pl n c (a b : W ops), L.M pl n c (addW ops a b) = addW ops (L.M pl n c a) (L.M pl n c b)
  M_zero : ∀ pl n c, L.M pl n c (zeroW ops) = zeroW ops
  finish_add : ∀ sc (a b : W ops),
    L.finish sc (addW ops a b) = ops.add (L.finish sc a) (L.finish sc b)
  finish_zero : ∀ sc, L.finish sc (zeroW ops) = ops.zero

variable {Pl SC StageH : Type} {NL : Nat} {ops : ValOps}

/-- **`AffineRecipe`**: link `n`'s recipe batch is `M` (plan and `l`'s coins only) of the carried
row, plus `own` (the recipe summands of rows laid in link `n`: generators, sample rows, switch
pieces). Discharged later from "the carried row's batch index is plan-fixed". -/
def AffineRecipe (P : Parts Pl NL StageH ops) (L : Lay Pl SC ops)
    (own : Pl → Hist NL StageH → Nat → LinkH → W ops) : Prop :=
  ∀ pl h n l c, P.recipeV pl h n l c = addW ops (L.M pl n (coinsOf l) c) (own pl h n l)

/-- **The step on the carried row** with coins `c`: `M`, then the closing's fold (`lowV γ ε` on
main, the kept factor on kept). -/
def stepW (L : Lay Pl SC ops) (pl : Pl) (n : Nat) (c : Coins) (x : W ops) : W ops :=
  (ops.lowV c.gamma c.eps (L.M pl n c x).1,
    fun k => ops.scaleV (ops.foldKeptFactor c.eps c.gamma) ((L.M pl n c x).2 k))

/-- **A link's laid rows at the closing's output**: `own` folded, plus Δ (main and kept). -/
def laidOf (ops : ValOps) (own : Pl → Hist NL StageH → Nat → LinkH → W ops) (pl : Pl)
    (h : Hist NL StageH) (n : Nat) (l : LinkH) : W ops :=
  (ops.add (ops.lowV l.gamma l.eps (own pl h n l).1) (ops.deltaV l.delta),
    fun k => ops.add (ops.scaleV (ops.foldKeptFactor l.eps l.gamma) ((own pl h n l).2 k))
      (deltaKeptV ops l k))

section Step

variable {L : Lay Pl SC ops} (hO : L.Ok)
include hO

theorem stepW_add (pl : Pl) (n : Nat) (c : Coins) (a b : W ops) :
    stepW L pl n c (addW ops a b) = addW ops (stepW L pl n c a) (stepW L pl n c b) := by
  unfold stepW
  rw [hO.M_add]
  unfold addW
  rw [hO.lin.lowV_add]
  exact Prod.ext rfl (funext fun k => hO.lin.scaleV_add _ _ _)

theorem stepW_zero (pl : Pl) (n : Nat) (c : Coins) : stepW L pl n c (zeroW ops) = zeroW ops := by
  unfold stepW
  rw [hO.M_zero]
  unfold zeroW
  rw [hO.lin.lowV_zero]
  exact Prod.ext rfl (funext fun _ => hO.lin.scaleV_zero _)

/-- **`carriedOf_split`**: closing link `n` with blob `l` gives the step of the carried row with
`l`'s coins plus `l`'s laid rows. -/
theorem carriedOf_split (P : Parts Pl NL StageH ops)
    {own : Pl → Hist NL StageH → Nat → LinkH → W ops} (hA : AffineRecipe P L own) (pl : Pl)
    (h : Hist NL StageH) (n : Nat) (l : LinkH) (hc : h.closedAt n = some l) :
    carriedOf P pl h (n + 1) =
      addW ops (stepW L pl n (coinsOf l) (carriedOf P pl h n)) (laidOf ops own pl h n l) := by
  show (match h.closedAt n with
    | none => _
    | some l => _) = _
  rw [hc]
  simp only
  rw [hA]
  unfold addW stepW laidOf
  rw [hO.lin.lowV_add, hO.lin.add_assoc]
  refine Prod.ext rfl (funext fun k => ?_)
  show ops.add (ops.scaleV _ (ops.add _ _)) _ = ops.add _ (ops.add _ _)
  rw [hO.lin.scaleV_add, hO.lin.add_assoc]
  rfl

end Step

/-! ## 3. The run with the declared coins, Ψ, `claimRunAt` -/

/-- One link's step with `decl`'s coins; past the last link it does nothing. -/
def stepD (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) (n : Nat) (x : W ops) :
    W ops :=
  if n < NL then stepW L pl n (decl.link n) x else x

/-- `k` steps from link `n`. -/
def runK (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) : Nat → Nat → W ops → W ops
  | 0, _, x => x
  | k + 1, n, x => runK L NL pl decl k (n + 1) (stepD L NL pl decl n x)

/-- **The run from link `n` to the end** with `decl`'s coins and no further rows. -/
def runFrom (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) (n : Nat) (x : W ops) :
    W ops :=
  runK L NL pl decl (NL - n) n x

/-- **`post n y`**: the carried row `y` entering link `n`, run to the end, finished. -/
def post (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) (n : Nat) (y : W ops) :
    ops.V :=
  L.finish decl.stage (runFrom L NL pl decl n y)

/-- **Ψ**: the share in the final claim of a value `v` laid in link `n` (at the closing's output,
i.e. already folded with link `n`'s coins): pushed through links `n + 1, …` and finished. -/
def psi (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) (n : Nat) (v : W ops) :
    ops.V :=
  post L NL pl decl (n + 1) v

/-- **`claimRunAt n x d`**: close the open link `n` with `decl`'s coins, carried row `x` and laid
value `d`, run to the end with `decl`'s coins and no further rows, finish. With `n ≥ NL` (all
closed) it is `finish (x + d)`. -/
def claimRunAt (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) (n : Nat)
    (x d : W ops) : ops.V :=
  post L NL pl decl (n + 1) (addW ops (stepD L NL pl decl n x) d)

section Run

variable {L : Lay Pl SC ops} (pl : Pl) (decl : DeclC SC)

theorem runFrom_succ {n : Nat} (hn : n < NL) (x : W ops) :
    runFrom L NL pl decl n x = runFrom L NL pl decl (n + 1) (stepD L NL pl decl n x) := by
  unfold runFrom
  rw [show NL - n = (NL - (n + 1)) + 1 by omega]
  rfl

theorem runFrom_ge {n : Nat} (hn : NL ≤ n) (x : W ops) : runFrom L NL pl decl n x = x := by
  unfold runFrom
  rw [show NL - n = 0 by omega]
  rfl

theorem stepD_ge {n : Nat} (hn : NL ≤ n) (x : W ops) : stepD L NL pl decl n x = x := by
  unfold stepD
  rw [if_neg (by omega)]

/-- `post n y = post (n + 1) (stepD n y)`, at every `n`. -/
theorem post_step (n : Nat) (y : W ops) :
    post L NL pl decl n y = post L NL pl decl (n + 1) (stepD L NL pl decl n y) := by
  unfold post
  by_cases hn : n < NL
  · rw [runFrom_succ pl decl hn]
  · rw [stepD_ge pl decl (by omega), runFrom_ge pl decl (by omega),
      runFrom_ge pl decl (by omega)]

variable (hO : L.Ok)
include hO

theorem stepD_add (n : Nat) (a b : W ops) :
    stepD L NL pl decl n (addW ops a b) =
      addW ops (stepD L NL pl decl n a) (stepD L NL pl decl n b) := by
  unfold stepD
  split
  · exact stepW_add hO pl n _ a b
  · rfl

theorem stepD_zero (n : Nat) : stepD L NL pl decl n (zeroW ops) = zeroW ops := by
  unfold stepD
  split
  · exact stepW_zero hO pl n _
  · rfl

theorem runK_add (k : Nat) : ∀ (n : Nat) (a b : W ops),
    runK L NL pl decl k n (addW ops a b) =
      addW ops (runK L NL pl decl k n a) (runK L NL pl decl k n b) := by
  induction k with
  | zero => intro n a b; rfl
  | succ k ih =>
    intro n a b
    show runK L NL pl decl k (n + 1) (stepD L NL pl decl n (addW ops a b)) = _
    rw [stepD_add pl decl hO, ih]
    rfl

theorem runK_zero (k : Nat) : ∀ n : Nat, runK L NL pl decl k n (zeroW ops) = zeroW ops := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    show runK L NL pl decl k (n + 1) (stepD L NL pl decl n (zeroW ops)) = _
    rw [stepD_zero pl decl hO, ih]

theorem post_add (n : Nat) (a b : W ops) :
    post L NL pl decl n (addW ops a b) =
      ops.add (post L NL pl decl n a) (post L NL pl decl n b) := by
  unfold post runFrom
  rw [runK_add pl decl hO, hO.finish_add]

theorem post_zero (n : Nat) : post L NL pl decl n (zeroW ops) = ops.zero := by
  unfold post runFrom
  rw [runK_zero pl decl hO, hO.finish_zero]

/-- Ψ is additive. -/
theorem psi_add (n : Nat) (a b : W ops) :
    psi L NL pl decl n (addW ops a b) =
      ops.add (psi L NL pl decl n a) (psi L NL pl decl n b) :=
  post_add pl decl hO (n + 1) a b

/-- Ψ of zero is zero. -/
theorem psi_zero (n : Nat) : psi L NL pl decl n (zeroW ops) = ops.zero :=
  post_zero pl decl hO (n + 1)

/-- **`claimRunAt` splits**: the carried row's share plus the laid value's Ψ. -/
theorem claimRunAt_eq (n : Nat) (x d : W ops) :
    claimRunAt L NL pl decl n x d =
      ops.add (post L NL pl decl n x) (psi L NL pl decl n d) := by
  unfold claimRunAt psi
  rw [post_add pl decl hO, ← post_step]

/-- **`lay_adds`** (row adds its Ψ): laying a value `v` in the open link `n` moves the claim by
`psi n v`. -/
theorem lay_adds (n : Nat) (x d v : W ops) :
    claimRunAt L NL pl decl n x (addW ops d v) =
      ops.add (claimRunAt L NL pl decl n x d) (psi L NL pl decl n v) := by
  rw [claimRunAt_eq pl decl hO, claimRunAt_eq pl decl hO, psi_add pl decl hO, hO.lin.add_assoc]

/-- **`claim_end`**: with every link closed (`n ≥ NL`) and nothing pending, `claimRunAt` is
`finish` of the carried row. -/
theorem claim_end {n : Nat} (hn : NL ≤ n) (x : W ops) :
    claimRunAt L NL pl decl n x (zeroW ops) = L.finish decl.stage x := by
  unfold claimRunAt post
  rw [stepD_ge pl decl hn, addW_zeroW hO.lin, runFrom_ge pl decl (by omega)]

/-- **`claim_start`**: zero carried row, nothing laid: the claim is zero (chain start `T := 0`). -/
theorem claim_start (n : Nat) : claimRunAt L NL pl decl n (zeroW ops) (zeroW ops) = ops.zero := by
  rw [claimRunAt_eq pl decl hO, post_zero pl decl hO, psi_zero pl decl hO, hO.lin.add_zero]

end Run

section Congr

variable {L : Lay Pl SC ops} (pl : Pl)

theorem runK_congr (decl decl' : DeclC SC) (k : Nat) :
    ∀ (n : Nat), (∀ m, n ≤ m → m < NL → decl.link m = decl'.link m) → ∀ x : W ops,
      runK L NL pl decl k n x = runK L NL pl decl' k n x := by
  induction k with
  | zero => intro n _ x; rfl
  | succ k ih =>
    intro n hc x
    show runK L NL pl decl k (n + 1) (stepD L NL pl decl n x) =
      runK L NL pl decl' k (n + 1) (stepD L NL pl decl' n x)
    have hs : stepD L NL pl decl n x = stepD L NL pl decl' n x := by
      unfold stepD
      split
      · rename_i hn
        rw [hc n (Nat.le_refl n) hn]
      · rfl
    rw [hs]
    exact ih (n + 1) (fun m hm hmN => hc m (by omega) hmN) _

/-- **`psi_congr`**: Ψ of a value laid in link `n` reads only `decl`'s coins of links `> n` (and the
stage coins). The value itself is folded with link `n`'s coins, so a row's Ψ reads links `≥ n`. -/
theorem psi_congr (decl decl' : DeclC SC) (n : Nat)
    (hc : ∀ m, n < m → m < NL → decl.link m = decl'.link m) (hs : decl.stage = decl'.stage)
    (v : W ops) : psi L NL pl decl n v = psi L NL pl decl' n v := by
  unfold psi post runFrom
  rw [hs, runK_congr pl decl decl' _ (n + 1) (fun m hm hmN => hc m (by omega) hmN)]

/-- `claimRunAt` at open link `n` reads only `decl`'s coins of links `≥ n` and the stage coins. -/
theorem claimRunAt_congr (decl decl' : DeclC SC) (n : Nat)
    (hc : ∀ m, n ≤ m → m < NL → decl.link m = decl'.link m) (hs : decl.stage = decl'.stage)
    (x d : W ops) : claimRunAt L NL pl decl n x d = claimRunAt L NL pl decl' n x d := by
  have h0 : stepD L NL pl decl n x = stepD L NL pl decl' n x := by
    unfold stepD
    split
    · rename_i hn
      rw [hc n (Nat.le_refl n) hn]
    · rfl
  unfold claimRunAt
  rw [h0]
  exact psi_congr pl decl decl' n (fun m hm hmN => hc m (by omega) hmN) hs _

end Congr

/-! ### The claim on a hist -/

/-- **The claim of hist `h` at open link `n` with laid value `d`.** -/
def claimAt (P : Parts Pl NL StageH ops) (L : Lay Pl SC ops) (pl : Pl) (decl : DeclC SC)
    (h : Hist NL StageH) (n : Nat) (d : W ops) : ops.V :=
  claimRunAt L NL pl decl n (carriedOf P pl h n) d

/-- **`close_step`** (closing keeps the claim): closing link `n` with blob `l` whose coins are
`decl`'s, when the laid value `d` was `l`'s laid rows, leaves the claim unchanged; the next link
opens with nothing laid. -/
theorem close_step {L : Lay Pl SC ops} (hO : L.Ok) (P : Parts Pl NL StageH ops)
    (hP : P.RecipeLocal) {own : Pl → Hist NL StageH → Nat → LinkH → W ops}
    (hA : AffineRecipe P L own) (pl : Pl) (decl : DeclC SC) (h : Hist NL StageH) (n : Fin NL)
    (l : LinkH) (hcoin : coinsOf l = decl.link n) :
    claimAt P L pl decl (h.close n l) (n.val + 1) (zeroW ops) =
      claimAt P L pl decl h n.val (laidOf ops own pl (h.close n l) n.val l) := by
  unfold claimAt
  rw [claimRunAt_eq pl decl hO, psi_zero pl decl hO, hO.lin.add_zero,
    carriedOf_split hO P hA pl _ n.val l (Hist.closedAt_close_self h n l),
    valueOf_close_keep P hP pl h n l (Nat.le_refl _), hcoin]
  unfold claimRunAt stepD
  rw [if_pos n.isLt]

/-- **`claim_end_hist`**: at the end (all `NL` links closed, nothing laid) the claim is `finish`
of the last carried row: BASE's claim with the stage coins `decl.stage`. -/
theorem claim_end_hist {L : Lay Pl SC ops} (hO : L.Ok) (P : Parts Pl NL StageH ops) (pl : Pl)
    (decl : DeclC SC) (h : Hist NL StageH) :
    claimAt P L pl decl h NL (zeroW ops) = L.finish decl.stage (carriedOf P pl h NL) :=
  claim_end pl decl hO (Nat.le_refl NL) _

/-- **Reading the open link off a hist** (4.4's choice): its index (`NL` once all are closed) and
the value at the closing's output of the rows laid in it so far, folded with the given coins. -/
structure OpenRead (Pl : Type) (NL : Nat) (StageH : Type) (ops : ValOps) where
  idx : Hist NL StageH → Nat
  laid : Pl → Hist NL StageH → Coins → W ops

/-- **`claimRun`** on a hist: close the open link with `decl`'s coins and its laid rows, run to the
end with `decl`'s coins and no further rows, finish. -/
def claimRun (Q : OpenRead Pl NL StageH ops) (P : Parts Pl NL StageH ops) (L : Lay Pl SC ops)
    (pl : Pl) (decl : DeclC SC) (h : Hist NL StageH) : ops.V :=
  claimAt P L pl decl h (Q.idx h) (Q.laid pl h (decl.link (Q.idx h)))

/-- **`lay_adds_hist`**: a hist move that keeps the open link and the blobs below it and adds the
value `r c` to the laid rows (under coins `c`) adds `psi n (r (decl n))` to `claimRun`. -/
theorem lay_adds_hist {L : Lay Pl SC ops} (hO : L.Ok) (Q : OpenRead Pl NL StageH ops)
    (P : Parts Pl NL StageH ops) (hP : P.RecipeLocal) (pl : Pl) (decl : DeclC SC)
    (h h' : Hist NL StageH) (r : Coins → W ops) (hi : Q.idx h' = Q.idx h)
    (hb : ∀ m, m < Q.idx h → h'.closedAt m = h.closedAt m)
    (hl : ∀ c, Q.laid pl h' c = addW ops (Q.laid pl h c) (r c)) :
    claimRun Q P L pl decl h' =
      ops.add (claimRun Q P L pl decl h) (psi L NL pl decl (Q.idx h) (r (decl.link (Q.idx h)))) := by
  unfold claimRun claimAt
  rw [hi, hl, carriedOf_congr P hP pl (Q.idx h) hb]
  exact lay_adds pl decl hO _ _ _ _

/-- **`close_step_hist`**: closing the open link `n` with blob `l` (coins = `decl`'s) keeps
`claimRun`, when the reader's laid value before is `l`'s laid rows and after is zero. -/
theorem close_step_hist {L : Lay Pl SC ops} (hO : L.Ok) (Q : OpenRead Pl NL StageH ops)
    (P : Parts Pl NL StageH ops) (hP : P.RecipeLocal)
    {own : Pl → Hist NL StageH → Nat → LinkH → W ops} (hA : AffineRecipe P L own) (pl : Pl)
    (decl : DeclC SC) (h : Hist NL StageH) (n : Fin NL) (l : LinkH)
    (hcoin : coinsOf l = decl.link n) (hi : Q.idx h = n.val) (hi' : Q.idx (h.close n l) = n.val + 1)
    (hlaid : Q.laid pl h (decl.link n) = laidOf ops own pl (h.close n l) n.val l)
    (hlaid' : ∀ c, Q.laid pl (h.close n l) c = zeroW ops) :
    claimRun Q P L pl decl (h.close n l) = claimRun Q P L pl decl h := by
  unfold claimRun
  rw [hi', hlaid', hi, hlaid]
  exact close_step hO P hP hA pl decl h n l hcoin

/-- **`claimRun_end`**: open index `NL`, nothing laid: `claimRun` is BASE's claim. -/
theorem claimRun_end {L : Lay Pl SC ops} (hO : L.Ok) (Q : OpenRead Pl NL StageH ops)
    (P : Parts Pl NL StageH ops) (pl : Pl) (decl : DeclC SC) (h : Hist NL StageH)
    (hi : Q.idx h = NL) (hlaid : Q.laid pl h (decl.link NL) = zeroW ops) :
    claimRun Q P L pl decl h = L.finish decl.stage (carriedOf P pl h NL) := by
  unfold claimRun
  rw [hi, hlaid]
  exact claim_end_hist hO P pl decl h

/-! ## 4. The pending door term -/

/-- **`pendingDoor`**: the Ψ-sum of rows laid but not yet added to `T` (each with its link). -/
def pendingDoor (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) :
    List (Nat × W ops) → ops.V
  | [] => ops.zero
  | r :: rs => ops.add (psi L NL pl decl r.1 r.2) (pendingDoor L NL pl decl rs)

/-- **The tie with pending rows**: `T + pending = claim`. -/
def TieP (L : Lay Pl SC ops) (NL : Nat) (pl : Pl) (decl : DeclC SC) (T : ops.V)
    (rs : List (Nat × W ops)) (claim : ops.V) : Prop :=
  ops.add T (pendingDoor L NL pl decl rs) = claim

section Pending

variable {L : Lay Pl SC ops} (pl : Pl) (decl : DeclC SC) (hO : L.Ok)
include hO

/-- **Plain form**: nothing pending, `T = claim`. -/
theorem tieP_nil (T claim : ops.V) : TieP L NL pl decl T [] claim ↔ T = claim := by
  unfold TieP pendingDoor
  rw [hO.lin.add_zero]

/-- Lay a row in link `n` and add its Ψ at once. -/
theorem tieP_lay_now {T : ops.V} {rs : List (Nat × W ops)} {n : Nat} {x d : W ops}
    (ht : TieP L NL pl decl T rs (claimRunAt L NL pl decl n x d)) (v : W ops) :
    TieP L NL pl decl (ops.add T (psi L NL pl decl n v)) rs
      (claimRunAt L NL pl decl n x (addW ops d v)) := by
  unfold TieP at *
  rw [lay_adds pl decl hO, ← ht, hO.lin.add_assoc, hO.lin.add_comm (psi L NL pl decl n v),
    ← hO.lin.add_assoc]

/-- Lay a row in link `n` and leave its Ψ pending (door rows of chunk C). -/
theorem tieP_lay_pending {T : ops.V} {rs : List (Nat × W ops)} {n : Nat} {x d : W ops}
    (ht : TieP L NL pl decl T rs (claimRunAt L NL pl decl n x d)) (v : W ops) :
    TieP L NL pl decl T ((n, v) :: rs) (claimRunAt L NL pl decl n x (addW ops d v)) := by
  unfold TieP at *
  rw [lay_adds pl decl hO, ← ht]
  show ops.add T (ops.add (psi L NL pl decl n v) (pendingDoor L NL pl decl rs)) = _
  rw [hO.lin.add_comm (psi L NL pl decl n v), ← hO.lin.add_assoc]

/-- **Adding a pending row's Ψ** moves it from pending to `T`. -/
theorem tieP_add_pending {T claim : ops.V} {m : Nat} {v : W ops} {rs : List (Nat × W ops)}
    (ht : TieP L NL pl decl T ((m, v) :: rs) claim) :
    TieP L NL pl decl (ops.add T (psi L NL pl decl m v)) rs claim := by
  unfold TieP at *
  rw [← ht, hO.lin.add_assoc]
  rfl

/-- Adding all pending Ψs at once leaves the plain form. -/
theorem tieP_add_all {T claim : ops.V} {rs : List (Nat × W ops)}
    (ht : TieP L NL pl decl T rs claim) :
    TieP L NL pl decl (ops.add T (pendingDoor L NL pl decl rs)) [] claim := by
  unfold TieP at *
  show ops.add _ ops.zero = _
  rw [hO.lin.add_zero, ht]

/-- Pending is additive over appending. -/
theorem pendingDoor_append (rs ss : List (Nat × W ops)) :
    pendingDoor L NL pl decl (rs ++ ss) =
      ops.add (pendingDoor L NL pl decl rs) (pendingDoor L NL pl decl ss) := by
  induction rs with
  | nil => exact (hO.lin.zero_add _).symm
  | cons r rs ih =>
    show ops.add _ (pendingDoor L NL pl decl (rs ++ ss)) = ops.add (ops.add _ _) _
    rw [ih, hO.lin.add_assoc]

/-- The pending rows of one link `n` read as the Ψ of their sum. -/
theorem pendingDoor_one_link (n : Nat) (vs : List (W ops)) :
    pendingDoor L NL pl decl (vs.map fun v => (n, v)) =
      psi L NL pl decl n (vs.foldr (addW ops) (zeroW ops)) := by
  induction vs with
  | nil => exact (psi_zero pl decl hO n).symm
  | cons v vs ih =>
    show ops.add _ (pendingDoor L NL pl decl (vs.map fun v => (n, v))) = _
    rw [ih]
    exact (psi_add pl decl hO n v _).symm

end Pending

/-! ## 5. A concrete instance -/

namespace Inst

/-- Integer values: `lowV` doubles, `scaleV` triples, Δ reads zero. -/
def opsZ : ValOps where
  V := Int
  zero := 0
  add := (· + ·)
  lowV := fun _ _ v => 2 * v
  scaleV := fun _ v => 3 * v
  foldKeptFactor := fun e _ => e
  deltaV := fun _ => 0

theorem linZ : Lin opsZ where
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  lowV_add := fun _ _ a b => Int.mul_add 2 a b
  lowV_zero := fun _ _ => Int.mul_zero 2
  scaleV_add := fun _ a b => Int.mul_add 3 a b
  scaleV_zero := fun _ => Int.mul_zero 3

/-- `M` is the identity on the carried row; `finish` reads the main value. -/
def layZ : Lay Unit Unit opsZ where
  M := fun _ _ _ x => x
  finish := fun _ x => x.1

theorem layZ_ok : layZ.Ok where
  lin := linZ
  M_add := fun _ _ _ _ _ => rfl
  M_zero := fun _ _ _ => rfl
  finish_add := fun _ _ _ => rfl
  finish_zero := fun _ => rfl

/-- The recipe is the carried row itself (no own summands); no open or sample rows. -/
def partsZ : Parts Unit 2 Unit opsZ where
  recipeV := fun _ _ _ _ c => c
  openRowV := fun _ _ _ _ _ => (0 : Int)
  sampleRowV := fun _ _ _ _ _ => (0 : Int)

theorem partsZ_local : partsZ.RecipeLocal := fun _ _ _ _ _ _ _ => rfl

theorem partsZ_affine : AffineRecipe partsZ layZ (fun _ _ _ _ => zeroW opsZ) := by
  intro pl h n l c
  exact (addW_zeroW linZ c).symm

/-- A reader that says the open link is the first unclosed one, with nothing laid. -/
def readZ : OpenRead Unit 2 Unit opsZ where
  idx := fun h => if (h.closedAt 0).isSome then (if (h.closedAt 1).isSome then 2 else 1) else 0
  laid := fun _ _ _ => zeroW opsZ

/-- Ψ in the instance: a value `1` laid in link 0 passes link 1's fold once (`lowV` doubles). -/
example (decl : DeclC Unit) :
    psi layZ 2 () decl 0 ((1 : Int), fun _ => (0 : Int)) = (2 : Int) := rfl

/-- The end lemma, instantiated. -/
theorem claimRun_end_Z (decl : DeclC Unit) (h : Hist 2 Unit) (hi : readZ.idx h = 2) :
    claimRun readZ partsZ layZ () decl h = (carriedOf partsZ () h 2).1 :=
  claimRun_end layZ_ok readZ partsZ () decl h hi rfl

/-- The row law, instantiated. -/
theorem lay_adds_Z (decl : DeclC Unit) (n : Nat) (x d v : W opsZ) :
    claimRunAt layZ 2 () decl n x (addW opsZ d v) =
      opsZ.add (claimRunAt layZ 2 () decl n x d) (psi layZ 2 () decl n v) :=
  lay_adds () decl layZ_ok n x d v

end Inst

end FlashVerify.Lane.Batch.ClaimPsi
