import FlashVerify.Lane.Batch.FormRecipe
import Johnson.Desc.Own.Send

/-!
# SW-PSI interface: Ψ of a row (definitions and open specs)

Statements and status: `docs/lane-notes/SW-PSI.md` §8, §9. Upstream (read-only, pinned `9e2bdd8f`):
`OnBytes/Iop/Cs.lean` (`switchLift`, `switchGenerators`), `OnBytes/Iop/Ground.lean`
(`addToGroupRow`, `addFormTo`, `addTermTo`, `addEntryTo`), `OnBytes/Iop/Fold.lean` (`foldOutput`),
`Johnson/Desc/Own/Send.lean` (`formMade`, `padMade`).

Ψ(row) = the row's share of BASE's claim: its form pushed through every later step with the declared
coins. Here up to the finish switch's input (after closing 24); the K12 stages are not here.
- Coins `SwCoins` (a projection of Batch's `DeclC`), plan `LinkPlan` per link, row index `i`.
- Upstream side: `liftF`, `closeF`, `carryF`, `laterF`, `genF` (main generator form), `rowC` and
  `psiRow` (any `Row`, through upstream's `addToGroupRow`).
- Recipe side (Batch's `RT`/`RF`, read through `ρ`): `psiMain`, `pushRT` (one piece's closed form).
- Specs as `Prop`s: `MainPsiSpec` (proved in `SwPsi.lean`), `SamplePsiSpec` (open).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.SwPsi

open OnBytes
open OnBytes.Model (Reading)
open FlashVerify.Lane.Batch.FormRecipe

/-! ## 1. Coins and plan -/

/-- One closing's declared coins: χ (the BAT draw), ε, γ (as Batch's `Coins`). -/
structure SwCoin where
  chi : E
  eps : E
  gamma : List E

/-- The declared coins as K2's Ψ reads them: per closing m, and K12's stage coins (abstract, not
read here). Field for field a projection of Batch's `DeclC` (`link`, `stage`). -/
structure SwCoins (SC : Type) where
  link : Nat → SwCoin
  stage : SC

/-- Link m's layout (plan, (c)): the switch into link m (`switchLift`'s `vars cut trb tb`) and
closing m's move of the group's form (`addFormTo`: `insertChoice a (k - a) (first / 2^a)`). -/
structure LinkPlan where
  vars : Nat
  cut : RowCut
  trb : Nat
  tb : Nat
  a : Nat
  k : Nat
  first : Nat

/-- The last link closing (the next switch is the finish switch). -/
def lastLink : Nat := 24

/-- The batch weight of row `i`: χ^i, as a running product from 1. -/
def wPow (x : E) : Nat → E
  | 0 => oneE
  | i + 1 => mulE (wPow x i) x

/-- The plan's shape facts at a link (all (c); `gamma.length = k` is also the D chunk's check that
the drawn γ, of the plan's length k, equals the declared one (a)). -/
def LinkOk (p : LinkPlan) (c : SwCoin) : Prop :=
  p.cut.bits = 0 ∧ p.a = p.trb ∧ p.trb ≤ p.k ∧ c.gamma.length = p.k

/-- The plan's row bits that γ fixes at a closing: the switch's row choice, then `onGroup`'s. -/
def rowVal (p : LinkPlan) : Nat := p.cut.firstRow % 2 ^ p.trb + 2 ^ p.trb * (p.first / 2 ^ p.a)

/-- The zero pairs a switch puts in above the first `vars` pairs. -/
def zc (p : LinkPlan) : Nat := p.tb - (p.vars + p.trb)

/-! ## 2. Upstream side: the later steps, by upstream's operations -/

/-- A switch's move (`switchLift`) by link m's plan. -/
def liftF (p : LinkPlan) (G : Form) : Form := switchLift G p.vars p.cut p.trb p.tb

/-- **The main generator row's form** at a draw (`switchGenerators`: `f` the code's squares at the
position, `s` the message scale). -/
def genF (p : LinkPlan) (f : List F) (s : E) : Form :=
  liftF p (Form.ofTensor (Tensor.product (f.take p.vars) s))

/-- **One row's share of a closing**: `addFormTo`'s move and batch weight χ^i, then
`foldOutput`'s `fixLow γ ε`. -/
def closeF (c : SwCoin) (p : LinkPlan) (i : Nat) (G : Form) : Form :=
  ((G.insertChoice p.a (p.k - p.a) (p.first / 2 ^ p.a)).scale (wPow c.chi i)).fixLow c.gamma c.eps

/-- **The carried steps** after closing n: for m = n+1, n+2, …, switch m's lift and closing m, where
the row is part of the carried row (batch index 0, weight χ^0). -/
def carryF {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n : Nat) (G : Form) : Nat → Form
  | 0 => G
  | r + 1 => closeF (C.link (n + r + 1)) (P (n + r + 1)) 0
      (liftF (P (n + r + 1)) (carryF C P n G r))

/-- **The later steps** of a form laid on group g_n at batch index `i`: closing n, then the carried
steps. -/
def laterF {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (G : Form) (r : Nat) : Form :=
  carryF C P n (closeF (C.link n) (P n) i G) r

/-- **A row's share in `c` after closing n** (generic in the row's kind): the row alone batched onto
group layout `L` at weight χ_n^i (upstream's `addToGroupRow`, from an empty accumulator), then
`foldOutput`'s `fixLow γ_n ε_n`. Kept members' parts (`acc.kept`) and mask parts (`acc.d`) are not
in it. Nothing if upstream's batch refuses the row. -/
def rowC (S : Statement) (L : GroupLayout) (c : SwCoin) (i : Nat) (row : Row) : Option Form :=
  (addToGroupRow S L row (wPow c.chi i) {}).map fun acc => acc.c.fixLow c.gamma c.eps

/-- **A row's share at the finish switch's input** (after closing 24): `rowC`, then the carried
steps. -/
def psiRow {SC : Type} (S : Statement) (L : GroupLayout) (C : SwCoins SC) (P : Nat → LinkPlan)
    (n i : Nat) (row : Row) : Option Form :=
  (rowC S L (C.link n) i row).map fun G => carryF C P n G (lastLink - n)

/-- The form on kept member `o` in a group row's kept list, found by oracle number as upstream's
`onKept` and `switchCarried` find it; the empty form if `o` has none. -/
def keptOf (kept : Array KeptForm) (o : Nat) : Form :=
  ((kept.find? (·.oracle == o)).map (·.c)).getD {}

/-- **A row's share on kept member `o`'s own main table after closing n** (the kept counterpart of
`rowC`): the row alone batched onto group layout `L` at weight χ_n^i (upstream's `addToGroupRow`,
from an empty accumulator), the form it leaves on `o` in `acc.kept`, then `foldOutput`'s kept
scaling `foldKeptFactor ε_n γ_n` (`= ε_n · Π(1 − γ_t)`, `Fold.lean:88`, `:341`).
Covers: the parts of the row on `o`'s main table, when `o` is a kept member of `L`. Excludes: the
mask parts (to `acc.d`), the row's parts on `c` (that is `rowC`) and on other kept members, and
everything after closing n (switch n+1's `switchAddKept`, which moves this form onto the new
oracle message `anew` with pad corrections, is not modelled here). Nothing if upstream's batch
refuses the row. -/
def rowK (S : Statement) (L : GroupLayout) (c : SwCoin) (i o : Nat) (row : Row) : Option Form :=
  (addToGroupRow S L row (wPow c.chi i) {}).map fun acc =>
    (keptOf acc.kept o).scale (foldKeptFactor c.eps c.gamma)

/-! ## 3. Recipe side: Ψ -/

section Recipe

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- `z` zero pairs put in after the first `v` pairs. -/
def padZ (Q : List (K × K)) (v z : Nat) : List (K × K) := Q.take v ++ choiceK z 0 ++ Q.drop v

/-- The column pairs after closing n + r: the switches' zero pads put in. -/
def padSteps (P : Nat → LinkPlan) (n : Nat) (fp : List (K × K)) : Nat → List (K × K)
  | 0 => padZ fp (P n).vars (zc (P n))
  | r + 1 => padZ (padSteps P n fp r) (P (n + r + 1)).vars (zc (P (n + r + 1)))

/-- The zero pairs put in up to closing n + r. -/
def zsum (P : Nat → LinkPlan) (n : Nat) : Nat → Nat
  | 0 => zc (P n)
  | r + 1 => zsum P n r + zc (P (n + r + 1))

/-- The column count after closing n + r (plan). -/
def cols (P : Nat → LinkPlan) (n r : Nat) : Nat := (P n).vars + zsum P n r

/-- The product tensor's pairs `(1, f_t)`. -/
def fpairs (f : List F) : List (K × K) := f.map fun x => (1, ρ.val (ofF x))

/-- Closing m's factor on a row: `ε_m · eq(γ_m; plan row bits)`. -/
def linkFactor {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (m : Nat) : K :=
  ρ.val (C.link m).eps * eqK ((C.link m).gamma.map ρ.val) (rowVal (P m))

/-- **Ψ's scalar**: `ms · χ_n^i · Π_{r ≤ R} linkFactor (n + r)`. -/
def psiScalar {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (ms : K) (R : Nat) : K :=
  ms * ρ.val (C.link n).chi ^ i * ((List.range (R + 1)).map fun r => linkFactor ρ C P (n + r)).prod

/-- **Ψ of the main generator row's form** (link n, batch index `i`, squares `f`, scale `ms`),
after closing 24. -/
def psiMain {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (f : List F) (ms : K) :
    RT K :=
  ⟨psiScalar ρ C P n i ms (lastLink - n),
    padSteps P n (fpairs ρ (f.take (P n).vars)) (lastLink - n)⟩


/-! ## 4. Generic closed form of a piece, and the row-kind specs -/

/-- The later links' factor: `Π_{m=n+1..24} ε_m · eq(γ_m; rowVal (P m))`. -/
def laterScalar {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n : Nat) : K :=
  ((List.range (lastLink - n)).map fun r => linkFactor ρ C P (n + r + 1)).prod

/-- The later switches' zero pads on the column pairs left after closing n. -/
def padFrom (P : Nat → LinkPlan) (n : Nat) (Q : List (K × K)) : List (K × K) :=
  (List.range (lastLink - n)).foldl (fun Q r => padZ Q (P (n + r + 1)).vars (zc (P (n + r + 1)))) Q

/-- The zero pairs the switches after n put in up to switch n + r. -/
def zFrom (P : Nat → LinkPlan) (n r : Nat) : Nat :=
  ((List.range r).map fun r' => zc (P (n + r' + 1))).sum

/-- **Ψ of one piece** (a recipe tensor on group g_n's main table, before closing n's fold, the
group's k row variables lowest): times χ_n^i, fixed at γ_n with ε_n, then the later links' factor
and pads. -/
def pushRT {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (r : RT K) : RT K :=
  ⟨r.scalar * ρ.val (C.link n).chi ^ i *
      (ρ.val (C.link n).eps * fixK r.pairs ((C.link n).gamma.map ρ.val)) * laterScalar ρ C P n,
    padFrom P n (r.pairs.drop (C.link n).gamma.length)⟩

/-- Plan facts (c) for the links after n, starting from `c0` column pairs: each link's shape
(`LinkOk`) and each next code's column count fits. -/
def LaterOk {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n c0 : Nat) : Prop :=
  ∀ r < lastLink - n, LinkOk (P (n + r + 1)) (C.link (n + r + 1)) ∧
    (P (n + r + 1)).vars ≤ c0 + zFrom P n r

/-- **Main generator row (form part), the spec** (proved in `SwPsi.lean`: `mainPsiSpec`). -/
def MainPsiSpec : Prop :=
  ∀ (SC : Type) (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (f : List F) (s : E),
    (∀ r ≤ lastLink - n, LinkOk (P (n + r)) (C.link (n + r))) →
    (P n).vars ≤ f.length →
    (∀ r < lastLink - n, (P (n + r + 1)).vars ≤ cols P n r) →
    Reads ρ (RF.ofTensor (psiMain ρ C P n i f (ρ.val s)))
      (laterF C P n i (genF (P n) f s) (lastLink - n))

/-- A sample row's main-table pieces on the group (`Own.formMade`): the term `Tensor.eq` at the
seed's point with its front factor, moved by `onGroup` (`addTermTo`), and one unit per main pad
place, as a choice tensor at its group index (`addEntryTo`) over `nv` variables. -/
def samplePieces (codes : Codes) (s : OracleShape) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) (a k first nv : Nat) : List (RT K) :=
  let c := Send.cube codes s
  let onMain := Tensor.eq (seed.z.take c.mainBits) (Send.front seed.z c c.mainBits false)
  (if c.hasMain then [(readT ρ onMain).insertChoice a (k - a) (first / 2 ^ a)] else []) ++
    (places.filter fun p => p.part == .main).map fun p =>
      ⟨ρ.val (subE (if p.answer == answer then mulE seed.beta p.basis else zeroE)
          (onMain.entry p.index)),
        choiceK nv (groupIndex p.index a first k)⟩

/-- **Sample row, the spec** (open; generic in codes, shape, oracle, seed, answer): if upstream's
batch takes the sample row of a non-kept member `o` of layout `L` at closing n, batch index `i`, its
share at the finish switch's input reads as the pieces' Ψ on its `2^N` entries (N the final
column count; units are single entries, not periodic, so the read is bounded). Premises: layout and
plan facts (c), unit group indices inside the table (c), `γ_n.length = L.k` (decl format, (c)/(a)), and **`rowBits o .main ≤ mainBits`** — the member's
main row bits fit the sample cube's main bits, a plan fact (c) since both come from the same shape.
**That premise was MISSING when this spec was first published (865ce712) and the spec was FALSE
without it** (the owner approved adding it, 13 Nov; counterexample and proof in `SW-PSI.md` §10): with
`L.k > nv` a main pad unit sits below `2^k`, upstream's `fixLow` weights it by `eqWeight` over all
k coordinates of γ, and the recipe's `fixK (choiceK nv gi)` stops after `nv` and drops the
`(1 − γ_t)` factors.
The mask parts (to `d`) are not in it. -/
def SamplePsiSpec : Prop :=
  ∀ (SC : Type) (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (S : Statement)
    (L : GroupLayout) (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (answer : Nat) (row : Row) (places : List PadPlace) (idx first nv : Nat) (G : Form),
    VerifiableInference.Desc.Own.formMade codes s o seed answer = some row →
    VerifiableInference.Desc.Own.padMade codes s = some places →
    L.find o = some idx → L.kept.getD idx false = false → L.mainFirst.getD idx none = some first →
    (Send.cube codes s).mainBits + (L.k - S.rowBits o .main) = nv →
    S.rowBits o .main ≤ (Send.cube codes s).mainBits →
    (∀ p ∈ places, p.part = .main → groupIndex p.index (S.rowBits o .main) first L.k < 2 ^ nv) →
    (C.link n).gamma.length = L.k →
    LaterOk C P n (nv - L.k) →
    psiRow S L C P n i row = some G →
    ∀ j < 2 ^ (nv - L.k + zFrom P n (lastLink - n)),
      RF.val ⟨(samplePieces ρ codes s seed answer places (S.rowBits o .main) L.k first nv).map
        (pushRT ρ C P n i)⟩ j = ρ.val (G.entry j)

/-! ## 5. Kept members at closing n -/

/-- The kept factor read: `ε · Π(1 − γ_t)` (upstream's `foldKeptFactor`). -/
def keptFactorK (c : SwCoin) : K := ρ.val c.eps * (c.gamma.map fun g => 1 - ρ.val g).prod

/-- **Ψ of one piece on a kept member's own table at closing n**: times χ_n^i and the kept factor;
the pairs are unchanged (a kept form is not moved and not folded, `Fold.lean:210-216`). -/
def keptRT (c : SwCoin) (i : Nat) (r : RT K) : RT K :=
  ⟨r.scalar * ρ.val c.chi ^ i * keptFactorK ρ c, r.pairs⟩

/-- A sample row's main-table pieces on a KEPT member's own table (`Own.formMade`): the term
`Tensor.eq` at the seed's point with its front factor, NOT moved (a kept member's form stays on its
own table, `addTermTo`'s kept branch), and one unit per main pad place, as a choice tensor at its
own index over `mainBits` variables (`addEntryTo`'s kept branch). -/
def keptPieces (codes : Codes) (s : OracleShape) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) : List (RT K) :=
  let c := Send.cube codes s
  let onMain := Tensor.eq (seed.z.take c.mainBits) (Send.front seed.z c c.mainBits false)
  (if c.hasMain then [readT ρ onMain] else []) ++
    (places.filter fun p => p.part == .main).map fun p =>
      ⟨ρ.val (subE (if p.answer == answer then mulE seed.beta p.basis else zeroE)
          (onMain.entry p.index)),
        choiceK c.mainBits p.index⟩

/-- **Sample row of a KEPT member, at closing n** (proved in `SwPsi.lean`: `keptClosePsiSpec`;
generic in codes, shape, oracle, seed, answer): if upstream's batch takes the sample row of a kept
member `o` of layout `L` at closing n, batch index `i`, the form it leaves on `o`'s own main table
after closing n's fold (`rowK`) reads as the pieces' kept Ψ on its first `2^mainBits` entries.
Premise besides the layout's: main pad units' indices are inside `2^mainBits` (c).
This is ONLY closing n. It is not the kept counterpart of `SamplePsiSpec` (which runs to closing
24): switch n+1 moves the kept form onto `anew` (`switchAddKept`, with pad corrections), and
closing n+1 batches that row again; that chain is not stated here. Mask parts are not in it. -/
def KeptClosePsiSpec : Prop :=
  ∀ (S : Statement) (L : GroupLayout) (c : SwCoin) (i : Nat) (codes : Codes) (s : OracleShape)
    (o : Nat) (seed : SampleSeed) (answer : Nat) (row : Row) (places : List PadPlace) (idx : Nat)
    (G : Form),
    VerifiableInference.Desc.Own.formMade codes s o seed answer = some row →
    VerifiableInference.Desc.Own.padMade codes s = some places →
    L.find o = some idx → L.kept.getD idx false = true →
    (∀ p ∈ places, p.part = .main → p.index < 2 ^ (Send.cube codes s).mainBits) →
    rowK S L c i o row = some G →
    ∀ j < 2 ^ (Send.cube codes s).mainBits,
      RF.val ⟨(keptPieces ρ codes s seed answer places).map (keptRT ρ c i)⟩ j = ρ.val (G.entry j)

end Recipe

end FlashVerify.Lane.Enc.SwPsi
