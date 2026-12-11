import FlashVerify.Lane.Layers.K4LayerSeq

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-C (whole layer step): the plan of the stored block `proof:c1:l0:p3` — 21 round shapes, 170 positions

K4's table (`rounds P hp g`, `OnBytes/Desc/First/K4/Rounds.lean`) is a list of rounds `Rd` (name,
elements sent, elements drawn, how many never 0, rows). A step row of the layer chunk needs, per
position, what its circuit depends on: the round's name (its kind and its round channel), the
message's words (`3 · sent`), the drawn elements, the never-0 count, and whether "coin-zero" is
tested there. That is `Sh` (`shOf kc k d`); the rows count is not part of it (no circuit reads it).

* `Nums`, `numsOf P hp`, `tableOf`: the numbers the first group's table depends on; **`rounds_zero`**:
  `rounds P hp 0 = tableOf (numsOf P hp)` (by `rfl`).
* `shapes` (21), `planStr`/`planF` (170 positions), read off `fixtures/k4/payload.json`
  (`proof:c1:l0:p3`, chain rounds 1048..1217; the stored group 0, so the embedding's rounds are there).
* **`stored_shapes`**: at the stored numbers (`Stored`: `lt = 10`, … ; the two rows counts are free),
  the table's shapes, position by position, are the plan's (`rfl`). With `kcOf_zero` (`= 13 + muV +
  lt = 49`), the coin is at position 49 (the terms sumcheck's "PSC epsilon").
* `shape_at`: the plan's shape at a position is the table's.

Read off the payload, the seven sumchecks' "PSC round" runs are 26, 10, 10, 23, 26, 24, 18 rounds
(137 of 170), as in the single-shape K4-C note.
-/

namespace FlashVerify.Lane.Layers.K4L

open OnBytes.Model (ledNS ledNP ledNO)
open OnBytes.Model.Layer (Pub HPlan2 nEndT)
open OnBytes.Desc.First.K4 (Rd rounds pointRd batchRd masked layerRds)

/-! ## 1. A position's shape -/

/-- **What a step row depends on**: the round's name, elements sent, drawn, never-0, and whether
"coin-zero" is tested there. -/
structure Sh where
  nm : String
  sent : ℕ
  drawn : ℕ
  nz : ℕ
  coin : Bool
  deriving DecidableEq, Inhabited, Repr

/-- The shape of the table's round `d` at position `k` (coin at `kc`). -/
def shOf (kc k : ℕ) (d : Rd) : Sh := ⟨d.name.name, d.sent, d.drawn, d.notZero, k == kc⟩

/-- The shapes of a table, position by position from `k`. -/
def shapesFrom (kc : ℕ) : ℕ → List Rd → List Sh
  | _, [] => []
  | k, d :: ds => shOf kc k d :: shapesFrom kc (k + 1) ds

theorem shapesFrom_get (kc : ℕ) : ∀ (k : ℕ) (ds : List Rd) (i : ℕ) (d : Rd), ds[i]? = some d →
    (shapesFrom kc k ds)[i]? = some (shOf kc (k + i) d)
  | _, [], _, _, h => by simp at h
  | k, d :: ds, 0, d', h => by simp at h; subst h; rfl
  | k, d :: ds, i + 1, d', h => by
    simp only [shapesFrom, List.getElem?_cons_succ]
    rw [shapesFrom_get kc (k + 1) ds i d' (by simpa using h)]
    congr 2
    omega

theorem shapesFrom_length (kc : ℕ) : ∀ (k : ℕ) (ds : List Rd), (shapesFrom kc k ds).length = ds.length
  | _, [] => rfl
  | k, _ :: ds => by simp [shapesFrom, shapesFrom_length kc (k + 1) ds]

/-! ## 2. The first group's table as numbers -/

/-- The numbers the first group's table depends on (in `rounds`' own expressions). -/
structure Nums where
  lt : ℕ
  zl : ℕ
  tl : ℕ
  ns : ℕ
  nsR : ℕ
  lNI : ℕ
  muV : ℕ
  np : ℕ
  no : ℕ
  nE : ℕ
  lamS : ℕ
  sE : ℕ
  muH : ℕ
  llm : ℕ
  muH2 : ℕ
  ncl : ℕ
  lk : ℕ

/-- The first group's table at the numbers `x` (`rounds` with `g = 0`). -/
def tableOf (x : Nums) : List Rd :=
  [pointRd .zero x.lt] ++ [pointRd .zero x.zl, pointRd .zero x.tl] ++
  [batchRd x.ns x.nsR, pointRd .join x.lNI] ++ layerRds x.muV ++
  [batchRd x.np x.np] ++ masked x.lt 2 2 x.no ++
  masked x.lt 2 1 x.nE ++ [batchRd 0 2] ++
  masked x.lamS 1 2 x.sE ++
  layerRds x.muH ++ [pointRd .join x.llm] ++ layerRds x.muH2 ++
  [batchRd 1 x.ncl] ++ masked x.lk 1 1 1

/-- The numbers of a plan, in the first group. -/
def numsOf (P : Pub) (hp : HPlan2) : Nums :=
  ⟨P.y.h.lt, P.y.ls + P.y.h.lt, P.y.lPd - P.y.ls, ledNS P.y.h.xl * P.y.NI, ledNS P.y.h.xl, P.rd.lNI,
    P.rd.muV, ledNP P.y.h.xl * P.y.NI, ledNO P.y.h.xl * P.y.NI, nEndT P.y, hp.lamS,
    2 + (1 + P.y.LamM) + (hp.NCL - 1), P.rd.muH, P.y.h.ll - 1, P.rd.muH2, hp.NCL, P.wsLay.lk⟩

/-- **K4's table in the first group is `tableOf` its numbers.** -/
theorem rounds_zero (P : Pub) (hp : HPlan2) : rounds P hp 0 = tableOf (numsOf P hp) := rfl

/-- The "coin-zero" position in the first group: behind HEAR's norms part. -/
theorem kcOf_zero (P : Pub) : kcOf P 0 = 13 + P.rd.muV + P.y.h.lt := by
  simp [kcOf, OnBytes.Desc.First.K4.Rt.rowsNorms, layerRds, masked]
  omega

/-! ## 3. The stored block's shapes and plan -/

/-- **The 21 round shapes of the stored block** (`'a' + index` in `planStr`). -/
def shapes : List Sh :=
  [⟨"ZERO", 0, 10, 0, false⟩, ⟨"ZERO", 0, 16, 0, false⟩, ⟨"ZERO", 0, 7, 0, false⟩,
   ⟨"BAT-sigma", 72, 1, 0, false⟩, ⟨"JOIN", 0, 3, 0, false⟩, ⟨"PSC epsilon", 1, 1, 0, false⟩,
   ⟨"PSC round", 2, 1, 0, false⟩, ⟨"PSC Y", 2, 1, 1, false⟩, ⟨"PSC values", 2, 0, 0, false⟩,
   ⟨"LINE", 0, 1, 0, false⟩, ⟨"BAT-sigma", 56, 1, 0, false⟩, ⟨"PSC epsilon", 2, 1, 0, false⟩,
   ⟨"PSC values", 32, 0, 0, false⟩, ⟨"PSC epsilon", 2, 1, 0, true⟩, ⟨"PSC Y", 1, 1, 1, false⟩,
   ⟨"PSC values", 266, 0, 0, false⟩, ⟨"BAT-sigma", 0, 1, 0, false⟩, ⟨"PSC values", 37, 0, 0, false⟩,
   ⟨"JOIN", 0, 1, 0, false⟩, ⟨"BAT-sigma", 1, 1, 0, false⟩, ⟨"PSC values", 1, 0, 0, false⟩]

/-- The number of shapes. -/
abbrev mS : ℕ := 21

theorem shapes_length : shapes.length = mS := rfl

/-- Shape `s`. -/
def shapeF (s : Fin mS) : Sh := shapes.getD s.val default

/-- **The plan**: one letter per position (`'a' + shape`), 170 positions. -/
def planStr : String :=
  "abcdefgggggggggggggggggggggggggghijklgggggggggghmnggggggggggopqfggggggggggggggggggggggghrfgggggggggggggggggggggggggghijsfgggggggggggggggggggggggghijtfggggggggggggggggggou"

/-- The plan as shape indices. -/
def planF : List (Fin mS) := planStr.toList.map fun c => Fin.ofNat mS (c.toNat - 97)

theorem planF_length : planF.length = 170 := by decide +kernel

/-- The stored numbers (the two rows counts `nsR`, `ncl` are left free: no step row reads them). -/
structure Stored (x : Nums) : Prop where
  lt : x.lt = 10
  zl : x.zl = 16
  tl : x.tl = 7
  ns : x.ns = 72
  lNI : x.lNI = 3
  muV : x.muV = 26
  np : x.np = 56
  no : x.no = 32
  nE : x.nE = 266
  lamS : x.lamS = 23
  sE : x.sE = 37
  muH : x.muH = 26
  llm : x.llm = 1
  muH2 : x.muH2 = 24
  lk : x.lk = 18

/-- A round without its rows count (no step reads it). -/
def noRows (d : Rd) : Rd := { d with rows := 0 }

theorem shapesFrom_rows (kc : ℕ) : ∀ (k : ℕ) (ds ds' : List Rd), ds.map noRows = ds'.map noRows →
    shapesFrom kc k ds = shapesFrom kc k ds'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | k, d :: ds, d' :: ds', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have e : shOf kc k d = shOf kc k d' := by
      have := congrArg (fun r => shOf kc k r) h.1
      simpa [noRows, shOf] using this
    simp only [shapesFrom, e, shapesFrom_rows kc (k + 1) ds ds' h.2]

theorem tableOf_rows (x : Nums) :
    (tableOf x).map noRows = (tableOf { x with nsR := 0, ncl := 0 }).map noRows := by
  simp [tableOf, noRows, batchRd, pointRd, masked, layerRds, List.map_append, List.map_replicate]

/-- The stored shapes, at closed numbers (checked by the kernel). -/
theorem stored_closed :
    shapesFrom 49 0 (tableOf ⟨10, 16, 7, 72, 0, 3, 26, 56, 32, 266, 23, 37, 26, 1, 24, 0, 18⟩) =
      planF.map shapeF := by
  decide +kernel

/-- **The stored block's shapes are the plan's**, position by position (coin at 49). -/
theorem stored_shapes (x : Nums) (h : Stored x) :
    shapesFrom 49 0 (tableOf x) = planF.map shapeF := by
  obtain ⟨lt, zl, tl, ns, nsR, lNI, muV, np, no, nE, lamS, sE, muH, llm, muH2, ncl, lk⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [shapesFrom_rows 49 0 _ _ (tableOf_rows _)]
  exact stored_closed

/-- The stored table has 170 rounds. -/
theorem stored_length (x : Nums) (h : Stored x) : (tableOf x).length = 170 := by
  rw [← shapesFrom_length 49 0, stored_shapes x h, List.length_map, planF_length]

/-- **The plan's shape at a position is the table's** (coin at `kc`). -/
theorem shape_at {kc : ℕ} {ds : List Rd} (hs : shapesFrom kc 0 ds = planF.map shapeF) {p : ℕ}
    {d : Rd} {s : Fin mS} (hd : ds[p]? = some d) (hp : planF[p]? = some s) :
    shOf kc p d = shapeF s := by
  have h1 := shapesFrom_get kc 0 ds p d hd
  rw [hs, List.getElem?_map, hp, Nat.zero_add] at h1
  exact (Option.some.inj h1).symm

/-- The coin shape draws one element. -/
theorem coin_drawn : ∀ s : Fin mS, (shapeF s).coin = true → (shapeF s).drawn = 1 := by decide

end FlashVerify.Lane.Layers.K4L
