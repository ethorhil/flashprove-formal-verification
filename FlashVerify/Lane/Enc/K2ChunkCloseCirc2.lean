import FlashVerify.Lane.Enc.K2ClosePos
import FlashVerify.Lane.Enc.K2LimbRange

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT6 (part 1): the close v2's position and limb ties, closed by checks

The close row v1 (`K2ChunkCloseCirc.close`) leaves 27 named ties (`Ties`). This file closes nine of
them — `hcols`, `hc`, `ho`, `hw`, `hx` and the data `av`, `w`, `left`, `idx` they pick — from three
in-circuit checks on the row's own cells, and leaves the rest named (`Ties2`):

* `LimbRows` (K2-CT2r) on the logged columns `h.lg.cols` and on the fused ones `h.rest`: every G16
  limb cell `< 2^32` **and every assembled word `< P`** (route (A), 14 Nov). Gives `hx` via
  `K2ClosePos.hx_of`, and the below-prime third of `wordsOK` via `K2ColsBelow`; class **a**.
  **As of 15 Nov this is called from `closeMain` and lands in `CSpec.l1`/`CSpec.l2`** — it used to
  be a hypothesis in `XSpec` with the circuit called nowhere.
* `PosSet` (K2-CT3) on `posC`: the column is group 0's position cell down the rows (`Lay2.off 0`),
  the draws are the rounds cells `h.q.poss`, the product chains are the hint cells `t`, the copies
  are the other groups' position cells (`Lay2.off (q+1)`); gives `hcols` (`colsOk_of`), `hc`
  (`hc_of`), `ho` (`ho_of`, `left = []`), `hw` (`hw_of`); class **a**.

What each remaining premise of `Ties2` is, by class, is in `docs/lane-notes/K2-CT6.md`. The new
layout premises are plan constants (class **c**: `hlay`, `hoff`, `hnod`, `hlenT`, `hkey`, `hW`,
`hidx`) or the rounds row's guard (class **b**: `hposB`, `hmod`, from `K2ChunkGuard.guardK_facts`'
G34 `inRange`). No honest-run lemma is used.

The circuit (v1 close + the three checks in one row) is `K2ChunkCloseCirc2Row` (next part);
`close_sound2` here is stated against `CSpec ∧ XSpec`, the two specs that row gives.
-/

namespace FlashVerify.Lane.Enc.K2ChunkCloseCirc2

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Lane.Enc.K2ChunkSeq
open OnBytes
open Tw.K2 (Par9 S9 Front SwOut SwIn switchNotices sendByL8 switchBehind)
open VerifiableInference.Desc.First (S HeadOwn FinOwn)
open VerifiableInference.Desc.First.K2 (P2 par9 rounds flat behindArgs codeSwitchKind decideWith)
open FlashVerify.Lane.Enc.K2ChunkClose (RestPre rest_of_behind ColsOk close_of_decide)
open FlashVerify.Lane.Enc.K2Join (JCells JSpec JTie S1 S3 stAt pairs id0 keptIds)
open FlashVerify.Lane.Enc.ReadOld (placesOf treesOf widthAt keyAt bookOf)
open FlashVerify.Lane.Enc.ReadOld.SymC (RowsOut RowsSpec Sel)
open FlashVerify.Lane.Enc.ReadOld.Glue (selOf rowAt)
open FlashVerify.Lane.Enc.K2RowCheck (RowLSpec RowLTie)
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Contract.Ledger (cellListBytes cellListBytes_inj)
open FlashVerify.Narrow (Word)
open FlashVerify.Pilot.ChunkVm (KX StepOK)
open FlashVerify.Lane.Enc.K2ChunkCloseCirc
open FlashVerify.Lane.Enc.K2ClosePos (PosIn PosSpec vals cols_eq_listOf pos_of_wire colsOk_of hc_of
  ho_of hw_of hx_of slotOf map_slotOf wOf colsL_append)

/-! ## 1. The v2 layout and the position wiring -/

/-- **The v2 layout**: `n + 1` opened positions (the drawn count, `= cnt = np`), `m + 1` opened
groups, group `i`'s position cell at `off i` of every position's cells (plan constants). -/
structure Lay2 (z : Sz) where
  n : ℕ
  m : ℕ
  hcnt : z.cnt = n + 1
  hnp : z.np = n + 1
  off : Fin (m + 1) → Fin z.Lc

variable {z : Sz} (Ly : Lay z) (L2 : Lay2 z)

/-- The row's positions' cells: the logged ones, then the fused ones. -/
def csOf {α : Type} (h : CHz z α) : Vector (Vector α z.Lc) z.cnt := h.lg.cols.append h.rest

/-- **PosSet's input, wired from the row**: column = group 0's position cells, draws = the rounds
cells, chains = `t`, copies = the other groups' position cells. -/
def posC {α : Type} (h : CHz z α) (t : ProvableVector (fields (L2.n + 1)) (L2.n + 1) α) :
    PosIn L2.n L2.m α :=
  ⟨Vector.ofFn fun k : Fin (L2.n + 1) =>
      ((csOf h)[k.val]'(by rw [L2.hcnt]; exact k.isLt))[(L2.off 0).val]'(L2.off 0).isLt,
    Vector.ofFn fun k : Fin (L2.n + 1) => h.q.poss[k.val]'(by rw [L2.hnp]; exact k.isLt),
    t,
    Vector.ofFn fun q : Fin L2.m => Vector.ofFn fun k : Fin (L2.n + 1) =>
      ((csOf h)[k.val]'(by rw [L2.hcnt]; exact k.isLt))[(L2.off q.succ).val]'(L2.off q.succ).isLt⟩

/-- **What the v2 row's extra check says** (`PosSet`).

**`LimbRows` is no longer here.** Until 15 Nov this structure carried `l1`/`l2`
(`K2LimbRange.RowSpec` on the logged and the fused positions) as HYPOTHESES, and
`K2LimbRange.LimbRows.circuit` was called from no row at all — the check was proved and not wired
(CT6 steps 1–3 of `docs/lane-notes/K2-CT2r.md:27-36`, written 13 Nov, never done). `closeMain`
now calls it twice, so `CSpec.l1`/`CSpec.l2` are facts the row DISCHARGES and `ties_of` takes them
as arguments instead of binding them. -/
-- NOTE the arity: `XSpec L2 h t`, NOT `XSpec Ly L2 h t`. Dropping `l1`/`l2` removed the only
-- fields that mentioned `Ly`, so Lean no longer auto-binds that section variable here and the
-- structure takes one parameter fewer. The resulting errors appear at the USE SITES, as an
-- argument type mismatch (`Ly : Lay z` where `Lay2 ?` was expected), never at the declaration.
structure XSpec (h : CHz z (F P)) (t : ProvableVector (fields (L2.n + 1)) (L2.n + 1) (F P)) :
    Prop where
  pos : PosSpec (posC L2 h t)

/-- A column of position cells read off the rows is a vector wired cell by cell. -/
theorem wire_col {N Lc m1 : ℕ} (cs : Vector (Vector (F P) Lc) N) (o : Fin Lc)
    (v : Vector (F P) m1) (hN : N = m1)
    (hv : ∀ k (h1 : k < m1), v[k] = (cs[k]'(hN ▸ h1))[o.val]'o.isLt) :
    (colsL cs).map (fun c => c.getD o.val 0) = v.toList := by
  apply List.ext_getElem
  · simp [colsL, hN]
  · intro i h1 h2
    have hi : i < m1 := by simpa using h2
    simp only [colsL, List.getElem_map, Vector.getElem_toList]
    rw [List.getD_eq_getElem _ _ (by simp), hv i hi]
    simp

theorem vals_poss (h : CHz z (F P)) (t : ProvableVector (fields (L2.n + 1)) (L2.n + 1) (F P)) :
    vals (posC L2 h t).poss = h.q.poss.toList.map ZMod.val := by
  apply List.ext_getElem
  · simp only [vals, List.length_map, Vector.length_toList]
    exact L2.hnp.symm
  · intro i h1 h2
    simp [vals, posC]

theorem vals_col_length (h : CHz z (F P)) (t : ProvableVector (fields (L2.n + 1)) (L2.n + 1) (F P)) :
    (vals (posC L2 h t).col).length = z.cnt := by
  rw [L2.hcnt]
  simp [vals]

/-- The rounds' second view draws the rounds cells. -/
theorem drawn_of_rounds {sd need nr np : ℕ} {q : K2ChunkRounds.RoundsC sd need nr np (F P)}
    {r₁ r₂ : Fmt.RoundView} (h12 : K2ChunkRounds.roundsOf q = [r₁, r₂]) :
    r₂.drawn.poss = q.poss.toList.map ZMod.val := by
  have e : (K2ChunkRounds.roundsOf q)[1]? = some r₂ := by rw [h12]; rfl
  simp only [K2ChunkRounds.roundsOf, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at e
  rw [← e]

/-- **Every group's position cells are PosSet's column or one of its copies** (wiring). -/
theorem wire_groups (h : CHz z (F P)) (t : ProvableVector (fields (L2.n + 1)) (L2.n + 1) (F P))
    {lay : List K2ChunkSeq.Slot} (hoff : ∀ g ∈ lay, ∃ i : Fin (L2.m + 1), g.off = (L2.off i).val) :
    ∀ g ∈ lay, (colsL h.lg.cols ++ colsL h.rest).map (fun c => c.getD g.off 0) =
        (posC L2 h t).col.toList ∨
      ∃ q : Fin L2.m, (colsL h.lg.cols ++ colsL h.rest).map (fun c => c.getD g.off 0) =
        ((posC L2 h t).cp[q.val]).toList := by
  intro g hg
  obtain ⟨i, hi⟩ := hoff g hg
  rw [hi, colsL_append]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨q, rfl⟩
  · left
    exact wire_col _ _ _ L2.hcnt (fun k h1 => by simp [posC, csOf])
  · right
    exact ⟨q, wire_col _ _ _ L2.hcnt (fun k h1 => by simp [posC, csOf])⟩

/-! ## 2. The ties left (`Ties2`) and the ties made (`ties_of`) -/

variable [NeZero z.nT] (e : Fmt.Entry) (hk : e.logN ≤ 32) (Sl : Sel (2 ^ z.kk) (2 ^ z.hh) z.nKs)
variable {H : CutHashI}

/-- **The ties v2 leaves named**: `Ties` less `hcols`, `hc`, `ho`, `hw`, `hx` (and the data `av`,
`w`, `left`), plus the layout premises those checks need (plan: `hlay`, `hoff`, `hnod`, `hlenT`,
`hkey`, `hW`, `idx`/`hidx`; guard: `hposB`, `hmod`). -/
structure Ties2 {Cl : Type} (ft : ℕ) (p : P2) (lay : List K2ChunkSeq.Slot) (bf : RecForm H S)
    (h : CHz z (F P)) (outs : Vector (RowsOut z.nKs (F P)) z.cnt) (s : S) (r₁ r₂ : Fmt.RoundView)
    (acc : List (List (F P))) where
  gs : List (List (Nat × List UInt64))
  hfit : roundsFit (rounds p) [r₁, r₂] = true
  hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
    (colsOf lay acc) = gs
  sd : Side p s (noDigest r₁) (noDigest r₂) gs
  live : ReadOld.Live.LiveRep (liveC Ly h) sd.inp
  hL : e.logN = z.L
  row : Fmt.Row
  hRep : Loc.Rep e z.mL z.nE z.nTr row (dec Ly.hXl h.xl) sd.inp
  hcode : (sd.inp.st.codes.base.getD sd.inp.old.code default).logN = e.logN
  -- layout of the opened groups (plan constants, class c)
  hlay : lay.map (fun g => (g.key, g.W)) = p.read.map (fun r => (p.firstTree + r.1 - ft, r.2.2))
  hoff : ∀ g ∈ lay, ∃ i : Fin (L2.m + 1), g.off = (L2.off i).val
  hnod : (treesOf (ReadOld.Live.plOf sd.inp)).Nodup
  hlenT : (treesOf (ReadOld.Live.plOf sd.inp)).length = lay.length
  hkey : (treesOf (ReadOld.Live.plOf sd.inp)).map (keyAt sd.inp.firstTree sd.inp.book) =
    p.read.map (·.1)
  hW : ∀ t ∈ treesOf (ReadOld.Live.plOf sd.inp),
    (slotOf (treesOf (ReadOld.Live.plOf sd.inp)) lay t).W = widthAt sd.inp.book t
  idx : ℕ → ℕ → ℕ
  hidx : ∀ t ∈ treesOf (ReadOld.Live.plOf sd.inp), ∀ q,
    q < (slotOf (treesOf (ReadOld.Live.plOf sd.inp)) lay t).W → ∃ hq : idx t q < z.NW,
      (Ly.wl ⟨idx t q, hq⟩).val = (slotOf (treesOf (ReadOld.Live.plOf sd.inp)) lay t).off + 1 + 2 * q ∧
      (Ly.wh ⟨idx t q, hq⟩).val = (slotOf (treesOf (ReadOld.Live.plOf sd.inp)) lay t).off + 1 + 2 * q + 1
  -- the drawn positions (the rounds row's guard, class b)
  hposB : ∀ x ∈ r₂.drawn.poss, x < 2 ^ 32
  hmod : ∀ r ∈ p.read, r₂.drawn.poss.map (· % 2 ^ r.2.1) = r₂.drawn.poss
  -- G16, G31, the joins, SW-5, rowL, the out record: as `Ties`
  out : ℕ → RowsOut sd.inp.old.keptRows (F P)
  hout : ∀ slot (hs : slot < z.cnt),
    RowsSpec Sl (ReadOld.SymC.pt (g16C Ly ((2 : F P) ^ 32) h).gk)
      (ReadOld.SymC.pt (g16C Ly ((2 : F P) ^ 32) h).gh) ((g16C Ly ((2 : F P) ^ 32) h).x[slot]).w
      outs[slot] →
    RowsSpec (selOf sd.inp (ReadOld.Live.plOf sd.inp) idx) (OnBytes.Slice.readL sd.inp.old.gamma)
      (OnBytes.Slice.readL (sd.inp.old.gamma.take sd.inp.old.layout.h)) (xwOf Ly h slot) (out slot)
  hLt : 0 < sd.inp.T.shape.maskRows → h.lt.a = ((id0 sd.inp : ℕ) : F P) ∧
    h.lt.b = ((sd.inp.st.oracles.size : ℕ) : F P) ∧ id0 sd.inp < P ∧ sd.inp.st.oracles.size < P
  tJg : JTie (dec Ly.hXg h.xg : JCells 0 (F P)) (S1 sd.inp) sd.inp.grp (id0 sd.inp) false
  hKp : (pairs sd.inp).length ≤ z.nKp
  tJk : ∀ k (hk : k < (pairs sd.inp).length),
    JTie (dec Ly.hXk (h.xk[k]'(Nat.lt_of_lt_of_le hk hKp)) : JCells z.nJ (F P)) (stAt sd.inp k)
      sd.inp.grp ((pairs sd.inp)[k]).1 ((pairs sd.inp)[k]).2.keptAgain
  hTie : ∀ y : Array E, y.size = z.cnt * sd.inp.old.rows →
    Rows.Tie (dec Ly.hXr h.xr : Rows.Cells z.nK z.nC z.nPr z.nPt (F P)) (S3 sd.inp) sd.inp.old
      sd.inp.T sd.inp.grp (keptIds sd.inp) (OnBytes.Positions.ofDraws e.logN sd.inp.drawn.poss) y
  hRowL : ∀ (y : Array E) (rows : List Row), y.size = z.cnt * sd.inp.old.rows →
    (∀ slot, slot < z.cnt → ∀ q, q < sd.inp.old.rows →
      OnBytes.Slice.readV y (slot * sd.inp.old.rows + q) = FlashVerify.E3.toE (rowAt (out slot) q)) →
    VerifiableInference.Desc.Own.swRows (S3 sd.inp) sd.inp.old sd.inp.T (id0 sd.inp) (keptIds sd.inp)
      (OnBytes.Positions.ofDraws e.logN sd.inp.drawn.poss) y = some rows →
    RowLTie h.cR (S3 sd.inp) sd.inp.grp rows
  outRec : ∀ s', blockStep ft (codeSwitchKind (Cl := Cl) p) s ([r₁, r₂], colsOf lay acc) = some s' →
    h.rc'.toList = bf.cells s'

theorem acc_length (h : CHz z (F P)) : (colsL h.lg.cols ++ colsL h.rest).length = z.cnt := by
  simp [colsL, Sz.cnt]

/-- **`Ties` from `Ties2` and the extra checks**: `hcols`, `hc`, `ho`, `hw`, `hx` are made here. -/
def ties_of {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {bf : RecForm H S}
    {h : CHz z (F P)} {t : ProvableVector (fields (L2.n + 1)) (L2.n + 1) (F P)}
    {outs : Vector (RowsOut z.nKs (F P)) z.cnt} {s : S} {r₁ r₂ : Fmt.RoundView}
    (T : Ties2 Ly L2 e Sl (Cl := Cl) ft p lay bf h outs s r₁ r₂ (colsL h.lg.cols ++ colsL h.rest))
    (hX : XSpec L2 h t)
    (hl1 : K2LimbRange.RowSpec Ly.wl Ly.wh h.lg.cols)
    (hl2 : K2LimbRange.RowSpec Ly.wl Ly.wh h.rest)
    (h12 : K2ChunkRounds.roundsOf h.q = [r₁, r₂]) :
    Ties Ly e Sl (Cl := Cl) ft p lay bf h outs s r₁ r₂ (colsL h.lg.cols ++ colsL h.rest) :=
  have hr2 : r₂.drawn.poss = h.q.poss.toList.map ZMod.val := drawn_of_rounds h12
  have hb : ∀ j : Fin (L2.n + 1), ((posC L2 h t).poss[j.val]).val < 2 ^ 32 := fun j => by
    apply T.hposB
    rw [hr2]
    exact List.mem_map.2 ⟨h.q.poss[j.val]'(by rw [L2.hnp]; exact j.isLt), by simp, by simp [posC]⟩
  have hL : vals (posC L2 h t).col = Fmt.listOf r₂.drawn.poss := by
    rw [cols_eq_listOf hX.pos hb, vals_poss, ← hr2]
  have hpos : ∀ g ∈ lay, (colsL h.lg.cols ++ colsL h.rest).map (fun c => (c.getD g.off 0).val) =
      vals (posC L2 h t).col :=
    pos_of_wire hX.pos (wire_groups L2 h t T.hoff)
  have hsl : (treesOf (ReadOld.Live.plOf T.sd.inp)).map
      (slotOf (treesOf (ReadOld.Live.plOf T.sd.inp)) lay) = lay := map_slotOf T.hnod T.hlenT
  have hlen : (Fmt.listOf r₂.drawn.poss).length = (colsL h.lg.cols ++ colsL h.rest).length := by
    rw [← hL, vals_col_length, acc_length]
  { gs := T.gs
    hfit := T.hfit
    hcols := colsOk_of T.hlay hpos hL T.hmod
    hgs := T.hgs
    sd := T.sd
    live := T.live
    hL := T.hL
    row := T.row
    hRep := T.hRep
    hcode := T.hcode
    av := fun k => (vals (posC L2 h t).col).getD k 0
    w := wOf (slotOf (treesOf (ReadOld.Live.plOf T.sd.inp)) lay) (colsL h.lg.cols ++ colsL h.rest)
    left := []
    hc := hc_of hL (vals_col_length L2 h t)
    hw := fun t' ht' k _ => hw_of T.hW t' ht' k
    ho := by
      have hO := ho_of T.hgs hsl T.hkey hpos T.hmod hlen
      rw [acc_length] at hO
      exact hO
    idx := T.idx
    hx := hx_of Ly h T.idx T.hW T.hidx
      (K2LimbRange.hbd_of (K2LimbRange.rowSpec_append hl1 hl2))
    out := T.out
    hout := T.hout
    hLt := T.hLt
    tJg := T.tJg
    hKp := T.hKp
    tJk := T.tJk
    hTie := T.hTie
    hRowL := T.hRowL
    outRec := T.outRec
    hbelow := by
      rw [colsL_append]
      exact K2ColsBelow.colWordsBelow_of_names hsl T.hW T.hidx
        (K2LimbRange.hbelow_of (K2LimbRange.rowSpec_append hl1 hl2)) }

/-- The hypothesis form of `Ties2` for a row (as `TiesFor`). -/
def TiesFor2 {Cl : Type} (ft : ℕ) (p : P2) (lay : List K2ChunkSeq.Slot) (bf : RecForm H S)
    (a : CI z (F P)) (s : S) (acc : List (List (F P))) : Type :=
  ∀ ys outs, SwSpec Ly e Sl a.h ys outs → ∀ r₁ r₂,
    K2ChunkRounds.roundsOf a.h.q = [r₁, r₂] → a.h.rc.toList = bf.cells s → acc = colsL a.h.lg.cols →
    Ties2 Ly L2 e Sl (Cl := Cl) ft p lay bf a.h outs s r₁ r₂ (acc ++ colsL a.h.rest)

variable {Ly L2 e Sl} in
include hk in
/-- **The close v2 is sound against the opened state**: v1's spec, the extra checks' spec and the
remaining ties give `Block.step`'s yes and the out record — or a hash collision. -/
theorem close_sound2 {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} (bf : RecForm H S)
    (fr : S → ByteArray) (hH : H.InStatement) (a : CI z (F P)) (o : Cut (F P))
    (hS : CSpec Ly e Sl (H := H) a o) (t : ProvableVector (fields (L2.n + 1)) (L2.n + 1) (F P))
    (hX : XSpec L2 a.h t)
    (s : S) (rs : List Fmt.RoundView) (acc : List (List (F P)))
    (hs : Rel H (K2ChunkRounds.encS bf) (K2ChunkRounds.encO bf z.sd z.need z.nr z.np) fr a.x
      (.opened s rs acc))
    (hT : TiesFor2 Ly L2 e Sl (Cl := Cl) ft p lay bf a s acc) :
    (FlashVerify.Arm.wordsOK rs (colsOf lay (acc ++ colsL a.h.rest)) = true ∧
      ∃ s', blockStep ft (codeSwitchKind (Cl := Cl) p) s (rs, colsOf lay (acc ++ colsL a.h.rest)) = some s' ∧
      Rel H (K2ChunkRounds.encS bf) (K2ChunkRounds.encO bf z.sd z.need z.nr z.np) fr o (.post s')) ∨
      HashCollision :=
  close_sound (Cl := Cl) (ft := ft) (p := p) (lay := lay) hk bf fr hH a o hS s rs acc hs
    (fun ys outs hso r₁ r₂ h12 hrc hacc => by
      subst hacc
      exact ties_of Ly L2 e Sl (hT ys outs hso r₁ r₂ h12 hrc rfl) hX hS.l1 hS.l2 h12)

end FlashVerify.Lane.Enc.K2ChunkCloseCirc2
