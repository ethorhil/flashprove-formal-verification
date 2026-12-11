import FlashVerify.Serial.ValueLaw
import FlashVerify.Lane.Batch.K10
import FlashVerify.Lane.Head.RoundChannel.Spec

/-!
# Blob `n` as chunk D writes it: the coin half of `formTie_close` (replaces `CoinBind`)

Chunk D (K10-C) closes link `n` and writes blob `n` (`ValueLaw.LinkH`, contract 17's Δ_n plus the
coins). This file says what that blob holds.

**Section 1, the layout.** `posC`, **`linkC`** (`LinkH`'s cells: χ, ε, γ, the positions, the seeds,
Δ's `c` section, the kept sections with their indices), **`linkCells`** with `linkC_length` (the
write's cell cost), `linkCompressions`, **`linkBytes`** (8 little-endian bytes per cell, as
`Ledger.cellListBytes`), `linkBytes_inj` (one to one on canonical blobs), **`linkH_read`** (a
handle over the cut hash `H` gives the blob back, or a collision of `H`). `keptIdx` numbers the kept
sections; `lookup_keptIdx`.

**Section 2, the draws.** `drawOne` (a round's single drawn element), **`closeDraws`** (χ of "BAT",
ε of "FOLD epsilon", γ of the `k` "FOLD round"s, from the closing's `2 + k` views),
**`TranscriptDraws`** (the same draws from the views that RC-1's `readRounds` reads off the chain).
**`ClosingCoins`**: upstream's closing step says yes with χ the coin its batch combined the row with,
ε and γ the coins its fold (`closeOut`, i.e. `foldOutput`) took. `closingCoins_of_close` (every yes of
`closeFrame` takes the drawn coins), `closeDraws_of_coins` (the coins are the drawn ones).

**Section 3, the writer.** `linkOf`, `writeLink` (the blob from the views' draws, the open part `cur`
read from the hist, and Δ), **`WriteOk`** (the writer gadget's spec: the handle is `H`'s hash of the
blob's bytes). **`linkH_coins_of_write`** (main), `linkH_delta_of_write` (Δ's specs at the blob's own
coins), `linkH_of_write` (both).

Premises of `linkH_coins_of_write`, each ending (a)/(b)/(c):
* `hclose : closeFrame owed f S es rs = .ok (f', S')`: (a) chunk D's in-circuit guards
  (`K10.k10_sound`, `StepDuty`).
* `hread : readRounds lab c ds ws = some (rs, c')`: (b) **round binding, belongs to Head (RC-1)**: the
  views chunk D holds are the ones the chain carry reads at this link (`BlockReads.rounds`).
* `hpin : (hi.cur.pos, hi.cur.seeds) = wc`: (b) belongs to 4.4: chunk D's input relation pins the hist
  `hi` with cell part `wc` (`WitSplit.Pins`, `firstRelW_read`).
* `hw : WriteOk H rs wc δ hd`: (a) the writer gadget (in-circuit compare: the blob's χ/ε/γ cells are
  the views' drawn cells, its positions/seeds cells are `wc`'s, its Δ cells are Δ's; then a flat
  `formatHash` over the cells). The CLean gadget itself is **not built here**.
Extra premise of `linkH_delta_of_write`: `hδ`, Δ's specs at the views' draws: (a) chunk D's Δ writer
(`DeltaI.ofPad`, `deltaSpec_ofPad`; circuit open, belongs to Batch K10-C).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.LinkHWrite

open OnBytes
open OnBytes.Model (Reading)
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open FlashVerify.Contract
open FlashVerify.Lane.Batch (Codec)
open FlashVerify.Lane.Batch.K13Pile (natC prodC listC isoC arrayC encL_length encL_length_const
  e_length)
open FlashVerify.Lane.Batch.K10Delta (DeltaRaw DeltaI deltaRawC deltaCells deltaRawC_length
  DeltaSpec DeltaKeptSpec)
open FlashVerify.Lane.Batch.K10 (Guards closeOut)
open FlashVerify.Lane.Head.RoundChannel (readRounds)
open FlashVerify.Serial.ValueLaw (LinkH Hist)

/-! ## 1. The layout -/

/-- The positions: `logN`, then `draws` and `all` as lists. -/
def posC : Codec Positions :=
  isoC (prodC natC (prodC (arrayC natC) (arrayC natC))) (fun p => (p.logN, p.draws, p.all))
    (fun x => ⟨x.1, x.2.1, x.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- **Blob `n`'s cells**: χ (3), ε (3), γ (1 + 3 each), the positions, the seeds (1 + 3 each), Δ's
`c` section, the kept sections (1, then index and section each). -/
def linkC : Codec LinkH :=
  isoC (prodC Codec.e (prodC Codec.e (prodC (listC Codec.e) (prodC posC (prodC (listC Codec.e)
      (prodC deltaRawC (listC (prodC natC deltaRawC))))))))
    (fun l => (l.chi, l.eps, l.gamma, l.pos, l.seeds, l.delta, l.deltaKept))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- **The write's cell count.** -/
def linkCells (l : LinkH) : Nat :=
  6 + (1 + 3 * l.gamma.length) + (3 + l.pos.draws.size + l.pos.all.size) +
    (1 + 3 * l.seeds.length) + deltaCells l.delta +
    (1 + (l.deltaKept.map fun q => 1 + deltaCells q.2).sum)

theorem listE_length (xs : List E) : ((listC Codec.e).enc xs).length = 1 + 3 * xs.length := by
  show ((xs.length : F P) :: Codec.e.encL xs).length = _
  rw [List.length_cons, encL_length_const Codec.e e_length]
  omega

theorem arrayN_length (a : Array Nat) : ((arrayC natC).enc a).length = 1 + a.size := by
  show (((a.toList.length : F P) :: natC.encL a.toList)).length = _
  rw [List.length_cons, encL_length_const natC (fun _ => rfl), Array.length_toList]
  -- the per-element length is 1, and omega does not normalise the `1 *` coefficient.
  simp only [one_mul]
  omega

theorem posC_length (p : Positions) : (posC.enc p).length = 3 + p.draws.size + p.all.size := by
  show ([(p.logN : F P)] ++ ((arrayC natC).enc p.draws ++ (arrayC natC).enc p.all)).length = _
  rw [List.length_append, List.length_append, arrayN_length, arrayN_length, List.length_singleton]
  omega

theorem keptC_length (ks : List (Nat × DeltaRaw)) :
    ((listC (prodC natC deltaRawC)).enc ks).length =
      1 + (ks.map fun q => 1 + deltaCells q.2).sum := by
  show (((ks.length : F P) :: (prodC natC deltaRawC).encL ks)).length = _
  rw [List.length_cons, encL_length]
  have e : (ks.map fun x => ((prodC natC deltaRawC).enc x).length) =
      ks.map fun q => 1 + deltaCells q.2 := by
    refine List.map_congr_left fun q _ => ?_
    show ([(q.1 : F P)] ++ deltaRawC.enc q.2).length = _
    rw [List.length_append, deltaRawC_length, List.length_singleton]
  rw [e]
  omega

/-- **The cell cost of the write** (`linkCells`). -/
theorem linkC_length (l : LinkH) : (linkC.enc l).length = linkCells l := by
  show (Codec.e.enc l.chi ++ (Codec.e.enc l.eps ++ ((listC Codec.e).enc l.gamma ++
    (posC.enc l.pos ++ ((listC Codec.e).enc l.seeds ++ (deltaRawC.enc l.delta ++
    (listC (prodC natC deltaRawC)).enc l.deltaKept)))))).length = _
  simp only [List.length_append, e_length, listE_length, posC_length, deltaRawC_length,
    keptC_length, linkCells]
  omega

/-- BLAKE2b compressions of the write (8 bytes a cell, 128-byte blocks). -/
def linkCompressions (l : LinkH) : Nat := (linkCells l + 15) / 16

/-- **Blob `n`'s bytes**: its cells' canonical bytes. -/
def linkBytes (l : LinkH) : ByteArray := Ledger.cellListBytes (linkC.enc l)

theorem linkBytes_size (l : LinkH) : (linkBytes l).size = 8 * linkCells l := by
  rw [linkBytes, Ledger.cellListBytes_size, linkC_length]

/-- **One to one on canonical blobs.** -/
theorem linkBytes_inj {l l' : LinkH} (hc : linkC.canon l) (hc' : linkC.canon l')
    (h : linkBytes l = linkBytes l') : l = l' := by
  have e : linkC.enc l ++ [] = linkC.enc l' ++ [] := by
    rw [List.append_nil, List.append_nil]; exact Ledger.cellListBytes_inj h
  exact (linkC.prefix_inj hc hc' e).1

/-- **Reading blob `n` through its handle**: a canonical blob whose bytes hash to the handle the
writer wrote is the written blob, or the cut hash collides. -/
theorem linkH_read (H : CutHashI) {l l' : LinkH} (hc : linkC.canon l) (hc' : linkC.canon l')
    (h : H.hash (linkBytes l') = H.hash (linkBytes l)) : l' = l ∨ H.Collision := by
  by_cases e : linkBytes l' = linkBytes l
  · exact Or.inl (linkBytes_inj hc' hc e)
  · exact Or.inr (H.collide _ _ e h)

/-- The kept sections numbered from `i`. -/
def keptIdxFrom : Nat → List DeltaRaw → List (Nat × DeltaRaw)
  | _, [] => []
  | i, d :: ds => (i, d) :: keptIdxFrom (i + 1) ds

/-- The kept sections numbered in order: section `k` is the closing's kept form `k`. -/
def keptIdx (ks : List DeltaRaw) : List (Nat × DeltaRaw) := keptIdxFrom 0 ks

theorem lookup_keptIdxFrom : ∀ (ks : List DeltaRaw) (i k : Nat),
    (keptIdxFrom i ks).lookup (i + k) = ks[k]?
  | [], _, _ => rfl
  | d :: ds, i, k => by
    cases k with
    | zero => simp [keptIdxFrom, List.lookup]
    | succ k =>
      have hne : (i + (k + 1) == i) = false := by simp
      rw [keptIdxFrom, List.lookup, hne]
      have e : i + (k + 1) = (i + 1) + k := by omega
      rw [e, lookup_keptIdxFrom ds (i + 1) k]
      rfl

/-- **`deltaKeptV`'s lookup at `k` is kept section `k`.** -/
theorem lookup_keptIdx (ks : List DeltaRaw) (k : Nat) : (keptIdx ks).lookup k = ks[k]? := by
  have := lookup_keptIdxFrom ks 0 k
  rwa [Nat.zero_add] at this

/-! ## 2. The draws -/

/-- A round's single drawn element (as `heard` reads it). -/
def drawOne (r : Fmt.RoundView) : Option E :=
  match r.drawn.elems with
  | [t] => some (E.ofTriple t)
  | _ => none

/-- **The closing's draws from its `2 + k` views**: χ of "BAT", ε of "FOLD epsilon", γ of the
"FOLD round"s in order. -/
def closeDraws : List Fmt.RoundView → Option (E × E × List E)
  | rB :: rE :: rR =>
    (drawOne rB).bind fun chi => (drawOne rE).bind fun eps =>
      (rR.mapM drawOne).map fun g => (chi, eps, g)
  | _ => none

/-- **The draws from the transcript**: the closing's draws from the views RC-1's `readRounds` reads
at the carry `c` for the declared rounds `ds`. -/
def TranscriptDraws (lab : Nat) (c : ChainCarry) (ds : List Fmt.DeclaredRound)
    (ws : List (List Fmt.ItemValue × Nat)) (d : E × E × List E) : Prop :=
  ∃ rs c', readRounds lab c ds ws = some (rs, c') ∧ closeDraws rs = some d

/-- **The coins upstream's closing step takes**: it says yes (`Guards`, frame behind `closeOut`),
its batch combined the row with `chi`, its fold took `eps` and `gamma` (`foldOutput … eps gamma`). -/
def ClosingCoins (owed : Option Nat) (f : ReqFrame) (S : Statement) (es : List Fmt.Entry)
    (rs : List Fmt.RoundView) (f' : ReqFrame) (S' : Statement) (chi eps : E) (gamma : List E) :
    Prop :=
  ∃ G lay row m d2 sum ms, Guards owed f S es rs G lay row m d2 sum eps ms ∧
    gamma = ms.map (·.2.2) ∧ f' = closeOut f G lay row m d2.st sum eps ms ∧ S' = d2.st ∧
    (∃ eB rB xs, es.head? = some eB ∧ rs.head? = some rB ∧ HeardMeans "BAT" 0 eB rB 0 xs chi) ∧
    ∃ input d, Ground.beginRunP (onSt S) f.group = some (input, d) ∧
      Own.batch d.st f.group input chi = some row

theorem drawOne_of_heard {name : String} {items : Nat} {e : Fmt.Entry} {r : Fmt.RoundView}
    {roots : Nat} {xs : List E} {x : E} (h : HeardMeans name items e r roots xs x) :
    drawOne r = some x := by
  obtain ⟨t, ht, rfl⟩ := h.2.2.2.2.2.2
  unfold drawOne
  rw [ht]

theorem mapM_of_rounds : ∀ (rs : List Fmt.RoundView) (es : List Fmt.Entry) (ms : List (E × E × E)),
    K10.HeardRounds es rs ms → rs.mapM drawOne = some (ms.map (·.2.2))
  | [], [], [], _ => rfl
  | r :: rs, e :: es, (c0, c2, g) :: ms, h => by
    obtain ⟨h1, h2⟩ := h
    rw [List.mapM_cons, drawOne_of_heard h1, mapM_of_rounds rs es ms h2]
    rfl
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => h.elim

theorem draws_of_guards {owed : Option Nat} {f : ReqFrame} {S : Statement} {es : List Fmt.Entry}
    {rs : List Fmt.RoundView} {G : ReqGroup} {lay : GroupLayout} {row : GroupRow} {m : Nat}
    {d2 : _root_.Desc.Plain.DState Unit} {sum eps : E} {ms : List (E × E × E)}
    (hG : Guards owed f S es rs G lay row m d2 sum eps ms) :
    ∃ chi, closeDraws rs = some (chi, eps, ms.map (·.2.2)) ∧
      (∃ eB rB xs, es.head? = some eB ∧ rs.head? = some rB ∧ HeardMeans "BAT" 0 eB rB 0 xs chi) ∧
      ∃ input d, Ground.beginRunP (onSt S) f.group = some (input, d) ∧
        Own.batch d.st f.group input chi = some row := by
  obtain ⟨-, -, -, -, eB, eE, eR, rB, rE, rR, S1, hes, hrs, hbat, -, -, -, -, -, -, -, heps, -,
    hrounds⟩ := hG
  obtain ⟨-, input, d, hbr, xs, x, hx, -, hrow, -, -⟩ := hbat
  refine ⟨x, ?_, ⟨eB, rB, xs, by simp [hes], by simp [hrs], hx⟩, input, d, hbr, hrow⟩
  subst hrs
  simp only [closeDraws, drawOne_of_heard hx, drawOne_of_heard heps, Option.bind_some,
    mapM_of_rounds rR eR ms hrounds, Option.map_some]

/-- **Every yes of upstream's closing takes the drawn coins.** -/
theorem closingCoins_of_close {owed : Option Nat} {f f' : ReqFrame} {S S' : Statement}
    {es : List Fmt.Entry} {rs : List Fmt.RoundView} (h : closeFrame owed f S es rs = .ok (f', S')) :
    ∃ chi eps gamma, closeDraws rs = some (chi, eps, gamma) ∧
      ClosingCoins owed f S es rs f' S' chi eps gamma := by
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hG, hf, hS⟩ :=
    (K10.closeFrame_ok_iff owed f S es rs f' S').1 h
  obtain ⟨chi, hd, hx, input, d, hbr, hrow⟩ := draws_of_guards hG
  exact ⟨chi, eps, _, hd, G, lay, row, m, d2, sum, ms, hG, rfl, hf, hS, hx, input, d, hbr, hrow⟩

/-- **The closing's coins are the drawn ones** (so they are unique). -/
theorem closeDraws_of_coins {owed : Option Nat} {f f' : ReqFrame} {S S' : Statement}
    {es : List Fmt.Entry} {rs : List Fmt.RoundView} {chi eps : E} {gamma : List E}
    (h : ClosingCoins owed f S es rs f' S' chi eps gamma) :
    closeDraws rs = some (chi, eps, gamma) := by
  obtain ⟨G, lay, row, m, d2, sum, ms, hG, rfl, -, -, ⟨eB, rB, xs, -, hrB, hx⟩, -⟩ := h
  obtain ⟨chi', hd, ⟨eB', rB', xs', -, hrB', hx'⟩, -⟩ := draws_of_guards hG
  rw [hrB] at hrB'
  cases hrB'
  have e : some chi = some chi' := (drawOne_of_heard hx).symm.trans (drawOne_of_heard hx')
  cases e
  exact hd

/-! ## 3. The writer -/

/-- **Blob `n` from its parts**: the draws `d = (χ, ε, γ)`, the open part `wc` (positions, seeds)
read from the hist, and Δ. -/
def linkOf (d : E × E × List E) (wc : Option Positions × List E) (δ : DeltaI) : LinkH where
  chi := d.1
  eps := d.2.1
  gamma := d.2.2
  pos := wc.1.getD {}
  seeds := wc.2
  delta := δ.raw
  deltaKept := keptIdx δ.kept

/-- **What chunk D writes**: the blob at its views' draws. -/
def writeLink (rs : List Fmt.RoundView) (wc : Option Positions × List E) (δ : DeltaI) :
    Option LinkH :=
  (closeDraws rs).map fun d => linkOf d wc δ

/-- **The writer gadget's spec** (a): the handle `hd` is `H`'s hash of the written blob's bytes. -/
def WriteOk (H : CutHashI) (rs : List Fmt.RoundView) (wc : Option Positions × List E) (δ : DeltaI)
    (hd : ByteArray) : Prop :=
  ∃ l, writeLink rs wc δ = some l ∧ hd = H.hash (linkBytes l)

/-- **`linkH_coins_of_write`.** The blob behind the handle chunk D writes at closing link `n` has
χ/ε/γ the coins upstream's closing step takes (`ClosingCoins`), drawn from the transcript at that
link (`TranscriptDraws`); the positions and seeds of the hist's open part before the close; Δ's `c`
section and its kept sections numbered in order. -/
theorem linkH_coins_of_write (H : CutHashI) {owed : Option Nat} {f f' : ReqFrame}
    {S S' : Statement} {es : List Fmt.Entry} {rs : List Fmt.RoundView}
    (hclose : closeFrame owed f S es rs = .ok (f', S'))
    {lab : Nat} {c c' : ChainCarry} {ds : List Fmt.DeclaredRound}
    {ws : List (List Fmt.ItemValue × Nat)} (hread : readRounds lab c ds ws = some (rs, c'))
    {NL : Nat} {StageH : Type} {hi : Hist NL StageH} {wc : Option Positions × List E}
    (hpin : (hi.cur.pos, hi.cur.seeds) = wc) {δ : DeltaI} {hd : ByteArray}
    (hw : WriteOk H rs wc δ hd) :
    ∃ l : LinkH, writeLink rs wc δ = some l ∧ hd = H.hash (linkBytes l) ∧
      ClosingCoins owed f S es rs f' S' l.chi l.eps l.gamma ∧
      TranscriptDraws lab c ds ws (l.chi, l.eps, l.gamma) ∧
      l.pos = hi.cur.pos.getD {} ∧ l.seeds = hi.cur.seeds ∧
      l.delta = δ.raw ∧ l.deltaKept = keptIdx δ.kept := by
  obtain ⟨l, hl, hh⟩ := hw
  obtain ⟨chi, eps, gamma, hd', hcc⟩ := closingCoins_of_close hclose
  unfold writeLink at hl
  rw [hd', Option.map_some, Option.some.injEq] at hl
  subst hl hpin
  exact ⟨_, by unfold writeLink; rw [hd']; rfl, hh, hcc, ⟨rs, c', hread, hd'⟩, rfl, rfl, rfl, rfl⟩

/-- Δ's `c` section at the blob's own coins. -/
def DeltaSpecL (l : LinkH) (D : Form) : Prop :=
  ∀ (K : Type) [CommRing K] (ρ : Reading K) (p : Nat),
    ρ.val (l.delta.toForm.entry p) = ρ.val ((D.fixLow l.gamma l.eps).entry p)

/-- Kept section `k` (found by `deltaKeptV`'s lookup) at the blob's own kept factor. -/
def KeptSpecL (l : LinkH) (Dk : List Form) : Prop :=
  ∀ k d, l.deltaKept.lookup k = some d → ∃ Dd, Dk[k]? = some Dd ∧
    ∀ (K : Type) [CommRing K] (ρ : Reading K) (p : Nat),
      ρ.val (d.toForm.entry p) = ρ.val ((Dd.scale (foldKeptFactor l.eps l.gamma)).entry p)

theorem forall₂_get?_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ (i : Nat) {a : α}, l[i]? = some a → ∃ b, l'[i]? = some b ∧ R a b := by
  induction h with
  | nil => intro i a h; simp at h
  | cons hr _ ih =>
    intro i a h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, hr⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact ih i h

/-- **Δ's specs at the blob's own coins**, when chunk D computed Δ at its views' draws. -/
theorem linkH_delta_of_write {rs : List Fmt.RoundView} {wc : Option Positions × List E}
    {δ : DeltaI} {l : LinkH} (hl : writeLink rs wc δ = some l) {D : Form} {Dk : List Form}
    (hδ : ∀ d : E × E × List E, closeDraws rs = some d →
      DeltaSpec δ D d.2.2 d.2.1 ∧ DeltaKeptSpec δ Dk (foldKeptFactor d.2.1 d.2.2)) :
    DeltaSpecL l D ∧ KeptSpecL l Dk := by
  unfold writeLink at hl
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨h1, h2⟩ := hδ d hd
  refine ⟨by intro K _ ρ p; exact h1 K ρ p, fun k dk hk => ?_⟩
  have hk' : δ.kept[k]? = some dk := by
    have := lookup_keptIdx δ.kept k
    rw [show (linkOf d wc δ).deltaKept = keptIdx δ.kept from rfl] at hk
    rw [← this, hk]
  exact forall₂_get?_left h2 k hk'

/-- **`linkH_of_write`**: `linkH_coins_of_write` with Δ's specs at the blob's coins. -/
theorem linkH_of_write (H : CutHashI) {owed : Option Nat} {f f' : ReqFrame}
    {S S' : Statement} {es : List Fmt.Entry} {rs : List Fmt.RoundView}
    (hclose : closeFrame owed f S es rs = .ok (f', S'))
    {lab : Nat} {c c' : ChainCarry} {ds : List Fmt.DeclaredRound}
    {ws : List (List Fmt.ItemValue × Nat)} (hread : readRounds lab c ds ws = some (rs, c'))
    {NL : Nat} {StageH : Type} {hi : Hist NL StageH} {wc : Option Positions × List E}
    (hpin : (hi.cur.pos, hi.cur.seeds) = wc) {δ : DeltaI} {hd : ByteArray}
    (hw : WriteOk H rs wc δ hd) {D : Form} {Dk : List Form}
    (hδ : ∀ d : E × E × List E, closeDraws rs = some d →
      DeltaSpec δ D d.2.2 d.2.1 ∧ DeltaKeptSpec δ Dk (foldKeptFactor d.2.1 d.2.2)) :
    ∃ l : LinkH, hd = H.hash (linkBytes l) ∧
      ClosingCoins owed f S es rs f' S' l.chi l.eps l.gamma ∧
      TranscriptDraws lab c ds ws (l.chi, l.eps, l.gamma) ∧
      l.pos = hi.cur.pos.getD {} ∧ l.seeds = hi.cur.seeds ∧
      l.delta = δ.raw ∧ l.deltaKept = keptIdx δ.kept ∧ DeltaSpecL l D ∧ KeptSpecL l Dk := by
  obtain ⟨l, hl, hh, h1, h2, h3, h4, h5, h6⟩ :=
    linkH_coins_of_write H hclose hread hpin hw
  obtain ⟨h7, h8⟩ := linkH_delta_of_write hl hδ
  exact ⟨l, hh, h1, h2, h3, h4, h5, h6, h7, h8⟩

end FlashVerify.Lane.Batch.LinkHWrite
