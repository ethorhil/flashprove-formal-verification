import FlashVerify.Contract.Compose
import FlashVerify.Contract.Channels
import FlashVerify.Compose.StateBytes
import FlashVerify.Transcript.Draw

/-!
# K1-C: the K1 send as a chunk kind — the part state and its two-position sequence

One K1 place (a send: `SEND seed`, then `SEND answer`) at the part level, in the K7 pilot's form
(`Pilot/K7Chunk.lean`): the carried state is the part the block writes plus the chain value.

* `K1P`: the chain value `rho`, a stage counter (0 before, 1 after the seed round, 2 sent), the
  seed round's message words (the roots it announces), its draws (`Fmt.Drawn`), the answers.
* `k1Q lab r0 nR e1 e2 K1 nA dec`: position 0 is the `SEND seed` round (upstream `Chain.queryW` at
  `formatHash`, kind `seeds`, then `Fmt.drawRound`), position 1 the `SEND answer` round
  (`Chain.queryW`, kind `nothing`) followed by the block's decision `dec r₁ r₂` on the two round
  views. For a K1 place `dec` is `sendP groundG P.gp true d₀ P.sent` (upstream's send, own = true,
  `Send.Spec` / `spec_iff`); here it is a parameter, so the chunk kind is the same for the three
  variants (plain, later moment, first segment): their seats differ only in carried-record tests.
* `K1Cells nR e1 nW`: the cut cells (stage, chain value, root words, drawn elements, answer words),
  `absP`, `R1`, `cuts1` (one chunk over both positions), `sb1` (canonical bytes).
* `segment_of_facts`: the two round facts (`Contract.RoundOK`), stage 0, the seed factor not 0 and
  the decision's tie `hdec` give the segment `0 → 2` from `absP x` to `absP (after …)`.

The sizes (`nR` root words, the seed round's entry `e1`, `nA` answers in `nW = 3 nA` words) are
parameters; the instance ties them to the stored plan by `rfl`/`decide` (`K1ChunkInst`).
-/

namespace FlashVerify.Lane.Enc.K1Chunk

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Draw (P_eq)

/-- The part of the arm state one K1 place writes, and the chain value. -/
structure K1P where
  rho : ByteArray
  st : ℕ
  roots : List UInt64
  d1 : Fmt.Drawn
  an : List Fmt.Ext

/-- The answers in the `SEND answer` message: `nA` elements of three words each. -/
def ansOf (nA : ℕ) (ws : List UInt64) : List Fmt.Ext :=
  List.ofFn (n := nA) fun i => (ws.getD (3 * i.val) 0, ws.getD (3 * i.val + 1) 0, ws.getD (3 * i.val + 2) 0)

/-- The empty draw (a round of kind `nothing`). -/
def noDrawn : Fmt.Drawn := ⟨[], [], [], none⟩

variable (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (K1 nA : ℕ) (dec : Fmt.RoundView → Fmt.RoundView → Bool)

/-- **The two-position part sequence of one K1 send.** Position 0: the `SEND seed` round's query on
the chain value (kind `seeds`, no work, `K1` verifier blocks) and its draws. Position 1: the
`SEND answer` round's query (kind `nothing`, no blocks) and the block's decision on the two round
views (the seed round's items are its roots only, which a view leaves out). -/
def k1Q : SeqSpec where
  σ := K1P
  ω _ := List UInt64 × ℕ
  step k s w :=
    if k = 0 then
      if s.st = 0 ∧ w.1.length = nR then
        match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, r0⟩ (wordsBA w.1) .seeds 0 w.2 K1 with
        | some (c, bs) => some ⟨c.rho, 1, w.1, Fmt.drawRound .two e1 .seeds (Fmt.rowOf bs), []⟩
        | none => none
      else none
    else if k = 1 then
      if s.st = 1 ∧ w.1.length = 3 * nA then
        match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, r0 + 1⟩ (wordsBA w.1) .nothing 0
            w.2 0 with
        | some (c, bs) =>
          if dec ⟨[], s.d1⟩ ⟨(ansOf nA w.1).map .answer, Fmt.drawRound .two e2 .nothing (Fmt.rowOf bs)⟩
          then some ⟨c.rho, 2, s.roots, s.d1, ansOf nA w.1⟩ else none
        | none => none
      else none
    else none
  len := 2
  inh _ := ⟨([], 0)⟩

/-! ## The cut cells -/

/-- **The carried cells**: stage, chain value, the seed round's message words (its roots), its drawn
elements, the answer message words. -/
structure K1Cells (nR : ℕ) (e1 : Fmt.Entry) (nW : ℕ) (F : Type) where
  st : F
  rho : Vector (Word F) 4
  roots : Vector (Word F) nR
  sd : Vector (Ext F) e1.drawE
  an : Vector (Word F) nW
deriving ProvableStruct

variable (nW : ℕ)

/-- The part state the cells mean. -/
def absP (x : K1Cells nR e1 nW (F P)) : K1P :=
  ⟨wordsBA (x.rho.toList.map Word.toU), x.st.val, x.roots.toList.map Word.toU,
    ⟨x.sd.toList.map extWordsOf, [], [], none⟩, ansOf nA (x.an.toList.map Word.toU)⟩

def R1 : StateRel K1P where
  Cells := K1Cells nR e1 nW
  abs := absP nR e1 nA nW

/-- One chunk over both positions. -/
def cuts1 : Cuts (k1Q lab r0 nR e1 e2 K1 nA dec) 1 where
  pos i := 2 * i
  zero := rfl
  last := rfl
  mono _ _ := by omega

def sb1 : StateBytes (R1 nR e1 nA nW).Cells (8 * ProvableType.size (K1Cells nR e1 nW)) :=
  (Compose.stateBytesFor (R1 nR e1 nA nW)).toStateBytes

/-- The cells after the send: stage 2, the next chain value, the seed round's words and draws, the
answer words. -/
def after (nx : Vector (Word (F P)) 4) (roots : Vector (Word (F P)) nR) (sd : Vector (Ext (F P)) e1.drawE)
    (an : Vector (Word (F P)) nW) : K1Cells nR e1 nW (F P) :=
  ⟨2, nx, roots, sd, an⟩

/-! ## Values -/

theorem natCast_val (y : ℕ) (hy : y < 2 ^ 48) : ((y : F P)).val = y :=
  ZMod.val_natCast_of_lt (lt_trans hy (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num))

theorem two_val : ((2 : F P)).val = 2 := natCast_val 2 (by norm_num)

/-- The drawn cells of a round with no positions, trits or seal. -/
theorem drawnOf_plain {e : Fmt.Entry} (d : DrawnCells e false (F P)) (hp : e.poss = 0) (ht : e.trits = 0) :
    drawnOf d = ⟨d.elems.toList.map extWordsOf, [], [], none⟩ := by
  have h2 : d.poss.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hp])
  have h3 : d.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [ht])
  have h4 : d.digest.toList = [] := List.eq_nil_of_length_eq_zero (by simp [sealCount])
  unfold drawnOf
  rw [h2, h3, h4]
  rfl

theorem drawnOf_none {e : Fmt.Entry} (d : DrawnCells e false (F P)) (he : e.drawE = 0) (hp : e.poss = 0)
    (ht : e.trits = 0) : drawnOf d = noDrawn := by
  rw [drawnOf_plain d hp ht]
  have h1 : d.elems.toList = [] := List.eq_nil_of_length_eq_zero (by simp [he])
  rw [h1]
  rfl

/-- A field element that is not 0 has a non-zero word. -/
theorem u64OfF_ne_zero {a : F P} (h : a ≠ 0) : u64OfF a ≠ 0 := by
  intro h0
  apply h
  have hl : a.val < 2 ^ 64 := lt_trans (ZMod.val_lt a) (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num)
  have : (UInt64.ofNat a.val).toNat = 0 := by rw [show UInt64.ofNat a.val = u64OfF a from rfl, h0]; rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl] at this
  exact (ZMod.val_eq_zero a).1 this

/-- An element of E that is not 0, as words, is not `(0, 0, 0)`. -/
theorem extWordsOf_ne_zero {y : Ext (F P)} (h : FlashVerify.E3.toE y ≠ 0) :
    extWordsOf y ≠ ((0, 0, 0) : Fmt.Ext) := by
  intro h0
  apply h
  simp only [extWordsOf, Prod.mk.injEq] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  have e1 : y.c0 = 0 := by_contra fun hc => u64OfF_ne_zero hc h1
  have e2 : y.c1 = 0 := by_contra fun hc => u64OfF_ne_zero hc h2
  have e3 : y.c2 = 0 := by_contra fun hc => u64OfF_ne_zero hc h3
  apply Code.Cubic.ext <;> simp [FlashVerify.E3.toE, e1, e2, e3]

/-! ## The segment from the step's facts -/

variable {lab r0 nR e1 e2 K1 nA dec nW}

theorem length_ansOf (ws : List UInt64) : (ansOf nA ws).length = nA := by simp [ansOf]

theorem sd_getD (sd : Vector (Ext (F P)) e1.drawE) (hE : 0 < e1.drawE) :
    (sd.toList.map extWordsOf).getD (e1.drawE - 1) (0, 0, 0) = extWordsOf (sd[e1.drawE - 1]'(by omega)) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

/-- **The segment of one K1 send from the step row's facts**: stage 0; the `SEND seed` round fact
at the cells' chain value (counter `r0`); the `SEND answer` round fact at the next chain value
(counter `r0 + 1`); and the decision's yes on the two round views the cells spell (`hdc`: from
the send circuit's soundness, `K1ChunkStep.SendTie`). -/
theorem segment_of_facts (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48) (hW : nW = 3 * nA)
    (hp1 : e1.poss = 0) (ht1 : e1.trits = 0)
    (hE2 : e2.drawE = 0) (hp2 : e2.poss = 0) (ht2 : e2.trits = 0)
    (x : K1Cells nR e1 nW (F P))
    (msg1 : Vector (Word (F P)) nR) (nonce1 : Word (F P)) (nx1 : Vector (Word (F P)) 4)
    (d1 : DrawnCells e1 false (F P))
    (msg2 : Vector (Word (F P)) nW) (nonce2 : Word (F P)) (nx2 : Vector (Word (F P)) 4)
    (d2 : DrawnCells e2 false (F P))
    (hst : x.st = 0)
    (hq1 : RoundOK .seeds 0 K1 (⟨(lab : F P), (r0 : F P), x.rho, msg1, nonce1, nx1, d1⟩ :
      RoundMsg nR e1 false (F P)))
    (hq2 : RoundOK .nothing 0 0 (⟨(lab : F P), ((r0 + 1 : ℕ) : F P), nx1, msg2, nonce2, nx2, d2⟩ :
      RoundMsg nW e2 false (F P)))
    (hdc : dec ⟨[], ⟨d1.elems.toList.map extWordsOf, [], [], none⟩⟩
      ⟨(ansOf nA (msg2.toList.map Word.toU)).map .answer, noDrawn⟩ = true) :
    (k1Q lab r0 nR e1 e2 K1 nA dec).Segment 0 2 (absP nR e1 nA nW x)
      (absP nR e1 nA nW (after nR e1 nW nx2 msg1 d1.elems msg2)) := by
  obtain ⟨b1, hb1, hd1⟩ := hq1
  obtain ⟨b2, hb2, hd2⟩ := hq2
  dsimp only at hb1 hb2 hd1 hd2
  rw [natCast_val lab hlab, natCast_val r0 (by omega)] at hb1
  rw [natCast_val lab hlab, natCast_val (r0 + 1) hr] at hb2
  simp only [wordOf] at hb1 hb2
  rw [drawnOf_plain d1 hp1 ht1] at hd1
  rw [drawnOf_none d2 hE2 hp2 ht2] at hd2
  let w0 : List UInt64 × ℕ := (msg1.toList.map Word.toU, nonce1.toU.toNat)
  let w1 : List UInt64 × ℕ := (msg2.toList.map Word.toU, nonce2.toU.toNat)
  let s1 : K1P := ⟨wordsBA (nx1.toList.map Word.toU), 1, msg1.toList.map Word.toU,
    ⟨d1.elems.toList.map extWordsOf, [], [], none⟩, []⟩
  have h0 : (k1Q lab r0 nR e1 e2 K1 nA dec).step 0 (absP nR e1 nA nW x) w0 = some s1 := by
    have hc : ((absP nR e1 nA nW x).st = 0 ∧ w0.1.length = nR) := by
      refine ⟨?_, by simp [w0]⟩
      show x.st.val = 0
      rw [hst, ZMod.val_zero]
    simp only [k1Q, if_pos hc]
    show (match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, wordsBA (x.rho.toList.map Word.toU), r0⟩
        (wordsBA (msg1.toList.map Word.toU)) .seeds 0 nonce1.toU.toNat K1 with
      | some (c, bs) => some (⟨c.rho, 1, msg1.toList.map Word.toU,
          Fmt.drawRound .two e1 .seeds (Fmt.rowOf bs), []⟩ : K1P)
      | none => none) = some s1
    erw [hb1]
    simp only [s1, ← hd1]
    rfl
  have h1 : (k1Q lab r0 nR e1 e2 K1 nA dec).step 1 s1 w1 =
      some (absP nR e1 nA nW (after nR e1 nW nx2 msg1 d1.elems msg2)) := by
    have hc : (s1.st = 1 ∧ w1.1.length = 3 * nA) := ⟨rfl, by simp [w1, hW]⟩
    have hdc' : dec ⟨[], s1.d1⟩ ⟨(ansOf nA w1.1).map .answer, noDrawn⟩ = true := hdc
    simp only [k1Q, show (1 : ℕ) ≠ 0 from Nat.one_ne_zero, if_false, if_pos rfl, if_pos hc]
    show (match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, wordsBA (nx1.toList.map Word.toU), r0 + 1⟩
        (wordsBA (msg2.toList.map Word.toU)) .nothing 0 nonce2.toU.toNat 0 with
      | some (c, bs) =>
        if dec ⟨[], s1.d1⟩ ⟨(ansOf nA w1.1).map .answer, Fmt.drawRound .two e2 .nothing (Fmt.rowOf bs)⟩
        then some (⟨c.rho, 2, s1.roots, s1.d1, ansOf nA w1.1⟩ : K1P) else none
      | none => none) = _
    erw [hb2]
    simp only [← hd2, hdc', if_true]
    show some _ = some _
    simp only [absP, after, two_val, s1]
    rfl
  refine ⟨fun j => if j = 0 then w0 else w1, ?_⟩
  show ((k1Q lab r0 nR e1 e2 K1 nA dec).step 0 (absP nR e1 nA nW x) w0).bind
    (fun y => ((k1Q lab r0 nR e1 e2 K1 nA dec).step 1 y w1).bind (fun z => some z)) = _
  rw [h0]
  show ((k1Q lab r0 nR e1 e2 K1 nA dec).step 1 s1 w1).bind (fun z => some z) = _
  rw [h1]
  rfl

end FlashVerify.Lane.Enc.K1Chunk
