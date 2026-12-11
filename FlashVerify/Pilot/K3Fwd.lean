import FlashVerify.Pilot.K3Cells
import FlashVerify.Pilot.LogAppend

/-!
# Step 4.5 pilot: the K3 chunk's forward step on values

From a state `s` represented by the cut-in cells `x` (`K3S.k3LogState`), the three round facts,
the gadgets' specs and the log update, the three steps of `K3S.q3` run and end in a state
represented by the cut-out cells: the value half of the chunk's forward `ChunkSpecR`.
-/

namespace FlashVerify.Pilot.K3Fwd

open FlashVerify.Contract (logDigest RoundOK RoundMsg drawnOf wordOf extWordsOf u64OfF)
open FlashVerify.Pilot.K3S
open FlashVerify.Narrow (Word)
open FlashVerify.Log (canonE eOfExt splitOf)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Draw (P P_eq)

/-- The core the cut cells stand for. -/
def absCore (x : K3Cut (F P)) : Core :=
  (x.next.val, eOfExt x.claim, eOfExt x.eps, eOfExt x.last, (wordsBA (x.rho.toList.map Word.toU)).data,
    x.r.val, eOfExt x.fac)

theorem compact_of_core {s : K3S} {a : Core}
    (h : (match k3Compact s with | some c => (Sum.inl c : Core ⊕ K3S) | none => Sum.inr s) = Sum.inl a) :
    k3Compact s = some a := by
  cases hc : k3Compact s with
  | none => rw [hc] at h; cases h
  | some c => rw [hc] at h; cases h; rfl

/-- **What `Rel x s` says**: the core is the cells' (so `k3Compact s` is defined), and the log's
digest, closed-block count and open tail are the cells'. -/
theorem rel_unpack {x : K3Cut (F P)} {s : K3S} (h : k3LogState.rel.Rel x s) :
    k3Compact s = some (absCore x) ∧
      wordsBA (x.dig.toList.map Word.toU) = logDigest (k3Split.closed s 0) ∧
      (k3Split.closed s 0).length = x.cnt.val ∧
      k3Split.tail s 0 = x.tail.toList.take x.tlen.val := by
  obtain ⟨hc, hl⟩ := h
  obtain ⟨h1, h2, h3⟩ := hl 0
  simp only [k3LogState, k3Split, splitOf] at hc
  refine ⟨?_, h1, h2, h3⟩
  cases e : k3Compact s with
  | none => rw [e] at hc; cases hc
  | some c => rw [e] at hc; cases hc; rfl

open Classical in
/-- `k3Compact s = some a`: the conditions and the core. -/
theorem compact_facts {s : K3S} {a : Core} (h : k3Compact s = some a) :
    (s.next < P ∧ s.r < P ∧ canonE s.claim ∧ canonE s.eps ∧ canonE s.last ∧ canonE s.fac ∧
      s.rho.size = 32 ∧ ∀ n ∈ s.ev.flatMap Ser.enc, n < P) ∧ coreOf s = a := by
  unfold k3Compact at h
  split_ifs at h with hc
  exact ⟨hc, Option.some.inj h⟩

open Classical in
theorem compact_of_facts {s : K3S}
    (h : s.next < P ∧ s.r < P ∧ canonE s.claim ∧ canonE s.eps ∧ canonE s.last ∧ canonE s.fac ∧
      s.rho.size = 32 ∧ ∀ n ∈ s.ev.flatMap Ser.enc, n < P) : k3Compact s = some (coreOf s) := by
  unfold k3Compact; rw [if_pos h]

/-- **A step of `q3` from a round fact**: the query is the fact's, so the step is `tieStep` at the
fact's next chain value and drawn elements. -/
theorem step_of_roundOK {n : ℕ} {e : Fmt.Entry} {kind : Fmt.Kind} {w K : ℕ} (lab k : ℕ)
    (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ) (hkd : kd k = kind) (hwk : wk k = w) (hKb : Kb k = K)
    (he : [e0, eY, eV].getD k e0 = e) (s : K3S) (m : RoundMsg n e false (F P))
    (hok : RoundOK kind w K m) (hlab : m.lab.val = lab) (hr : m.r.val = s.r)
    (hrho : wordsBA (m.rho.toList.map wordOf) = s.rho) :
    (q3 lab kd wk Kb).step k s (m.msg.toList.map wordOf, (wordOf m.nonce).toNat) =
      tieStep k s ⟨lab, wordsBA (m.next.toList.map wordOf), m.r.val + 1⟩ (m.msg.toList.map wordOf)
        (drawnOf m.drawn) := by
  obtain ⟨blocks, hq, hd⟩ := hok
  rw [hlab, hrho, hr] at hq
  show (match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.r⟩ (wordsBA (m.msg.toList.map wordOf))
      (kd k) (wk k) (wordOf m.nonce).toNat (Kb k) with
    | none => none
    | some (c, blocks) => tieStep k s c (m.msg.toList.map wordOf)
        (Fmt.drawRound .two ([e0, eY, eV].getD k e0) (kd k) (Fmt.rowOf blocks))) = _
  rw [hkd, hwk, hKb]
  rw [show Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.r⟩ (wordsBA (m.msg.toList.map wordOf))
      kind w (wordOf m.nonce).toNat K = some (⟨lab, wordsBA (m.next.toList.map wordOf), s.r + 1⟩, blocks)
    from hq]
  simp only [he, hd, hr]

/-! ## The forward step on values -/

open FlashVerify.Pilot.K3Cells
open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Round (tw)
open VerifiableInference.Desc.Part.MaskedSum (complete valueAt rowForm)
open FlashVerify.Pilot.K3Tie (tieClaim tieClaim_round tieEnd)
open FlashVerify.Pilot.K3Log (Ev evOfW)

theorem ofTriple_ext (x : E3.Ext (F P)) : OnBytes.E.ofTriple (extWordsOf x) = eOfExt x := rfl

theorem canonE_valueAt (g : List E) (r : E) : canonE (valueAt g r) := by
  cases g with
  | nil => exact canonE_zeroE
  | cons c g => exact canonE_addE _ _

theorem toList3 {α : Type} (v : Vector α 3) : v.toList = [v[0], v[1], v[2]] := by
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [_, _, _], _ => rfl

theorem toList9 {α : Type} (v : Vector α 9) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]] := by
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [_, _, _, _, _, _, _, _, _], _ => rfl

/-- A 9-word message read as three elements. -/
theorem elems3_msg9 (M : Vector (Word (F P)) 9) (a b c : E3.Ext (F P))
    (ha : extWordsOf a = (M[0].toU, M[1].toU, M[2].toU))
    (hb : extWordsOf b = (M[3].toU, M[4].toU, M[5].toU))
    (hc : extWordsOf c = (M[6].toU, M[7].toU, M[8].toU)) :
    elems3 (M.toList.map wordOf) = [eOfExt a, eOfExt b, eOfExt c] := by
  rw [toList9]
  simp only [List.map_cons, List.map_nil]
  rw [← ofTriple_ext, ← ofTriple_ext, ← ofTriple_ext, ha, hb, hc]
  rfl

theorem elems3_msg3 (M : Vector (Word (F P)) 3) (a : E3.Ext (F P))
    (ha : extWordsOf a = (M[0].toU, M[1].toU, M[2].toU)) :
    (elems3 (M.toList.map wordOf)).getD 0 zeroE = eOfExt a := by
  rw [toList3]
  simp only [List.map_cons, List.map_nil]
  rw [← ofTriple_ext, ha]
  rfl

theorem val_lt_P (a : ℕ) (h : a < 2 ^ 33) : a < P := by rw [P_num]; omega

theorem val_add_k (a : F P) (k : ℕ) (ha : a.val < 2 ^ 32) (hk : k < 2 ^ 32) :
    (a + (k : F P)).val = a.val + k := by
  have hk' : ((k : F P)).val = k := ZMod.val_natCast_of_lt (val_lt_P k (by omega))
  rw [ZMod.val_add_of_lt (by rw [hk']; exact val_lt_P _ (by omega)), hk']

/-- **Step 0 (`PSC epsilon`)**: the claim `μ + ε·0`, ε stored and logged. -/
theorem step0 (lab : ℕ) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ) (hkd : kd 0 = .join) (hwk : wk 0 = 0)
    (hKb : Kb 0 = 5) (s : K3S) (r : F P) (R R' : Vector (Word (F P)) 4) (M : Vector (Word (F P)) 3)
    (N : Word (F P)) (eps : E3.Ext (F P))
    (hok : RoundOK .join 0 5 (⟨(lab : F P), r, R, M, N, R', ⟨#v[eps], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 3 e0 false (F P)))
    (hlab : (lab : F P).val = lab) (hr : r.val = s.r) (hrho : wordsBA (R.toList.map wordOf) = s.rho) :
    (q3 lab kd wk Kb).step 0 s (M.toList.map wordOf, (wordOf N).toNat) =
      some ⟨s.next, addE ((elems3 (M.toList.map wordOf)).getD 0 zeroE) (mulE (eOfExt eps) zeroE),
        eOfExt eps, s.last, wordsBA (R'.toList.map wordOf), r.val + 1, s.fac,
        s.ev ++ [.chal (eOfExt eps)]⟩ := by
  have e := step_of_roundOK lab 0 kd wk Kb hkd hwk hKb rfl s _ hok hlab hr hrho
  simp only at e
  rw [e]
  show tieStep 0 s _ _ ⟨[extWordsOf eps], [], [], none⟩ = _
  unfold tieStep
  dsimp only
  rw [if_pos (by simp)]
  rfl

/-- **Step 1 (`PSC Y`)**: the claim through Y's round, β stored as the last challenge and logged. -/
theorem step1 (lab : ℕ) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ) (hkd : kd 1 = .elems) (hwk : wk 1 = 0)
    (hKb : Kb 1 = 9) (s : K3S) (r : F P) (R R' : Vector (Word (F P)) 4) (M : Vector (Word (F P)) 9)
    (N : Word (F P)) (beta : E3.Ext (F P))
    (hok : RoundOK .elems 0 9 (⟨(lab : F P), r, R, M, N, R', ⟨#v[beta], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 9 eY false (F P)))
    (hlab : (lab : F P).val = lab) (hr : r.val = s.r) (hrho : wordsBA (R.toList.map wordOf) = s.rho) :
    (q3 lab kd wk Kb).step 1 s (M.toList.map wordOf, (wordOf N).toNat) =
      some ⟨s.next, valueAt (complete (.point zeroE 4) (elems3 (M.toList.map wordOf)) s.claim)
        (eOfExt beta), s.eps, eOfExt beta, wordsBA (R'.toList.map wordOf), r.val + 1, s.fac,
        s.ev ++ [.chal (eOfExt beta)]⟩ := by
  have e := step_of_roundOK lab 1 kd wk Kb hkd hwk hKb rfl s _ hok hlab hr hrho
  simp only at e
  rw [e]
  show tieStep 1 s _ _ ⟨[extWordsOf beta], [], [], none⟩ = _
  unfold tieStep
  dsimp only
  rw [if_pos (by simp)]
  rfl

/-- **Step 2 (`PSC values`)**: the seven writes and the row logged, the slot counter `+ 7`. -/
theorem step2 (lab : ℕ) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ) (hkd : kd 2 = .nothing) (hwk : wk 2 = 0)
    (hKb : Kb 2 = 0) (s : K3S) (r : F P) (R R' : Vector (Word (F P)) 4) (M : Vector (Word (F P)) 9)
    (N : Word (F P))
    (hok : RoundOK .nothing 0 0 (⟨(lab : F P), r, R, M, N, R', ⟨#v[], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 9 eV false (F P)))
    (hlab : (lab : F P).val = lab) (hr : r.val = s.r) (hrho : wordsBA (R.toList.map wordOf) = s.rho) :
    (q3 lab kd wk Kb).step 2 s (M.toList.map wordOf, (wordOf N).toNat) =
      some ⟨s.next + 7, s.claim, s.eps, s.last, wordsBA (R'.toList.map wordOf), r.val + 1, s.fac,
        s.ev ++ (tieWs s.next (elems3 (M.toList.map wordOf)) s.last).map evOfW ++
          [.row (rowForm (tieHeard s) (tieEnd s.fac [s.last] (elems3 (M.toList.map wordOf))) {})]⟩ := by
  have e := step_of_roundOK lab 2 kd wk Kb hkd hwk hKb rfl s _ hok hlab hr hrho
  simp only at e
  rw [e]
  show tieStep 2 s _ _ ⟨[], [], [], none⟩ = _
  unfold tieStep
  dsimp only
  rw [if_pos (by simp)]
  rfl

/-! ## The whole chunk on values -/

/-- The cut cells after the chunk, on values (`K3Chunk.cutOut` evaluated). -/
def cutV (t : ℕ) (x : K3Cut (F P)) (c1 eps beta : E3.Ext (F P)) (R3 dig : Vector (Word (F P)) 4)
    (tl : Vector (F P) 10) : K3Cut (F P) :=
  ⟨x.next + 7, c1, eps, beta, R3, x.r + 3, x.fac, dig, x.cnt + (((t + 89) / 10 : ℕ) : F P), tl,
    (((t + 89) % 10 : ℕ) : F P)⟩

/-- The state before the third round, with the log of the cut-in state. -/
def midS (s : K3S) (C1 ε β : E) (rho : ByteArray) : K3S := ⟨s.next, C1, ε, β, rho, s.r + 2, s.fac, s.ev⟩

/-- The state after the three rounds. -/
def endS (s : K3S) (C1 ε β : E) (rho2 rho3 : ByteArray) (v0 v1 v2 : E) : K3S :=
  ⟨s.next + 7, C1, ε, β, rho3, s.r + 3, s.fac, s.ev ++ tieEvs (midS s C1 ε β rho2) v0 v1 v2⟩

/-- **`Rel` from its parts** (the converse of `rel_unpack`). -/
theorem rel_pack {y : K3Cut (F P)} {s : K3S} (hc : k3Compact s = some (absCore y))
    (h1 : wordsBA (y.dig.toList.map Word.toU) = logDigest (k3Split.closed s 0))
    (h2 : (k3Split.closed s 0).length = y.cnt.val)
    (h3 : k3Split.tail s 0 = y.tail.toList.take y.tlen.val) : k3LogState.rel.Rel y s := by
  refine ⟨?_, fun j => ?_⟩
  · show k3Split.core s = Sum.inl (absCore y)
    simp only [k3Split, splitOf]
    rw [hc]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨h1, h2, h3⟩

theorem lit_add (a : F P) (k : ℕ) [k.AtLeastTwo] (ha : a.val < 2 ^ 32) (hk : k < 2 ^ 32) :
    (a + (OfNat.ofNat k : F P)).val = a.val + k := by
  exact val_add_k a k ha hk

/-- **The K3 chunk's forward step on values.** From cells `x` representing `s`, the three round
facts (chained by the row's links), the message words read as elements, Y's round (`PscRound`'s
spec), the products, the range facts and the log update, the three rounds of `q3` run from `s` to a
state represented by the cut-out cells `cutV`. -/
theorem fwd (lab t : ℕ) (ht : t < 10) (hlab : lab < P) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ)
    (hkd0 : kd 0 = .join) (hkd1 : kd 1 = .elems) (hkd2 : kd 2 = .nothing)
    (hwk0 : wk 0 = 0) (hwk1 : wk 1 = 0) (hwk2 : wk 2 = 0) (hKb0 : Kb 0 = 5) (hKb1 : Kb 1 = 9)
    (hKb2 : Kb 2 = 0) (x : K3Cut (F P)) (s : K3S) (hrel : k3LogState.rel.Rel x s)
    (M0 : Vector (Word (F P)) 3) (MY MV : Vector (Word (F P)) 9) (N0 NY NV : Word (F P))
    (R1 R2 R3 : Vector (Word (F P)) 4) (eps beta mu s0 s1 s2 v0 v1 v2 c1 b2 b3 cst : E3.Ext (F P))
    (h0 : RoundOK .join 0 5 (⟨(lab : F P), x.r, x.rho, M0, N0, R1, ⟨#v[eps], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 3 e0 false (F P)))
    (hY : RoundOK .elems 0 9 (⟨(lab : F P), x.r + 1, R1, MY, NY, R2, ⟨#v[beta], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 9 eY false (F P)))
    (hV : RoundOK .nothing 0 0 (⟨(lab : F P), x.r + 2, R2, MV, NV, R3, ⟨#v[], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 9 eV false (F P)))
    (hmu : extWordsOf mu = (M0[0].toU, M0[1].toU, M0[2].toU))
    (hs0 : extWordsOf s0 = (MY[0].toU, MY[1].toU, MY[2].toU))
    (hs1 : extWordsOf s1 = (MY[3].toU, MY[4].toU, MY[5].toU))
    (hs2 : extWordsOf s2 = (MY[6].toU, MY[7].toU, MY[8].toU))
    (hv0 : extWordsOf v0 = (MV[0].toU, MV[1].toU, MV[2].toU))
    (hv1 : extWordsOf v1 = (MV[3].toU, MV[4].toU, MV[5].toU))
    (hv2 : extWordsOf v2 = (MV[6].toU, MV[7].toU, MV[8].toU))
    (hc1 : E3.toE c1 = Round.roundM 0 [1, 0, 0, 0] [E3.toE s0, E3.toE s1, E3.toE s2] (E3.toE mu)
      (E3.toE beta))
    (hb2 : E3.toE b2 = E3.toE beta * E3.toE beta) (hb3 : E3.toE b3 = E3.toE b2 * E3.toE beta)
    (hcst : E3.toE cst = E3.toE eps * (E3.toE v0 - E3.toE x.fac * (E3.toE v1 * E3.toE v1 * E3.toE v2)) -
      E3.toE c1)
    (hnx : x.next.val < 2 ^ 32) (hrr : x.r.val < 2 ^ 32) (hcnt : x.cnt.val < 2 ^ 32)
    (htl : x.tlen = ((t : ℕ) : F P))
    (EV : Vector (F P) 89) (hEV : EV.toList = tieCells x.next eps beta v0 v1 v2 b2 b3 cst)
    (o : LogAppend.Out (F P)) (hlog : LogAppend.Spec t ⟨x.dig, x.tail, EV⟩ o) :
    ∃ s', k3LogState.rel.Rel (cutV t x c1 eps beta R3 o.dig o.tl) s' ∧
      (q3 lab kd wk Kb).Segment 0 3 s s' := by
  obtain ⟨hcs, hdig, hcnt', htail⟩ := rel_unpack hrel
  obtain ⟨⟨hsn, hsr, hcl, hep, hla, hfa, hrs, hev⟩, hcore⟩ := compact_facts hcs
  simp only [coreOf, absCore, Prod.mk.injEq] at hcore
  obtain ⟨en, ecl, eep, ela, erho, er, efa⟩ := hcore
  have erho' : wordsBA (x.rho.toList.map wordOf) = s.rho := (rho_inj erho).symm
  have hlabv : ((lab : ℕ) : F P).val = lab := ZMod.val_natCast_of_lt hlab
  have hr1 : (x.r + 1).val = x.r.val + 1 := by
    have := val_add_k x.r 1 hrr (by norm_num); rwa [Nat.cast_one] at this
  have hr2 : (x.r + 2).val = x.r.val + 2 := lit_add x.r 2 hrr (by norm_num)
  have hm0 := elems3_msg3 M0 mu hmu
  have hmY := elems3_msg9 MY s0 s1 s2 hs0 hs1 hs2
  have hmV := elems3_msg9 MV v0 v1 v2 hv0 hv1 hv2
  -- Y's claim
  have hC1 : valueAt (complete (.point zeroE 4) [eOfExt s0, eOfExt s1, eOfExt s2]
      (addE (eOfExt mu) (mulE (eOfExt eps) zeroE))) (eOfExt beta) = eOfExt c1 := by
    apply eq_eOfExt (canonE_valueAt _ _)
    have := tieClaim_round (eOfExt mu) (eOfExt eps) [eOfExt s0, eOfExt s1, eOfExt s2] (eOfExt beta)
      (by simp)
    refine this.trans ?_
    rw [hc1, show K3.momOf (.point zeroE 4) ([eOfExt s0, eOfExt s1, eOfExt s2].length + 1) =
      [1, 0, 0, 0] by show [1, tw zeroE, tw zeroE, tw zeroE] = _; rw [Round.tw_zero]]
    simp only [List.map_cons, List.map_nil, tw_eOfExt]
    rfl
  refine ⟨endS s (eOfExt c1) (eOfExt eps) (eOfExt beta) (wordsBA (R2.toList.map wordOf))
    (wordsBA (R3.toList.map wordOf)) (eOfExt v0) (eOfExt v1) (eOfExt v2), ?_, ?_⟩
  · have hst : k3Stream (endS s (eOfExt c1) (eOfExt eps) (eOfExt beta) (wordsBA (R2.toList.map wordOf))
        (wordsBA (R3.toList.map wordOf)) (eOfExt v0) (eOfExt v1) (eOfExt v2)) =
          k3Stream s ++ tieCells (s.next : F P) eps beta v0 v1 v2 b2 b3 cst :=
      k3Stream_tie (midS s (eOfExt c1) (eOfExt eps) (eOfExt beta) (wordsBA (R2.toList.map wordOf)))
        (eOfExt v0) (eOfExt v1) (eOfExt v2) eps beta v0 v1 v2 b2 b3 cst (tw_eOfExt eps).symm
        (tw_eOfExt beta).symm (tw_eOfExt v0).symm (tw_eOfExt v1).symm (tw_eOfExt v2).symm
        (by show _ = tw (eOfExt beta) * tw (eOfExt beta); rw [tw_eOfExt, hb2])
        (by show _ = tw (eOfExt beta) * tw (eOfExt beta) * tw (eOfExt beta); rw [tw_eOfExt, hb3, hb2])
        (by
          show _ = -(tw (eOfExt c1) - tw (eOfExt eps) * (tw (eOfExt v0) - tw s.fac *
            (tw (eOfExt v1) * tw (eOfExt v1) * tw (eOfExt v2))))
          rw [efa]
          simp only [tw_eOfExt]
          rw [hcst]
          ring)
    have hsp : k3Split.closed (endS s (eOfExt c1) (eOfExt eps) (eOfExt beta)
        (wordsBA (R2.toList.map wordOf)) (wordsBA (R3.toList.map wordOf)) (eOfExt v0) (eOfExt v1)
          (eOfExt v2)) 0 = k3Split.closed s 0 ++ (Log.chunks10 (k3Split.tail s 0 ++
            tieCells (s.next : F P) eps beta v0 v1 v2 b2 b3 cst)).1.map Log.blockBytes ∧
        k3Split.tail (endS s (eOfExt c1) (eOfExt eps) (eOfExt beta)
        (wordsBA (R2.toList.map wordOf)) (wordsBA (R3.toList.map wordOf)) (eOfExt v0) (eOfExt v1)
          (eOfExt v2)) 0 = (Log.chunks10 (k3Split.tail s 0 ++
            tieCells (s.next : F P) eps beta v0 v1 v2 b2 b3 cst)).2 :=
      LogAppend.split_append k3Compact k3Stream k3Compact_inj s _ _ hst
    have htlv : x.tlen.val = t := by rw [htl]; exact ZMod.val_natCast_of_lt (val_lt_P t (by omega))
    have hcat : k3Split.tail s 0 ++ tieCells (s.next : F P) eps beta v0 v1 v2 b2 b3 cst =
        LogAppend.cat t x.tail EV := by
      rw [htail, htlv, en, ZMod.natCast_zmod_val, ← hEV]; rfl
    rw [hcat] at hsp
    obtain ⟨-, hd, htl2⟩ := hlog
    have hlen := LogAppend.cat_length t ht x.tail EV
    have hch := LogAppend.chunks10_slices ((t + 89) / 10) (LogAppend.cat t x.tail EV)
      (by rw [hlen]; omega) (by rw [hlen]; omega)
    refine rel_pack ?_ ?_ ?_ ?_
    · rw [compact_of_facts ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩]
      · congr 1
        show (s.next + 7, eOfExt c1, eOfExt eps, eOfExt beta, (wordsBA (R3.toList.map wordOf)).data,
          s.r + 3, s.fac) = ((x.next + 7).val, eOfExt c1, eOfExt eps, eOfExt beta,
            (wordsBA (R3.toList.map Word.toU)).data, (x.r + 3).val, eOfExt x.fac)
        rw [en, er, efa, lit_add x.next 7 hnx (by norm_num), lit_add x.r 3 hrr (by norm_num)]
        rfl
      · show s.next + 7 < P
        rw [en]; exact val_lt_P _ (by omega)
      · show s.r + 3 < P
        rw [er]; exact val_lt_P _ (by omega)
      · exact canonE_eOfExt c1
      · exact canonE_eOfExt eps
      · exact canonE_eOfExt beta
      · exact hfa
      · show (wordsBA (R3.toList.map wordOf)).size = 32
        rw [Transcript.Call.size_wordsBA]; simp
      · intro n hn
        simp only [endS, List.flatMap_append, List.mem_append] at hn
        rcases hn with hn | hn
        · exact hev n hn
        · exact tieEvs_lt _ _ _ _ (canonE_eOfExt eps) (canonE_eOfExt beta) (canonE_eOfExt v0)
            (canonE_eOfExt v1) (canonE_eOfExt v2) (by show s.next + 6 < P; rw [en]; exact val_lt_P _ (by omega))
            n hn
    · show wordsBA (o.dig.toList.map Word.toU) = _
      rw [hsp.1, LogAppend.logDigest_append, ← hdig]
      exact hd
    · show _ = (x.cnt + (((t + 89) / 10 : ℕ) : F P)).val
      rw [hsp.1, List.length_append, hcnt', List.length_map, hch, val_add_k x.cnt _ hcnt (by omega)]
      simp [LogAppend.slices]
    · show _ = o.tl.toList.take ((((t + 89) % 10 : ℕ) : F P)).val
      rw [hsp.2, ZMod.val_natCast_of_lt (val_lt_P _ (by omega))]
      exact htl2.symm
  · refine ⟨fun j => ([(M0.toList.map wordOf, (wordOf N0).toNat), (MY.toList.map wordOf,
      (wordOf NY).toNat), (MV.toList.map wordOf, (wordOf NV).toNat)].getD j ([], 0) :
        List UInt64 × ℕ), ?_⟩
    simp only [Contract.SeqSpec.runFrom, List.getD_cons_zero, List.getD_cons_succ]
    rw [step0 lab kd wk Kb hkd0 hwk0 hKb0 s x.r x.rho R1 M0 N0 eps h0 hlabv er.symm erho',
      Option.bind_some, step1 lab kd wk Kb hkd1 hwk1 hKb1 _ (x.r + 1) R1 R2 MY NY beta hY hlabv ?_ rfl,
      Option.bind_some, step2 lab kd wk Kb hkd2 hwk2 hKb2 _ (x.r + 2) R2 R3 MV NV hV hlabv ?_ rfl,
      Option.bind_some]
    · rw [hm0, hmY, hmV, hC1]
      dsimp only
      simp only [endS, midS, tieEvs, tieRow, Option.some.injEq, List.append_assoc,
        List.cons_append, List.nil_append]
      rw [show (x.r + 2).val + 1 = s.r + 3 by rw [hr2, er]]
      rfl
    · show (x.r + 2).val = (x.r + 1).val + 1
      rw [hr2, hr1]
    · exact hr1

end FlashVerify.Pilot.K3Fwd
