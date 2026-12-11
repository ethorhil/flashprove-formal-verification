import FlashVerify.Lane.Layers.K5GroupGad

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the group step's position duty, the shared part

* `chain_of_round`: the round fact at the carried chain value (counter `r0 + k - 1`) is the group's
  `chainStep` at round `k - 1`, with the drawn elements the cells' `eOfExt`;
* `stepAt_of`, `seg_of`: the plan entry, the chain step and `hstep` give one position of `Q5G`;
* `chal_small`, `evs_small`: the codes of logged values are below `P`.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW)

attribute [local irreducible] planG

/-- **The round fact is the group's chain step.** -/
theorem chain_of_round {lab r0 wk : ℕ} (hlab : lab < 2 ^ 48) (s : Fin NC) (kc : F P)
    (hk1 : 1 ≤ kc.val) (hr : r0 + kc.val < P) (rho : Vector (Word (F P)) 4)
    (msg : Vector (Word (F P)) (nWC s)) (nonce : Word (F P)) (nx : Vector (Word (F P)) 4)
    (d : DrawnCells (entC s) false (F P))
    (h : RoundOK (kindC s) (workC wk s) (KbC s)
      (⟨(lab : F P), (r0 : F P) + kc - 1, rho, msg, nonce, nx, d⟩ : RoundMsg (nWC s) (entC s) false (F P))) :
    chainStep lab r0 wk s (kc.val - 1) (wordsBA (rho.toList.map Word.toU))
        (msg.toList.map Word.toU, nonce.toU.toNat) =
      some (wordsBA (nx.toList.map Word.toU), d.elems.toList.map eOfExt) := by
  obtain ⟨blocks, hq, hd⟩ := h
  dsimp only at hq hd
  rw [RoundFactD.lab_val lab hlab, K5C.rOf_val' r0 kc hk1 hr] at hq
  simp only [wordOf] at hq
  unfold chainStep
  erw [hq]
  show some _ = some _
  congr 1
  refine Prod.ext rfl ?_
  show (Fmt.drawRound .two (entC s) (kindC s) (Fmt.rowOf blocks)).elems.map OnBytes.E.ofTriple = _
  rw [← hd]
  show (d.elems.toList.map extWordsOf).map OnBytes.E.ofTriple = _
  rw [List.map_map]
  rfl

/-- The group's step from its pieces. -/
theorem stepAt_of {lab r0 wk n0 p : ℕ} {σ : GS} {w : List UInt64 × ℕ} {s : Fin NC} {a : Vector ℕ 2}
    (hget : (planG n0)[p]? = some (s, a)) (hw : w.1.length = nWC s)
    (hlt : ∀ x ∈ w.1, x.toNat < P) {rho' : ByteArray} {ds : List E}
    (hc : chainStep lab r0 wk s p σ.rho w = some (rho', ds)) {h' : HS}
    (hh : hstep (opC s) a[0] a[1] σ.h (K3S.elems3 w.1) ds = some h') :
    stepAt lab r0 wk n0 p σ w = some ⟨rho', h'⟩ := by
  unfold stepAt
  rw [hget]
  simp only
  rw [if_pos ⟨hw, hlt⟩, hc]
  simp only [hh, Option.map_some]

/-- **One position of the group.** -/
theorem seg_of {lab r0 wk n0 p : ℕ} {σ : GS} {w : List UInt64 × ℕ} {s : Fin NC} {a : Vector ℕ 2}
    (hget : (planG n0)[p]? = some (s, a)) (hw : w.1.length = nWC s)
    (hlt : ∀ x ∈ w.1, x.toNat < P) {rho' : ByteArray} {ds : List E}
    (hc : chainStep lab r0 wk s p σ.rho w = some (rho', ds)) {h' : HS}
    (hh : hstep (opC s) a[0] a[1] σ.h (K3S.elems3 w.1) ds = some h') :
    (Q5G lab r0 wk n0).Segment p (p + 1) σ ⟨rho', h'⟩ := by
  refine ⟨fun _ => w, ?_⟩
  rw [show p + 1 - p = 1 by omega]
  show ((Q5G lab r0 wk n0).step p σ w).bind (fun y => some y) = _
  show (stepAt lab r0 wk n0 p σ w).bind (fun y => some y) = _
  rw [stepAt_of hget hw hlt hc hh]
  rfl

/-! ## Small codes -/

theorem enc_chal (r : E) : Ser.enc (Ev.chal r) = [1, 0, r.c0.toNat, r.c1.toNat, r.c2.toNat] := rfl

theorem chal_small {r : E} (h : canonE r) : ∀ n ∈ Ser.enc (Ev.chal r), n < P := by
  rw [enc_chal]
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  have hP : 2 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem chals_small {l : List E} (h : ∀ r ∈ l, canonE r) :
    ∀ n ∈ (l.map Ev.chal).flatMap Ser.enc, n < P := by
  intro n hn
  obtain ⟨_, hx, hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact chal_small (h r hr) n hn

end FlashVerify.Lane.Layers.K5G
