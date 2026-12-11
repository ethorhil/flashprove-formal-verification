/-
K8-1: the K8 RNG round, call 0 only.

The RNG round of K8 (`Desc/First/K8/Hear.lean`, `round p`) sends no prover message; its chain step
is upstream's `Fmt.Chain.queryW`. This file proves that the chain's next value (and whether the
round passes at all) depends on call 0 alone: blocks 0 and 1 of the answer both come from call 0,
the work test reads block 0, and the next chain value is block `firstBlock w - 1 ∈ {0, 1}`.
So a chunk row that carries `rho` and hashes call 0 only gives exactly upstream's chain step;
the other calls (the trits, `cfF`) are a function of the same inputs and can be recomputed later
from `rho` (lane note K8-0, section 4; contract 16.2 rule 1).
-/
import Fmt.Rules5

namespace FlashVerify.Lane.Lookup.K8Rng

open Fmt

variable (h : Nat → Nat → Nat → ByteArray → ByteArray → Id ByteArray)

/-- Call 0 of the round after chain `c`. -/
def call0 (c : Chain) (msg : ByteArray) (kind : Kind) (w nonce : Nat) : ByteArray :=
  Id.run <| callW h c.label c.rho (c.round + 1) msg kind w nonce 0

/-- The chain step computed from call 0 only: the row a chunk proves, carrying `rho`. -/
def next0 (c : Chain) (msg : ByteArray) (kind : Kind) (w nonce : Nat) : Option Chain :=
  if askOK c.label c.rho (c.round + 1) msg kind w nonce then
    let c0 := call0 h c msg kind w nonce
    if (w == 0 || (wordAt (c0.extract 0 32) 0).toNat % 2 ^ w == 0) then
      some ⟨c.label, c0.extract (32 * (firstBlock w - 1)) (32 * (firstBlock w - 1) + 32),
        c.round + 1⟩
    else none
  else none

/-- the fetch at the identity monad -/
abbrev ff (lab : Nat) (rho : ByteArray) (i : Nat) (msg : ByteArray) (kind : Kind) (w nonce n j : Nat)
    (acc : Array ByteArray) : Array ByteArray :=
  Id.run (fetchFrom (m := Id) h lab rho i msg kind w nonce n j acc)

theorem ff_succ (lab : Nat) (rho : ByteArray) (i : Nat) (msg : ByteArray) (kind : Kind)
    (w nonce n j : Nat) (acc : Array ByteArray) :
    ff h lab rho i msg kind w nonce (n + 1) j acc =
      ff h lab rho i msg kind w nonce n (j + 1)
        ((acc.push ((Id.run (callW h lab rho i msg kind w nonce j)).extract 0 32)).push
          ((Id.run (callW h lab rho i msg kind w nonce j)).extract 32 64)) := rfl

/-- `fetchFrom` keeps what is there and adds two blocks a call. -/
theorem ff_spec (lab : Nat) (rho : ByteArray) (i : Nat) (msg : ByteArray) (kind : Kind)
    (w nonce : Nat) : ∀ (n j : Nat) (acc : Array ByteArray),
    (ff h lab rho i msg kind w nonce n j acc).size = acc.size + 2 * n ∧
    ∀ t, t < acc.size → (ff h lab rho i msg kind w nonce n j acc)[t]? = acc[t]?
  | 0, _, acc => ⟨by show acc.size = acc.size + 2 * 0; omega, fun _ _ => rfl⟩
  | n + 1, j, acc => by
    obtain ⟨h1, h2⟩ := ff_spec lab rho i msg kind w nonce n (j + 1)
      ((acc.push ((Id.run (callW h lab rho i msg kind w nonce j)).extract 0 32)).push
        ((Id.run (callW h lab rho i msg kind w nonce j)).extract 32 64))
    rw [ff_succ]
    refine ⟨?_, fun t ht => ?_⟩
    · rw [h1]; simp; omega
    · rw [h2 t (by simp only [Array.size_push]; omega)]
      simp [Array.getElem?_push, show t ≠ acc.size by omega, show t ≠ acc.size + 1 by omega]

/-- Blocks 0 and 1 of any fetch of at least one call are call 0's two halves. -/
theorem ff_first (lab : Nat) (rho : ByteArray) (i : Nat) (msg : ByteArray) (kind : Kind)
    (w nonce n : Nat) :
    (ff h lab rho i msg kind w nonce (n + 1) 0 #[]).size = 2 * n + 2 ∧
    (ff h lab rho i msg kind w nonce (n + 1) 0 #[])[0]? =
      some ((Id.run (callW h lab rho i msg kind w nonce 0)).extract 0 32) ∧
    (ff h lab rho i msg kind w nonce (n + 1) 0 #[])[1]? =
      some ((Id.run (callW h lab rho i msg kind w nonce 0)).extract 32 64) := by
  obtain ⟨h1, h2⟩ := ff_spec h lab rho i msg kind w nonce n 1
      ((#[].push ((Id.run (callW h lab rho i msg kind w nonce 0)).extract 0 32)).push
        ((Id.run (callW h lab rho i msg kind w nonce 0)).extract 32 64))
  rw [ff_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; simp; omega
  · rw [h2 0 (by simp)]; simp
  · rw [h2 1 (by simp)]; simp

private theorem extract_32_64 (b : ByteArray) :
    b.extract (32 * (2 - 1)) (32 * (2 - 1) + 32) = b.extract 32 64 := rfl

/-- **K8-1.** The chain part of upstream's round step is `next0`: call 0 alone decides whether the
round passes and what the next `rho` is. Holds for every message, kind, work, nonce and block count
`K`, so in particular for K8's RNG round (no message, `K` = the trit blocks). -/
theorem queryW_chain_eq_next0 (c : Chain) (msg : ByteArray) (kind : Kind) (w nonce K : Nat) :
    (Id.run (Chain.queryW (m := Id) h c msg kind w nonce K)).map Prod.fst =
      next0 h c msg kind w nonce := by
  have hfb : 1 ≤ firstBlock w := by unfold firstBlock; split <;> omega
  obtain ⟨m, hm⟩ : ∃ m, (firstBlock w + K + 1) / 2 = m + 1 :=
    ⟨(firstBlock w + K + 1) / 2 - 1, by omega⟩
  obtain ⟨hs, h0, h1⟩ := ff_first h c.label c.rho (c.round + 1) msg kind w nonce m
  have hfetch : Id.run (fetchW (m := Id) h c.label c.rho (c.round + 1) msg kind w nonce
      (firstBlock w + K)) =
      (ff h c.label c.rho (c.round + 1) msg kind w nonce (m + 1) 0 #[]).extract 0
        (firstBlock w + K) := by
    simp only [fetchW, ff, hm]; rfl
  generalize ff h c.label c.rho (c.round + 1) msg kind w nonce (m + 1) 0 #[] = bs at hs h0 h1 hfetch
  have e0 : (bs.extract 0 (firstBlock w + K)).getD 0 ByteArray.empty =
      (call0 h c msg kind w nonce).extract 0 32 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
    rw [if_pos (by omega)]; simp only [Nat.zero_add]; rw [h0]; rfl
  have hpass : passesA w (bs.extract 0 (firstBlock w + K)) =
      (w == 0 || (wordAt ((call0 h c msg kind w nonce).extract 0 32) 0).toNat % 2 ^ w == 0) := by
    unfold passesA; rw [e0]
  have hnext : nextA w (bs.extract 0 (firstBlock w + K)) =
      (call0 h c msg kind w nonce).extract
        (32 * (firstBlock w - 1)) (32 * (firstBlock w - 1) + 32) := by
    unfold nextA
    by_cases hw : w = 0
    · have hf : firstBlock w = 1 := by simp [firstBlock, hw]
      rw [hf] at e0 ⊢; exact e0
    · have hf : firstBlock w = 2 := by simp [firstBlock, hw]
      rw [hf]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
      rw [if_pos (by omega)]; simp only [Nat.zero_add]; rw [h1]; rfl
  unfold Chain.queryW next0
  by_cases hask : askOK c.label c.rho (c.round + 1) msg kind w nonce = true
  · simp only [hask, if_true]
    show Option.map Prod.fst (if passesA w (Id.run (fetchW (m := Id) h c.label c.rho (c.round + 1)
      msg kind w nonce (firstBlock w + K))) then some _ else none) = _
    rw [hfetch, hpass]
    have hf2 : fetchW (m := Id) h c.label c.rho (c.round + 1) msg kind w nonce (firstBlock w + K) =
        bs.extract 0 (firstBlock w + K) := hfetch
    rw [hf2, hnext]
    split <;> simp
  · simp [hask]

/-- The other calls (`j ≠ 0`, the trits) are a function of the chain value before the round and of
the round's public inputs: what a later chunk recomputes from the carried `rho`. -/
theorem call_of_rho (c c' : Chain) (msg : ByteArray) (kind : Kind) (w nonce j : Nat)
    (hl : c.label = c'.label) (hr : c.rho = c'.rho) (hi : c.round = c'.round) :
    Id.run (callW h c.label c.rho (c.round + 1) msg kind w nonce j) =
      Id.run (callW h c'.label c'.rho (c'.round + 1) msg kind w nonce j) := by
  rw [hl, hr, hi]

end FlashVerify.Lane.Lookup.K8Rng
