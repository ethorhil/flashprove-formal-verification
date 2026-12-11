import FlashVerify.Lane.Lookup.K3LayOwes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay's local spec: the record side of K3's head-calls place

Notes: `docs/lane-notes/K3-lay-spec.md`.

Upstream runs K3's place as a block (`Law.blockVia`, Via.lean:73): the chain reader
(`Fmt.Rules8.step`) reads the place's rounds, each giving one `Fmt.RoundView` (`vals` from the
message, `drawn` from the chain's answer); then the block's `decide := fun s rs _ => decideVia seat p
s rs` runs on the record `S` with those views. K3-C (`K3Chunk.placeQ`, state `TS`) is the chain half.
This file is the record half:

* `LayS`: the record `S` and the round views heard so far at the place.
* `layQ claim p3 n`: positions `0 … n-1` (the place's rounds) append one view each and keep the
  record; position `n` runs `decideVia (seatCalls claim) p3` on the record and the views. Length
  `n + 1`. In the block's shared local run `Lloc`, K3-C's lens and K3-lay's lens sit at the same
  offset `j₀`; K3-C's span is `j₀ … j₀ + n`, K3-lay's `j₀ … j₀ + n + 1`.
* `segment_decide`: a `layQ` segment from any round position `a ≤ n` to `n + 1` is an accepted
  decide on the record (this is `K3LayOwes`'s `hlay` / `fromK3Lay6_of_decide`'s `hd`).
* `owes_lay`: `FromK3Lay6` at the end of every `layQ` run from an `Entry3` record.
* `owes_step`: the same through a block-local lens, in the form `MidFrame.owesAt_trans` takes.
* `k3LayOwes_lay`: a `Join.K3LayOwes` for any handover whose K3 lens is onto a block-local run
  `Lloc` that projects to `layQ` with a down-direction (W3).
-/

namespace FlashVerify.Lane.Lookup.K3LaySpec

open FlashVerify.Contract
open OnBytes.Model (Aff)
open OnBytes.Model.Forest (Shape)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K3 (seatCalls)
open VerifiableInference.Desc.K3.Law (decideVia)
open FlashVerify.Lane.Lookup.K3LaySeat (seatSh)
open FlashVerify.Lane.Lookup.K3LayOwes (FromK3Lay6 Entry3 Owes owes_local k3LayOwes)

/-! ## 1. The spec -/

/-- **K3-lay's local state**: the record and the round views heard so far at the place. -/
structure LayS where
  rcd : S
  rs : List Fmt.RoundView

/-- **One step of K3-lay.** A round position `k < n` appends exactly one view (the round's
`RoundView`, a witness here; in the block's `Lloc` it is the view of K3-C's round at the same
position) and keeps the record. Position `n` is the block's decide on the record and the views. -/
def layStep {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n k : ℕ)
    (t : LayS) (w : List Fmt.RoundView) : Option LayS :=
  if k < n then
    (if w.length = 1 then some ⟨t.rcd, t.rs ++ w⟩ else none)
  else if k = n then
    match decideVia (seatCalls claim) p3 t.rcd t.rs with
    | .ok s' => some ⟨s', []⟩
    | .error _ => none
  else none

/-- **K3-lay's local spec**: `n` round positions, then the decide. `n` is the place's round count
(`p3.rounds.length`, the block's `rounds := p.rounds`). -/
abbrev layQ {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ) :
    SeqSpec where
  σ := LayS
  ω _ := List Fmt.RoundView
  step k t w := layStep claim p3 n k t w
  len := n + 1
  inh _ := ⟨[]⟩

/-! ## 2. A segment over the span is the accepted decide -/

section Spec

variable {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ)

/-- The run lemma: from round position `k` with `k + m = n`, `m + 1` steps end in an accepted
decide on the record. -/
theorem decide_of_run (ws : ∀ j, (layQ claim p3 n).ω j) :
    ∀ (m k : ℕ) (t t' : LayS), k + m = n → (layQ claim p3 n).runFrom ws k (m + 1) t = some t' →
      ∃ rs, decideVia (seatCalls claim) p3 t.rcd rs = .ok t'.rcd := by
  intro m
  induction m with
  | zero =>
    intro k t t' hk h
    have hk' : k = n := by omega
    have h1 : (layStep claim p3 n k t (ws k)).bind (fun x => some x) = some t' := h
    unfold layStep at h1
    rw [if_neg (by omega : ¬ k < n), if_pos hk'] at h1
    cases hd : decideVia (seatCalls claim) p3 t.rcd t.rs with
    | error e => rw [hd] at h1; simp at h1
    | ok s' =>
      rw [hd] at h1
      have h2 := Option.some.inj h1
      subst h2
      exact ⟨t.rs, hd⟩
  | succ m ih =>
    intro k t t' hk h
    have hlt : k < n := by omega
    have h1 : (layStep claim p3 n k t (ws k)).bind
        ((layQ claim p3 n).runFrom ws (k + 1) (m + 1)) = some t' := h
    unfold layStep at h1
    rw [if_pos hlt] at h1
    by_cases hw : (ws k).length = 1
    · rw [if_pos hw] at h1
      exact ih (k + 1) ⟨t.rcd, t.rs ++ ws k⟩ t' (by omega) h1
    · rw [if_neg hw] at h1
      cases h1

/-- **`segment ⇒ decide`**: a `layQ` segment from a round position `a ≤ n` to the end `n + 1`
is an accepted `decideVia (seatCalls claim) p3` on the record. -/
theorem segment_decide {a : ℕ} (ha : a ≤ n) {t t' : LayS}
    (h : (layQ claim p3 n).Segment a (n + 1) t t') :
    ∃ rs, decideVia (seatCalls claim) p3 t.rcd rs = .ok t'.rcd := by
  obtain ⟨ws, h⟩ := h
  rw [show n + 1 - a = (n - a) + 1 by omega] at h
  exact decide_of_run claim p3 n ws (n - a) a t t' (by omega) h

end Spec

/-! ## 3. The owed fact -/

section Owes

variable {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
  (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
  (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP n : ℕ)

/-- **K3-lay owes `FromK3Lay6`** on its own spec: every whole `layQ` run from an `Entry3` record
ends in a record with `FromK3Lay6` at the stored head seat. Premises (c) as in
`K3LayOwes.fromK3Lay6_of_decide`; `Entry3` is (b). -/
theorem owes_lay {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X) :
    ∀ t t', Entry3 p3 t.rcd → (layQ claim p3 n).Segment 0 (n + 1) t t' →
      Owes p h6 iU3 lt lPd nsP LayS.rcd t' :=
  owes_local claim X p h6 iU3 p3 lt lPd nsP hp hs hX hcensus ht hns hZ hXZ (L3 := layQ claim p3 n) LayS.rcd 0
    (n + 1) (fun _ _ hseg => segment_decide claim p3 n (Nat.zero_le n) hseg)

/-- **The owed fact through a block-local lens** (4.4's L_c ruling). `ℓ : Lens Lloc (layQ …)` is
K3-lay's lens into the block's shared local run, placed at `j₀`; `hdown` is `Placed.down` at
`p = 0`, `p' = n + 1` (from `Placed ℓ j₀` and `LensDown ℓ`, lane/front44 `ChainSeqBlock`). The
conclusion is the `hstep` of `MidFrame.owesAt_trans j₀ … (j₀ + n + 1)`: with the block's
`OwesAt j₀ (Entry3 p3 ∘ rec ∘ ℓ.get)` (class (b)) it gives
`OwesAt (j₀ + (n + 1)) (fun t => FromK3Lay6 … (ℓ.get t).rcd)`. -/
theorem owes_step {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {Lloc : SeqSpec} (get : Lloc.σ → LayS) (j₀ : ℕ)
    (hdown : ∀ t t', Lloc.Segment j₀ (j₀ + (n + 1)) t t' →
      (layQ claim p3 n).Segment 0 (n + 1) (get t) (get t')) :
    ∀ t t', Lloc.Segment j₀ (j₀ + (n + 1)) t t' → Entry3 p3 (get t).rcd →
      FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP (get t').rcd :=
  fun t t' hseg he =>
    owes_lay claim X p h6 iU3 p3 lt lPd nsP n hp hs hX hcensus ht hns hZ hXZ (get t) (get t') he
      (hdown t t' hseg)

/-- **`Join.K3LayOwes` through a block-local run** (W3, lead 3, 15 Nov). The handover's K3 lens is
onto the block's local run `Lloc` — **not** onto `layQ`, where `Handover.ℓ3` cannot exist for a
chain-advancing block (`docs/obligations.md`, the `Join.Lens Lloc (layQ …)` row) — and K3-lay is
read off `Lloc` by a plain projection `get`, exactly as in `owes_step`. `hdown` is the down-direction
over the lens's span `lpos lo = j₀ … lpos k₆ = j₀ + (n + 1)` (`hlo`, `hk6`); `K3Lloc.hdown_lloc`
supplies it at `Lloc := K3Lloc.lloc …`, `get := LState.lay`, `j₀ := 0`. `hFr` matches the
handover's `FromK3Lay6` to this one; `hrec` says the handover's record is K3-lay's.

**What stays bound:** `h` itself, i.e. a law-carrying `Join.Lens Q Lloc` (an **instantiation
obligation**, register row, OPEN); `hFr`, `hrec`, `hlo`, `hk6` (facts of that handover); the class
(c) premises `hp … hXZ` as in `owes_lay`. No `hlay` premise is left: it is `segment_decide` after
`hdown`.

The old form (lens onto `layQ`) is the special case `Lloc := layQ claim p3 n`, `get := id`,
`j₀ := 0`, `hdown := fun _ _ h => h`; it had no consumer. -/
def k3LayOwes_lay {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {Q Lloc L6 : SeqSpec} (h : Join.Handover Q Lloc L6 S) (get : Lloc.σ → LayS)
    (hFr : ∀ s, h.FromK3Lay6 s ↔
      FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP s)
    (hrec : ∀ s, h.recOf s = (get (h.ℓ3.get s)).rcd)
    (j₀ : ℕ) (hlo : h.ℓ3.lpos h.ℓ3.lo = j₀) (hk6 : h.ℓ3.lpos h.k₆ = j₀ + (n + 1))
    (hdown : ∀ t t', Lloc.Segment j₀ (j₀ + (n + 1)) t t' →
      (layQ claim p3 n).Segment 0 (n + 1) (get t) (get t')) :
    Join.K3LayOwes h (fun t => Entry3 p3 (get t).rcd) :=
  k3LayOwes claim X p h6 iU3 p3 lt lPd nsP hp hs hX hcensus ht hns hZ hXZ h hFr
    (fun t => (get t).rcd) hrec
    (fun t t' hseg => by
      rw [hlo, hk6] at hseg
      exact segment_decide claim p3 n (Nat.zero_le n) (hdown t t' hseg))

end Owes

end FlashVerify.Lane.Lookup.K3LaySpec
