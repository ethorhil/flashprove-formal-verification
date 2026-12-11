import FlashVerify.Lane.Head.RoundChannel.Spec
import Johnson.Desc.Kinds.HeadLaw
import OnBytes.Tie.Pv.Keeps.KeepsPend

/-!
# `Canonical`'s draws half, free from the draw rules (Head, step 4.6)

`Head.Law.Canonical rs` (upstream `Johnson/Desc/Kinds/HeadLaw.lean:281`) has two halves: every `.e`
item of a round's `vals`, and every element of its `drawn.elems`, is three words below the prime.

**The draws half is not a premise for rounds read by RC-1's reader.** `readRound` builds its view as
`roundViewOf w.1 (Fmt.drawRound .two d.entry k (Fmt.rowOf blocks))` (`Spec.lean`), so `drawn` is
computed by the draw rules from the hash output, not supplied by the witness. Upstream already proves
every element the rules draw is below the prime: `OnBytes.Tie.Pv.Keeps.Pend.drawRound_ok`
(`KeepsPend.lean:200`, through `drawElems_ok`, `drawSeedL_ok`, `Nz.drawE_ok`, `Nz.drawNZ_good`).
**Taken, not re-derived.** This file only carries it from `Fmt.Fld.two.okE` to `OnBytes.okE ∘ E.ofTriple`
(the form `Canonical` uses; per-word identity `Contract.okE_ofTriple_iff`) and through
`readRound` / `readRounds` / `noDigest`.

**The vals half stays a premise**: those items are the witness's (`w.1`), so the rules say nothing
about them. It is Prox's third of `wordsOK` (cell relation or range check), not this file's.

**Scope of what is claimed.** The result holds for `rs` produced by `readRounds`. As of 14 Nov no
code on `lane/head`, `main` or any lane branch instantiates `Canonical` at all: its only uses are the
binders of `K6HeardCoef.hearAt6_decide` / `forms6_decide`, where `rs` is free, and neither theorem
has a caller (git grep of `FlashVerify/` on every `github/lane/*` branch and `main`). So whoever
composes `hearAt6_decide` with K6's read (`K6Chunk.k6_blockStep`'s `hrd`) discharges the draws half
with `canonical_of_readRounds` / `canonical_noDigest_of_readRounds`.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract (ChainCarry)
open VerifiableInference.Desc (noDigest)
open VerifiableInference.Desc.Kinds.Head.Law (Canonical)

/-- The rules' per-element test at field two is `OnBytes.okE` of the triple. -/
theorem okE_ofTriple_of_fld (x : Fmt.Ext) (h : Fmt.Fld.two.okE x = true) :
    OnBytes.okE (OnBytes.E.ofTriple x) = true := by
  have hp : OnBytes.pW.toNat = Fmt.Fld.two.p := by decide
  simp only [Fmt.Fld.okE, Fmt.Fld.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (FlashVerify.Contract.okE_ofTriple_iff x).2 ⟨?_, ?_, ?_⟩ <;>
    simp only [UInt64.lt_iff_toNat_lt, hp] <;> assumption

/-- Every element a round read by `readRound` draws is below the prime (draw rules; no premise). -/
theorem readRound_drawn_ok {lab : ℕ} {c c' : ChainCarry} {d : Fmt.DeclaredRound}
    {w : List Fmt.ItemValue × ℕ} {v : Fmt.RoundView} (h : readRound lab c d w = some (v, c')) :
    ∀ x ∈ v.drawn.elems, OnBytes.okE (OnBytes.E.ofTriple x) = true := by
  unfold readRound at h
  split at h
  · cases h
  · rename_i k _
    split at h
    · split at h
      · cases h
      · cases h
        intro x hx
        exact okE_ofTriple_of_fld x (OnBytes.Tie.Pv.Keeps.Pend.drawRound_ok _ _ _ x hx)
    · cases h

/-- The same for every round `readRounds` returns. -/
theorem readRounds_drawn_ok (lab : ℕ) :
    ∀ (c c' : ChainCarry) (ds : List Fmt.DeclaredRound) (ws : List (List Fmt.ItemValue × ℕ))
      (rs : List Fmt.RoundView), readRounds lab c ds ws = some (rs, c') →
      ∀ r ∈ rs, ∀ x ∈ r.drawn.elems, OnBytes.okE (OnBytes.E.ofTriple x) = true
  | c, c', [], [], rs, h => by
    simp only [readRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro r hr; cases hr
  | c, c', d :: ds, w :: ws, rs, h => by
    simp only [readRounds, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, c1⟩, h1, ⟨rs', c2⟩, h2, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact readRound_drawn_ok h1
    · exact readRounds_drawn_ok lab c1 c2 ds ws rs' h2 r hr
  | _, _, [], _ :: _, _, h => by simp [readRounds] at h
  | _, _, _ :: _, [], _, h => by simp [readRounds] at h

/-- **`Canonical` from its vals half**, for rounds read by `readRounds`: the draws half is free. -/
theorem canonical_of_readRounds {lab : ℕ} {c c' : ChainCarry} {ds : List Fmt.DeclaredRound}
    {ws : List (List Fmt.ItemValue × ℕ)} {rs : List Fmt.RoundView}
    (hrd : readRounds lab c ds ws = some (rs, c'))
    (hv : ∀ r ∈ rs, ∀ x, Fmt.ItemValue.e x ∈ r.vals → OnBytes.okE (OnBytes.E.ofTriple x) = true) :
    Canonical rs :=
  fun r hr => ⟨hv r hr, readRounds_drawn_ok lab c c' ds ws rs hrd r hr⟩

/-- The same at the views without digest (`rs.map noDigest`, as `K6Chunk.k6_blockStep` decides on):
`noDigest` keeps `vals` and `drawn.elems`. -/
theorem canonical_noDigest_of_readRounds {lab : ℕ} {c c' : ChainCarry}
    {ds : List Fmt.DeclaredRound} {ws : List (List Fmt.ItemValue × ℕ)} {rs : List Fmt.RoundView}
    (hrd : readRounds lab c ds ws = some (rs, c'))
    (hv : ∀ r ∈ rs, ∀ x, Fmt.ItemValue.e x ∈ r.vals → OnBytes.okE (OnBytes.E.ofTriple x) = true) :
    Canonical (rs.map noDigest) := by
  intro r hr
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
  exact canonical_of_readRounds hrd hv r0 hr0

end FlashVerify.Lane.Head.RoundChannel
