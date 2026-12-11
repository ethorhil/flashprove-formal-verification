import FlashVerify.Lane.Lookup.K3ChunkProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, card K3-C: the place chunk kind at `proof:c1:l24:p3` (the HEAD link's calls place)

The link-24 counterpart of `K3ChunkProof.lean`. The kind, the ensemble and their soundness are
generic (`Lane/Lookup/K3Chunk.lean`); a place instance fixes the shapes, the plan, the label and the
hint widths, and decides the side facts.

**This instance reuses `K3ChunkProof`'s shapes, label, hint widths and side facts verbatim, and
fixes only the plan.** Why each is sound to reuse:

* **Shapes.** Every one of the head place's **1080** rounds is one of `K3ChunkProof`'s 13 shapes
  (`entries=1080 unmapped=0`, by `#eval` of `placeAt X 24 false` at
  `VerifierAndGoals.storedPublicFiles`, mapping each entry on `(name, msg, drawE, drawNZ)`). Not one
  round needs a new shape. The repeated upstream names (`PSC values` ×3, `PSC Y` ×2, `PSC round` ×2 —
  13 distinct shapes but only **9 distinct names**) are separated by `msg`, so the index mapping is
  unambiguous: `PSC values` 72→s4, 48→s5, 24→s12; `PSC Y` 72→s3, 48→s7; `PSC round` 48→s9, 24→s10.
* **The suffixes are load-bearing, not cosmetic.** `Shape.Ok` does not read names, but `hall` does —
  it is a `Nodup` over `nm ++ ":step:" ++ e.name` and `rname = "round:" ++ e.name` per shape, so it
  reduces exactly to *the shapes' names are pairwise distinct*. Without the `/1`, `/2` suffixes the
  head place's raw names collide and `hall` fails. Reusing `K3ChunkProof.shapes` carries them.
* **⚠️ `kd` and `K` are DERIVED, not measured at this place.** They are `Shape` fields, so they
  arrive with the reused shapes — but the round-to-shape match above keys on
  `(name, msg, drawE, drawNZ)` only, and **neither `kd` nor `K` is part of that key**. They are
  therefore taken from `K3ChunkProof`'s shapes via the chain-level label, **not measured at the
  head place.** The reuse is still sound on its own ground — `hok`/`hR`/`hall` are `by decide`
  over `shapes` alone (see **Side facts**) — but **if a later place ever disagrees with this
  instance, this is the assumption that breaks first**, and it would not show up as a failed
  `decide` here.
* **Label.** `lab` is **chain-level, not place-level**: two different places' fixtures
  (`fixtures/k3/place-rounds.json`, 1046 rounds, and `tie-rounds.json`, 5 rounds) each carry exactly
  one distinct label and it is the **same** one, `1179798785`; and the generator asserts a single
  label across a place's rounds (`tools/k3_chunk_gen.py:23-24`) while the describing tool checks the
  **order file's chain-0** label against the description's (`tools/k3_place_values.lean:195`). This
  place is on the same chain (`c1`), so it takes the same label.
* **Side facts.** `hok`, `hR` and `hall` are `by decide` over `shapes` **alone** — none depends on
  `plan` or `lab` — so with the same shapes they are the same propositions.
  (`hR` in fact holds for any shape set: every `rname` begins `"round:"` and nothing in
  `nm :: baseNames` does.)
* **Hint widths.** `mN = 9`, `mD = 24` cover these shapes: the largest message is 9 words and the
  largest `drawE` is 24.

The plan is one letter per round, `'a' + shape index`, in the place's own round order.

**⚠ WHAT `ensemble_soundness` DOES AND DOES NOT SAY (lead ruling, 15 Nov).** It is soundness **for
the plan `planStr` denotes** — not for the stored place. Nothing in Lean ties `planStr` to
`placeAt X 24 false` at `VerifierAndGoals.storedPublicFiles`: the `#eval` quoted above is
**justification, not proof**, and `planStr` is `@[irreducible]` precisely so that no kernel check
unfolds it, which forecloses a `decide` tie. That tie is **class (c)**, one obligation shared by
this file, `K3ChunkKey` and `K3ChunkProof` — see the row *"K3-C's `planStr` ↔ the stored place"* in
`docs/obligations.md`. It is **OPEN and the closer is UNOWNED**; the likely route is a digest-level
tie rather than an unfolding, so **do not start by trying `decide`**.
-/

namespace FlashVerify.Lane.Lookup.K3ChunkHead

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Lane.Lookup.K3Chunk

/-- The head place's 13 round shapes: `K3ChunkProof`'s, verbatim (see the header). -/
abbrev shapes : Fin 13 → Shape := K3ChunkProof.shapes

/-- The chain's label, shared with every place on chain `c1`. -/
abbrev lab : ℕ := K3ChunkProof.lab

/-- Hint widths, unchanged: at most `mN` message words and `mD` drawn elements per round. -/
abbrev mN : ℕ := K3ChunkProof.mN
abbrev mD : ℕ := K3ChunkProof.mD

theorem lab_lt : lab < 2 ^ 48 := K3ChunkProof.lab_lt
theorem hm : 13 < P := K3ChunkProof.hm
theorem hok : ∀ s, (shapes s).Ok := K3ChunkProof.hok
theorem hR : ∀ s, rname (shapes s) ∉ nm :: baseNames := K3ChunkProof.hR
theorem hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange 13).map fun s => rname (shapes s)).reverse ++
      baseNames)).Nodup := K3ChunkProof.hall

/-- The plan of `proof:c1:l24:p3`, one letter per round (`'a'` + shape index), 1080 rounds.
Irreducible, so that no elaboration or kernel check unfolds the stored plan. -/
@[irreducible] def planStr : String := "abcdecdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfgchficjhficjjhficjjjhficjjjjhficjjjjjhficjjjjjjhficjjjjjjjhficjjjjjjjjhficjjjjjjjjjhficjjjjjjjjjjhficjjjjjjjjjjjhficjjjjjjjjjjjjhficjjjjjjjjjjjjjhficjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjhficjjjjjjhficjjjjjjjhficjjjjjjjjhficjjjjjjjjjhficjjjjjjjjjjhficjjjjjjjjjjjhficjjjjjjjjjjjjhficjjjjjjjjjjjjjhficjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjjjjjhficjjjjjjjjjjjjjjjjjjjkkkkklcjjjjjjjjjjjjjjjjjjjjjjjjhm"

def plan : List (PlanE 13 0) := planStr.toList.map fun c => (K3ChunkProof.code c, #v[])

/-- **Ensemble soundness at `proof:c1:l24:p3`**: for any cut schedule of the place and its chunk `i`
(`n` rounds from position `off`), every balance check gives `Compose.ChunkSpecR`. -/
theorem ensemble_soundness (nP nO : ℕ) {N : ℕ} (cuts : Cuts (placeQ lab shapes plan) N) (i : Fin N)
    (n off : ℕ) (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n)
    (hpos : off + n + 2 < P) (balance : Balance (F P)) :
    (ens lab lab_lt hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance).ensemble.Soundness
      balance (fun _ _ => True) (ChunkSpecR R cuts sb (T3 nP nO) (T3 nP nO) i) :=
  K3Chunk.ensemble_soundness lab lab_lt hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance

end FlashVerify.Lane.Lookup.K3ChunkHead
