import FlashVerify.Lane.Lookup.K3Chunk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, card K3-C: the place chunk kind at `key:c1:l0:p2` (MS-1 instance)

Written by `tools/k3_chunk_gen.py` from `fixtures/key/key_c1_l0_p2/payload.json` (9581 rounds, 12 shapes). The kind, the
ensemble and their soundness are generic (`Lane/Lookup/K3Chunk.lean`); this file only fixes the
shapes (first appearance order; a repeated upstream name gets its coefficient count as a suffix,
the channel name is the only thing the name feeds), the plan (one letter per round, `'a'` + shape),
the label and the hint widths, and decides the side facts (`hok`, `hR`, `hall`).

**⚠ WHAT `ensemble_soundness` DOES AND DOES NOT SAY (lead ruling, 15 Nov).** It is soundness **for
the plan `planStr` denotes** — not for the stored place. Nothing in Lean ties `planStr` to that
place at `VerifierAndGoals.storedPublicFiles`: the generator and the fixture named above are
**provenance, not proof**, and `planStr` is `@[irreducible]` precisely so that no kernel check
unfolds it, which forecloses a `decide` tie. That tie is **class (c)**, one obligation shared by
this file, `K3ChunkKey`, `K3ChunkProof` and `K3ChunkHead` — see the row *"K3-C's `planStr` ↔ the
stored place"* in `docs/obligations.md`. It is **OPEN and the closer is UNOWNED**; the likely route
is a digest-level tie rather than an unfolding, so **do not start by trying `decide`**.
-/

namespace FlashVerify.Lane.Lookup.K3ChunkKey

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Lane.Lookup.K3Chunk

def ent (name : String) (msg drawE drawNZ : ℕ) : Fmt.Entry :=
  { name := name, msg := msg, drawE := drawE, drawNZ := drawNZ }

def s0 : Shape := ⟨0, ent "LKP" 0 1 0, .elems, 5⟩
def s1 : Shape := ⟨3, ent "PSC epsilon" 24 1 0, .join, 5⟩
def s2 : Shape := ⟨9, ent "PSC Y" 72 1 1, .elems, 9⟩
def s3 : Shape := ⟨9, ent "PSC values" 72 0 0, .nothing, 0⟩
def s4 : Shape := ⟨6, ent "PSC values/2" 48 0 0, .nothing, 0⟩
def s5 : Shape := ⟨6, ent "PSC Y/2" 48 1 1, .elems, 9⟩
def s6 : Shape := ⟨0, ent "JOIN" 0 6 0, .elems, 27⟩
def s7 : Shape := ⟨0, ent "LINE" 0 1 0, .elems, 5⟩
def s8 : Shape := ⟨6, ent "PSC round" 48 1 0, .elems, 5⟩
def s9 : Shape := ⟨3, ent "PSC round/1" 24 1 0, .elems, 5⟩
def s10 : Shape := ⟨0, ent "ZERO" 0 14 0, .elems, 63⟩
def s11 : Shape := ⟨3, ent "PSC values/1" 24 0 0, .nothing, 0⟩

/-- **The 12 round shapes of `key:c1:l0:p2`.** -/
def shapes : Fin 12 → Shape := ![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-- The plan of `key:c1:l0:p2`, one letter per round (`'a'` + shape index). Irreducible, so that no
elaboration or kernel check unfolds the stored plan (the export only runs it). -/
@[irreducible] def planStr : String := "abcdbcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebcebfebfebfebfebfebfebfebfebfebfebfegbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbfehbifehbiifehbiiifehbiiiifehbiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiifehbiiiiiifehbiiiiiiifehbiiiiiiiifehbiiiiiiiiifehbiiiiiiiiiifehbiiiiiiiiiiifehbiiiiiiiiiiiifehbiiiiiiiiiiiiifehbiiiiiiiijjjjjjkbiiiiiiiiiiiiiifl"

def code (c : Char) : Fin 12 := ⟨(c.toNat - 97) % 12, Nat.mod_lt _ (by norm_num)⟩

/-- **The place's plan** (MS-1 form, no plan constants). -/
def plan : List (PlanE 12 0) := planStr.toList.map fun c => (code c, #v[])

/-- The place's label. -/
def lab : ℕ := 1179798786

/-- Hint widths: at most `mN` message words and `mD` drawn elements per round. -/
def mN : ℕ := 9
def mD : ℕ := 14

theorem lab_lt : lab < 2 ^ 48 := by unfold lab; norm_num

theorem hm : 12 < P := by rw [hPv]; norm_num

theorem hok : ∀ s, (shapes s).Ok := by decide

theorem hR : ∀ s, rname (shapes s) ∉ nm :: baseNames := by decide

theorem hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange 12).map fun s => rname (shapes s)).reverse ++ baseNames)).Nodup := by
  decide

/-- **Ensemble soundness at `key:c1:l0:p2`**: for any cut schedule of the place and its chunk `i` (`n`
rounds from position `off`), every balance check gives `Compose.ChunkSpecR`. -/
theorem ensemble_soundness (nP nO : ℕ) {N : ℕ} (cuts : Cuts (placeQ lab shapes plan) N) (i : Fin N)
    (n off : ℕ) (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n)
    (hpos : off + n + 2 < P) (balance : Balance (F P)) :
    (ens lab lab_lt hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance).ensemble.Soundness
      balance (fun _ _ => True) (ChunkSpecR R cuts sb (T3 nP nO) (T3 nP nO) i) :=
  K3Chunk.ensemble_soundness lab lab_lt hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance

end FlashVerify.Lane.Lookup.K3ChunkKey
