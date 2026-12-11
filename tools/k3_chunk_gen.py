#!/usr/bin/env python3
"""K3-C (on MS-1): write a K3 place's chunk-kind instance from its stored rounds: the shapes (first
appearance order), the plan string, the label, the hint widths, and the decided side facts. The
generic kind, ensemble and soundness are in FlashVerify/Lane/Lookup/K3Chunk.lean. Test-data
generator, no proof (every fact it writes is checked by Lean: `decide`, or the fixture tool's replay).
usage: python3 -I tools/k3_chunk_gen.py ROUNDS_JSON NAMESPACE PLACE_ID OUT.lean
ROUNDS_JSON: fixtures/k3/place-rounds.json (proof:c1:l0:p2) or fixtures/key/key_c1_l0_p2/payload.json."""
import json, sys
src, ns, place, out = sys.argv[1:5]
d = json.load(open(src))
rs = d["rounds"]
def drawn(r): return r.get("drawn_elems", r.get("drawn"))
def key(r):
    return (r["entry"], len(r["msg_words"]), r["kind"], r["K_blocks"], len(drawn(r)),
            r.get("drawNZ", 1 if r["entry"] == "PSC Y" else 0))
shapes = []
for r in rs:
    assert r["work"] == 0
    if key(r) not in shapes: shapes.append(key(r))
S = len(shapes)
assert S <= 26
plan = "".join(chr(97 + shapes.index(key(r))) for r in rs)
lab = rs[0].get("lab", d.get("lab"))
assert all(r.get("lab", lab) == lab for r in rs)
mN = max(s[1] for s in shapes)
mD = max(s[4] for s in shapes)
# channel names: the upstream name, suffixed by the coefficient count where the name repeats
cnt = {}
for s in shapes: cnt[s[0]] = cnt.get(s[0], 0) + 1
first, names = {}, []
for s in shapes:
    if cnt[s[0]] > 1 and s[0] in first: names.append(f"{s[0]}/{s[1] // 3}")
    else: names.append(s[0]); first[s[0]] = True
assert len(set(names)) == S
defs = "\n".join(f'def s{j} : Shape := ⟨{s[1]}, ent "{names[j]}" {8 * s[1]} {s[4]} {s[5]}, .{s[2]}, {s[3]}⟩'
                 for j, s in enumerate(shapes))
vec = ", ".join(f"s{j}" for j in range(S))
t = f'''import FlashVerify.Lane.Lookup.K3Chunk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, card K3-C: the place chunk kind at `{place}` (MS-1 instance)

Written by `tools/k3_chunk_gen.py` from `{src}` ({len(rs)} rounds, {S} shapes). The kind, the
ensemble and their soundness are generic (`Lane/Lookup/K3Chunk.lean`); this file only fixes the
shapes (first appearance order; a repeated upstream name gets its coefficient count as a suffix,
the channel name is the only thing the name feeds), the plan (one letter per round, `'a'` + shape),
the label and the hint widths, and decides the side facts (`hok`, `hR`, `hall`).
-/

namespace FlashVerify.Lane.Lookup.{ns}

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Lane.Lookup.K3Chunk

def ent (name : String) (msg drawE drawNZ : ℕ) : Fmt.Entry :=
  {{ name := name, msg := msg, drawE := drawE, drawNZ := drawNZ }}

{defs}

/-- **The {S} round shapes of `{place}`.** -/
def shapes : Fin {S} → Shape := ![{vec}]

/-- The plan of `{place}`, one letter per round (`'a'` + shape index). Irreducible, so that no
elaboration or kernel check unfolds the stored plan (the export only runs it). -/
@[irreducible] def planStr : String := "{plan}"

def code (c : Char) : Fin {S} := ⟨(c.toNat - 97) % {S}, Nat.mod_lt _ (by norm_num)⟩

/-- **The place's plan** (MS-1 form, no plan constants). -/
def plan : List (PlanE {S} 0) := planStr.toList.map fun c => (code c, #v[])

/-- The place's label. -/
def lab : ℕ := {lab}

/-- Hint widths: at most `mN` message words and `mD` drawn elements per round. -/
def mN : ℕ := {mN}
def mD : ℕ := {mD}

theorem lab_lt : lab < 2 ^ 48 := by unfold lab; norm_num

theorem hm : {S} < P := by rw [hPv]; norm_num

theorem hok : ∀ s, (shapes s).Ok := by decide

theorem hR : ∀ s, rname (shapes s) ∉ nm :: baseNames := by decide

theorem hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange {S}).map fun s => rname (shapes s)).reverse ++ baseNames)).Nodup := by
  decide

/-- **Ensemble soundness at `{place}`**: for any cut schedule of the place and its chunk `i` (`n`
rounds from position `off`), every balance check gives `Compose.ChunkSpecR`. -/
theorem ensemble_soundness (nP nO : ℕ) {{N : ℕ}} (cuts : Cuts (placeQ lab shapes plan) N) (i : Fin N)
    (n off : ℕ) (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n)
    (hpos : off + n + 2 < P) (balance : Balance (F P)) :
    (ens lab lab_lt hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance).ensemble.Soundness
      balance (fun _ _ => True) (ChunkSpecR R cuts sb (T3 nP nO) (T3 nP nO) i) :=
  K3Chunk.ensemble_soundness lab lab_lt hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD balance

end FlashVerify.Lane.Lookup.{ns}
'''
open(out, "w").write(t)
print(f"{out}: {S} shapes, {len(rs)} rounds, lab {lab}, mN {mN}, mD {mD}; names {names}")
