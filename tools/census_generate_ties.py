#!/usr/bin/env python3
"""Generate closed candidates from discovery data; Lean must check each equation."""
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
OUT = ROOT / 'FlashVerify/Census'
OUT.mkdir(parents=True, exist_ok=True)
steps = json.loads((ROOT/'evidence/census/inputs/proof-steps.json').read_text())
head = '''import Johnson.Desc.Ok.PlanWritten.CutTestLaws
import Johnson.Desc.First.Driver.Chain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FlashVerify.Census
open VerifiableInference.Desc VerifiableInference.PlanWritten

/- Closed facts about upstream's WRITTEN cuts. Applying these to the live
description still needs cutIs, e.g. upstream P5J.cuts_of_laid. -/
abbrev CutRow := String × Place × Nat × Nat × List (Nat × List Oracle) × List (Nat × Nat)
def schedule (xs : List CutRow) : List (Place × Nat × List (Nat × Nat)) :=
  xs.map fun r => (r.2.1, r.2.2.1, r.2.2.2.2.2)

'''
def pairs(xs): return '['+', '.join(f'({a}, {b})' for a,b in xs)+']'
body = head
for c, nm, up in [(1,'proofFirst','cutFirstFull'),(2,'proofShared','cutSharedFull'),(3,'proofThird','cutSecondFull')]:
    own = [s for s in steps if s['chain']==c]
    body += f'def {nm} : List (Place × Nat × List (Nat × Nat)) := [\n'
    lines=[]
    for s in own:
        link='none' if s['link'] is None else f'some {s["link"]}'
        lines.append(f'  (⟨{c}, {link}, {s["piece"]}, .{s["kind"]}⟩, {s["rounds"]}, {pairs(s["before_pairs_literal"])})')
    body += ',\n'.join(lines)+']\n\n'
    body += f'theorem {nm}_tie : schedule {up} = {nm} := by decide +kernel\n\n'
    body += f'theorem {nm}_size : {nm}.length = {len(own)} ∧ ({nm}.map (·.2.1)).sum = {sum(s["rounds"] for s in own)} := by decide\n\n'
body += '''/- The driver orders are sites, not counts of the claims returned there. -/
def proofParts : List First.ModelPart :=
  (List.replicate 12 [First.ModelPart.layers, First.ModelPart.attention]).flatten ++ [.head]
def driverSites (after : Bool) : List (Nat × Nat × String) :=
  proofParts.zipIdx.flatMap fun (p, l) =>
    (if after then First.orderAfterOf p else First.orderOf p).map fun (h, n) => (l, h, n)

'''
sites=json.loads((ROOT/'evidence/census/inputs/proof-claim-sites.json').read_text())
for after,name,phase in [(False,'proofClaims','claim_list'),(True,'proofAfter','after_check')]:
    rows=[s for s in sites if s['phase']==phase]
    body += f'def {name} : List (Nat × Nat × String) := [\n'
    body += ',\n'.join(f'  ({s["link"]}, {s["hear_index"]}, {json.dumps(s["list_or_check_name"])})' for s in rows)+']\n\n'
    body += f'theorem {name}_tie : driverSites {str(after).lower()} = {name} := by decide +kernel\n\n'
    body += f'theorem {name}_size : {name}.length = {len(rows)} := by decide\n\n'
body += '''theorem proof_of_cut {Xi : Type} (F : FileDescription Xi) (h : cutIs F = true) :
    schedule (cutOf F.first.blocksInOrder) = proofFirst ∧
    schedule (cutOf F.shared.blocksInOrder) = proofShared ∧
    schedule (cutOf F.second.blocksInOrder) = proofThird := by
  obtain ⟨h1, h2, h3⟩ := cutIs_eq h
  exact ⟨(congrArg schedule h1).trans proofFirst_tie,
    (congrArg schedule h2).trans proofShared_tie,
    (congrArg schedule h3).trans proofThird_tie⟩

theorem proof_total :
    proofFirst.length + proofShared.length + proofThird.length = 374 ∧
    ((proofFirst ++ proofShared ++ proofThird).map (·.2.1)).sum = 48391 := by decide

end FlashVerify.Census
'''
(OUT/'Proof.lean').write_text(body)
