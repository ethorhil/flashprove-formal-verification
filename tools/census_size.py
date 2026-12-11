#!/usr/bin/env python3
"""Discovery/estimate only. Read written rounds; never execute the verifier."""
import collections
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
from census_literals import Literal, at_def, uncomment


def dry(arm):
    text = uncomment((WORK / f'upstream/FlashProve/lean/Johnson/G/Dry{arm}Lit.lean').read_text())
    prefix = f'dry{arm}'
    body = text[text.index(f'def {prefix}RecsFull'):text.index(f'def {prefix}RunsFull0')]
    recs = []
    for m in re.finditer(r'\brr\s+(?=⟨)', body):
        p = Literal(body, m.end())
        e = p.value()
        k = re.match(r'\s*\.(\w+)', body[p.pos:])[1]
        assert len(e) == 12 and e[1] == 1
        recs.append((e, k))
    chains = []
    for c in range(3):
        names = ([prefix + f'RunsFull0p{i}' for i in range(9)]
                 if arm == 'Proof' and c == 0 else [prefix + f'RunsFull{c}'])
        runs = sum((at_def(text, n).value() for n in names), [])
        chains.append([recs[i] for n, i in runs for _ in range(n)])
    return chains


def cost(e, kind, first=False):
    # Fmt.wordsAtMost / firstBlock / fetchW. First-try truncation is hypothetical.
    words = (3 * e[6] if first else 18 * (e[6] - e[7]) + 36 * e[7])
    words += e[8] + (e[10] + 31) // 32 + (4 if kind == 'sealed' else 0)
    calls = ((1 if e[2] == 0 else 2) + (words + 3) // 4 + 1) // 2
    return calls, calls * ((e[3] + 32 + 127) // 128)


def main():
    out = ROOT / 'evidence/census'
    out.mkdir(parents=True, exist_ok=True)
    all_rows = []
    totals = {}
    for arm in ['Proof', 'Key', 'Link']:
        if arm == 'Link':
            es = json.loads((ROOT / 'evidence/census/inputs/link-record-entries.json').read_text())[1:]
            # No link entry has trits or a seal; the kind does not affect this count.
            chains = [[(e, 'unused') for e in es]]
        else:
            chains = dry(arm)
        ar = []
        for c, rounds in enumerate(chains, 1):
            for i, (e, k) in enumerate(rounds):
                calls, comp = cost(e, k)
                fc, fcomp = cost(e, k, True)
                row = dict(arm=arm.lower(), chain=c, round=i, name=e[0], kind=k,
                           msg_bytes=e[3], drawE=e[6], drawNZ=e[7], trits=e[10],
                           calls=calls, compressions=comp,
                           hypothetical_first_calls=fc, hypothetical_first_compressions=fcomp)
                ar.append(row)
        totals[arm] = {key: sum(r[key] for r in ar) for key in
                       ['calls', 'compressions', 'hypothetical_first_compressions']}
        totals[arm]['rounds'] = len(ar)
        totals[arm]['by_round_name'] = {name: {k:sum(r[k] for r in ar if r['name'] == name)
                                                  for k in ['calls', 'compressions']}
                                             for name in sorted({r['name'] for r in ar})}
        all_rows += ar
    import csv
    with (out / 'transcript-cost.csv').open('w') as f:
        w = csv.DictWriter(f, lineterminator='\n', fieldnames=list(all_rows[0])); w.writeheader(); w.writerows(all_rows)
    (out / 'transcript-cost.json').write_text(json.dumps(totals, indent=2) + '\n')
    print(json.dumps({a:{k:v for k,v in t.items() if k!='by_round_name'} for a,t in totals.items()}, indent=2))


if __name__ == '__main__':
    main()
