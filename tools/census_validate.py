#!/usr/bin/env python3
"""Independent source pins and cross-representation checks; these are tests, not proofs."""
import copy
import hashlib
import json
import subprocess
from pathlib import Path
from census_literals import at_def, uncomment

ROOT=Path(__file__).resolve().parents[1]
UP=ROOT.parent/'upstream/FlashProve'
OUT=ROOT/'evidence/census'
PIN='9e2bdd8ff5bf9c62f18263d7dac189b0400b260c'

def read(n):return json.loads((OUT/n).read_text())
def sha(b):return hashlib.sha256(b).hexdigest()

def check_steps(steps):
    key=[s for s in steps if s['arm']=='key']
    source=uncomment((UP/'lean/Johnson/RunOne/Sound/KeyPlacesInScope.lean').read_text())
    for chain,name in enumerate(['W₁','W₂','W₃'],1):
        rows=[s for s in key if s['chain']==chain]
        actual=[((s['chain'],s['link'],s['piece'],s['kind']),s['rounds']) for s in rows]
        assert actual==at_def(source,name).value(),name
        off=0
        for i,s in enumerate(rows):
            assert s['chain_index']==i
            assert s['round_start_in_chain']==off
            off+=s['rounds'];assert s['round_end_exclusive']==off
            assert sum(r['count'] for r in s['entry_runs'])==s['rounds']
    assert len({s['id'] for s in steps})==43

def main():
    checks=[]
    assert subprocess.check_output(['git','-C',str(UP),'rev-parse','HEAD'],text=True).strip()==PIN
    definitions=read('source-definitions.json')
    paths={'lean/'+v['path'] for v in definitions.values()}
    paths|={'lean/Johnson/G/DryProofLit.lean','lean/Johnson/G/DryKeyLit.lean',
            'lean/Johnson/RunOne/Sound/KeyPlacesInScope.lean','lean/Johnson/Desc/Link/LinkWritten.lean',
            'lean/Fmt/Rules5.lean','lean/Fmt/Rules6Round.lean','lean/Fmt/Rules7.lean'}
    old=read('inputs/proof-summary.json')
    assert old['upstream_commit']==PIN
    for s in old['sources']:
        assert sha((UP/s['path']).read_bytes())==s['sha256']
        paths.add(s['path'])
    manifest=[]
    for path in sorted(paths):
        b=(UP/path).read_bytes()
        assert b==subprocess.check_output(['git','-C',str(UP),'show',PIN+':'+path])
        manifest.append(dict(path=path,sha256=sha(b)))
    for v in definitions.values():assert sha((UP/'lean'/v['path']).read_bytes())==v['source_sha256']
    checks.append('All consumed source files match pinned upstream blobs; old proof-census source hashes match')
    (OUT/'source-manifest.json').write_text(json.dumps({'upstream_commit':PIN,'sources':manifest,
        'reused_inputs':[{'path':str(p.relative_to(OUT)),'sha256':sha(p.read_bytes())}
                         for p in sorted((OUT/'inputs').glob('*.json'))]},indent=2)+'\n')
    steps=read('key-link-steps.json');check_steps(steps)
    checks.append('Key places/kinds/rounds match upstream W1/W2/W3, including every zero-round row; offsets contiguous')
    link=read('link-evaluated.json')
    entries=[[r['entry'][0],*r['entry'][1]] for b in link for r in b['rounds']]
    assert entries==read('inputs/link-record-entries.json')[1:]
    checks.append('Every actual link block entry matches the earlier independent link-record extraction')
    for b in read('key-k14-evaluated.json'):
        s=next(s for s in steps if s['arm']=='key' and s['chain']==2 and s['piece']==b['piece'])
        es=[r['entry'] for r in s['entry_runs'] for _ in range(r['count'])]
        assert es==[[r['entry'][0],*r['entry'][1]] for r in b['rounds']]
        assert s['before']==b['before'] and s['claim_runs']==b['claims'] and s['after_checks']==b['after']
    checks.append('Typed K14 block entries agree with dry key rounds; before/claim/after lists agree')
    proof=read('inputs/proof-steps.json');owners=read('ownership.json')
    assert {s['id'] for s in proof+steps}=={s['id'] for s in owners}
    assert len(owners)==417 and len({s['id'] for s in owners})==417
    assert sum(s['zero_round'] for s in owners)==152
    assert sum(s['rounds'] for s in owners)==67381
    checks.append('Exactly one owner for each of 417 steps, including all 152 zero-round steps')
    for mutation in ['drop_zero_round','shift_offset','change_kind']:
        bad=copy.deepcopy(steps)
        i=next(i for i,s in enumerate(bad) if s['arm']=='key' and s['zero_round'])
        if mutation=='drop_zero_round':bad.pop(i)
        elif mutation=='shift_offset':bad[i]['round_start_in_chain']+=1
        else:bad[i]['kind']='K15'
        try:check_steps(bad)
        except AssertionError:pass
        else:raise AssertionError('Undetected census mutation: '+mutation)
    checks.append('Negative controls reject missing roundless step, shifted offset and changed kind')
    report={'status':'tested, not proved','checks':checks}
    (OUT/'validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
