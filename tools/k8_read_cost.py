"""Derived allocation of the reference expression plans, not an AIR export.

The allocation formula is checked against expanded small circuits by the Lean
tests. This walks integer expression costs over the stored routing, avoiding
materializing huge expression trees. No checkpoint or existing result changes.
"""
import argparse
from array import array
import hashlib
import json
from pathlib import Path

from k8_self_fixture import read_one

DIGEST = 'b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    path = Path(__file__).resolve().parents[1] / 'fixtures/k8/preclaim.json'
    with path.open('rb') as source:
        assert hashlib.file_digest(source, 'sha256').hexdigest() == DIGEST
    tl = read_one(path, 'after_tail')
    F = read_one(path, 'checkpoint.preclaim.F')
    tau, mz, nm = tl['tau'], tl['mz'], tl['NM']
    np2 = min(2**64, 1 << max(0, (tau-1).bit_length()))
    firsts, first = [], 0
    for mat in tl['mats'][:nm]:
        firsts.append(first)
        count = (mat['m']+2)//3
        first += np2*min(2**64, 1 << max(0, (count-1).bit_length()))
    # A powTerm of a source has exactly exponent multiplications as an
    # expression tree. Squaring shares no witness cells in Checks.circuit.
    counts = array('Q', [0])*(2*mz)
    q = before = 0
    for mu in range(nm):
        m = tl['mats'][mu]['m']
        for un in (0, 2):
            for fn in tl['funs']:
                if fn['mat'] != mu or fn['tree'] != un:
                    continue
                length = fn['len']
                kr = F['planClaimsF']+first+q*np2
                for sg in range(m//length if length else 0):
                    for j in range(length):
                        x = before+sg*length+j
                        counts[x] += kr+1
                        counts[mz+x] += kr+2
                    kr += np2+1
                q += m//length if length else 0
        before += m
    assert before == mz and q == tl['nX4Laid']
    read_mults = sum(counts)
    # fast plan terms: one per (x, g, j) update in the first half
    terms = array('Q', [0])*mz
    q = before = 0
    for mu in range(nm):
        m = tl['mats'][mu]['m']
        for un in (0, 2):
            for fn in tl['funs']:
                if fn['mat'] != mu or fn['tree'] != un:
                    continue
                length = fn['len']
                for sg in range(m//length if length else 0):
                    for j in range(length):
                        terms[before+sg*length+j] += 1
                q += m//length if length else 0
        before += m
    G = q
    pop = lambda n: bin(n).count('1')
    # c4 table
    c4 = dict(rules=2*tau, aux=0, nonzero=0)
    # tie
    es = [F['planClaimsF']+firsts[mu] for mu in range(nm)]
    shp = tl['shp'][:nm]
    top = max(range(nm), key=lambda i: (shp[i]['R'], -i))
    Rt = shp[top]['R']
    K = 1+max(np2.bit_length()-1, max(e.bit_length()-1 for e in es))
    t_rules = K+1+(Rt-1)+(Rt-1)
    t_aux = K
    t_nz = 1+(Rt-1)
    for mu, s in enumerate(shp):
        t_rules += 2+pop(es[mu])
        t_aux += pop(es[mu])
        if mu != top:
            t_rules += s['R']
        for r in range(s['mS']):
            for j in range(min(3, max(0, s['m']-3*r))):
                t_rules += 2
        t_rules += 3*s['k']
    conds = dict(
        R_le_mS=all(s['R'] <= s['mS'] for s in shp),
        R_le_Rt=all(s['R'] <= Rt for s in shp),
        mS_le_Rt=all(s['mS'] <= Rt for s in shp),
        m_le_3mS=all(s['m'] <= 3*s['mS'] for s in shp),
        Rt_ge_2=Rt >= 2)
    tie = dict(rules=t_rules, aux=t_aux, nonzero=t_nz, K=K, top=top, Rt=Rt,
        np2=np2, np2_eq_tau=(np2 == tau), static_conditions=conds)
    # read
    rpop = pop(F['planClaimsF']+first)
    r_rules = rpop+(G-1)+2*mz
    r_aux = G+rpop
    rf = dict(rules=r_rules, aux=r_aux, nonzero=0, G=G, chain_popcount=rpop,
        product_terms=sum(terms), max_terms_per_x=max(terms),
        mean_terms_per_x=sum(terms)/mz)
    def tot(*parts):
        rules = sum(x['rules'] for x in parts)
        aux = sum(x['aux'] for x in parts)
        nz = sum(x['nonzero'] for x in parts)
        return dict(rules=rules, aux=aux, nonzero=nz,
            cells=3*(aux+nz), constraints=3*(rules+nz))
    for x in (c4, tie, rf):
        x['cells'] = 3*(x['aux']+x['nonzero'])
        x['constraints'] = 3*(x['rules']+x['nonzero'])
    fast = dict(c4=c4, tie=tie, read_fast_planned=rf, total=tot(c4, tie, rf))
    pairs = tie_mults = tie_inverses = tie_assertions = 0
    for mu, s in enumerate(tl['shp'][:nm]):
        exponent = F['planClaimsF']+firsts[mu]
        rows = len(tl['rowX'][mu])
        pairs += rows*(rows-1)//2
        tie_inverses += rows*(rows-1)//2
        tie_assertions += 1+rows*(rows-1)//2
        for r in range(s['R']):
            tie_mults += np2*r+1
            tie_inverses += 1
            tie_assertions += 2
        for r in range(s['mS']):
            for j in range(min(3,max(0,s['m']-3*r))):
                v = exponent+np2*r+2+j
                tie_mults += 3*v+1
                tie_inverses += 1
                tie_assertions += 3
        tie_mults += s['k']*(exponent+1)
        tie_assertions += 3*s['k']
    data = dict(source_sha256=DIGEST,
        scope='derived expression-plan allocation; not a generated full AIR; excludes row inputs/padding/LogUp',
        read=dict(multiplications=read_mults,local_cells=3*read_mults,
            constraints=3*(read_mults+2*mz)),
        tie=dict(multiplications=tie_mults,inverses=tie_inverses,distinct_pairs=pairs,
            local_cells=3*(tie_mults+tie_inverses),constraints=3*(tie_mults+tie_assertions)),
        fast=fast,
        compressions_added=0)
    args.output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(data), flush=True)


if __name__ == '__main__':
    main()
