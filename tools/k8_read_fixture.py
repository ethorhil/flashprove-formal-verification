"""Independent read/tie replay from preclaim; samples are constraint-test data.

Uses the existing streaming 803-claim dense ledger replay. No input is changed.
The complete read/tie value predicates are checked, while the output keeps a
small deterministic set of arithmetic steps for CLean's interpreter.
"""
import argparse
import hashlib
import json
from pathlib import Path

from k8_self_fixture import ONE, ZERO, P, add, mul, power, read_one, replay, word

DIGEST = 'b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    path = Path(__file__).resolve().parents[1] / 'fixtures/k8/preclaim.json'
    with path.open('rb') as source:
        assert hashlib.file_digest(source, 'sha256').hexdigest() == DIGEST
    cp, F, _, ledger, _, _ = replay(path)
    tl = read_one(path, 'after_tail')
    theta = word(F['theta'])
    mz, tau, nm = tl['mz'], tl['tau'], tl['NM']
    np2 = min(2**64, 2**max(0, (tau-1).bit_length()))
    firsts, first = [], 0
    for mat in tl['mats'][:nm]:
        firsts.append(first)
        count = (mat['m']+2)//3
        first += np2 * min(2**64, 2**max(0, (count-1).bit_length()))
    first_r = first
    from k8_self_fixture import Row
    want = Row(2*mz)
    before = q = updates = 0
    samples = []
    step = power(theta, np2)
    functions = tl['funs']
    for mu in range(nm):
        m = tl['mats'][mu]['m']
        for un in (0, 2):
            for fn in functions:
                if fn['mat'] != mu or fn['tree'] != un:
                    continue
                length = fn['len']
                assert length != 0 and m != 0 and m % length == 0 and len(fn['phi']) == length
                exponent = F['planClaimsF'] + first_r + q*np2
                kr = power(theta, exponent)
                for sg in range(m//length):
                    for j in range(length):
                        phi = word(fn['phi'][j])
                        x = before+sg*length+j
                        low, high = want.get(x), want.get(mz+x)
                        value = mul(kr, phi)
                        want.update(x, value)
                        want.update(mz+x, mul(value, (2**10, 0, 0)))
                        if updates < 8 or updates % 32767 == 0:
                            samples.append(dict(index=updates, x=x, kr=kr, phi=phi,
                                low_before=low, high_before=high,
                                low=want.get(x), high=want.get(mz+x)))
                        updates += 1
                    kr = mul(kr, step)
                q += m//length
        before += m
    assert before == mz and q == tl['nX4Laid']
    nbw = 1 if tau == 2**(tau.bit_length()-1) else 2
    zz = tl['ix']['ZZ']
    actual = ledger[zz][2*nbw]
    assert actual.n == want.n
    for j in range(want.n):
        assert actual.get(j) == want.get(j), ('read', j)
    reads = [dict(x=j, value=actual.get(j)) for j in sorted(set(
        [0, 1, 2, mz-1, mz, 2*mz-1] + list(range(0, 2*mz, 32767))))]
    print(f'PASS all {2*mz} read weights; {q} segments; {updates} arithmetic updates', flush=True)
    ties, pair_count = [], 0
    L5 = ledger[zz][2*nbw+1]
    trits = read_one(path.parents[2] / 'fixtures/k8/payload.json', 'rounds.item.drawn_trits')
    xi = [power(theta, u) for u in range(tau)]
    column_before = 0
    for mu in range(nm):
        shape = tl['shp'][mu]
        row = tl['rowX'][mu]
        coef = [word(x) for x in row]
        hi = [mul(power(theta, np2*128*(r//128)), power(theta, np2*(r%128)))
              for r in range(shape['mS'])]
        assert shape['R'] == len(coef) == len(hi)
        assert coef == hi and ZERO not in coef and len(set(coef)) == len(coef)
        assert word(tl['loX'][mu][0]) == ONE and shape['m'] <= 3*shape['mS']
        ka = power(theta, F['planClaimsF']+firsts[mu])
        c0 = tl['off'][mu]
        for r in range(shape['mS']):
            for j in range(min(3, max(0, shape['m']-3*r))):
                i = 3*r+j
                v = mul(mul(ka, hi[r]), ((2**20)**(i % 3) % P, 0, 0))
                assert v != ZERO
                assert L5.get(c0+i) == v and L5.get(mz+c0+i) == mul(v, (2**10, 0, 0))
        symbol = ledger[tl['gtTree'][mu]][0]
        gamma = [word(x) for x in tl['gamX'][mu]]
        assert gamma == [word(x) for x in tl['gamV'][mu]]
        for c, gam in enumerate(gamma):
            total = ZERO
            for u in range(tau):
                trit = trits[(column_before+c)*tau+u]
                assert trit in (-1, 0, 1)
                if trit == 1:
                    total = add(total, xi[u])
                elif trit == -1:
                    total = add(total, tuple((-v) % P for v in xi[u]))
            assert total == gam, ('gamma', mu, c)
            assert symbol.get(c) == mul(tuple((-v) % P for v in ka), gam)
        column_before += len(gamma)
        pair_count += len(coef)*(len(coef)-1)//2
        indices = sorted(set([0, len(coef)-1] + list(range(0, len(coef), 8191))))
        ties.append(dict(mu=mu, exponent=F['planClaimsF']+firsts[mu], count=len(coef),
            coef=[dict(r=r, value=coef[r]) for r in indices],
            columns=[dict(c=c,gamma=gamma[c],value=symbol.get(c))
                     for c in sorted(set([0,len(gamma)-1,len(gamma)//2]))]))
    print(f'PASS all {nm} tie predicates; quadratic reference distinctness has {pair_count} pairs', flush=True)
    args.output.write_text(json.dumps(dict(schema=1,source_sha256=DIGEST,theta=theta,
        tau=tau,np2=np2,mz=mz,nm=nm,segments=q,updates=updates,
        reads=reads,steps=samples,ties=ties,distinct_pairs=pair_count), indent=2)+'\n')
    print(f'WROTE {args.output}', flush=True)


if __name__ == '__main__':
    main()
