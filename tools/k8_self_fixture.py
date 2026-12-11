"""Replay dense additions from the ignored preclaim fixture; sample self-test rows.

Runtime differential evidence only, never imported by a theorem. The Python
arithmetic is independent of CLean. The output is scratch data consumed by
K8SelfTest.lean, not a replacement checkpoint or an acceptance certificate.
Requires ijson==3.4.0.post0. No input file is modified.
"""
import argparse
from array import array
import hashlib
import json
from pathlib import Path

import ijson

P = 2**64 - 2**32 + 1
ZERO = (0, 0, 0)
ONE = (1, 0, 0)


def add(a, b):
    return tuple((x + y) % P for x, y in zip(a, b))


def mul(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    return ((a0*b0 + 2*(a1*b2 + a2*b1)) % P,
            (a0*b1 + a1*b0 + 2*a2*b2) % P,
            (a0*b2 + a1*b1 + a2*b0) % P)


def power(x, n):
    y = ONE
    while n:
        if n & 1:
            y = mul(y, x)
        x = mul(x, x)
        n >>= 1
    return y


def word(x):
    assert len(x) == 3 and all(isinstance(v, int) and 0 <= v < P for v in x)
    return tuple(x)


class Row:
    def __init__(self, n, first=0):
        self.first = first
        self.n = n
        self.coords = [array('Q', [0]) * n for _ in range(3)]

    def get(self, i):
        if not 0 <= i < self.n:
            return ZERO
        return tuple(a[i] for a in self.coords)

    def update(self, i, x):
        assert 0 <= i < self.n
        for a, v in zip(self.coords, x):
            a[i] = (a[i] + v) % P


def read_one(path, prefix):
    with path.open('rb') as source:
        return next(ijson.items(source, prefix))


def replay(path):
    cp = read_one(path, 'checkpoint')
    F = cp['preclaim']['F']
    tl = cp['preclaim']['tl']
    assert F['nClaim'] == 0 and not F['doorShutF'] and F['thetaDrawnF']
    assert len(F['kapMapF']) == F['planClaimsF'] and not any(F['kapMapF'])
    theta = word(F['theta'])
    assert not tl['lsTail']
    assert cp['encoding']['zero_LS_length'] == F['ns']
    ledger = []
    for tree, lens in zip(F['trees'], cp['encoding']['zero_L_lengths'], strict=True):
        rows = []
        for r, n in zip(tree['rows'], lens, strict=True):
            assert not r['L']
            rows.append(Row(n, r['L0']))
        ledger.append(rows)
    slots = Row(F['ns'])
    constant = word(F['c0'])
    count, entries, runs, run_cells = 0, 0, 0, 0
    with path.open('rb') as source:
        for cl in ijson.items(source, 'claim_runs.item.claims.item'):
            assert count < F['planClaimsF']
            exponent = count if cl['eqFirst'] is None else F['planClaimsF'] + cl['eqFirst']
            w = power(theta, exponent)
            form = cl['form']
            constant = add(constant, mul(w, word(form['const'])))
            for ent in form['ents']:
                r = ledger[ent['tree']][ent['row']]
                assert ent['idx'] >= r.first
                r.update(ent['idx'] - r.first, mul(w, word(ent['coef'])))
                entries += 1
            for j, e in form['slots']:
                slots.update(j, mul(w, word(e)))
            for run in cl['runs']:
                r = ledger[run['tree']][run['row']]
                first = run['first'] - r.first
                n, w0 = run['n'], run['w0']
                assert r.first <= run['first'] and 0 <= first <= r.n
                assert n <= r.n - first and w0 <= len(run['w']) and n <= len(run['w']) - w0
                factor = mul(w, word(run['coef']))
                for j in range(n):
                    r.update(first+j, mul(factor, word(run['w'][w0+j])))
                runs += 1
                run_cells += n
            count += 1
    assert count == F['planClaimsF'] == 803
    final = read_one(path, 'after_fork')
    assert final['nClaim'] == count
    assert final['L_lengths'] == [[r.n for r in rows] for rows in ledger]
    print(json.dumps(dict(added=count, entries=entries, runs=runs, run_cells=run_cells)), flush=True)
    return cp, F, tl, ledger, slots, constant


def samples(cp, F, tl, ledger, slots):
    # Exact upstream selfUnits/selfDigits/selfLinked/selfPlanes/selfSymbols
    # addresses. noneZero includes its bounds check, including count == 0.
    tree_meta = F['trees']
    ix = tl['ix']
    zz, bz, mz = ix['ZZ'], ix['BZ'], tl['mz']
    nb = len(tl['blocks'])
    categories = {}

    def row_at(t, r):
        if not 0 <= t < len(ledger) or not 0 <= r < len(ledger[t]):
            return Row(0)
        return ledger[t][r]

    def interval(t, r, start, count):
        row = row_at(t, r)
        assert start + count <= row.n, (t, r, start, count, row.n)
        return (row.get(j) for j in range(start, start+count))

    def check_words(name, sequences):
        n, found = 0, []
        # Retain a deterministic spaced sample, first and last. The complete
        # sequence is still checked; this sampling only limits interpreter size.
        last = None
        for xs in sequences:
            for x in xs:
                assert x != ZERO, (name, n)
                assert all(0 <= c < P for c in x)
                if n < 8 or n % 8191 == 0:
                    found.append(x)
                n += 1
                last = x
        if last is not None:
            found.append(last)
        categories[name] = dict(checked=n, samples=found)

    def unit_sequences():
        for n in range(3):
            t = ix['U'][n] if n < len(ix['U']) else None
            if t is None:
                continue
            K = tree_meta[t]['K'] if t < len(tree_meta) else 0
            count = tl['nUF'][n] if n < len(tl['nUF']) else 0
            for x in range(count):
                # Lean Nat.div/mod by 0: x/0 = 0 and x%0 = x.
                yield [row_at(t, x//K if K else 0).get(x % K if K else x)]

    check_words('units', unit_sequences())
    check_words('digits', (interval(zz, r, start, mz)
                          for b in range(nb) for r, start in [(b, 0), (nb+b, mz)]))
    check_words('linked', (interval(zz, r, 0, 2*mz) for r in [2*nb, 2*nb+1]))
    KB = 2**(tl['f9']['kT'] + tl['f9']['cK'])
    check_words('planes', (interval(bz, r, 0, KB) for r in range(3)))
    check_words('symbols', (interval(tl['gtTree'][mu], 0, 0, s['J']*s['k'])
                           for mu, s in enumerate(tl['shp'][:tl['NM']])))
    a, b = tl['slotA'], tl['slotB']
    assert b <= slots.n and a <= b
    saved = [slots.get(j) for j in range(a, b)]
    return dict(schema=1, source='fixtures/k8/preclaim.json', base=cp['base'],
                categories=categories, slot_window=dict(first=a, stop=b,
                count=len(saved), samples=saved[:8] + saved[-8:]),
                scope='independent dense-add replay; full scalar nonzero census; sampled CLean rows')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    fixture = Path(__file__).resolve().parents[1] / 'fixtures/k8/preclaim.json'
    cp, F, tl, ledger, slots, constant = replay(fixture)
    result = samples(cp, F, tl, ledger, slots)
    with fixture.open('rb') as source:
        result['source_sha256'] = hashlib.file_digest(source, 'sha256').hexdigest()
    assert result['source_sha256'] == 'b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2'
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v['checked'] for k, v in result['categories'].items()}), flush=True)
    print(f'WROTE {args.output}', flush=True)


if __name__ == '__main__':
    main()
