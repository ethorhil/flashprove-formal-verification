"""Extract second-test inputs directly from the ignored preclaim checkpoint.

Uses its recorded after-tail for K8's coefficient vectors; independently checks
all powers and point routes. The source-verifier replay produces the same JSON
schema for a complete cross-check. Never modifies the checkpoint. Requires
ijson==3.4.0.post0 (also used by k8_self_fixture.py).
"""
import argparse
import hashlib
import json
from pathlib import Path

import ijson

P = 2**64 - 2**32 + 1
ZERO = (0, 0, 0)
ONE = (1, 0, 0)
DIGEST = 'b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2'


def word(x):
    assert len(x) == 3 and all(isinstance(v, int) and 0 <= v < P for v in x)
    return tuple(x)


def mul(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    return ((a0*b0 + 2*(a1*b2 + a2*b1)) % P,
            (a0*b1 + a1*b0 + 2*a2*b2) % P,
            (a0*b2 + a1*b1 + a2*b0) % P)


def sub(a, b):
    return tuple((x-y) % P for x, y in zip(a, b, strict=True))


def eq_plain(z, idx):
    value = ONE
    for j, x in enumerate(z):
        x = word(x)
        value = mul(value, x if (idx >> (len(z)-1-j)) & 1 else sub(ONE, x))
    return value


def read_one(path, prefix):
    with path.open('rb') as source:
        return next(ijson.items(source, prefix))


def get(xs, j):
    return word(xs[j]) if j < len(xs) else ZERO


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    fixture = Path(__file__).resolve().parents[1] / 'fixtures/k8/preclaim.json'
    with fixture.open('rb') as source:
        assert hashlib.file_digest(source, 'sha256').hexdigest() == DIGEST
    cp = read_one(fixture, 'checkpoint')
    after = read_one(fixture, 'after_tail')
    tl = cp['preclaim']['tl']
    F = cp['preclaim']['F']
    g = after['heard']
    assert g == tl['heard'], 'saved challenges changed across the claim/after pass'
    n, lidb = after['z1']['call']['n'], after['lidb']
    assert n == tl['z1']['call']['n'] and lidb == tl['lidb']
    io = n-min(n, lidb)
    assert get(g['e'], 0) == sub(ONE, get(g['zy'], 0))
    assert get(g['e'], 1) == get(g['zy'], 0)
    for q in range(2):
        for j in range(n):
            assert get(g['zk'][q], j) == (get(g['zy'], 1+j) if j < io else get(g['zx'], j-io))
    theta = word(F['theta'])
    c4, c5 = after['vt'], after['vp']
    assert len(c4) == len(c5) == after['tau'] > 0
    power = ONE
    for a, b in zip(c4, c5, strict=True):
        assert word(a) == power and word(b) == power
        power = mul(power, theta)
    points = [g['zk'][0], g['zk'][1], g['zb0'][:5], g['zb1'][:5],
              g['zb0'][5:], g['zb1'][5:]]
    eqs = [dict(z=z, cases=[dict(idx=i, expected=eq_plain(z, i))
                           for i in [0, 1, 3, 2**len(z)-1, 2**len(z)]]) for z in points]
    data = dict(schema=1, source_sha256=DIGEST, n=n, lidb=lidb,
                e=g['e'], zy=g['zy'], zx=g['zx'], zk=g['zk'], theta=theta,
                c4=c4, c5=c5, eq_samples=eqs)
    args.output.write_text(json.dumps(data, indent=2)+'\n')
    print(f'PASS: checkpoint points n={n}; all {len(c4)} c4/c5 powers; 30 independent equality weights')
    print(f'WROTE {args.output}')


if __name__ == '__main__':
    main()
