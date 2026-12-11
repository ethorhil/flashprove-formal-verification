"""Replay stored dense additions and extract all plane operands independently.

Runtime evidence only. Uses k8_self_fixture's ordered claim replay; does not
modify preclaim.json. The upstream-only replay exports the same schema for a
full comparison. Requires the existing ijson dependency.
"""
import argparse
import hashlib
import json
from pathlib import Path

from k8_self_fixture import ONE, ZERO, mul, power, read_one, replay, word
from k8_second_fixture import eq_plain

DIGEST = 'b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    fixture = Path(__file__).resolve().parents[1] / 'fixtures/k8/preclaim.json'
    with fixture.open('rb') as source:
        assert hashlib.file_digest(source, 'sha256').hexdigest() == DIGEST
    cp, F, _, ledger, _, _ = replay(fixture)
    tl = read_one(fixture, 'after_tail')
    g = tl['heard']
    theta, bit_factor = word(F['theta']), word(tl['bitFactor9'])
    bz, jo = tl['ix']['BZ'], tl['joinObj9']
    tree = F['trees'][bz]
    assert len(tree['rows']) == 3 and tree['R'] == 32
    k = tree['K']
    zb = [g['zb0'], g['zb1']]
    coef = [[eq_plain(z[:5], r) for r in range(32)] for z in zb] + [[ONE]*32]
    L = [[ledger[bz][e].get(x) for x in range(k)] for e in range(3)]
    neg_one = ((2**64-2**32), 0, 0)
    for e in range(2):
        mk = mul(power(theta, jo+1+e), bit_factor if e == 0 else neg_one)
        for x in range(k):
            assert L[e][x] == mul(mk, eq_plain(zb[e][5:], x)), (e, x)
    kp = power(theta, jo+3)
    for x in range(k):
        assert L[2][x] == mul(kp, (2**(x % 32), 0, 0)), x
    data = dict(schema=1, source_sha256=DIGEST, jo=jo, k=k,
                theta=theta, bitFactor=bit_factor, zb0=g['zb0'], zb1=g['zb1'],
                c0=coef[0], c1=coef[1], c2=coef[2], L0=L[0], L1=L[1], L2=L[2])
    args.output.write_text(json.dumps(data, indent=2)+'\n')
    print(f'PASS: all {3*k} post-add plane columns and 96 reconstructed coefficients; jo={jo}, k={k}', flush=True)
    print(f'WROTE {args.output}', flush=True)


if __name__ == '__main__':
    main()
