#!/usr/bin/env python3
"""Check fixtures/vertex/vertices.json on its own, with hashlib only.

Run:  python3 -I tools/check_vertices.py [--file FILE] [--upstream DIR | --no-upstream]

Checks:
  1. every tuple: d == BLAKE2b-256(u64le(166) ++ u64le(0) ++ l ++ r, salt=cfg[:16], person=cfg[16:]),
     and all tuples share the one cfg of the provenance;
  2. every path: its first vertex has the leaf digest as the child on the leaf's side, each next
     vertex has the previous d on the side given by the position's bit, and the last d is the root;
  3. with the upstream files (default ../upstream/FlashProve): cfg is the configuration digest of
     config/{policy.txt,layout.txt,KL.bin}; the root is bytes 8..40 of ivk/leaf/0.bin; each leaf
     digest is H(174) of the column and salt at the recorded offsets of example.proof; each value
     marked "given digest at proof offset N" is the 32 bytes of example.proof at N.
Prints one line; exit code 0 only if all checks pass.
"""
import argparse
import hashlib
import json
import os
import re
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def vertex(cfg, l, r):
    return hashlib.blake2b(struct.pack('<QQ', 166, 0) + l + r, digest_size=32,
                           salt=cfg[:16], person=cfg[16:]).digest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--file', default=os.path.join(HERE, '..', 'fixtures', 'vertex', 'vertices.json'))
    ap.add_argument('--upstream', default=os.path.normpath(os.path.join(HERE, '..', '..', 'upstream', 'FlashProve')))
    ap.add_argument('--no-upstream', action='store_true')
    a = ap.parse_args()
    j = json.load(open(a.file))
    prov, vs = j['provenance'], j['vertices']
    cfg, root = bytes.fromhex(prov['cfg']['hex']), bytes.fromhex(prov['root']['hex'])
    bad = []

    # 1. each tuple on its own
    for n, v in enumerate(vs):
        c, l, r, d = (bytes.fromhex(v[k]) for k in ('cfg', 'l', 'r', 'd'))
        if c != cfg or len(l) != 32 or len(r) != 32:
            bad.append('tuple %d: wrong cfg or length' % n)
        elif vertex(c, l, r) != d:
            bad.append('tuple %d: d does not match' % n)

    # 2. each path, leaf to root
    depth = prov['tree']['depth']
    for p in prov['paths']:
        x, cur = p['position'], bytes.fromhex(p['leaf_digest'])
        if len(p['vertices']) != depth:
            bad.append('path %d: not %d vertices' % (x, depth))
            continue
        for k, n in enumerate(p['vertices']):
            v = vs[n]
            side = v['r'] if (x >> k) & 1 else v['l']
            if bytes.fromhex(side) != cur:
                bad.append('path %d, level %d: the child is not the previous digest' % (x, k))
            cur = bytes.fromhex(v['d'])
        if cur != root:
            bad.append('path %d: does not end in the root' % x)

    # 3. against the upstream files
    up = 'not compared with upstream files'
    if not a.no_upstream:
        ex = os.path.join(a.upstream, 'examples', 'full-size')
        rd = lambda n: open(os.path.join(ex, n), 'rb').read()
        for name, h in prov['sha256'].items():
            if hashlib.sha256(rd(name)).hexdigest() != h:
                bad.append('%s: sha256 differs' % name)
        files = [rd('config/' + n) for n in ('policy.txt', 'layout.txt', 'KL.bin')]
        cdata = struct.pack('<Q', 3) + b''.join(struct.pack('<Q', len(f)) + f for f in files)
        if hashlib.blake2b(struct.pack('<QQ', 169, 2) + cdata, digest_size=32).digest() != cfg:
            bad.append('cfg is not the configuration digest of the public files')
        if rd('ivk/leaf/0.bin')[8:40] != root:
            bad.append('root is not bytes 8..40 of ivk/leaf/0.bin')
        proof = rd('example.proof')
        W, s = prov['tree']['column_words'], prov['tree']['salt_bytes']
        for p in prov['paths']:
            col = proof[p['column_offset']:p['column_offset'] + 8 * W]
            salt = proof[p['salt_offset']:p['salt_offset'] + s]
            fill = 0 if (16 + 8 * W) % 128 + s <= 128 else 128 - (16 + 8 * W) % 128
            lab = struct.pack('<QQ', 174 + (W << 32) + ((s // 8) << 56), (1 << depth) + p['position'])
            leaf = hashlib.blake2b(lab + col + bytes(fill) + salt, digest_size=32, salt=cfg[:16], person=cfg[16:]).digest()
            if leaf.hex() != p['leaf_digest']:
                bad.append('path %d: leaf digest differs from H(174) of the proof bytes' % p['position'])
        given = 0
        for v, info in zip(vs, prov['vertex_info']):
            for side in ('l', 'r'):
                m = re.match(r'given digest at proof offset (\d+)$', info[side + '_from'])
                if m:
                    given += 1
                    off = int(m.group(1))
                    if proof[off:off + 32].hex() != v[side]:
                        bad.append('a given digest differs from example.proof at %d' % off)
        up = 'cfg, root, %d leaf digests and %d given digests match the upstream files' % (len(prov['paths']), given)

    if bad:
        print('check_vertices: FAIL (%d problems): %s' % (len(bad), '; '.join(bad[:5])))
        sys.exit(1)
    print('check_vertices: PASS: %d tuples recomputed, %d complete paths of depth %d reach root %s..; %s'
          % (len(vs), len(prov['paths']), depth, root.hex()[:16], up))


if __name__ == '__main__':
    main()
