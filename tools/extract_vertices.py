#!/usr/bin/env python3
"""Extract real Merkle vertex hashes (number 166) from FlashProve's full-size example.

Run:  python3 -I tools/extract_vertices.py [--upstream DIR] [--paths K] [--lines FILE] [--out FILE]

What it reads (read-only), all under DIR/examples/full-size (DIR defaults to ../upstream/FlashProve
next to this repository):
  example.proof    the opening of the stored leaf table (copy 0) in the shared chain's round 4 (LOC)
  ivk/leaf/0.bin   bytes 8..40: that table's root (FORMAT.md R13.3)
  config/policy.txt, config/layout.txt, config/KL.bin: the public files, hashed into the
                   configuration's digest cfg (FORMAT.md R4.9)
  SHA256SUMS       every input file is checked against it first

What it does, by FORMAT.md section 6 (R7.1 to R7.10), with nothing taken from a parser:
  1. cfg = BLAKE2b-256(label(169, 0, 2) ++ u64(3) ++ (u64(len f) ++ f for the three files)).
  2. Reads 64 leaves of the opening (column of 2048 words + 40-byte salt each, no fill) from
     example.proof at OPENING_OFFSET, and hashes each leaf under number 174 with start cfg.
  3. Runs the walk of R7.9 over depth 32, taking the given digests from the file in order, and
     makes every inner vertex with H(166, 0, 0, cfg; left ++ right).
  4. Asserts that the walk ends in the root stored in ivk/leaf/0.bin and that the opening uses
     exactly the bytes up to the next item.
  5. Writes the complete paths (leaf to root) of the first K opened leaves as (cfg, l, r, d) tuples.

The 64 positions and the opening's offset were read off the upstream parser's output
(tools/parser/parse_files.py --lines, line "list" of chain "shared", round 4). They are not trusted:
each position enters its leaf's hash as the index 2^32 + x, so a wrong position or offset cannot
reach the root. With --lines FILE (the parser's proof.lines.jsonl) the script also compares them.
"""
import argparse
import hashlib
import json
import os
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_UPSTREAM = os.path.normpath(os.path.join(HERE, '..', '..', 'upstream', 'FlashProve'))
DEFAULT_OUT = os.path.join(HERE, '..', 'fixtures', 'vertex', 'vertices.json')

P = (1 << 64) - (1 << 32) + 1      # the base field's prime (R1.3)
DEPTH = 32                         # the stored table's depth a (parser: tree uid 29, depth 32)
WIDTH = 2048                       # words in a column, W = 2^v
SALT = 40                          # salt bytes
OPENING_OFFSET = 16549772          # first column of the opening in example.proof
POSITIONS = [
    6531011, 51291530, 122392678, 122808426, 277967097, 291346630, 373304108, 437300448,
    691669228, 727780457, 748148855, 888323824, 890671804, 956113334, 1015772372, 1062175950,
    1080936324, 1091706428, 1245584958, 1287423688, 1307562651, 1337421301, 1342950467, 1352236375,
    1652034064, 1801132501, 1892917583, 1930945384, 2102857761, 2138551285, 2236667000, 2249687251,
    2291558755, 2329783724, 2388873262, 2402407263, 2548058747, 2572967265, 2603720979, 2671514057,
    2677710064, 2695188821, 2750723388, 2827108027, 2845076422, 2867365147, 3057808891, 3227335167,
    3302003406, 3343184214, 3349186430, 3497967460, 3579023697, 3624026633, 3652279062, 3744136852,
    3754397170, 3828922208, 3829653651, 3870210306, 4023188069, 4039991531, 4125290091, 4263142705]
INPUTS = ['example.proof', 'ivk/leaf/0.bin', 'config/policy.txt', 'config/layout.txt', 'config/KL.bin']


def fail(msg):
    sys.exit('extract_vertices: FAILED: ' + msg)


def label(word0, index):
    return struct.pack('<QQ', word0, index)


def blake(lab, data, cfg):
    return hashlib.blake2b(lab + data, digest_size=32, salt=cfg[:16], person=cfg[16:]).digest()


def config_digest(files):
    data = struct.pack('<Q', len(files)) + b''.join(struct.pack('<Q', len(f)) + f for f in files)
    return hashlib.blake2b(label(169, 2) + data, digest_size=32).digest()   # number 169, index 2, no start


def vertex(cfg, left, right):
    return blake(label(166, 0), left + right, cfg)


def leaf_digest(cfg, x, column_bytes, salt):
    fill = 0 if (16 + len(column_bytes)) % 128 + len(salt) <= 128 else 128 - (16 + len(column_bytes)) % 128
    word0 = 174 + (WIDTH << 32) + ((len(salt) // 8) << 56)      # tree 0; W and s/8 in the label (R2.1)
    return blake(label(word0, (1 << DEPTH) + x), column_bytes + bytes(fill) + salt, cfg)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--upstream', default=DEFAULT_UPSTREAM)
    ap.add_argument('--paths', type=int, default=4, help='how many complete paths to write (1..64)')
    ap.add_argument('--lines', help="the parser's proof.lines.jsonl, to compare offsets and positions")
    ap.add_argument('--out', default=DEFAULT_OUT)
    args = ap.parse_args()
    ex = os.path.join(args.upstream, 'examples', 'full-size')
    if not 1 <= args.paths <= len(POSITIONS):
        fail('--paths must be 1..64')

    # 0. inputs, checked against the example's own SHA256SUMS
    sums = {}
    for line in open(os.path.join(ex, 'SHA256SUMS')):
        h, name = line.split()
        sums[name] = h
    data, shas = {}, {}
    for name in INPUTS:
        data[name] = open(os.path.join(ex, name), 'rb').read()
        shas[name] = hashlib.sha256(data[name]).hexdigest()
        if shas[name] != sums.get(name):
            fail('%s does not match SHA256SUMS' % name)
    proof = data['example.proof']

    # 1. the configuration's digest
    cfg = config_digest([data['config/policy.txt'], data['config/layout.txt'], data['config/KL.bin']])

    # 2. the opened leaves
    if POSITIONS != sorted(set(POSITIONS)) or POSITIONS[-1] >> DEPTH:
        fail('positions are not strictly increasing below 2^32')
    leaf_len = 8 * WIDTH + SALT
    at = OPENING_OFFSET
    value = {}       # (depth, place) -> digest
    origin = {}      # (depth, place) -> where the value comes from
    leaves = []
    for x in POSITIONS:
        col = proof[at:at + 8 * WIDTH]
        salt = proof[at + 8 * WIDTH:at + leaf_len]
        if any(w >= P for w in struct.unpack('<%dQ' % WIDTH, col)):
            fail('a column word at offset %d is not below p' % at)
        d = leaf_digest(cfg, x, col, salt)
        value[(DEPTH, x)] = d
        origin[(DEPTH, x)] = 'leaf %d: H(174) of column at proof offset %d, salt at %d' % (x, at, at + 8 * WIDTH)
        leaves.append(dict(position=x, column_offset=at, salt_offset=at + 8 * WIDTH, leaf_digest=d.hex()))
        at += leaf_len

    # 3. the walk of R7.9; the given digests follow the leaves, deepest level first
    given_start = at
    computed = {}    # (depth, place) of a parent -> (left, right, digest)
    now = list(POSITIONS)
    for d in range(DEPTH, 0, -1):
        nxt, v = [], 0
        while v < len(now):
            i = now[v]
            if i % 2 == 0 and v + 1 < len(now) and now[v + 1] == i + 1:
                v += 2
            else:
                sib = i ^ 1
                if at + 32 > len(proof):
                    fail('the file ends inside the opening')
                value[(d, sib)] = proof[at:at + 32]
                origin[(d, sib)] = 'given digest at proof offset %d' % at
                at += 32
                v += 1
            p = i >> 1
            left, right = value[(d, 2 * p)], value[(d, 2 * p + 1)]
            dig = vertex(cfg, left, right)
            value[(d - 1, p)] = dig
            origin[(d - 1, p)] = 'computed vertex'
            computed[(d - 1, p)] = (left, right, dig)
            nxt.append(p)
        now = nxt
    root = value[(0, 0)]
    given = (at - given_start) // 32

    # 4. the root and the opening's length
    stored_root = data['ivk/leaf/0.bin'][8:40]
    if root != stored_root:
        fail('the walk ends in %s, not in the root %s of ivk/leaf/0.bin' % (root.hex(), stored_root.hex()))
    if args.lines:
        compare_with_parser(args.lines, cfg, leaves, given_start, at)

    # 5. complete paths of the first K leaves, bottom-up; a vertex shared by two paths is written once
    index, vertices, info, paths = {}, [], [], []
    for leaf in leaves[:args.paths]:
        x, chain = leaf['position'], []
        for k in range(1, DEPTH + 1):
            key = (DEPTH - k, x >> k)
            if key not in index:
                left, right, dig = computed[key]
                index[key] = len(vertices)
                vertices.append(dict(cfg=cfg.hex(), l=left.hex(), r=right.hex(), d=dig.hex()))
                info.append(dict(depth=key[0], place=key[1],
                                 l_from=origin[(key[0] + 1, 2 * key[1])],
                                 r_from=origin[(key[0] + 1, 2 * key[1] + 1)]))
            chain.append(index[key])
        paths.append(dict(leaf, vertices=chain,
                          note='vertices[k] is the vertex k+1 levels above the leaf; its child on the leaf side '
                               'is the left one when bit k of the position is 0'))

    out = dict(
        provenance=dict(
            what='Inner vertices of a Merkle tree, FORMAT.md R7.7: d = H(166, 0, 0, cfg; l ++ r) = '
                 'BLAKE2b-256(u64le(166) ++ u64le(0) ++ l ++ r, salt=cfg[0:16], person=cfg[16:32]). '
                 'Lean: Fmt.vertexW (lean/Fmt/Rules7.lean:209).',
            source='FlashProve examples/full-size, files checked against its SHA256SUMS',
            sha256=shas,
            cfg=dict(hex=cfg.hex(), how='configuration digest R4.9: BLAKE2b-256(u64le(169) ++ u64le(2) ++ u64le(3) ++ '
                     'for f in (config/policy.txt, config/layout.txt, config/KL.bin): u64le(len f) ++ f), no salt/person; '
                     'equals the item "configuration" in the plans that tools/audit/pubtool writes'),
            tree=dict(what='the stored leaf table, copy 0 (weight table), as opened in example.proof by the shared '
                           "chain's round 4 (LOC); parser tree uid 29",
                      depth=DEPTH, column_words=WIDTH, salt_bytes=SALT,
                      leaf_hash='H(174, tree 0 with W=2048 and s/8=5 in the label, index 2^32 + x, start cfg; '
                                'column ++ salt), no fill (R7.3, R7.4)'),
            root=dict(hex=root.hex(), where='ivk/leaf/0.bin bytes 8..40 (the leaf table root, R13.3); the walk of all '
                      '64 opened leaves ends there'),
            opening=dict(offset=OPENING_OFFSET, end=at, leaves=len(POSITIONS), given_digests=given,
                         given_offset=given_start, positions=POSITIONS,
                         decoding='64 x (2048 words + 40 salt bytes) from offset, then the given digests in '
                                  'R7.9 walk order (deepest level first, left to right)'),
            paths=paths,
            vertex_info=info,
            how_to_rerun='python3 -I tools/extract_vertices.py && python3 -I tools/check_vertices.py'),
        vertices=vertices)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, 'w') as f:
        json.dump(out, f, indent=1)
        f.write('\n')
    print('extract_vertices: %d vertices from %d complete paths (depth %d); walk over all %d leaves and %d given '
          'digests ends in the root of ivk/leaf/0.bin %s; wrote %s'
          % (len(vertices), len(paths), DEPTH, len(POSITIONS), given, root.hex()[:16] + '..', os.path.relpath(args.out)))


def compare_with_parser(lines_path, cfg, leaves, given_start, end):
    """Compare offsets and positions with the upstream parser's proof.lines.jsonl (optional)."""
    cols, digs, lst, cfg_seen = [], [], None, None
    with open(lines_path) as f:
        for line in f:
            if '"chain":"shared","round":4,' not in line and "configuration's digest" not in line:
                continue
            d = json.loads(line)
            if d.get('name') == "configuration's digest":
                cfg_seen = d['value']
            elif d.get('name') == 'list':
                lst = d['v']
            elif d.get('part') == 'opening' and d['kind'] == 'column':
                cols.append((d['pos'], d['off']))
            elif d.get('part') == 'opening' and d['kind'] == 'digest':
                digs.append(d['off'])
    ok = (cfg_seen == cfg.hex() and lst == POSITIONS
          and cols == [(l['position'], l['column_offset']) for l in leaves]
          and digs == list(range(given_start, end, 32)))
    if not ok:
        fail("offsets or positions differ from the parser's lines")
    print("extract_vertices: offsets, positions and cfg agree with the parser's lines")


if __name__ == '__main__':
    main()
