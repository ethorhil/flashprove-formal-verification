# Vertical slice: one Merkle vertex hash, proved against FlashProve's definition

Status, 6 Nov 2026 (night): **steps 1–5 proved in Lean; proved on Plonky3 for 103 real vertex hashes (tested).**
Everything uses only `propext`, `Classical.choice`, `Quot.sound` (`FlashVerify/Axioms.lean`,
checked by `lake build`).

| Proved piece | File | Theorem | Commit |
|---|---|---|---|
| byte gadgets, G, round, compression, 80-byte padding | `Gadgets/`, `Blake2b/` | `G.spec_eq_G`, `Round.soundness`, `Compress.soundness`, `Salted80.salted80` | `1e52b81`–`9eba59d` |
| byte layer: `load64Plain`, `store64`, `++`, `extract` | `Blake2b/Bytes.lean` | `Bytes.formatHash_vertex`, `Bytes.bytes32_toBA` | `f21fca5` |
| vertex circuit = `formatHash 166 0 0 cfg (l ++ r)` | `Blake2b/Vertex.lean` | `Vertex.soundness`, `Vertex.completeness` | `cb2dbc0` |
| … = `vertexW (HO Fmt.oracle) cfg l r` | `Blake2b/Vertex.lean` | `Vertex.spec_vertexW` (via `HO_oracle`, `hDom_vertex`) | `cb2dbc0` |
| exportable ensemble, sound for any balance check | `Slice/Ensemble.lean` | `Slice.soundness`, `Slice.sliceSpec_vertexW` | `32459a3` |

**What `Slice.soundness` says.** Public input: n tuples `(cfg, l, r, d)` of 128 cells. If a
witness satisfies every table's constraints and every channel balances (any `Balance`, so LogUp
included), then for every public tuple the inputs are bytes and `d` is FlashProve's vertex hash;
`sliceSpec_vertexW` then gives `d = Fmt.vertexW (HO Fmt.oracle) cfg l r`.

**Not proved:** ensemble completeness (CLean has no ensemble completeness theorem yet; the vertex
circuit's own completeness is proved). Not covered by any theorem: CLean's exporter, the Rust
backend, Plonky3 (trusted, see trust-model.md).

**Layout.** Tables: `vertex` (demand mode, one row per distinct public tuple: 96 byte range
checks, 4 Xor64, one Compress; 14,016 witness cells), then `bytes` (256 rows) and `byte_xor` (65,536 rows).
The verifier pulls the n public tuples from the `vertex` channel. Goldilocks primality is
FlashProve's own `Code.pGold_prime` (Lucas test), so the export needs no `native_decide`.

**Tested** (an M2 laptop, 16 GB; receipts in `slice/results/`): CLean's exporter (`lake exe
export_vertex 103`) → generated Rust (6.5 MB) → CLean f3abad7's Rust backend → Plonky3 (Goldilocks,
the cost test's FRI settings).
- Honest, 103 tuples: **accepted**. Witness 1.9 s, prove 44 s, verify 15 s, proof 36 MB, peak RAM
  0.7 GB. The vertex row is 14,113 columns wide, which is why the proof is large.
- One trace cell changed after honest generation: proof made, **rejected by the verifier**
  (`OodEvaluationMismatch`).
- One byte of one public `d` changed: proof made, **rejected by the verifier** (the public input
  is bound into the transcript: `InvalidPowWitness`).
- Proof made with one wrong byte of one public `d` from the start (honest traces): **rejected
  by the verifier** by the LogUp balance (`TerminalSumNonZero`), the check `Slice.soundness`
  relies on.
- Witness generation for a wrong `d`: did not finish (stopped after 4.5 min). Refused before
  proving, so not circuit evidence.
- Build: the generated vertex functions are 1.3–3.4 MB of Rust each; at opt-level 1 or 3 rustc
  ran past the laptop's 16 GB, so the harness crate builds at opt-level 0 (about 7.5 min, about
  4 GB) while Plonky3 and the backend stay at opt-level 3. Proving is single-threaded.
Real data: 103 vertex tuples from `examples/full-size` (`fixtures/vertex/`): 4 complete
leaf-to-root paths of the stored leaf table that reach the root in `ivk/leaf/0.bin`
(`tools/check_vertices.py`: PASS).

**Effort (measured).** About 2,070 non-blank Lean lines (plus a 285-line generator) cover 265
lines of FlashProve definitions (41 definitions: BLAKE2b compression, padding, byte reads and
writes, `formatHash`, `hDom`, `vertexW`): **about 8 Lean lines per definition line**. Agent time:
about 3.5 h for the whole slice (16:53–20:30), on top of the earlier setup. Proof-check time is now
small: Compress builds in under 2 min after pinning its elaboration data (it was 9 min).
Re-estimate of PLAN step 4 (rough, low confidence): `verify` unfolds to about 8,000 definitions;
at this sample's 6.5 lines per definition that is about 50k definition lines, so about 400k Lean
lines at 8 per line, or roughly 700 agent-hours at this pace. BLAKE2b may be more or
less proof-heavy than the rest; the next block kind (E3 arithmetic) will test that.

Lessons: pin `localLength`, `output` and `channelsWithGuarantees` of large sub-circuits
(otherwise every caller re-runs their bodies and elaboration times out); a table that pulls from a
channel must be listed before the table that pushes to it.

## Exact target (read in `upstream/FlashProve/lean`)
- `Fmt.vertexW h cfg l r := h 166 0 0 cfg (l ++ r)` (`Fmt/Rules7.lean:209`). It is
  generic in the hash family `h`.
- In the verifier, `h` is the oracle's family: `HO Fmt.oracle`. FlashProve
  proves `HO_oracle (hd : hDom n t i s b) : HO oracle n t i s b = formatHash n t i s b`
  (`Fmt/Rules23Laws.lean:411`).
- `formatHash 166 0 0 cfg bytes = Fmt.blake2b 32 cfg[0:16] cfg[16:32]
  (label 166 0 0 ++ bytes)` (`Fmt/Rules23.lean:170`), with
  `label n t i = u64(n + 2^16·t) ++ u64(i)` (16 bytes).
- `Fmt.blake2b` is `@[irreducible]` and equals
  `Run.Blake2b.blake2bSaltedPlain salt pers msg dlen` (`Fmt/Blake2b.lean`). It is
  kernel-computable and ultimately calls `Run.Blake2b.compress`, which is 12
  unrolled rounds on UInt64 (`Run/Blake2b/Compress.lean:168`).
- With `l`, `r` 32-byte digests, the message is 16 + 64 = **80 bytes: one final
  BLAKE2b block** (t = 80, last flag set). The parameter block puts digest
  length 32, fanout 1, depth 1, salt = `cfg[0:16]`, personalization =
  `cfg[16:32]` into `h0`.

## Statement to prove
For a CLean circuit `vertex` with inputs `cfg`, `l`, `r` (32 bytes each, as byte
cells) and output `d` (32 bytes):

> constraints hold ⇒ `d = (Fmt.formatHash 166 0 0 cfg (l ++ r))` (as bytes),
> and therefore `= HO Fmt.oracle 166 0 0 cfg (l ++ r) = Fmt.vertexW (HO Fmt.oracle) cfg l r`
> whenever `hDom 166 0 0 cfg (l ++ r)` holds (checked once in Lean for these sizes).

Plus completeness: honest witnesses exist for all byte inputs.

## Steps
1. **Gadgets with channel lookups** (exportable): byte add-with-carry, byte XOR,
   rotations. Port the earlier proved G/Add64 proofs onto them, and prove
   G-gadget ⇒ `Run.Blake2b.G`.
2. **Compression:** circuit ⇒ `Run.Blake2b.compress` on the UInt64 state. One
   `ROUND` lemma, then 12 rounds.
3. **Padding and parameters:** a Lean lemma reducing `blake2bSaltedPlain salt
   pers msg 32` to a single `compress` call when `msg.size = 80`, plus the
   bytes ↔ UInt64 conversions.
4. **Assemble:** the vertex circuit and its theorem against `formatHash 166`,
   then `vertexW (HO Fmt.oracle)`.
5. **Export and prove:** an ensemble with one row per vertex hash, CLean's
   exporter, Plonky3. Differential check: vertex digests recomputed by the
   circuit equal those in `examples/full-size` proofs.
6. **Measure:** circuit + proof lines per line of FlashProve definition covered,
   and the time spent. That re-estimates step 4.

## Environment
The repo root is a Lean 4.29.1 Lake project. It requires FlashProve's Lean
library by path (`../upstream/FlashProve/lean`), vendored backported CLean
(`vendor/clean`) and Mathlib `5e932f97`. `FlashVerify/JointImport.lean` imports
`Fmt.Rules7`, `Fmt.Rules23`, `Run.Blake2b.Compress`, the CLean AIR layer, the
Plonky3 printer and the BLAKE3 gadgets: **the build passes on the laptop in about 2
minutes.** The definitions the slice needs are 22 FlashProve modules (5.4k lines)
and use no Mathlib.
