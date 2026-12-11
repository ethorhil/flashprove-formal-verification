# Circuit size — estimate, not a measured full verifier

2026-11-07 17:45:17 UTC

**Budget roughly 23–30 billion main cells with ordinary padding. One proof in today’s in-memory backend is not plausible.** Hashing alone suggests **53–62 chunks of 16,384 compressions**, before arithmetic and headroom. The measured hash memory at that size is 62 GB; use smaller chunks for smaller machines. At 4,096 compressions the hash-only count is 210–245 chunks (15.6 GB measured per chunk); at 2,048 it is 419–489 chunks. These counts do not authorize separate uncomposed proofs.

## Counted written schedules and estimated hashing

Counts below are discovery data. The Fiat–Shamir count is Python arithmetic on written upstream rounds; Merkle shapes come from compiled Lean evaluation, then Python arithmetic. None is a proof that these constants describe an accepting full verifier.

| Arm | Rounds | FS calls | FS compressions | Merkle leaf compressions, max slots | Merkle nodes, independent paths |
|---|---:|---:|---:|---:|---:|
| proof | 48,391 | 371,382 | 384,548 | 73,210 | 407,361 |
| key | 18,949 | 57,870 | 68,470 | 14,102 | 21,674 |
| link | 41 | 482 | 1,724 | 20,940 | 9,368 |

Total FS: **454,742** compressions. Merkle: about **401,905 expected** or **546,655** without shared paths. Total: **856,647–1,001,397**. The lower figure assumes uniform independent positions; it is an expectation, not a lower bound. The upper figure is a sizing envelope on these listed openings, not a proved ceiling on executableVerifier (front hashes and binding work are discussed below).

FS formula: `wordsAtMost = poss + 18*(drawE-drawNZ) + 36*drawNZ + ceil(trits/32) + sealWords`; calls = `ceil((firstBlock(work)+ceil(words/4))/2)`; compressions/call = `ceil((messageBytes+32)/128)`. The 32 bytes are the label and call tail. Salt/personalization are parameters. Each call hashes its full message; no common-prefix saving assumed. Current first-try draw policy still allocates full rows. A proved first-try row truncation would give 310,110 FS compressions; this saving is excluded.

Merkle: one compression per internal node. Each leaf uses `ceil((16+8*W+fillLen(W,salt)+salt)/128)` compressions, including FlashProve’s salt alignment. Stored leaves use their own salt; other leaves assume the pinned 40-byte salt. 132 listed tree openings, 19,654 maximum leaf slots. Positions deduplicate; independent paths overcount shared ancestors. Expected nodes at level h are `2^h*(1-(1-2^-h)^N)`. No reuse across files is assumed. This model does not hash all 2^32 leaves of the stored trees.

## Per kind, all three files

Arithmetic ranges below are allocation-cell estimates, excluding hashing and forest routing. “Rows at 100 columns” is a layout equivalent, not an existing chip. Any implementation must retain its exact transcript/state/claim bindings. Hash work is attributed to the block where the round/opening occurs.

| Kind | Steps | Rounds | FS compressions | Merkle compressions, path envelope | Arithmetic cells | Rows at 100 columns |
|---|---:|---:|---:|---:|---:|---:|
| K1 | 60 | 120 | 3,626 | 0 | 0.2–2M | 2,000–20,000 |
| K2 | 25 | 50 | 2,829 | 435,372 | 0.2–2M | 2,000–20,000 |
| K3 | 52 | 62,531 | 190,261 | 0 | 8–30M | 80,000–300,000 |
| K4 | 12 | 2,018 | 7,986 | 0 | 5–20M | 50,000–200,000 |
| K5 | 12 | 1,944 | 9,036 | 0 | 2–15M | 20,000–150,000 |
| K6 | 1 | 82 | 272 | 0 | 0.5–3M | 5,000–30,000 |
| K7 | 1 | 1 | 1 | 0 | 0.0001–0.001M | 1–10 |
| K8 | 25 | 25 | 216,380 | 0 | 277–942M | 2,769,351–9,415,792 |
| K9 | 75 | 25 | 75 | 0 | 0.05–0.5M | 500–5,000 |
| K10 | 25 | 238 | 714 | 0 | 0.1–2M | 1,000–20,000 |
| K11 | 1 | 22 | 66 | 0 | 0.1–1M | 1,000–10,000 |
| K12 | 9 | 270 | 23,061 | 71,033 | 10–200M | 100,000–2,000,000 |
| K13 | 2 | 40 | 120 | 0 | 0.1–1M | 1,000–10,000 |
| K14 | 14 | 8 | 202 | 20,286 | 1–20M | 10,000–200,000 |
| K15 | 4 | 3 | 109 | 19,964 | 0.5–5M | 5,000–50,000 |
| frame | 99 | 4 | 4 | 0 | 0.01–0.1M | 100–1,000 |

Assumptions behind arithmetic: E3 Mul/MAdd/Fold/Inv allocate three cells and three constraints. K3’s 62,531 rounds use roughly 30–150 cells each, plus about 25 shared 2^16 equality tables (~4.9M cells), dot/join and ledger work. K4/K5 allow 7–35M for layer/attention identities and rotary factors. Two `TokenClaim` instances cost 307,206 cells (153,603 each); one dense head term about 1,000 E3 products / 3k cells, with head margin and other operations allowed separately. K8’s 1,730,844 words cost exactly 110,774,016 bit-allocation cells at 64 per word; the estimate adds 1–5 E3 operations per one of 55,387,008 trits. This arithmetic range is not measured. Other ranges allow row evaluation, folding, state checks and claim ledgers; K12 remains particularly uncertain.

## Width and height assumptions

| Component | Columns | Logical rows (before padding) |
|---|---:|---:|
| blake2b_f | 865 | 0.86–1.00M |
| blake2b_g | 193 | 96 per compression: 82–96M |
| xor64 | 25 | about 20 per compression: 17–20M |
| vertex caller | 153 | about 294k expected internal nodes, at most 438,403 paths |
| bytes / byte_xor | 1 each | 256 / 65,536 per ensemble |
| K8 Trits32 core | 64 allocated bit cells, plus input/output wiring | 1,730,844 words |
| arithmetic layout equivalent | 100 (assumed) | about 3–13M |
| current forest level row | `32 + N*(a+194) + 2*N^2` | a rows per separate tree grid |

The hash allocation model is 865 + 96*193 + 20*25 = **19,893 cells/compression**, before vertex callers and tables. The earlier benchmark measured about 26,400 including padding. That gives **22.6–26.4B hash cells**. Add ~0.30–1.24B arithmetic cells, ordinary padding, routing and callers for the 23–30B total. These heterogeneous tables have no useful single total column count; their cell counts add.

Forest routing must not be silently treated as the proposed narrow design: the current `GridRow.LRowN` contains **two N² arrays**. At one grid per listed tree opening it costs about **269.4M cells** before padding, with maximum width **143,477** at N=219. This layout is wide and repeats byte digests. One grid for all 19,654 slots would be far worse. Splitting the verifier forest into per-tree grids needs a composition proof, or implement/prove the sorted-neighbour layout (roughly 41–200 cells per slot/level). This is a recommendation for 4.1/4.3, not a new contract.

## Time, memory and omissions

At the existing 24.5 ms/compression benchmark, hash proving is **5.8–6.8 hours**, plus witness generation (about 22% in that benchmark). Hash peak-memory extrapolation is roughly **3.2–3.8 TB**, using 3.8 GB per 1,024 compressions. Raw eight-byte main cells alone are about 180–240 GB; they are not a safe RSS estimate. No full circuit or new prover benchmark was run.

The current narrow padding implementation may double downstream table heights because padding rows pull new facts. The 23–30B estimate assumes this is fixed or avoided; otherwise allow about twice the hash-table footprint. The cost benchmark, not the 103-vertex timing, supplies the 24.5 ms factor.

Fixed public-table hash checks can be discharged by upstream public-file theorems; those theorem imports are not all in this cache. Variable commitments, seed0/seedJ, chain starts/configuration hashing, binding-tree work and front checks still need circuits and sizing. Reserve several percent for those hashes and state/wiring overhead; their exact counts are not included above. Likewise these are not constraints/LogUp/FRI cells or proof bytes. Backend memory multipliers already account for much of that in the quoted benchmark.

The old 794,273 figure is called **hash calls** in upstream `docs/limits.md:426`, but compressions in this repo’s earlier cost report. It is a C++ run count with lazy draws and sharing, not a kernel-proved count for this fixed-row circuit. Do not subtract it from the FS count to infer Merkle cost.

Recommendations: preserve all chain/state/claim and hash-chain boundaries in the composition theorem; budget hundreds of small hash chunks on small-server (30 GiB) memory; keep K8 word ranges and long BASE transcript messages splittable; measure K3 and K8 arithmetic and the forest layout in the pilot before fixing capacities. Splitting proofs requires proved binding/composition. A count of chunks alone supplies neither.

Reproduce: `tools/census_size.py`, compiled `tools/CensusDiscover.lean`, `tools/census_merkle.py`, `tools/census_key_link.py`, then `tools/census_report_size.py`. Data and formulas are in `evidence/census/`.
