# Step 4.2 census

7 November 2026. Base `ce0bd8c`; upstream `9e2bdd8f`. Proof census reused from
the M4 pack. Lean ties committed as `b36f02a` on `codex/4-2-census`.

**Estimate: budget 23–30 billion main cells. Chunking with proved composition
looks necessary for the current backend.** This is a sizing model, not an
exported circuit or prover measurement. Full assumptions and per-kind columns,
rows and cells are in [size-estimate.md](../evidence/census/size-estimate.md).

| Counted written arm | Steps | Rounds | Roundless | FS compressions | Merkle compressions, path envelope |
|---|---:|---:|---:|---:|---:|
| Proof | 374 | 48,391 | 132 | 384,548 | 480,571 |
| Key | 35 | 18,949 | 17 | 68,470 | 35,776 |
| Link | 8 | 41 | 3 | 1,724 | 30,308 |
| Total | 417 | 67,381 | 152 | 454,742 | 546,655 |

Merkle sharing gives about 401,905 expected compressions under independent
uniform draws. With FS, the sizing interval is about **0.86–1.00 million**
compressions; its first endpoint is an expectation, not a lower bound. FS uses
the full `wordsAtMost` allocation. First-try draws alone do not justify
truncating these rows. Front/configuration/binding hashes still need an exact
count. The old 794,273 upstream figure counts hash calls, not compressions.

| Estimated component | Width / rows | Main cells |
|---|---|---:|
| Hash tables | f: 865 columns × C rows; g: 193 × 96C; xor: 25 × 20C | 22.6–26.4B with benchmark padding |
| K8 arithmetic | 1,730,844 words × 64 bit cells, plus trit processing | 277–942M |
| Other arithmetic | 3 cells per E3 operation; 100-column equivalent in CSV | 28–302M |
| Existing forest grid, separate tree grids | `32 + N*(a+194) + 2*N²`, a rows per grid | 269M before padding |
| Vertex callers | 153 columns per internal-node call | about 45–67M |

Two token claims allocate 307,206 cells; one dense head term is about 1,000 E3
products. These are included in the arithmetic allowances. K12 arithmetic and
state/ledger routing remain broad estimates. The forest grid is quadratic in
slots; a separate grid per tree or the proposed narrow design needs a proof.
Current unconditional padding can roughly double hash-table heights unless
fixed or avoided. These are main cells, not a count of all proving-system cells.

At the existing 24.5 ms/compression measurement, hashing alone takes about
5.8–6.8 hours, plus witness generation. Extrapolated hash RSS is 3.2–3.8 TB for
one proof. A 16,384-compression capacity suggests 53–62 chunks and about 62 GB
hash RSS per chunk. At 4,096: 210–245 chunks and 15.6 GB; at 2,048: 419–489
chunks and about 7.8 GB. Allow arithmetic and headroom. **Recommendation to
4.1/4.3:** keep transcript, state, claims and openings bound across chunks;
preserve K8 word splits and long BASE messages. Separate proofs require a
composition theorem. This report does not specify that contract.

## Key and link

The [43-row CSV](../evidence/census/key-link-steps.csv) and
[JSON](../evidence/census/key-link-steps.json) include kinds, variants, numeric
round entries, offsets, `before`, opening shapes/references, state lenses,
claims, after-checks and frames. `before` names oracle messages; it is not a
one-message/one-root correspondence. Parameter records and source bodies are
in `key-lookup-parameters.json` and `source-definitions.json`. The latter gives
70 exact definitions, source lines and hashes. State lenses are reviewed at
subtree granularity; no noninterference theorem is claimed.

Key chains have **19/12/4 steps and 18,851/68/30 rounds**. Each of its two
lookup links has lay, caller, K3, layer, behind-batching frame and clear. The
K3 instances take 9,581 and 9,220 rounds. Each exposes `objects`, `planes`,
`guests`; `guests` returns an empty list but remains an ordered site. The
roundless layer invokes these runs, makes rows, pays the join debt and checks
`doneG`. There are six named claim-list sites and no named after-checks. The
[claim table](../evidence/census/key-link-claims.json) links each body and seat
to its consumer; it does not confuse a claim-list site with one scalar claim.

Shared key: front, LIN point, K1 U, rec_gamma, LOC, K1 Omega, joins, LIN zeta,
SPLIT, K12 Gu, K12 Gomega, seal. Third: K14 second part, taken-source check,
K12 own, unsealed end. The taken-source check changes no state.

Link: front, LINK point, K1 send, rec_gamma twice, LINK, LINK phi, K12,
unsealed end. The two stored reads each have depth 32, width 2,048 words,
40-byte salt and 62 draws. Its K1 sends one depth-24 tree of width 645;
its K12 has 36 rounds. There are no named claims or after-checks.

[run-tests.json](../evidence/census/run-tests.json) records the enclosing
tests. Key uses three-chain `runCore`, restoring an empty seal only to view 1.
`wantedOk` and `owedOk` are slot gates beside `planOk`. Link uses the one-chain
`runEnd`, with no restored seal or idle chains. Link's `fin = true` does not
remove its end block's `untestedL` checks. Every `Block.step` still checks round
shape and exact columns before `decide`; every `chainAt` consumes everything.
The fixed digest used to lay descriptions must not start the actual transcript.

## Kernel ties and limits

**Proved:** 36 theorems in `FlashVerify.Census`, by `rfl`, `decide` (including
kernel reduction) or upstream theorems. All four modules and their own
`Census.Axioms` build. Their axiom output contains only `propext`,
`Classical.choice`, `Quot.sound`, or no axioms. No `sorry`, native decision
procedure or bit-vector decision procedure is used.

| Module | Proved scope |
|---|---|
| `Proof` | All written cut places/kinds, rounds and before lists; per-chain sizes; 374/48,391 total; 215 claim-list and 62 after sites from driver orders on the stated 25-part pattern; conditional `proof_of_cut` bridge |
| `Key` | 19/12/4 and 18,851/68/30; written round totals; wanted first schedule under explicit numerical premises; shared/third wanted schedules at upstream `keyOnceShape`; actual eight typed K14 blocks/before/empty claims; generic lookup order/names/after/length; conditional `key_of_wanted` |
| `Link` | Actual `linkProtocolChain frP` kind/round/before/claim/after projections, 8/41, both stored read shapes, final predicate |
| `Draws` | Upstream written K8 count, three populations and shapes; 1,730,844-word / 110,774,016-bit arithmetic |

[Per-theorem measurements](../evidence/census/kernel-measurements.csv) recheck
each original body under a fresh name. Kernel time is the profiler's cumulative
`type checking`; wall time and RSS include imports. The audit is
[axioms.txt](../evidence/census/axioms.txt). Reproduction and schemas:
[evidence README](../evidence/census/README.md).

**Not reached:** these are not unconditional ties from parsed stored public
files to every census field. No resource failure was used to declare them
impossible. The large uncached closures were inventoried and not built:

- Key's live per-chain rows need `Johnson.RunOne.Sound.rows_in_scope` or
  `laid_rows_in_scope` (`KeyPlacesInScope`), plus equality to our literals.
  Initial inventory: 538 missing modules / 113,485 source lines. This would
  remove `key_first_wanted`'s numerical premises at the full files. Full live
  key `before` and all-chain claim absence are still source-reviewed, beyond
  the K14 and generic lookup projections proved here.
- Proof's written cuts need `P5J.cutIs_of_laid` / `P5J.cuts_of_laid`, with
  `InScope` and `LaidAt`, to instantiate `proof_of_cut`. Initial inventory:
  1,295 missing modules / 251,749 lines. Driver-site correspondence to the
  actual laid blocks also needs the driver's successful-construction facts;
  the 215/62 theorem is about its order functions on the stated pattern.
- Full public well-formedness and successful laying need
  `AtFullSide.Top.theLive_zFull`, `theProofLaid_zFull_returns` and the relevant
  `layoutRead_full`. `LiveAtFull`'s initial inventory was 4,990 missing modules /
  866,523 lines. Written-round ties do not replace these hypotheses.
- Hash/cell/row counts, state lenses and the whole census JSON are not Lean
  theorems. The listed link and K14 projections are proved; their JSON export
  is compiled discovery. The K8 arithmetic lemma does not sum the entire dry
  list. Exact front hashing, full key sent-oracle evaluation and proof-arm
  individual claim bodies remain outside this result.

Inventories describe the initial cache, before small dependency repairs; see
`missing-*.json`. These are missing build artifacts, not failed mathematical
proofs. All traced steps have an owner; unresolved bindings are listed in
[untraced.json](../evidence/census/untraced.json).

## Ownership and integration

[ownership.csv](../evidence/census/ownership.csv) maps **all 417 steps**, including
99 frames and 152 roundless steps, to the six lanes of 4.6. There are no
unassigned step instances. Model-link frames belong to Layers or Head and
reply; key lookup frames to Lookup and range; shared/third/link frames to
Proximity and link; outer first-chain frames to Batch and close. Integration
also owns enclosing `runCore`/slot tests; the map does not make them vanish.

**Tested:** source pins, the two independent link extractions, typed K14 versus
dry key entries, complete ownership and contiguous offsets. Negative controls
reject a missing roundless row, a changed kind and a shifted offset.
The full default `lake build` passed (7,922 jobs). Its final guarded run used
one Lean process and peaked at 10,165,896 KiB aggregate RSS (about 9.7 GiB).
The initial broad attempt was interrupted when more dependents needed rebuilding;
its aggregate concurrency was not measured. No resource failure was observed.
See [build-validation.json](../evidence/census/build-validation.json).

Lead action: import `FlashVerify.Census.Proof`, `.Key`, `.Link`, `.Draws` in the
shared audit and copy its 36 `#print axioms` entries from `Census/Axioms.lean`
(or import that file). No edits were made to `FlashVerify.lean` or
`FlashVerify/Axioms.lean`, and no pinned statement was changed.
