# Merkle multi-openings (R7.10): design study (6 Nov 2026)

Design only, no circuit code. FlashProve paths are relative to `upstream/FlashProve/lean`.

## 1. What FlashProve already proves about `walkW`
- **Equations, not one-way facts.** `walk_id` (`Run/WalkTieProofs.lean:189`) and `walk_full`
  (`Run/WalkPaths.lean:233`) say: at `m := Id` with a pure hash `hN`, if `v.length = js.length`,
  `need d js ≤ s.length` and `(upN d js).length = 1`, then `Fmt.walkW … d (js.zip v) (s, acc) met =
  some ((octF hN d js v s).headD default, (s.drop (need d js), noteAll … ++ acc), metAll … ++ met)`.
  One level: `level_id` (`WalkTieProofs.lean:133`). So `walkW` is fully described by the library's
  pruned walk `octF` (`Hash/OctopusFacts.lean:250`, `octC` at `Hash/Octopus.lean`).
- **Which given digest is which vertex:** `places_eq` (`WalkTieProofs.lean:269`): `walkPlaces a xs =
  sibs a xs`; `places_length` (`:289`) and `length_sibs` (`:102`): it has `need a xs` members.
- **Positions:** `listOK_spec`, `listOK_one` (`WalkTieProofs.lean:306, 345`): a list `listOK` accepts
  is non-empty, strictly increasing, below 2^a, and climbs to one vertex. `listOf_mem`, `listOf_incr`
  (`Fmt/Rules6Laws.lean:106, 114`): `listOf` keeps exactly the drawn set, strictly increasing.
- **The reader:** `reader_id` (`WalkTieProofs.lean:402`), `reader_seen` (`WalkPaths.lean:464`):
  *if* `readOpeningW … = some o`, then `o.root` is the `octF` value and `o.seen = metAll ++ noteAll`.
  `opening_paths` (`WalkPaths.lean:588`) goes further in the same direction: accepted ⇒ every opened
  leaf has a whole path, and `octF` on it gives `o.root`. Loop forms: `openingF_eq`
  (`OnBytes/Chain/EngineLaws.lean:27`), `walkT_eq` (`OnBytes/Chain/Climb.lean:138`). Hash swap on
  `hDom`: `readOpeningW_dom` (`Run/OpenDomProofs.lean:303`).
- **Answer to the key question.** There is **no** theorem from per-vertex consistency to "the walk
  returns that root": all reader theorems start from `readOpeningW … = some o`. `Octopus.complete`
  (`OctopusFacts.lean:322`) needs a whole honest tree and honest given digests, which a circuit
  witness need not have. **The converse is easy**: `walk_full` is an equation, so a fact about `octF`
  suffices. Induction on depth; the step is `stepF_honest` (`OctopusFacts.lean:265`) with the leaf
  function replaced by a valuation `V d i`. **Checked in scratch** (Lean 4.29.1, on copies of the
  definitions, 61 lines): `octF_of_cons`, section 3.

## 2. Layout for one opening (N slots, depth a; full size N ≈ 73, a = 32)
| | A: emulate `walkLevelW` | **B: ancestor grid (recommended)** | C: vertex table + set argument |
|---|---|---|---|
| Idea | per level a compacted list, as the text does | per level all N slots, no compaction | one row per met vertex, keyed (d, i) |
| Hard part | data-dependent shift after each merge (routing network or a permutation per level) | in-row neighbour logic | given order needs sorted keys and **non-membership** checks |
| Cells/opening | ~2× B plus routing | ~100k | ~4k rows, but needs a sorted chain |
| Proof | close to `level_id`, but the shift proof is hard: ~2–3k lines | ~1.5k lines | ~2–3k lines (characterise `sibs` as a sorted set) |

**B in detail.** Slots are the draws, sorted, *with repeats* (no padding or active flags).
- **Slot row** (one per opening): sorted positions `ys_k`; pulls `(open, ys_k)` from a `perm` channel
  that the position draws push once each (multiplicity 1, so balance ⇒ multiset equality); pulls the
  leaf digest `(…, x, col, salt, leafW)` from a `leaf` channel for rep slots only; pushes
  `(open, a, k, ys_k, v_k)` on a `walk` channel and `(open, x, col)` on a `column` channel.
- **Level component `L_d`**, d = a … 1 (one component per depth, so channels stay a strict hierarchy:
  `root, L_1, …, L_a, slots, leaf, vertex, …`). One row per opening, per slot k: pull
  `(open, d, k, place_k, V_k)`; witness bit `b_k` and parent place `q_k` with `place_k = 2 q_k + b_k`;
  IsZero flags `eqc_k = [place_k = place_{k-1}]`, `eqp_k = [q_k = q_{k-1}]`; order check
  `eqp_k (1 − eqc_k)(1 − b_k) = 0`; `split_k = eqp_k (1 − eqc_k)` (both children of the parent are
  present); a suffix scan carries the right child's value back to the parent block's first slot;
  `lone_k` = block rep with no split; `S_k` = free witness digest when lone, else the routed value;
  pull `(cfg, L, R, P)` from the proved `vertex` channel (`Vertex.spec_vertexW`) for block reps;
  push `(open, d−1, k, q_k, P_k)`, copies inside a block. ~41 cells and 3 lookups per slot:
  ~3k cells per row, ~96k cells per opening.
- **Root row:** pulls `(open, 0, k, 0, root)` for all k. So `q = 0` at the top, which by induction
  gives `place = ys_k >>> (a − d)` as integers (no wrap: a ≤ 48) and sortedness of `ys`.
- **No given table, no counter.** Opening bytes are not hashed (the chain hashes `msg` only,
  `Fmt/Rules8.lean:442`), so the Lean side *extracts* the given list from the lone `S_k` cells,
  level a first, slots in order. Proving that this order is `sibs a xs` is the main proof job.
- **Cost:** walk logic ~0.1M cells per opening; hashing ~2,000 distinct vertices × ~19.6k cells
  (docs/layout-narrow.md) ≈ 39M, so vertex hashing dominates. Digests should travel as 8 u32 limbs
  (the `vertex` channel today carries 128 bytes).

## 3. The theorems the design needs
`Octopus`/`Run.WalkTie` names are FlashProve's; `Cons`, `Grid` are ours.
```lean
def Cons (hN : D → D → D) (V : ℕ → ℕ → D) : ℕ → List ℕ → Prop
  | 0, _ => True
  | d + 1, js => (∀ i ∈ up js, V d i = hN (V (d+1) (2*i)) (V (d+1) (2*i+1))) ∧ Cons hN V d (up js)
-- T1 (checked in scratch, 61 lines)
theorem octF_of_cons (V : ℕ → ℕ → D) : ∀ d js, Cons hN V d js →
    octF hN d js (js.map (V d)) ((sibs d js).map fun p => V p.1 p.2) = (upN d js).map (V 0)
-- T2 (~120 lines: walk_full, leaves_id, listOK_one, places_length; upN a xs = [0])
theorem readOpeningW_of_cons (h : ℕ → ℕ → ℕ → ByteArray → ByteArray → ByteArray) (cfg : ByteArray)
    (f : Fmt.Fld) (salt : ℕ) (sh : Fmt.Shape) (start : ByteArray) (xs : List ℕ)
    (cs : List (List UInt64 × ByteArray)) (V : ℕ → ℕ → ByteArray) (b : ByteArray) (i next : ℕ)
    (hok : Fmt.listOK sh.a xs = true) (hsl : Fmt.saltLenOK salt = true)
    (hleaf : xs.map (V sh.a) = leafV h sh start xs cs)
    (hcons : Cons (fun l r => h 166 0 0 cfg (l ++ r)) V sh.a xs)
    (hrd : Fmt.rdOpening f salt sh xs b i = some ((cs, (sibs sh.a xs).map fun p => V p.1 p.2), next)) :
    Fmt.readOpeningW (m := Id) h cfg f salt sh start xs b i = some
      ⟨cs.map (·.1), cs.map (·.2), (sibs sh.a xs).map (fun p => V p.1 p.2), V 0 0,
       metAll (fun l r => h 166 0 0 cfg (l ++ r)) sh.a xs (xs.map (V sh.a)) ((sibs sh.a xs).map fun p => V p.1 p.2)
         ++ noteAll sh.a xs ((sibs sh.a xs).map fun p => V p.1 p.2), next⟩
-- T3 list facts (~200 lines; Mathlib `List.Pairwise.eq_of_mem_iff`, Data/List/Sort.lean:336)
theorem listOf_eq (hs : ys.Pairwise (· ≤ ·)) (hp : ys.Perm l) : Fmt.listOf l = ys.destutter (· ≠ ·)
theorem upN_destutter (hs : ys.Pairwise (· ≤ ·)) (t : ℕ) :
    upN t (ys.destutter (· ≠ ·)) = (ys.map (· / 2 ^ t)).destutter (· ≠ ·)
theorem sibs1_filter (hp : js.Pairwise (· < ·)) (d : ℕ) :
    sibs1 d js = (js.filter fun i => sibOf i ∉ js).map fun i => (d, sibOf i)
-- T4 (circuit side, ~1,000 lines incl. row circuits and ensemble glue)
theorem grid_cons (G : Grid N a) (hG : G.RowsOK) : let xs := G.ys.destutter (· ≠ ·)
    Cons vertexHash G.V a xs ∧ xs.map (G.V a) = G.leaves ∧
    G.given = (sibs a xs).map (fun p => G.V p.1 p.2) ∧ G.V 0 0 = G.root
```
`checkOpeningW` and the column use follow from T2 (`o.root`, `o.next`, `o.cols` exact); `rdOpening`
on encoded bytes is the parser's lemma. **Effort for R7.10: about 1.4–1.7k Lean lines**, ~85% in T4.
FlashProve carries T1–T2 almost entirely (`walk_full`, `level_id`, `places_length`, `listOK_one`,
`leaves_id`, `pairwise_up`, `mem_up`); T3–T4 are new.

## 4. Risks and open questions
1. **R7.14 is not optional.** `readOpens` refuses unless `addSeen root (entered o.seen)` succeeds
   (`Fmt/Rules8.lean:417–421`; `agree` `:372`). Trees are opened more than once per session
   (FORMAT.md R7.14, `docs/format/FORMAT.md:692, 822`). The circuit must force one value per
   (root, depth, place) across openings; a collision would otherwise make the circuit accept what
   the verifier refuses. Flat AIR has no row-to-row constraints (`vendor/clean/Clean/Air/README.md`),
   so a key-unique record needs a VM-style sorted chain (`Clean/Air/Vm.lean`). Not designed here;
   estimate +0.5–1k lines. Option C's sorted table could serve both, which is its one advantage.
2. **Channel guarantee of `walk`.** It must be real (trust-model.md). Guarantees may read prover
   data (`Clean/Circuit/Channel.lean:49`), so `v = Val_O d place`, with `Val_O` the `octF` level
   values of the extracted opening, is a candidate; the per-row step then uses `level_ok`
   (`WalkPaths.lean:106`). Prototype on depth 3 before the full layout.
3. Small: pull multiplicities must be 0 or 1 (`Channel.lean:41`), which rep/lone flags meet; position
   draws (`Fmt.drawPos`, `Fmt/Rules6.lean:112`; per tree `listOf (poss.map (· % 2^a))`,
   `Rules8.lean:417`) and leaf hashes are not done; 32 level components vs one VM table; check that
   opening bytes are never hashed in the key and leaf files either.
4. **Open design question for item 1**, to settle if a quick prototype fails (the math for R7.10
   itself is routine and the core lemma already checks). Question: "In CLean flat-AIR ensembles
   (OrderedChannel, Vm.lean), what is the cheapest sound pattern for a write-once memory keyed by
   (root, 2^d + place) with ~10^5 data-dependent keys, so that every pull of a key returns one
   value, with a non-True guarantee we can state against FlashProve's `addSeen`/`agree`?"

## 5. R7.14 in flat AIR: one grid per root (proposal)
Settled by the prototype (`FlashVerify/Merkle/Grid.lean`, `Proto.lean`): the `walk` guarantee is
`WalkOK`: *some* valuation V is consistent on the levels so far and gives the slots' leaves and
values. It is existential, so it is stated message by message, with no prover data. The given list
is then `(sibs a xs).map V` (`readOpeningW_of_walkOK`), and the circuit never orders given digests.

That suggests R7.14 needs **no memory and no Vm.lean**:
- **One grid per root, not per opening.** All openings that the schedule reads under one root (the
  same tree in several rounds, chains or files) put their draws into one sorted slot list; each slot
  carries its opening's tag. One valuation V then serves every opening of that root. Each opening's
  given list is `(sibs a xs_o).map V`, its root is `V 0 0`, and any vertex met by two openings has
  the one value V: `addSeen`/`agree` (`Fmt/Rules8.lean:372–381`) accept.
- **Per opening:** tagged slots ↔ that opening's draws (two-way membership) gives `listOf` by
  `listOf_eq_of_mem`. `PCons` on the union implies `PCons` on any subset of slots (a one-line
  lemma, not written), so `readOpeningW_of_walkOK` applies to each opening as it is.
- **Different root groups:** the verifier compares by root *bytes*. Constrain the roots of different
  groups to be pairwise distinct (one inverse per pair, a few dozen roots). An honest prover's
  distinct trees have distinct salted roots except with negligible chance, so completeness loses
  only that case.
- **Cost:** the same slots, regrouped, so rows are wider (about 3 × 73 slots for a tree read three
  times). The prototype's sibling search is N² per row; at that width, switch to the sorted-neighbour
  form (section 2).
- **Open:** confirm from the pinned schedule which openings share a root, and that the `Seen` record
  spans exactly one session (`readChain`'s `seen` argument, `Fmt/Rules8.lean:468`).

**Fable:** with this pattern, the memory question in section 4 is
moot unless the schedule shows roots shared in ways that are not static.

## 6. Which openings share a root, and the span of `Seen` (read-only check, 7 Nov 2026)
Pinned FlashProve `9e2bdd8f` (docs/step0-report.md). Paths relative to `upstream/FlashProve`.

**Short answer: on the path we must prove (`executableVerifier`), no opening shares a record with
another, and there is no `Seen` record at all.** R7.14 by one grid per root (section 5) is then not
needed for the main theorem; one grid per tree (per forest) is.
- `executableVerifier` reads *parsed* files, not bytes (`lean/AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean:14-16, 37-40`).
  The parsed form gives, per tree, the union of all leaves opened anywhere in the file, each once,
  sorted; the parser refuses a file whose two openings of one leaf differ in column or salt
  (`tools/parser/PARSED-FORM.md:97-111`).
- Merkle checking there is the compiled forest check: `Forest {depth, treeRoot, cs}`, leaf number
  `t * 2^depth + j`; `runForest` runs `Octopus.octC` over all checks of the forest and compares every
  node left after `depth` levels with the root of its tree (`lean/OnBytes/TypedOracleCompiler/Compile/Batch/Verifier.lean:402-436`);
  `Forest.split` cuts it into one forest per check when the wire flag says so (`:448-450`);
  `verifyBSX` at `.../Batch/LessWire.lean:204-221`. This is the same `octC`/`octF` that T1
  (`octF_of_cons`) speaks about, so the grid carries over: a forest is one grid whose top level holds
  several places (one per tree), i.e. `WalkOK` at level a with `v k = V 0 (ys k / 2^a)`.
- No cross-opening record on that path: "the compiled verifier walks each tree by itself"; "within
  the limits each tree is opened at most once"; the strict reader's record "can only add refusals",
  and the bridge needs only `rootsDiffer` (all roots a file sends differ)
  (`lean/OnBytes/TypedOracleCompiler/Run/PageIs.lean:122-137`).

**The strict byte reader (`Fmt.readChain`), for reference** (it is what `executableVerifier` is
proved against, not what it runs):
- The record is keyed by the root's 32 bytes, not by tree: `Seen` (`lean/Fmt/Rules8.lean:312`),
  `addSeen` compares `r == root` only (`:377-382`, guard comment `:384-386`); FORMAT.md R7.14
  (`docs/format/FORMAT.md:692-701`). So sharing is data-dependent: two trees with equal root bytes
  share a record (only on a hash collision).
- Which openings may repeat a root, by the schedule: a round's `opens : List (Shape × Src)`
  (`Rules8.lean:166-176`); `.own n` is the n-th root of the chain, `.given root start` a stored tree
  or one of an earlier chain (`:75-77`). In the toy plans every own tree is opened in exactly one round
  (`lean/Fmt/M1Plan.lean:148, 154, 297`; `lean/Fmt/M2Plan.lean:111, 317-318`). Across files: the
  anchor's tree is opened in the key file's shared chain and again in the link, the leaf table's in
  the link and again in the proof file's shared chain (`docs/format/FORMAT.md:821-824`).
- Span: `readChain`'s `seen` is "the vertices met under each root by earlier chains of the session"
  (`Rules8.lean:466-468`); `wholeChain` starts it empty, a session of one chain (`:497-500`, doc
  `:40-43`). Across chains it is threaded by `OnBytes/Chain/Session.lean` (`Session.start := ⟨[]⟩`
  `:42`, `InSession.run` `:125`, `readIn`/`acceptIn` hand `o.seen` on `:131-142`): one verdict. The
  page's session is all files of one verdict (`FORMAT.md:703-706`), but the programs check key, leaf
  and proof file in three processes and compare nothing across files (`FORMAT.md:3983-3987`).

**Consequence for the design.** Target `runForest` (one grid per forest, slots = the parsed leaf
union, top level = tree numbers) instead of `readOpeningW`; drop the shared-root grids; keep
`rootsDiffer` in mind only where the strict reader is the target. Not checked: the full-size count of
forests and leaves per tree in the pinned schedule (verifier-map.md says the public files fix them).

## 7. The forest target (7 Nov 2026)
- **Forest.lean** (pure and oracle level, generic hash): `walkOK_reindex` (the grid's guarantee at
  level d of a depth-A grid is a depth-d valuation, so the top level holds one place per tree),
  `forestBody_of_walkOK` (top values = the trees' roots ⇒ the pure body of `runForest` says yes with
  `need` sibling digests), `det_runForest'` (under fixed oracle functions g, `runForest` is that
  body; a copy of FlashProve's `Joined.det_runForest`, whose module is not built), and
  `runForest_of_walkOK`: `(runForest F s).det g = true`. `walkOK_map` carries the guarantee across a
  hash map φ.
- **ForestEns.lean** (circuit): the forest root row `froot` (T public roots; one-hot selector by its
  sum; `ForestG`), the ensemble `ensembleF` `[rootF, level d-1 … level 0, slot, vertex, bytes,
  byteXor]` for any N, a, d ≤ a, T, and **`soundnessF`**. Corollaries: `forestBody_of_forestG` (at
  `vh cfg`), and `runForest_of_forestG` given a map φ from byte digests to `Dig lam` that turns `vh
  cfg` into g's node hash. That bridge (bytes ↔ `typedOracleFamily`) is not stated anywhere in
  FlashProve (`Joined/WalkAt.lean`: "Nothing says how g comes from a hash on strings"); it is the
  next open link.
- Names: `toString_inj` (`Nat.repr` is injective, via `Nat.toDigits_eq_if`) keeps `walkN t` and
  `levelN t` apart; the order proof is `Proto.soundChannels_of_rank` with `rankF`.
- **Witness generation (not done).** The slot row's extra cells (difference bits, equality flag and
  inverse) are functions of the pulled message and fit the witness IR. The level rows do not: their
  parents `P` are BLAKE2b vertex hashes, which the IR cannot compute, and the children's values are
  not in the message that triggers the row when it is demanded from above. Plan: generate bottom-up
  (`trigger := .push` on `walk t`, so the row is built from the level below), take each parent from
  a prover hint table of vertex digests keyed by (level, place), and select the sibling as the
  *first* matching slot (`sel` must be one-hot: with two matching slots the inverse constraint
  `(place_j − sib) n = 1 − Σ sel` is unsatisfiable).

## 8. The φ bridge: the executable oracle's node hash (7 Nov 2026)
Paths relative to `upstream/FlashProve/lean`.

**How `executableVerifier` makes the typed oracles.**
- `executableVerifier … = verdictThe files Fmt.oracle … (rideThe files Fmt.oracle …)`
  (`AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean:40-44`). Down the steps, a run calls
  `fastFAt` / `stepsFAt` (`Johnson/Top/Fire/Code/Vals/FastFull.lean:252, 270`), which binds the typed oracle
  functions once, `F := W4M.famPrepQ pr bk O …` with `pr := PV.MFull.prepF …`. By
  `famBound_eq` (`:242`) that is `PV.MFull.famFQ … (prepF …)`, and `fast_is_verify`
  (`Johnson/PV/FastIsVerifyF.lean:97`) equates the run with `verifyV … .evaluate (hashOf O)`.
- `famFQ_reads` (`Johnson/PV/MFullQ.lean:62`): at `prepF`, this F is what the writing side
  `mF = toImplV (W4M.mAt …)` reads out of the hash function `gOf O`
  (`OnBytes/TypedOracleCompiler/Run/PageRunFast.lean:46`: `gOf O _ s = bytesToDig (O (toBytes s))`;
  `gOf Fmt.oracle = oBits`, `PageRunFastLaws.lean:37`). `mAt = mVOf (bothAt …) bk`
  (`Johnson/PV/MvAt.lean:137`), and `mVOf C bk` reads out `PageRun.famRun (fun _ => L) (cutAll C) bk`
  (`Johnson/PV/MvAny.lean:56-63`, `rfl`). So F is `famRun (cutAll C) bk oBits`, with
  `C = bothAt …`, whose page has the configuration digest c.
- **At a vertex query** the cut writes `(pNode cfg).put q` (`cutAll_node`,
  `Johnson/PV/WordAll.lean:36`), which on two 256-bit strings is the bits of
  `Fmt.oStr 0 166 0 0 cfg (bytes l ++ bytes r)` (`pNodeAt_put`, `pNodeAt_166`,
  `OnBytes/TypedOracleCompiler/Run/Node178.lean:67, 87`). `oBits` on these bits is `bytesToDig` of
  `Fmt.oracle` at that string (`oBits_bytes`, `Run/OracleBits.lean:119`; `plain_oStr`,
  `Run/ParserHashProofs.lean:43`). On the vertex call's domain `Fmt.oracle (oStr 0 166 …) =
  formatHash 166 0 0 cfg (l ++ r)` (`HO_oracle`, `Fmt/Rules23Laws.lean:411`; our `hDom_vertex`).
  That is our `vh cfg l r`. FlashProve states the same law per file: `nodeIs_proof_oBits`,
  `nodeIs_key_oBits` (`OnBytes/K/Arm/ProofTrees.lean:136`, `KeyTrees.lean:149`), and `nodeIs_HO`
  for `gJ` (`OnBytes/Maker/Page/Request.lean:56`). **Leaves**: `leafRow_proof_oBits`
  (`ProofTrees.lean:124`) gives the leaf hash as `Fmt.oracle` at the format's leaf call (164 own,
  174 stored) where the page's spelling of leaves writes. Our circuit takes leaf digests as public
  inputs, so it needs no leaf law yet.
- **No link is missing upstream** for the vertex hash: the equation holds at every input of 32
  bytes, with no premise but cfg's length.

**What was missing on our side, and the fix.** The law speaks of 32-byte inputs only. The grid's
guarantee `WalkOK (vh cfg)` is existential in a valuation V that may hold values of other lengths
off the paths, so it cannot be carried to 256-bit digests (a sibling value of another length hashes
differently from its digest). `GridRowT.lean` states the walk channel's guarantee at
`vhT cfg l r = vh cfg (digToBytes (bytesToDig l)) (digToBytes (bytesToDig r))`. The rows are the
same circuits, since every value they hash is 32 bytes (`vhT_eq`). Then `bytesToDig` carries
`vhT` to the node hash at every input (`vhT_hom`). `runForest_of_nodeLaw` needs only the node law.

**Proved (NodeLaw.lean).** `famRun_node` / `nodeLaw_cutAll`: the law at `famRun (cutAll C) bk oBits`
for every cut C (cfg := `C.P.cfg`); `Prep.nodeLaw_famPrepQ`: at `W4M.famPrepQ (prepAt …) bk
Fmt.oracle` for every letter (cfg := c), through `famPrepQ_reads` (`Johnson/PV/MvPrepQ.lean:58`);
`runForest_of_famRun`: `ensemble accepts ⇒ ForestGT ⇒ runForest … .det g = true` at any g with
`hg : g node = famRun (cutAll C) bk oBits node`.
**Closed (NodeLawExec.lean, once Johnson.PV.MFullQ was built).** `nodeLaw_famFQ`: the node law at
the full-size executable family `PV.MFull.famFQ … (prepF …)` at `Fmt.oracle` (cfg := c), through
`PV.MFull.famFQ_reads` (`Johnson/PV/MFullQ.lean:62`) and `nodeLaw_cutAll`; `runForest_famFQ`:
`ForestGT ⇒ runForest … .det (famFQ …) = true`; **`soundness_runForest_famFQ`**: the forest ensemble
with witness generation (`ForestGen.ensembleFTG`) accepts ⇒ every executable forest that matches
the public opening (depth, roots, leaf numbers, leaf hashes) is accepted by `runForest` at the
executable family. No hypothesis on the hash.

## 9. Witness generation for the forest ensemble (7 Nov 2026)
`FlashVerify/Merkle/ForestGen.lean`; export `lake exe export_forest` (`ExportForest.lean`:
N = 2, a = 3, d = 3, T = 1, Goldilocks); Rust harness `forest/rust`.
- **Constraint change: an enable bit `on` per walk row** (level, slot, root rows: walk/open pulls
  and pushes with multiplicity `on`; `on (on - 1) = 0`; a level row's first slot is "first" only
  where `on = 1`, so a disabled row's first slot is a copy and pulls no vertex hash). Why: the
  generator pads every demand table to a power of two of at least the prover's minimum height
  (4) with one constant row, and GridRowT's rows pull and push unconditionally, so a padding row
  would leave unbalanced walk messages and a vertex pull of zeros. Re-proved: `rowG`, `slotG`,
  `frootG` (where `on = 1` they reduce to GridRowT's rows: `stepInG_on`, then `rowSoundT`,
  `slotSound`, `frootSoundT`) and the ensemble `soundnessFTG` with the same spec `ForestGT`, so
  `GridRowT.runForest_of_nodeLaw` applies unchanged. The step sub-circuit is GridRow's `step`.
- **Programs** (top-down, as the verifier's pull of `openT` starts the reaction; section 7's
  bottom-up plan has no start, since nothing pulls `walk 0` first): the root row from the public
  opening (each slot's tree by its top bits, its root by `listGet`); the level row t, demanded by
  the pull of `walk (t + 1)`, from that message and the prover hint table `walk` (row `t·N + k`:
  slot k's value at level t, then its sibling's value); flags and inverses from the places; `sel`
  = the first slot at the sibling's place (one-hot, which the inverse constraint needs); `n =
  (1 − Σ sel)/(place_j − sib_k)`; children by the low bit. The slot row's difference bits from the
  positions. Paddings `padL`, `padS`, `padR` (disabled rows that meet the constraints).
- Hints are keyed by (level, slot), not (level, place): one row per slot and level, no sparse table.
- **Status (7 Nov):** the Lean side is proved (`ForestGen.rowG`, `slotG`, `frootG`,
  `soundnessFTG`). **Tested** (`forest/rust`, logs in `forest/results/`): the real cfg and 8 real
  fixture digests as the leaves of a depth-3 test tree (not an opening of the stored full-size
  proof), openings at positions 2 and 5. Honest proof accepted (prove 27 s, verify 13 s, proof
  37.2 MB, because this ensemble still uses the wide vertex row of 14,113 columns; the narrow
  vertex chip would shrink it). Rejected by the verifier after a proof was produced: a tampered
  level-row cell (LogUp sum) and a proof made for a wrong root (LogUp sum). A wrong root against an
  honest proof is rejected at proof of work (binding only). Harness fix: its own vertex hash used
  `Blake2bMac` with an empty key, which is not FlashProve's unkeyed salted BLAKE2b; now
  `Blake2bVarCore::new_with_params(salt, persona, 0, 32)` (103 of 103 fixture vertices match,
  `examples/vtest.rs`).

## 10. The leaf law at the executable family, and what step 4 needs (7 Nov 2026)
**Proved (`FlashVerify/Merkle/LeafLawExec.lean`).**
- `leafLaw_famFQ_own`: at `famFQ … (prepF …)` (by `famFQ_reads`; the page's leaf code is
  `leavesJ L0 (8·salt) c id`, `Johnson/PV/MvAt.lean:113`), a leaf query whose body is
  `spell2 164 (leafPlace …, 2^a + x, colBytes col ++ fill)` and whose salt is `leafSalt start sl` is
  answered with `bytesToDig (Merkle.leafHash (Fmt.HO Fmt.oracle) sh start x (col, sl))`. The steps
  are `leavesJ_own` (`leafCode_at`, OnBytes/TypedOracleCompiler/Run/RowsE3.lean:87) and `famRun_leaf`.
- `runForest_famFQ_leaves`: `runForest_famFQ` with the leaf premise replaced by `SpellsLeaf`: each
  check's leaf query spells a leaf of an own tree whose leaf hash is the slot's public digest.
- `spellsLeaf_of_circuit`: that digest may be `Leaf.circuit`'s output (via `Leaf.spec_oracle`), when
  the query spells the circuit's own column, salt, start and index.
- Not covered: the leaves of stored tables (number 174, start cfg; `leafRow_proof_oBits` covers
  both, but our `leavesJ_own` uses `leafOK2_own`, the 164 case).

**Step 4a: the parsed-forest match.** For each forest `Fo` that `forestsOfX`
(OnBytes/TypedOracleCompiler/Compile/Batch/LessWire.lean:195) builds from the parsed proof, we need:
1. `Fo.depth = d`, and `Fo.treeRoot t` = the digest of the t-th public root. The roots come from the
   chain's transcript (`rts`), so this means the grid's public roots are the chain's.
2. `Fo.idx` strictly increasing and exactly the slots' positions. Within a tree this is the parsed
   form's order (each leaf once, increasing: tools/parser/PARSED-FORM.md:107-110). Across trees it
   needs `cs` ordered by tree number.
3. `SpellsLeaf` for each check, i.e. the wire's leaf body of an own tree's symbol is
   `spell2 164 (leafPlace tree W (sB/8), 2^a + x, colBytes col ++ fill)` and its salt is
   `leafSalt run salt` with the chain's run value. Upstream states this shape as a hypothesis
   (`ownLeaf_armD`'s `hsel`, OnBytes/TypedOracleCompiler/Run/ArmLaws.lean). It has to be shown for
   the executable's `embS` and the parsed openings (column, salt).

**Step 4b: the `forestsOf` link.** `afterBOX`/`afterFX` call `runForests Fs (readsF Fs)`. The
sibling digests are not chosen: they are **read off the proof's paths** (`Forest.reads`).
`runForest_*` gives `∃ s`. To close the link, the grid's free sibling values (the level rows'
`s k` where no slot holds the sibling) must equal the parsed paths' digests at `sibs d idx`. Either
the circuit takes `Fo.reads` as private input and constrains σ to it (one equality per lone slot
and level), or a lemma derives σ = reads from the binding of the root, which needs collision
resistance and so is no Lean theorem. Then
`det_runForests` (OnBytes/TypedOracleCompiler/Joined/WalkAt.lean:92; our `det_runForest'`) turns
`runForest F F.reads = true` per forest into the verifier's `runForests` yes. The remaining
`afterBOX` tests (`flatF Fs` count and `wellFormed`, `depth ≤ maxDepth`, LessWire.lean:196-198) are
checks on the parsed form's shape.
