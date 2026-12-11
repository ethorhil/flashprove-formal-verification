# FlashProve verifier: status at the pause (15 Nov 2026)

## 1. The goal, in one paragraph

FlashProve produces a *proof* that an AI model really produced a given answer to a given prompt.
That proof is large, and Ethereum cannot check it directly. We are building a **checker program
("verifier circuit")** whose correct run can be compressed into a tiny certificate that Ethereum
can check cheaply (about 250–300k gas per check).

What makes this project different: we do not ask anyone to trust that the checker was coded
correctly. We write it in **Lean**, a tool that checks mathematical proofs by machine, and we
prove one headline theorem:

> *If our checker accepts, then FlashProve's own official reference checker would also have accepted.*

So the trust rests on a machine-checked proof, not on a code review.

## 2. The work, in six big steps

| step | what it is | status |
|---|---|---|
| 0 | Pin down exactly which FlashProve version and which real example we target | **done** (6 Nov) |
| 1 | Three "could this kill the project?" tests: tools work together, cost per proof, Ethereum path | **done** (6 Nov). Proving time for the main hashing work measured; Ethereum path tested in a simulator only |
| 2 | Map the official checker and build one small piece end to end as a trial | **mostly done** |
| 3 | Basic building blocks, each with its own proof (the hash function, field arithmetic, random challenges) | **done** for everything needed so far |
| **4** | **Assemble the full checker from those blocks and prove the headline theorem** | **in progress. This is where the effort goes** |
| 5 | First real end-to-end run: real proof, compressed, checked as Ethereum would check it | not started |
| 6 | Cost tuning at full size | not started |

Step 4 has its own sub-steps:

- **4.0–4.5 (done):** agree on the "contract" (the exact theorem and how the pieces must fit
  together), and run a pilot on two contrasting pieces to measure effort.
- **4.6 (in progress, about 45%):** build and prove all the pieces in **six parallel lanes**. See below.
- **4.7 (not started):** plug the lanes' pieces together into the three main parts of the checker.
- **4.8 (not started):** prove the single headline theorem from those parts.

## 3. How the work is split: six lanes

The official checker runs through about 15 kinds of checks, in a fixed order. We grouped them into
six lanes by topic, each owned by one agent session (with a lead and an integrator above them):

| lane | what its part of the checker does, in plain words |
|---|---|
| **Encoding** | Reads and decodes the proof file and the data formats; owns pieces several lanes share |
| **Lookup and range** | Checks that values come from allowed tables and lie in allowed ranges. By far the largest by volume (about 90% of the checker's repeated steps) |
| **Layers** | Checks the model's internal computation layer by layer, including attention |
| **Head and reply** | Checks the final step: the model's output and the chosen next token |
| **Batch and close** | Combines many small claims into one and closes the books on all claims |
| **Proximity and link** | Checks that the committed data is consistent (the "proximity" tests) and that the data trees link up correctly |

Every lane has two layers of work:

1. **Lemma work.** Prove each small check correct on its own. This is largely finished
   everywhere: about 90% of the planned task cards.
2. **Chunk work.** Package the checks into exportable pieces of the real checker ("chunks") and
   **connect** every assumption a piece makes to the proof that justifies it. **Almost all the
   remaining work is here**, and it is the slower part.

## 4. Where each lane stands (14 Nov evening, the last snapshot)

| lane | realistic progress | in one line |
|---|---|---|
| Layers | **~70%** | Most advanced; remaining work is connecting assumptions to their proofs |
| Encoding | **~65%** | Large volume landed; one known gap ruled (a missing "value is below the prime" check), fix not started |
| Head and reply | **~50%** | Good progress; one piece turned out to assume what it was meant to establish |
| Lookup and range | **~40%** | First chunk exported; its link to the program side still needs one missing piece built |
| Batch and close | **~25%** | Groundwork done; chunk work is early |
| Proximity and link | **~20%** | Many building steps exist, but chunk landing is blocked on shared files and two items were reopened |
| **Lanes overall** | **~45%** (range 40–55%) | |

These are judgement figures, anchored on how many chunk-work milestones each lane has met. Our
confidence that the overall number sits in its range is about 60%, and the risk is that it is lower.

## 5. What to know about the pace

- **14 Nov was a "quality day", not a progress day.** Lots of work merged, but no chunk milestone was
  crossed. The day went into tightening rules after we found that several things counted as "done"
  were proved but **not actually connected** to the final theorem. That correction lowered some
  counts, for example Layers went from 7 "closed" items to 3. Painful, but it makes the figures honest.
- **The bottleneck is wiring, not proving.** The hard individual proofs mostly exist. What remains is
  making sure every assumption is backed by a proof that the headline theorem actually uses.
- **Open cross-lane items** are tracked in one register (`docs/obligations.md`), each with an owner
  and a state. A few items still have no owner. The most important is a statement three lanes
  depend on.

## 6. What remains after the lanes

1. Finish the chunk work in all six lanes (4.6). The slowest lanes, Proximity and Batch, set the pace.
2. Plug everything together (4.7) and prove the headline theorem (4.8).
3. First real end-to-end run on Ethereum's terms (step 5), then cost tuning (step 6).

The 8 Nov estimate for 4.6 was 7–10 weeks of calendar time, starting about 9 Nov. At about 45% after
roughly one week, the lanes are **ahead of that estimate on paper**. The remaining work is the harder
kind, though, so treat that lead with caution. Steps 4.7 and 4.8 come after 4.6 and are still
estimated with low confidence.
