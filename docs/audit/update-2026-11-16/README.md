# Update 1 of the step-4.6 progress audit (16 Nov 2026, measured ~07:00 CET)

Compared: baseline `main@e9b3b19c` (14 Nov 23:21) vs `main@6865ab4c` (16 Nov 02:58). No session was running at measurement time.
Headline 26.2% -> 29.3% (+3.1). Effort-weighted ladder 28.4 -> 30.5; effort view 24.0 -> 28.1; equal rungs 33.1 -> 35.0; pace 20.7 -> 23.0.

## Files
- `score2.py` — old and new rung scores per kind, with a one-line reason per changed kind; all views and lane figures.
- `counters-2026-11-16.txt` — output of `../baseline-2026-11-15/counters.sh main`.
- `report_template.html`, `ladder_rows.html`, `gen.py` — how the published page was built.
- `../baseline-2026-11-15/report-as-published-15-nov.html` — the page as it was before this update.

## Rubric extension made in this update (keep for later updates)
Rung 5: a `JoinB.Duty` on main stated against the shared boundary (`L_c` / `Q`) with open hypotheses and no consumer = 0.40;
0.30 if the circuit soundness under it is only assumed; scale by the share of the kind's blocks/instances it covers
(K9 shut = 1 of 3 sub-blocks -> 0.10; K12 proof_1_2 of 9 instances -> 0.16, same 0.4 scaling as at baseline).

## Scope line held fixed
Six lanes, 15 kinds + two shared packages. NOT counted: Front run stack, Composition, Front 4.4, and the `arm_lemma`
work the Lookup seat was given by ruling 253 (step 4.7 scope).

## Refs at this update (the next update's "old")
main 6865ab4c · lane/lookup 6a3567b4 · lane/head ca6dd2c8 · lane/batch 9bfda205 · prox8 9c9db746 ·
held, unlanded: lookup/arm-speaks 083bc3df · claude/k3-layframe 5b5ace0d · enc/k2-firstrelh d31180f3 (remote) ·
prox8-e0 ad53aa5e · prox8-shb2 7d1ceb1c · prox8-rows 7c2149f7 · composition wrapf c89e083e

## Premise rows used for rung 4 (rows / credit), old -> new
K1 13/1.5 -> 14/1.5 · K2 17/2 -> 24/2.95 · K3 15/2.5 -> 19/3.5 · K8 12/1 -> 13/1 · K4 14/3 -> 14/3 · K5 11/1.75 -> 16/4.25 ·
K6 17/4 -> 22/4.5 · K7 6/1.5 -> 6/1.5 · K11 6/2 -> 12/4.5 · K9 8/0.4 -> 12/1.15 · K10 16/1.5 -> 24.5/4.5 · K13 5/0.5 -> 5/0.5 ·
K12 25/3.5 -> 37/7.75. Totals about 180 -> 230 rows.

## Effort view inputs (lane-days spent; left low/mid/high), new
Encoding 10; 16/21.5/29 · Lookup 6.25; 12/16/21 · Layers 5.25; 9/12/16 · Head 5.25; 7/9/12 · Batch 4.85; 14/18/24 · Proximity 6.55; 16/21/27.

## Amendment after review (16 Nov, wiring session's three points, all verified in git)
- Landed lines e9b3b19c..6865ab4c: FlashVerify 42,934 insertions; FlashVerify/Lane 21,921; outside lanes 21,013
  (Contract 5,957; Arm 5,433; Axioms 3,371 of which Axioms/Lane 2,179; Front 3,146; Serial 2,700; Pilot 400).
- Lane/Prox: 46 of 47 files added on main already existed on prox/k12c-land@bdb68beb (7,925 lines now); branch held 62,802
  lines at baseline vs 54,621 on main. So ~8,000 of the ~21,000 net lane lines were landed, ~13,000 newly written.
- Rung 5 with the baseline 0.25 rule kept (K5 .25, K9 .083, K10 .25, K12 .10): rung 5 7.0 -> 9.0 (not 11.2);
  effort-weighted ladder 28.36 -> 30.11 (+1.75, not +2.15); headline 26.2 -> 29.1 (+2.9, not +3.1).
