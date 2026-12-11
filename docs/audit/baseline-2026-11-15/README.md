# Baseline for the step-4.6 progress audit (state at the pause, 15 Nov 2026 morning)

Report: `../step46-progress-audit-2026-11-15.html`.
Headline at baseline: **26%** (range 21–33). Effort-weighted ladder 28.4%, effort view 24.0%, equal rungs 33.1%, pace 20.7%.

## Refs the baseline was measured at
main e9b3b19c · integ/next acabe9cd · lane/enc-k12 f9145652 · lane/enc-sw eb76c94f · lane/lookup 3e9a126c ·
lane/layers c28d8e69 · lane/head 1c95aedd · lane/batch 6e9f4069 · lane/prox 44e33a32 · lane/prox-6 5c8230fe ·
lane/front44 14ef7473 · lane/arm-ties 9e1018f4 · prox/k12c-land bdb68beb · draft/batch-duty 20d4d75e ·
claude/recursing-wu-9e9777 10aef08c · export-cut-353 05757f1b

## Files here
- `score.py` — the rung scores per kind and all weightings. Edit only the scores that changed, rerun, diff.
- `counters.sh <ref>` — mechanical counters (read-only). `counters-baseline.txt` is its output at e9b3b19c.
  (`theChunks_defined=2` at baseline counts the generic `mainB` lemmas in `Contract/LaneBnd.lean`, not a
  stated final theorem; `theChunks` itself is undefined.)

## Rung rubric (keep identical for every update)
1. Rule proofs: share of the kind's variants/parts with a "rows ⇒ upstream decision" lemma.
2. Piece built: 1.0 = concrete chunk covering the whole check with a soundness theorem; ~0.5 = partial content
   or abstract placeholder parameters; 0 = no chunk kind.
3. Coverage: share of the kind's places/shapes with an instantiated chunk theorem.
4. Assumptions: (closed and wired + 0.5 × proved-not-wired) / all premise rows listed for the kind.
5. Join: 1.0 only for an unconditional `JoinB.Duty` over `L_c` on main; 0.25 for a draft/branch duty with open
   hypotheses (scaled by instance coverage).
6. Export and run: exported 0.4 + honest run accepted 0.3 + negatives rejected 0.3, averaged over the pieces.
Kind weights: 8 Nov plan hours. Rung weights (effort): 12/18/10/30/18/12.

## Premise rows counted at baseline (approximate, from the eight lane audits)
K1 13 · K2 17 · switch parts 14 · Lookup (K3, K8, p9) 27 · Layers 22 · Head 33 · Batch 30 · Proximity 27.
About 170 distinct after removing cross-lane duplicates. Closed and wired: fewer than 10. Proved, not wired: ~40.

## Effort view at baseline (lane-days spent / estimated left)
Encoding 9 / 20 · Lookup 4.75 / 17 · Layers 4.25 / 13 · Head 4.25 / 10 · Batch 4.25 / 20 · Proximity 5.75 / 22.

## Update procedure
1. `counters.sh main` and diff against `counters-baseline.txt`.
2. `git diff --stat <baseline-sha>..<tip> -- FlashVerify` per ref above, plus any new branches.
3. For each kind touched: re-read what changed (theorem, consumer, ref), move only the rung scores the change
   earns under the rubric, note any NEW premise rows (they lower rung 4's ratio).
4. Rerun `score.py`; report old → new per view, per lane, per rung, and list what moved each number.
5. Report scope added today separately from work done today.
