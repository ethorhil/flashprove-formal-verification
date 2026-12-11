#!/bin/bash
# Honest run and seam negatives for the counter chunk (G2 worked example, Pilot.ChunkVmEx), any ChunkVm
# kind's harness can copy this. From the repo root, after
#   lake env lean tools/cnt_fixture.lean                       # fixtures/cnt/input.json, slice-cnt/out/cnt.rs
#   CNT_EXTRA=1 lake env lean tools/cnt_fixture.lean           # fixtures/cnt/input-over1.json
#   cargo build --release --manifest-path slice-cnt/rust/Cargo.toml
# usage: slice-cnt/run_all.sh [INPUT_JSON] [NP] [NO] [TAG]
# Components: 0 cnt:entry, 1 cnt:step, 2 cnt:exit, 3 blake2b_f, 4 xor64, 5 blake2b_g, 6 byte_xor, 7 bytes.
# Public cells: commitment 0..31, prompt 32.., output 32+NP.., digIn at OFF = 32+NP+NO, digOut at OFF+32.
# Entry row (0): en 0, cut cells v 1, z 2, ..., digest bytes 45..76 (pulled with tag 0 from the verifier).
# Step row (1): en 0, k 1, v 2, z 3, inverses 4..6, range bits 7..38 (row r = step k = r + 1).
# Exit row (2): en 0, cut cells v 1, z 2, ..., digest bytes 45..76 (pushed with tag n + 2).
# Each run writes results/cnt-TAG-NAME.json (+ .log with /usr/bin/time). Exit 0 = expected outcome.
set -u
B=${CNT_BIN:-slice-cnt/rust/target/release/cnt-chunk}
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=${1:-fixtures/cnt/input.json}; NP=${2:-1}; NO=${3:-1}; TAG=${4:-n4}; R=slice-cnt/results
OFF=$((32 + NP + NO))
mkdir -p "$R"
run() {
  name=$1; inp=$2; shift 2
  /usr/bin/time $TFLAG "$B" "$inp" "$@" > "$R/cnt-$TAG-$name.json" 2> "$R/cnt-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/cnt-$TAG-$name.json")"
}
run honest "$IN"
run stats "$IN" --stats
# cut digest in: the public digIn (prover side, verifier side), the entry row's digest byte
run prove-wrong-digin "$IN" --prove-wrong-pub=$OFF
run wrong-digin "$IN" --wrong-pub=$OFF
run tamper-entry-dig "$IN" --tamper=0,0,45
run tamper-entry-v "$IN" --tamper=0,0,1
# cut digest out: the public digOut (both sides), the exit row's digest byte and cut value
run prove-wrong-digout "$IN" --prove-wrong-pub=$((OFF + 32))
run wrong-digout "$IN" --wrong-pub=$((OFF + 32))
run tamper-exit-dig "$IN" --tamper=2,0,45
run tamper-exit-v "$IN" --tamper=2,0,1
# step value: raw (+1, bits stale) and consistent (bits recomputed, only the chain catches it)
run tamper-step-v "$IN" --tamper=1,0,2
run step-value "$IN" --step-value=1,100
run tamper-step-k "$IN" --tamper=1,0,1
# many-row chain: skip a step (row 1 off), repeat a step (row 1 := row 0)
run skip-step "$IN" --set=1,1,0,0
run repeat-step "$IN" --copy-row=1,0,1
# over the chunk cap: one more step row (k = n + 1); and a fixture whose digOut is for n + 1 steps
run extra-step "$IN" --extra-step
OVER=$(dirname "$IN")/input-over1.json
# expected: exit 2, "witness generation failed: unhandled channel imbalance on: cnt" (no proof can be made)
[ -f "$OVER" ] && run over-cap-fixture "$OVER"
# inside the hash chip
run tamper-f "$IN" --tamper=3,0,432
