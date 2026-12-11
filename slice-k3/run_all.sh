#!/bin/bash
# Honest run and seam negatives for the K3 chunk ensemble (Pilot.K3Ensemble, nP = nO = 1, t = 0).
# From the repo root, after
#   lake env lean --tstack=262144 tools/k3_fixture.lean   # fixtures/k3/input.json
#   lake env lean --tstack=262144 tools/k3_export.lean    # slice-k3/out/k3.rs
#   cargo build --release --manifest-path slice-k3/rust/Cargo.toml
# usage: slice-k3/run_all.sh [INPUT_JSON] [TAG]
#
# Components (generated order): 0 k3chunk, 1 round:PSC epsilon, 2 round:PSC Y, 3 round:PSC values,
# 4 log:0:89 (the log table, LogTable.row), 5 blake2b_f, 6 blake2b_g, 7 xor64, 8 bytes, 9 byte_xor.
# Public cells (98): pub 0..33 (commitment 0..31, prompt 32, output 33), digIn 34..65, digOut 66..97.
# Chunk row (component 0): INPUT_WIDTH 173 = the In cells, then 1250 local cells (width 1423):
#   pub 0..33; x 34..75 (next 34, claim 35, eps 38, last 41, rho 44..51, r 52, fac 53, dig 56..63,
#   cnt 64, tail 65..74, tlen 75); m0 76 (6), mY 82 (18), mV 100 (18); n0 118, nY 120, nV 122;
#   rho1 124 (8), rho2 132, rho3 140; eps 148 (3), beta 151 (3); lo 154 (the claimed log update:
#   dig 154..161, tl 162..171); mult 172. The row pulls the log update (prev = x.dig, tail, the 89
#   event cells; out = lo) from the log table instead of computing it.
# Log row (component 4): INPUT_WIDTH 108 = prev 0..7, tail 8..17, ev 18..106, mult 107; event cell
#   12 (the first write's end value v0.c0) is column 30.
# Round rows (components 1..3, RoundFactD.RowIn n): r 0, rho 1..8, msg 9.., nonce, mult.
# Each run writes results/k3-TAG-NAME.json (+ .log with /usr/bin/time). Exit 0 = expected outcome.
set -u
B=${K3_BIN:-slice-k3/rust/target/release/k3-chunk}
# GNU time (-v) on Linux, BSD time (-l) on macOS
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=${1:-fixtures/k3/input.json}; TAG=${2:-stored}; R=slice-k3/results
mkdir -p "$R"
run() {
  name=$1; shift
  /usr/bin/time $TFLAG "$B" "$IN" "$@" > "$R/k3-$TAG-$name.json" 2> "$R/k3-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/k3-$TAG-$name.json")"
}
run honest
run stats --stats
# message seam: the chunk row's PSC Y words, and the PSC Y round row's
run tamper-chunk-msg --tamper=0,0,82
run tamper-round-msg --tamper=2,0,9
# chain seam: the chain value into the first round (chunk side, round side), between rounds 2 and 3
run tamper-chunk-rho --tamper=0,0,44
run tamper-round-rho --tamper=1,0,1
run tamper-chunk-rho2 --tamper=0,0,132
# draw seam: the chunk row's eps and beta cells
run tamper-chunk-eps --tamper=0,0,148
run tamper-chunk-beta --tamper=0,0,151
# state seam: the cut cells (factor, log digest in) and the public cut digests
run tamper-chunk-fac --tamper=0,0,53
run tamper-chunk-dig --tamper=0,0,56
run prove-wrong-digin --prove-wrong-pub=34
run prove-wrong-digout --prove-wrong-pub=66
run wrong-digin --wrong-pub=34
# log seam: the chunk row's claimed new log digest, and an event cell in the log table's row
run tamper-log-dig --tamper=0,0,154
run tamper-log-event --tamper=4,0,30
# inside the hash chip
run tamper-f --tamper=5,0,432
