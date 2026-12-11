#!/bin/bash
# Honest run and seam negatives for the K4 PSC-round chunk (K4-C, Lane.Layers.K4C). From the repo root, after
#   K4_EXPORT=1 lake env lean slice-k4/k4_fixture.lean      # fixtures/k4/input.json, slice-k4/out/k4.rs
#   cargo build --release --manifest-path slice-k4/rust/Cargo.toml
# usage: slice-k4/run_all.sh [INPUT_JSON] [TAG]
# Components: 0 chain:k4:entry, 1 chain:k4:step, 2 chain:k4:exit, 3 round:PSC round, 4 blake2b_f, 5 xor64,
# 6 blake2b_g, 7 byte_xor, 8 bytes (read the order off the harness's "components" field).
# Public cells (nP = nO = 1): commitment 0..31, prompt 32, output 33, digIn 34..65, digOut 66..97.
# Step row (1): en 0, k 1, cut cells 2..168 (rho 2..9, claim 10..12, zs 13..90, rs 91..168), hints:
# msg words 169..180, nonce 181..182, next rho 183..190, drawn element 191..193 (StepIn order).
# Entry/exit rows (0/2): en 0, cut cells 1..167. Round-fact row (3): r 0, rho 1..8, msg 9..20, nonce 21..22.
set -u
B=${K4_BIN:-slice-k4/rust/target/release/k4-chunk}
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=${1:-fixtures/k4/input.json}; TAG=${2:-run0}; R=slice-k4/results
OFF=34
mkdir -p "$R"
run() {
  name=$1; inp=$2; shift 2
  /usr/bin/time $TFLAG "$B" "$inp" "$@" > "$R/k4-$TAG-$name.json" 2> "$R/k4-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/k4-$TAG-$name.json")"
}
run honest "$IN"
run stats "$IN" --stats
# state: cut digests (public, both sides) and the cut cells of the entry/exit rows
run prove-wrong-digin "$IN" --prove-wrong-pub=$OFF
run wrong-digin "$IN" --wrong-pub=$OFF
run prove-wrong-digout "$IN" --prove-wrong-pub=$((OFF + 32))
run wrong-digout "$IN" --wrong-pub=$((OFF + 32))
run tamper-entry-rho "$IN" --tamper=0,0,1
run tamper-exit-claim "$IN" --tamper=2,0,9
# step row: counter, claim, point, challenge, message word, next chain value, drawn element
run tamper-step-k "$IN" --tamper=1,0,1
run tamper-step-claim "$IN" --tamper=1,0,10
run tamper-step-z "$IN" --tamper=1,0,13
run tamper-step-r "$IN" --tamper=1,0,91
run tamper-step-msg "$IN" --tamper=1,0,169
run tamper-step-next "$IN" --tamper=1,0,183
run tamper-step-drawn "$IN" --tamper=1,0,191
# many-row chain: skip a step (row 1 off), repeat a step (row 1 := row 0)
run skip-step "$IN" --set=1,1,0,0
run repeat-step "$IN" --copy-row=1,0,1
# round fact: the round row's chain value and message word
run tamper-round-rho "$IN" --tamper=3,0,1
run tamper-round-msg "$IN" --tamper=3,0,9
