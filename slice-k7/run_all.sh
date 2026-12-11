#!/bin/bash
# Honest run and seam negatives for the K7 chunk ensemble. From the repo root, after
#   cargo build --release --manifest-path slice-k7/rust/Cargo.toml
# usage: slice-k7/run_all.sh INPUT_JSON NP NO TAG
# Public cells: commitment 0..31, prompt 32.., output 32+NP.., digIn at OFF = 32+NP+NO, digOut at OFF+32.
# K7-1 VM-chain ensemble (Lane.Head.K7Chunk.ensemble), components in order:
#   0 entry row: en, then the cut cells x0 at 1: ent 1, rp 2, e 3..5, rho 6..13 (and the cut digest);
#   1 step row:  en 0, k 1, x at 2 (ent 2, rp 3, e 4..6, rho 7..14), msg 15..20, nonce 21..22, nxt 23..30;
#   2 exit row:  en 0, x at 1 (ent 1, rp 2, e 3..5, rho 6..13); its end message carries (0, rp, e, 0);
#   3 round row: rho 0..7, msg 8..13, nonce 14..15, mult 16; 4 blake2b_f, ...
# Each run writes results/k7-TAG-NAME.json (+ .log with /usr/bin/time -v). Exit 0 = expected outcome.
set -u
B=${K7_BIN:-slice-k7/rust/target/release/k7-chunk}
# GNU time (-v) on Linux, BSD time (-l) on macOS
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=$1; NP=$2; NO=$3; TAG=$4; R=slice-k7/results
OFF=$((32 + NP + NO))
run() {
  name=$1; shift
  /usr/bin/time $TFLAG "$B" "$IN" "$@" > "$R/k7-$TAG-$name.json" 2> "$R/k7-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/k7-$TAG-$name.json")"
}
run honest
run stats --stats
# message seam: the step row's REPLY words, and the round row's
run tamper-chunk-msg --tamper=1,0,15
run tamper-round-msg --tamper=3,0,8
# chain seam: the chain value into the round, on both sides; the next chain value
run tamper-chunk-rho --tamper=1,0,7
run tamper-round-rho --tamper=3,0,0
run tamper-chunk-nxt --tamper=1,0,23
# VM chain seam: the step counter; the cut cells on the entry and the exit rows
run tamper-step-k --tamper=1,0,1
run tamper-chunk-ent --tamper=0,0,1
run tamper-exit-rho --tamper=2,0,6
run tamper-exit-reply --tamper=2,0,3
# state seam: the public cut digests
run prove-wrong-digin --prove-wrong-pub=$OFF
run prove-wrong-digout --prove-wrong-pub=$((OFF + 32))
run wrong-digin --wrong-pub=$OFF
# public output seam (K7-1b): the last output token, which the end message binds the reply to
run prove-wrong-output --prove-wrong-pub=$((32 + NP + NO - 1))
# inside the hash chip
run tamper-f --tamper=4,0,432
