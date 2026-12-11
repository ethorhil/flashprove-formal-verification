#!/bin/bash
# Honest run and single-cell negatives for a K2 position chunk (K2-C export: Lane.Enc.K2Chunk
# ensemble at LeafG.none, proof:c1:l1:p1, capCuts at cap 110). From the repo root, after
#   lake env lean tools/k2_fixture.lean                                   # fixtures/k2/input.json
#   K2_CHUNK=<i> lake env lean --tstack=262144 tools/k2_export.lean       # out/k2-<i>.rs, input
#   cp slice-k2/out/k2-<i>.rs slice-k2/out/k2.rs
#   cargo build --release --manifest-path slice-k2/rust/Cargo.toml        # generated crate at opt-level 0
# usage: slice-k2/run_all.sh <i>
#
# Components (generated order, see the stats run): 0 chain:k2a:entry, 1 chain:k2a:step,
# 2 chain:k2a:exit, 3 blake2b_f, 4 xor64, 5 blake2b_g, 6 byte_xor, 7 bytes.
# Public cells (98): pub 0..33, digIn 34..65, digOut 66..97.
# Step row (component 1): en 0, k 1, cut x 2..98 (tag 2, recH 3..34, logH 35..66, frH 67..98),
#   hint: position cells c 99..417 (group 1: position 99, words as (lo, hi) limbs 100..347; group 2
#   348..354; group 3 355..417), roots R 418..513.
# Entry / exit rows (components 0 / 2): en 0, cut 1..97 (tag 1, recH 2..33, logH 34..65, frH 66..97).
# Each run writes results/k2-c<i>-NAME.json (+ .log). Exit 0 = expected outcome.
set -u
I=${1:-1}
B=${K2_BIN:-slice-k2/rust/target/release/k2-chunk}
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
T=${K2_TAG:-}
IN=slice-k2/out/k2-input-$T$I.json; R=slice-k2/results
mkdir -p "$R"
run() {
  name=$1; shift
  /usr/bin/time $TFLAG "$B" "$IN" "$@" > "$R/k2-${T}c$I-$name.json" 2> "$R/k2-${T}c$I-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/k2-${T}c$I-$name.json")"
}
run honest
run stats --stats
[ -n "${ONLY_HONEST:-}" ] && exit 0
# record handle: carried by the step (row 0 and a middle row), and at the exit cut
run tamper-step-rec --tamper=1,0,3
run tamper-step-rec-mid --tamper=1,3,3
run tamper-exit-rec --tamper=2,0,2
# forest-roots handle frH: on the step (Gr(R) = frH), and at the entry cut
run tamper-step-frh --tamper=1,0,67
run tamper-entry-frh --tamper=0,0,66
# a root byte of the hint (Gr's input)
run tamper-step-root --tamper=1,0,418
run tamper-step-root-mid --tamper=1,3,513
# a logged column word (low limb of group 1's first word; group 3's last limb) and a position cell
run tamper-step-word --tamper=1,0,100
run tamper-step-word3 --tamper=1,3,417
run tamper-step-pos --tamper=1,0,99
# the column log: a byte of the log the step reads, and the exit cut's log
run tamper-step-log --tamper=1,0,35
run tamper-exit-log --tamper=2,0,34
# stage tag, counter, enable flag
run tamper-step-tag --tamper=1,0,2
run tamper-step-k --tamper=1,0,1
run tamper-step-en --tamper=1,0,0
# public cut digests
run prove-wrong-digin --prove-wrong-pub=34
run prove-wrong-digout --prove-wrong-pub=66
run wrong-digin --wrong-pub=34
run wrong-digout --wrong-pub=66
# inside the hash chip
run tamper-f --tamper=3,0,100
