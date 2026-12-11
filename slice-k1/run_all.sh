#!/bin/bash
# Honest run and seam negatives for the K1 send chunk with its sample rows (K1-Cr:
# Lane.Enc.K1Chunk K1R ensemble, `Send.circuitRows` behind the limb adapter, proof:c1:l0:p1,
# nP = nO = 1). From the repo root, after
#   K1_INPUT=fixtures/k1/input-rows.json lake env lean --tstack=262144 tools/k1_export.lean
#   cargo build --release --manifest-path slice-k1/rust/Cargo.toml   # generated crate at opt-level 0
# usage: slice-k1/run_all.sh [INPUT_JSON] [TAG]
#
# Components (generated order): 0 chain:k1:entry, 1 chain:k1:step, 2 chain:k1:exit,
# 3 round:SEND answer, 4 round:SEND seed, 5 blake2b_f, 6 xor64, 7 blake2b_g, 8 byte_xor, 9 bytes.
# Public cells (98): pub 0..33, digIn 34..65, digOut 66..97.
# Step row (component 1), INPUT_WIDTH 393: en 0, k 1, x (K1CellsR) 2..191 (st 2, rho 3..10,
#   roots 11..26, sd 27..119, an 120..143, sample-row cells 144..191), h (SHR) 192..392 (msg1
#   192..207, nonce1 208, nx1 210..217, d1 elems 218..310 (seed factor 308..310), msg2 311..334,
#   nonce2 335, nx2 337..344, sample-row cells 345..392); locals from 393: NonZero 393..395, then
#   ExtW limbs (element 0's first limb word: lo 396).
# Entry / exit rows (components 0 / 2), INPUT_WIDTH 191: en 0, cut cells 1..190 (st 1, rho 2..9,
#   sample-row cells 143..190).
# Round rows (components 3 / 4, RoundFactD.RowIn n): r 0, rho 1..8, msg 9.., nonce, mult.
# Each run writes results/k1-TAG-NAME.json (+ .log with /usr/bin/time). Exit 0 = expected outcome.
set -u
B=${K1_BIN:-slice-k1/rust/target/release/k1-chunk}
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=${1:-fixtures/k1/input-rows.json}; TAG=${2:-stored}; R=slice-k1/results
mkdir -p "$R"
run() {
  name=$1; shift
  /usr/bin/time $TFLAG "$B" "$IN" "$@" > "$R/k1-$TAG-$name.json" 2> "$R/k1-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/k1-$TAG-$name.json")"
}
run honest
run stats --stats
# message seam: the step row's SEND seed / SEND answer words, and the round rows'
run tamper-step-msg1 --tamper=1,0,192
run tamper-round-msg1 --tamper=4,0,9
run tamper-step-msg2 --tamper=1,0,311
run tamper-round-msg2 --tamper=3,0,9
# chain seam: the chain value into SEND seed (step side, round side), between the rounds, out
run tamper-step-rho --tamper=1,0,3
run tamper-round-rho --tamper=4,0,1
run tamper-step-nx1 --tamper=1,0,210
run tamper-step-nx2 --tamper=1,0,337
# draw seam: a drawn element and the seed factor on the step row
run tamper-step-draw --tamper=1,0,218
run tamper-step-factor --tamper=1,0,308
# send seam: a limb of the adapter (Send.circuitRows' drawn word)
run tamper-send-limb --tamper=1,0,396
# sample-row seam: a sample-row cell the step makes, and one at the exit cut
run tamper-step-row --tamper=1,0,345
run tamper-exit-row --tamper=2,0,143
# many-row chain: the counter k, the stage, the enable flag
run tamper-step-k --tamper=1,0,1
run tamper-step-st --tamper=1,0,2
run tamper-step-en --tamper=1,0,0
# state seam: the cut cells at entry and exit, and the public cut digests
run tamper-entry-cut --tamper=0,0,2
run tamper-exit-cut --tamper=2,0,2
run prove-wrong-digin --prove-wrong-pub=34
run prove-wrong-digout --prove-wrong-pub=66
run wrong-digin --wrong-pub=34
run wrong-digout --wrong-pub=66
# inside the hash chip
run tamper-f --tamper=5,0,100
