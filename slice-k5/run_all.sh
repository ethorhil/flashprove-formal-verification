#!/bin/bash
# Honest run and negatives for the K5 group-step chunk (K5-C, Lane.Layers.K5G, `Export.exportK5G`). From the
# repo root, after
#   K5G_EXPORT=1 lake env lean --tstack=262144 slice-k5/k5g_fixture.lean   # fixtures/k5/input-group.json, slice-k5/out/k5g.rs
#   cargo build --release --locked --manifest-path slice-k5/rustg/Cargo.toml
# usage: slice-k5/run_all.sh [INPUT_JSON] [TAG]
# Components (from the export): 0 k5g:entry, 1..17 k5g:step:a..q, 18 k5g:exit, 19 log:0:10, 20..36 round facts
# (q p o n m l k j i h g f e d c b a), 37 k5g:plan, 38 blake2b_f, 39 xor64, 40 blake2b_g, 41 byte_xor, 42 bytes.
# Step row of code s (component 1 + s): row k = position k - 1 (the plan's code there); en 0, k 1, cut cells 2..87
# (GCut: rho, claim, beta, target, 20 values, log digest, block count), hint cells from 88 (HK s order:
# message words, nonce, next chain value, drawn elements, log result, [powers], [intermediate digests]), then aux.
# Plan of the stored group: position 0 code a, 1..17 b, 18 c, 19 d, 20 e, ...
set -u
B=${K5G_BIN:-slice-k5/rustg/target/release/k5g-chunk}
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=${1:-fixtures/k5/input-group.json}; TAG=${2:-run0}; R=slice-k5/results
mkdir -p "$R"
run() {
  name=$1; inp=$2; shift 2
  /usr/bin/time $TFLAG "$B" "$inp" "$@" > "$R/k5g-$TAG-$name.json" 2> "$R/k5g-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/k5g-$TAG-$name.json")"
}
E=5        # k5g:step:e (code 4): position 20 is row 21
run honest "$IN"
run stats "$IN" --stats
# N1 a message word: position 20, word 0 (low limb)
run msg-word "$IN" --tamper=$E,21,88
# N2 a draw: position 20's drawn element (code e: 24 words = 48 cells, nonce 2, next chain value 8 -> column 146)
run draw "$IN" --tamper=$E,21,146
# N3 a ledger write: the value cell (ev 2 = column 20) of the first write, in the log-table row that absorbs
# the first block (prev digest 0; log row: prev 0..7, tail 8..17, ev 18..27, multiplicity 28, result 119..126)
run ledger-write "$IN" --tamper=19,${N3_ROW:-0},${N3_COL:-20}
# N4 a plan code: the plan table's code at position 1 (b -> l)
run plan-code "$IN" --set=37,${N4_ROW:-1},${N4_COL:-1},${N4_VAL:-11}
# N5 a skipped step: position 20's row disabled (en := 0)
run skip-step "$IN" --set=$E,21,0,0
