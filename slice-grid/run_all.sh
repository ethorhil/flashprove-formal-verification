#!/bin/bash
# RC-2W: honest run and negatives for the Merkle grid at depth 13 (Lane.Head.MerkleGrid.Export).
# From the repo root, after
#   lake env lean --tstack=262144 tools/rc2_fixture.lean          # fixtures/rc2/n3r4/input.json, slice-grid/out/grid-n3r4.rs
#   RC2_ORDER=swap RC2_TAG=n3r4-swap RC2_EXPORT=0 lake env lean --tstack=262144 tools/rc2_fixture.lean
#   cp slice-grid/out/grid-n3r4.rs slice-grid/out/grid.rs
#   cargo build --release --manifest-path slice-grid/rust/Cargo.toml
# usage: slice-grid/run_all.sh [INPUT_JSON] [TAG]
# Components: 0 mgReader, 1 mgRow (grid), 2 vertex, 3 blake2b_f, 4 xor64, 5 blake2b_g, 6 byte_xor, 7 bytes.
# Grid row: cfg 0..31, R 32..63, bits 64..76, leaf 77..108, siblings 109..524, parents 525..940,
# link 941..953, inv 954..966, sel 967, en 968, mult 969, mults 970.
# Each run writes results/grid-TAG-NAME.json (+ .log with /usr/bin/time). Exit 0 = expected outcome.
set -u
B=${GRID_BIN:-slice-grid/rust/target/release/grid-harness}
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=${1:-fixtures/rc2/n3r4/input.json}; TAG=${2:-n3r4}; R=slice-grid/results
mkdir -p "$R"
run() {
  name=$1; inp=$2; shift 2
  /usr/bin/time $TFLAG "$B" "$inp" "$@" > "$R/grid-$TAG-$name.json" 2> "$R/grid-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/grid-$TAG-$name.json")"
}
run honest "$IN"
run stats "$IN" --stats
# a tampered sibling: in one grid row only (the pushed path and the vertex input change), and
# consistently in the reader's path and the grid rows (only the vertex facts catch it)
run tamper-grid-sib "$IN" --tamper=1,0,109
run forge-sib "$IN" --forge-sib=2,5
# a tampered bit: in one grid row only, and consistently in the reader and the grid rows
run tamper-grid-bit "$IN" --tamper=1,0,64
run forge-bit "$IN" --forge-bit=2,3
# a wrong root: in one grid row (the top check), consistently in the reader and its grid rows
run tamper-grid-root "$IN" --tamper=1,0,32
run forge-root "$IN" --forge-root
# a wrong parent (the vertex output) in one grid row
run tamper-grid-par "$IN" --tamper=1,0,530
# a pushed message with no pull: one more push of a grid row's opening (multiplicity + 1), and a
# copy of a live grid row into a padding row
run push-no-pull "$IN" --tamper=1,0,970
run copy-grid-row "$IN" --copy-row=1,0,15
# the reader's own cells: a leaf byte, a path byte
run tamper-reader-leaf "$IN" --tamper=0,0,$((9*3+4*3+13*3))
run tamper-reader-path "$IN" --tamper=0,0,$((9*3+4*3+13*3+32*3+3))
# out of order: read 0's first two distinct positions swapped (fixture, difference bits wrapped)
SW=$(dirname "$IN")-swap/input.json
[ -f "$SW" ] && run order-swap "$SW"
