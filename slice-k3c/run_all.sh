#!/bin/bash
# Honest run and seam negatives for a K3-C place chunk (Lane/Lookup/K3Chunk.lean on MS-1,
# nP = nO = 1). From the repo root, after
#   K3C_PLACE=key lake env lean --tstack=262144 tools/k3_chunk_fixture.lean   # slice-k3c/inputs/*.json
#   K3C_PLACE=key lake env lean --tstack=262144 tools/k3_chunk_export.lean    # slice-k3c/out/k3c.rs
#   cargo build --release --manifest-path slice-k3c/rust/Cargo.toml
# usage: slice-k3c/run_all.sh INPUT_JSON TAG
#
# Public cells (98): pub 0..33, digIn 34..65, digOut 66..97.
# Entry row (`k3c:entry`, EnIn TCut): en 0, the cut cells in 1..9 (rho words 1..8, rc 9).
# Exit row (`k3c:exit`, ExIn TCut unit): en 0, the cut cells out 1..9.
# Step rows (`k3c:step:<shape>`, StepA TCut (RH n e) 0): en 0, k 1, the carried cut cells 2..10,
#   message 11.., nonce, next (4 words), drawn.
# Round-fact rows (`round:<shape>`, RoundFactD.RowIn n): r 0, rho 1..8, msg 9.., nonce, mult.
# Each run writes results/k3c-TAG-NAME.json (+ .log with /usr/bin/time). Exit 0 = expected outcome.
set -u
B=${K3C_BIN:-slice-k3c/rust/target/release/k3c-chunk}
if /usr/bin/time -v true 2>/dev/null; then TFLAG=-v; else TFLAG=-l; fi
IN=$1; TAG=$2; R=slice-k3c/results
mkdir -p "$R"
run() {
  name=$1; shift
  /usr/bin/time $TFLAG timeout "${K3C_TIMEOUT:-5400}" "$B" "$IN" "$@" > "$R/k3c-$TAG-$name.json" 2> "$R/k3c-$TAG-$name.log"
  echo "$name: exit $? $(grep -o '"outcome":"[^"]*"' "$R/k3c-$TAG-$name.json") $(grep -o '"main_cells":[0-9]*' "$R/k3c-$TAG-$name.json") $(grep -o '"prove_s":[0-9.]*' "$R/k3c-$TAG-$name.json") $(grep -E 'Maximum resident|maximum resident' "$R/k3c-$TAG-$name.log" | tr -s ' ')"
}
run stats --stats
idx() { python3 -c "import json,sys; d=json.load(open(sys.argv[2])); n=[t['component'] for t in d['tables']]; print(n.index(sys.argv[1]))" "$1" "$R/k3c-$TAG-stats.json"; }
E=$(idx k3c:entry); X=$(idx k3c:exit); S=$(idx "k3c:step:PSC round"); F=$(idx "round:PSC round")
echo "components: entry $E, exit $X, step:PSC round $S, round:PSC round $F"
run honest
# cut seam: the public cut digests (proved for the wrong value), the entry's and the exit's cut
# cells (the digest gadget's input); chain seam inside the chunk: a step row's carried chain value
# and the round fact's chain value. K3C_SHORT=1: the two cut-digest negatives and one chain one.
run prove-wrong-digin --prove-wrong-pub=34
run prove-wrong-digout --prove-wrong-pub=66
run tamper-step-rho --tamper=$S,0,2
[ "${K3C_SHORT:-0}" = 1 ] && exit 0
run tamper-entry-cut --tamper=$E,0,1
run tamper-exit-cut --tamper=$X,0,1
run tamper-round-rho --tamper=$F,0,1
