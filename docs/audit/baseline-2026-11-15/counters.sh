#!/bin/bash
# Mechanical counters for the step-4.6 progress audit. Read-only (git plumbing only).
# Usage: counters.sh <ref-for-main>   e.g. counters.sh e9b3b19c   or   counters.sh main
R=${1:-main}; cd "$(git rev-parse --show-toplevel)" || exit 1
echo "ref=$R sha=$(git rev-parse --short $R) date=$(git log -1 --format=%ci $R)"
for L in Enc Lookup Layers Head Batch Prox Cut; do
  files=$(git ls-tree -r --name-only $R FlashVerify/Lane/$L | grep -c '\.lean$')
  lines=$(git ls-tree -r --name-only $R FlashVerify/Lane/$L | grep '\.lean$' | while read f; do git show $R:"$f"; done | wc -l | tr -d ' ')
  thms=$(git grep -hcE '^(theorem|lemma) ' $R -- FlashVerify/Lane/$L | awk '{s+=$1} END{print s+0}')
  echo "lane=$L files=$files lines=$lines theorems=$thms"
done
echo "all_lean_files=$(git ls-tree -r --name-only $R FlashVerify | grep -c '\.lean$')"
echo "duty_files_in_lanes=$(git grep -lE 'JoinB\.Duty|: *Duty [A-Za-z(]|DutyAt' $R -- FlashVerify/Lane | sed 's/^[^:]*://' | tr '\n' ' ')"
echo "chainseq_on_ref=$(git ls-tree -r --name-only $R FlashVerify/Contract | grep -E 'ChainSeq|ArmCut|/Q\.lean|Obligations' | tr '\n' ' ')"
echo "exported_theorem_files=$(git grep -lE '^theorem exported_' $R -- FlashVerify/Lane | wc -l | tr -d ' ')"
echo "exported_theorem_list=$(git grep -lE '^theorem exported_' $R -- FlashVerify/Lane | sed 's/^[^:]*:FlashVerify\/Lane\///' | tr '\n' ' ')"
echo "chunkspecr_files_by_lane=$(git grep -lE 'ChunkSpecR' $R -- FlashVerify/Lane | sed 's/^[^:]*:FlashVerify\/Lane\///' | awk -F/ '{print $1}' | sort | uniq -c | tr '\n' ' ')"
echo "k8_k9_k14_k15_chunk_files=$(git ls-tree -r --name-only $R FlashVerify/Lane | grep -E '/(K8|K9|K14|K15)[A-Za-z0-9]*(Chunk|Duty|Export|Ensemble)' | tr '\n' ' ')"
echo "k12_chunk_files=$(git ls-tree -r --name-only $R FlashVerify/Lane/Prox | grep -cE 'K12(Chunk|Duty)')"
echo "print_axioms_lines=$(git grep -hcE '^#print axioms' $R -- FlashVerify/Axioms | awk '{s+=$1} END{print s+0}')"
echo "sorry_lines=$(git grep -cE '^\s*sorry\b|:= sorry|by sorry' $R -- FlashVerify | awk -F: '{s+=$NF} END{print s+0}')"
echo "theChunks_defined=$(git grep -cE '^(def|abbrev|theorem) (theChunks|mainB) ' $R -- FlashVerify | awk -F: '{s+=$NF} END{print s+0}')"
