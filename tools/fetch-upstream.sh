#!/usr/bin/env bash
# Fetch the pinned upstream FlashProve sources next to this repository, where lakefile.lean
# expects them: ../upstream/FlashProve (commit 9e2bdd8ff5bf9c62f18263d7dac189b0400b260c).
# Nothing from upstream is stored in this repository except the derived fixtures (see NOTICE).
set -euo pipefail
PIN=9e2bdd8ff5bf9c62f18263d7dac189b0400b260c
URL=https://github.com/anthropics/FlashProve
here=$(cd "$(dirname "$0")/.." && pwd -P)
dest="$here/../upstream/FlashProve"
if [ -d "$dest/.git" ]; then
  have=$(git -C "$dest" rev-parse HEAD)
  [ "$have" = "$PIN" ] && { echo "upstream already at $PIN"; exit 0; }
  echo "upstream exists at $have, expected $PIN: fix or remove $dest" >&2; exit 1
fi
mkdir -p "$here/../upstream"
git clone --filter=blob:none --no-checkout "$URL" "$dest"
git -C "$dest" checkout --detach "$PIN"
echo "upstream at $(git -C "$dest" rev-parse HEAD)"
