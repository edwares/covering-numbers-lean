#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B terminal.py
python3 -B one_sat.py > generated/OneSat.lean
targets=(../TripleCover/{Perm?,Leaves?,Dag?_?,OneSat,Terminal}.lean)
for f in "${targets[@]}"; do
  cmp "$f" "generated/$(basename "$f")"
done
echo "Matched ${#targets[@]} Lean modules byte for byte."
