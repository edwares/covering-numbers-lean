#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 131072 )); then
  ulimit -s 131072
fi
python3 -B preflight.py
python3 -B witness-check.py
lean --version | grep 'version 4.36.0,'
if [[ ${GET_CACHE:-1} == 1 ]]; then
  mapfile -t deps < <(python3 -B preflight.py --mathlib-imports)
  (( ${#deps[@]} > 0 ))
  lake exe cache get "${deps[@]}"
fi
cmp lean-toolchain .lake/packages/mathlib/lean-toolchain
lake env python3 -B replay.py
