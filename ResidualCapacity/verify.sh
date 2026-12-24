#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 131072 )); then
  ulimit -s 131072
fi
if [[ -n ${MATHLIB_LEAN_PATH:-} ]]; then
  export LEAN_PATH="$PWD:$MATHLIB_LEAN_PATH"
  for src in ResidualCapacity/Basic ResidualCapacity/TwoLinks ResidualCapacity/Surplus ResidualCapacity; do
    lean -o "$src.olean" "$src.lean"
  done
else
  lake build
  export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD"
fi
lean -o Examples.olean Examples.lean
lean Audit.lean
for part in ResidualCapacity.Basic ResidualCapacity.TwoLinks ResidualCapacity.Surplus Examples; do
  leanchecker --verbose "$part"
done
