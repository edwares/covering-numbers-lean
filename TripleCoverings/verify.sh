#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 131072 )); then
  ulimit -s 131072
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"

lean --version
lake build TripleCover
lake env lean -DwarningAsError=true Results.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Independent.lean

if [[ "${1:-}" == "--replay" ]]; then
  checker="$(lean --print-prefix)/bin/leanchecker"
  LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export LEAN_PATH
  # The root contains only imports. Replay each proof module separately.
  if grep -Ev "^(module|public import TripleCover[.][[:alnum:]_]+|[[:space:]]*)$" TripleCover.lean; then
    echo "Unexpected declaration in TripleCover.lean" >&2
    exit 1
  fi
  for f in TripleCover/*.lean; do
    name="${f%.lean}"
    "$checker" --verbose "${name//\//.}"
  done
  echo 'All declaration-bearing project modules replayed successfully.'
fi
