#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 131072 )); then ulimit -s 131072; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --version
lake build Challenge Solution
lake env lean Audit.lean
# Compare the two public statements literally up to the proof delimiter.
python3 - <<'PY'
from pathlib import Path
import json
s=json.loads(Path('comparator.json').read_text())
if s['theorem_names'] != ['covering_17_9_4']:
    raise RuntimeError('unexpected target')
def stmt(m):
    src=Path(m+'.lean').read_text()
    start=src.index('theorem covering_17_9_4 :')
    return src[start:src.index(':= by',start)]
if stmt(s['challenge_module']) != stmt(s['solution_module']):
    raise RuntimeError('theorem statement mismatch')
print('Challenge and solution use identical theorem statements.')
PY
# Recheck the exported theorem and its dependencies from an empty environment.
lake env leanexport Solution -- covering_17_9_4 > "$work/result.ndjson"
leanchecker --from-export "$work/result.ndjson"
if [[ ${EXTRA_CHECKS:-0} == 1 ]]; then
  printf '{"permitted_axioms":["propext","Quot.sound","Classical.choice"],"nat_extension":true,"string_extension":true,"unpermitted_axiom_hard_error":true,"use_stdin":true}\n' > "$work/nanoda.json"
  nanoda_bin "$work/nanoda.json" < "$work/result.ndjson"
  con-ron --verified --jobs=2 "$work/result.ndjson"
fi
echo 'Local verification passed.'
