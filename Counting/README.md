# 38 covering-design lower bounds in Lean

Eric Dwares · December 2026

This is the completed counting checkpoint of 22 December 2026, developed with AI assistance at Eric Dwares's direction. It formalizes 38 previously known lower endpoints from the pinned Leaps in Bounds catalog; it does not claim discovery of these bounds. Twenty-five of the endpoints match existing upper witnesses in that snapshot. Priority and source attributions belong to the original literature and constructions and are retained in the certificate files.

- [Result table](checkpoint/results.csv) and [certificate status index](certificate-status.csv)
- [Lean source modules](checkpoint/source/formal/LeapsInBounds/Proofs)
- [Original checkpoint README](checkpoint/README.md) (historical)
- [Proof and witness replay logs](checkpoint/logs)

The 27 certificates in [PR #694](https://github.com/daniel-munro/leaps-in-bounds/pull/694) and the lower-29 certificate for C(15,8,4) in [PR #712](https://github.com/daniel-munro/leaps-in-bounds/pull/712) were merged. All 28 lower certificate IDs appear in the upstream [verification manifest](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/verified.yml) as checked on 23 December 2026 ET. The remaining ten checkpoint lower IDs were not listed in that manifest at review time. Local archive checks are distinct from upstream verification, and the current upstream files need not be byte-identical to this historical checkpoint.

The checkpoint's 38 proofs and 38 existing upper witnesses passed the local dry-run batches (62/62, 10/10, 4/4), and the axiom audit reports only propext, Classical.choice and Quot.sound. These are recorded checks, not fresh replay of this repackaging. In particular C(14,8,4) ≥ 23 is superseded by the separate exact-24 proof; C(15,8,4) ≥ 29 is not a proof of 30.

## Reproduce

Use Linux, Lean and Mathlib as pinned by the upstream checkout, Lean 4.36.0, Git, Bash and its Python dependencies. From this directory, choose a fresh disposable upstream clone. The upstream checkout, patch and certificate data together supply the full build context.

```sh
BUNDLE="$(pwd)/checkpoint"
git clone https://github.com/daniel-munro/leaps-in-bounds.git
cd leaps-in-bounds
git checkout 85d33939f3f76471a928050bd7bbcef44fa7804c
git apply --check "$BUNDLE/covering-38.patch"
git apply "$BUNDLE/covering-38.patch"
python scripts/check_notes.py
python scripts/check_certificates.py --allow-pending --new $(cat "$BUNDLE/checks/Allyml.txt")
sh scripts/build.sh check
python "$BUNDLE/verify_cases.py"
python "$BUNDLE/check_seven.py"
python scripts/verify_certificates.py --base HEAD --dry-run -v $(cat "$BUNDLE/checks/Allids.txt")
(cd formal && lake env lean "$BUNDLE/checks/AllAudit.lean")
```

See the archived README for retry conditions and optional generators. This curated copy excludes separate conditional/literature implications, open-target listings and frontier diagnostics; no completed proof or its reproduction inputs are removed. The full original archived ZIP had SHA-256 `c175eb8c6e182e0655490662c4c2d07cc804539f530fa37c1366e7f01aaccc90`; the copy's checksum file is generated anew. The upstream MIT notice is retained in [LEAPS-LICENSE.txt](LEAPS-LICENSE.txt).
