# Finite computations

Use Python 3.10 or later, with assertions enabled. Run these commands from this directory. No external package is needed for the four checks.

```sh
python3 verify.py
python3 demand.py
python3 geometry_audit.py
python3 constructions.py
```

## What each check establishes

- verify.py constructs the support graphs and enumerates maximal cliques. For one and two common rows it finds 4,856 and 18,260 cliques, respectively. After relabelling there are 160 and 354 representatives. The 502 exact integer weight vectors in separators.json exclude all except one and eleven. The script also verifies the one-row frequency pattern and runs an older integer-frequency check on the two-row case.
- demand.py uses demand.json to check 158 integer inequalities eliminating the eleven two-row survivors for every m ≥ 6. See the [certificate format](demand-notes.md). In Lean the implications are proved from the row equations without taking the JSON certificates as input.
- geometry_audit.py checks the one-row omission patterns and the three-row obstruction. Its two counts at h = 3 include residual choices, giving 243 full supports with 162 distinct visible projections.
- constructions.py checks the four starting lists for the infinite extension and the small examples. Function build(m) returns blocks on labels 0 through 2m for k = m+1. The eleven-point example is outside the theorem’s range and shows why the structural bound starts at m = 6.

## Witness attribution

- **13 and 15 points.** The [La Jolla Coverings Repository, version 1.2.1](https://doi.org/10.5281/zenodo.24119701) credits Gordon, Kuperberg and Patashnik for 13 points and Konstantin Katskov for 15. The Leaps in Bounds certificates for [13 points](https://github.com/daniel-munro/leaps-in-bounds/blob/85d33939f3f76471a928050bd7bbcef44fa7804c/certificates/covering-design/covering-design-13-7-3-upper-13.yml) and [15 points](https://github.com/daniel-munro/leaps-in-bounds/blob/85d33939f3f76471a928050bd7bbcef44fa7804c/certificates/covering-design/covering-design-15-8-3-upper-13.yml) reproduce these examples.
- **17 points.** The archive credits the original construction to Félix Rodríguez Martín. We used the doubled 34-point covering from Daniel M. Gordon, [La Jolla Coverings Repository, version 1.2](https://zenodo.org/records/19735294), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), as [preserved by R. Gardiner](https://github.com/renidrag/covering/blob/26628d5f9a21b4262aa6b540163e37c87041d97f/data/c34183-historical-witness.json). We restricted each block to labels 1–17, reindexed the points from zero and encoded each point by the mask of rows that contain it.
- **11 points.** This example comes from the one-row pattern at g = 1. It illustrates the limit of the structural theorem.
