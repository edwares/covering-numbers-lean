"""Linear certificates for all two-common-row survivors. Run with Python 3.10+."""
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

ROOT = Path(__file__).resolve().parent
MARKS = [3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]


def conflict(groups, p, q):
    # The positive mass of G gives a distinct point r regardless of its type in G.
    return p != q and any(all(r not in (p, q) and (p & q & r) == 0 for r in G)
                          for G in groups)


def lower_bound(C, objective, slope, intercept, certificate):
    """Prove objective . n > slope * m + intercept for all m >= 6.

    A column of the incidence matrix is the set of bits in its mask.
    Hence A*n = (m+1)1 - MARKS, n >= 0. For d > 0 and w such that
    A^T*w <= d*objective, multiplying the row equations by w yields a
    lower bound on d*objective . n. Check the slope and value at m=6.
    """
    d, *w = certificate
    assert len(w) == len(MARKS) and d > 0
    assert all(type(x) is int for x in certificate)
    for p, a in zip(C, objective, strict=True):
        assert sum(t for i, t in enumerate(w) if p >> i & 1) <= d * a
    assert sum(w) >= d * slope
    assert sum((7-u)*t for t, u in zip(w, MARKS, strict=True)) > d * (6*slope+intercept)


def check(item):
    C, M, A, H = (item[k] for k in ("clique", "witnesses", "active", "heavy"))
    assert sorted(set(C)) == C and all(0 < p < 2**11 for p in C)
    assert set(H) <= set(A) <= set(C) and len(A) == len(set(A))
    assert all(G and set(G) <= set(C) for G in M)
    tests = []
    for G in M:
        tests.append(([int(q in G) for q in C], 0, 0))
    for p in A:
        tests.append(([int(conflict(M, p, q)) for q in C], int(p in H), 0))
    tests.append(([int(q in A) + int(q in H) for q in C], 2, 2))
    for args, cert in zip(tests, item["bounds"], strict=True):
        lower_bound(C, *args, cert)
    return len(tests)


if __name__ == "__main__":
    import verify
    weights = json.loads((ROOT / "separators.json").read_text())["2"]
    cases = json.loads((ROOT / "demand.json").read_text())
    cliques = [list(C) for (C, _), w in zip(verify.representatives(2), weights, strict=True)
               if w is None]
    assert len(cliques) == 11 and cliques == [item["clique"] for item in cases]
    n = sum(map(check, cases))
    print(f"PASS. {n} integer weight certificates exclude all 11 survivors for every m >= 6.")
