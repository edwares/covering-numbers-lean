"""A finite, exact certificate for an infinite family of triple coverings.

Run with Python 3.10+ and assertions enabled. No solver, network or catalogs.
See Sections 3 to 5 of the accompanying preprint for the three cases.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def geometry(h):
    # A row signature is a mask on the three marked points.
    rows = [7]*h + [3, 5, 6]*(3-h) + [1, 2, 4]*h
    low = [sum(1 << j for j, r in enumerate(rows) if r & mark)
           for mark in (1, 2, 4)]
    assert len(rows) == 9+h and all(z.bit_count() == 6 for z in low)
    return rows, low


def graph(h):
    rows, low = geometry(h)
    types = []
    for p in range(1 << len(rows)):
        if p.bit_count() + (4-h) < 6:
            continue
        if not all((p & z).bit_count() == 3 for z in low):
            continue
        if not all(p & x & y for x, y in combinations(low, 2)):
            continue
        # For h=2 a four-entry type gives another degree-six point.
        # It cannot make a triple of degree-six points of joint multiplicity 3.
        if h == 2 and p.bit_count() == 4 and any(
                (p & x & y).bit_count() == 3 for x, y in combinations(low, 2)):
            continue
        types.append(p)
    return {p: {q for q in types if q != p and all(p & q & z for z in low)}
            for p in types}


def maximal(graph, clique, candidates, excluded):
    """Bron–Kerbosch with a pivot. Arguments are private to this recursive call."""
    if not candidates and not excluded:
        yield tuple(sorted(clique))
        return
    if not candidates:
        return
    pivot = max(candidates | excluded, key=lambda v: len(candidates & graph[v]))
    for p in candidates - graph[pivot]:
        yield from maximal(graph, clique + (p,), candidates & graph[p], excluded & graph[p])
        candidates.remove(p)
        excluded.add(p)


def actions(h, types):
    rows, _ = geometry(h)
    ids = list(range(len(rows)))
    perms = []
    for i, j in combinations(ids, 2):
        if rows[i] == rows[j]:
            f = ids.copy()
            f[i], f[j] = j, i
            perms.append(f)
    # Lift two transpositions of the marked points to row permutations.
    for mask in (3, 6):
        def swap(r):
            return r ^ mask if (r & mask).bit_count() == 1 else r
        f = [[i for i, s in enumerate(rows) if s == swap(r)][rows[:j].count(r)]
             for j, r in enumerate(rows)]
        perms.append(f)
    result = []
    for f in perms:
        assert sorted(f) == ids
        assert all(rows[i].bit_count() == rows[f[i]].bit_count() for i in ids)
        # Verify that this map carries all three marked supports to themselves,
        # allowing a common permutation of the three marks.
        marked = {sum(1 << i for i, r in enumerate(rows) if r & bit) for bit in (1, 2, 4)}
        assert {sum(1 << f[i] for i in ids if p >> i & 1) for p in marked} == marked
        move = {p: sum(1 << f[i] for i in ids if p >> i & 1) for p in types}
        assert set(move.values()) == set(types)
        result.append(move)
    return result


def representatives(h):
    G = graph(h)
    cliques = set(maximal(G, (), set(G), set()))
    maps = actions(h, G)
    for seed in sorted(cliques):
        if seed not in cliques:
            continue
        cliques.remove(seed)
        orbit = [seed]
        for c in orbit:
            for f in maps:
                d = tuple(sorted(f[p] for p in c))
                if d in cliques:
                    cliques.remove(d)
                    orbit.append(d)
        yield seed, len(orbit)
    assert not cliques


def matrix(h, clique):
    rows, _ = geometry(h)
    # M n = b + (m-6) 1. Each row signature already has |r| marked points.
    M = [[(p >> i) & 1 for p in clique] for i in range(len(rows))]
    b = [7-r.bit_count() for r in rows]
    return M, b


def check_separator(h, clique, y):
    M, b = matrix(h, clique)
    assert len(y) == len(M) and all(type(v) is int for v in y)
    assert sum(y) <= 0
    assert sum(a*v for a, v in zip(b, y)) < 0
    assert all(sum(a*v for a, v in zip(column, y)) >= 0 for column in zip(*M))


def echelon(M, rhs):
    """Gauss–Jordan over the rationals, with one or more right-hand sides."""
    A = [list(map(Fraction, left+right)) for left, right in zip(M, rhs)]
    pivots = []
    for j in range(len(M[0])):
        k = len(pivots)
        i = next((i for i in range(k, len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[k], A[i] = A[i], A[k]
        A[k] = [t / A[k][j] for t in A[k]]
        for i in range(len(A)):
            if i != k and A[i][j]:
                A[i] = [t - A[i][j]*u for t, u in zip(A[i], A[k])]
        pivots.append(j)
    return pivots, A


def one_common(clique):
    M, b = matrix(1, clique)
    # Variables are n_p. The two RHS columns are coefficients of g=(m-2)/3
    # and constants, since b + m - 6 = 3g + b - 4.
    pivots, A = echelon(M, [[3, z-4] for z in b])
    assert len(pivots) == len(clique) == 8
    assert all(not any(row) for row in A[len(pivots):])
    classes = [tuple(row[-2:]) for row in A[:len(pivots)]]
    assert Counter(classes) == {(1, 0): 6, (0, 1): 2}
    large = [p for p, c in zip(clique, classes) if c == (1, 0)]
    assert all(p.bit_count() == 5 for p in large)
    # A missing triple has empty projected intersection. Each link must be
    # a 5-cycle, so deleting a vertex always leaves a connected graph.
    for p in large:
        rem = [q for q in large if q != p]
        edges = [(q, r) for q, r in combinations(rem, 2) if not p & q & r]
        assert all(sum(q in e for e in edges) == 2 for q in rem)


def integer_solutions(clique, m):
    M, b = matrix(2, clique)
    pivots, A = echelon(M, [[z+m-6] for z in b])
    if any(row[-1] for row in A[len(pivots):]):
        return
    free = [j for j in range(len(clique)) if j not in pivots]
    equations = []
    for j, row in zip(pivots, A):
        d = lcm(*(t.denominator for t in row))
        equations.append((j, d, int(row[-1]*d), [int(row[k]*d) for k in free]))
    # Each type uses a row with at least one marked point. No frequency exceeds m.
    n = [0]*len(clique)
    for values in product(range(m+1), repeat=len(free)):
        if sum(values) > 2*m-2:
            continue
        for j, a in zip(free, values):
            n[j] = a
        for j, d, rhs, coeffs in equations:
            a, r = divmod(rhs - sum(u*v for u, v in zip(coeffs, values)), d)
            if r or a < 0 or a > m:
                break
            n[j] = a
        else:
            assert sum(n) == 2*m-2
            assert all(sum(x*y for x, y in zip(row, n)) == z+m-6 for row, z in zip(M, b))
            yield {p: a for p, a in zip(clique, n) if a}


def low_types(clique):
    _, low = geometry(2)
    return {p for p in clique if p.bit_count() <= 6 and all(
        (p & x & y).bit_count() == 2 for x, y in combinations(low, 2))}


def check_residuals(n, m):
    low = low_types(n)
    # A label omitted from a residual row has projected weight at least 5.
    # At weight 5, omission forces degree 6, hence membership in low.
    allowed = {p for p in n if p.bit_count() >= 6 or p in low}
    # forbid[p] lists types q such that p, q and a third present type have no
    # common marked row. Then p and q cannot have opposite residual omissions.
    forbid = {p: {q for q in n if p != q and any(not p & q & r for r in n)}
              for p in n}
    # Only an isolated type of weight >=7 or a possible low of weight 6
    # could omit both residual rows.
    both = {p for p in allowed if not forbid[p] and
            (p.bit_count() >= 7 or (p.bit_count() == 6 and p in low))}
    def mass(types):
        return sum(n[p] for p in types)
    for size in range(1, len(allowed)+1):
        for first in combinations(allowed, size):
            a = set(first)
            if mass(a) < m-3:
                continue
            b = allowed - set().union(*(forbid[p] for p in a))
            if mass(b) < m-3:
                continue
            assert mass(a | b) + mass(a & b & both) < 2*(m-3), (m, n, a, b)


def run(certs):
    for h in (1, 2):
        data = list(representatives(h))
        ys = certs[str(h)]
        assert len(ys) == len(data)
        survivors = []
        for (c, size), y in zip(data, ys):
            if y is None:
                survivors.append(c)
            else:
                check_separator(h, c, y)
        print('h', h, 'types', len(graph(h)), 'maximal cliques', sum(size for c, size in data),
              'representatives', len(data), 'separated', len(data)-len(survivors),
              'remaining', len(survivors))
        if h == 1:
            for c in survivors:
                one_common(c)
            print('h 1 verified six equal classes, two singletons and all five-cycle links')
        else:
            for c in survivors:
                assert len(low_types(c)) <= 1
            # At most one further low is possible, hence m <= 10.
            for m in range(6, 11):
                total = 0
                for c in survivors:
                    for n in integer_solutions(c, m):
                        check_residuals(n, m)
                        total += 1
                print('h 2 m', m, 'integer solutions excluded', total)
    print("PASS. Finite checks for the three marked point theorem.")


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('separators.json')
    run(json.loads(path.read_text()))
