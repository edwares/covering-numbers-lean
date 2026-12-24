"""Small independent searches for the new seven-row and twelve-row lemmas.

This script is an additional regression check. The Lean code proves both
the reductions and the search, and never imports Python output as a fact.
"""
from functools import lru_cache
from collections import Counter
from itertools import combinations


@lru_cache(None)
def choices(groups, d):
    """One subset per orbit of permutations inside the current row cells."""
    if not groups:
        return (0,) if not d else ()
    g, tail = groups[0], groups[1:]
    ans, unused = [], g
    for n in range(min(g.bit_count(), d) + 1):
        for z in choices(tail, d - n):
            ans.append((g ^ unused) | z)
        unused &= unused - 1
    return tuple(ans)


def check_links(k):
    scores = Counter()
    def visit(cols, counts, groups, slots, cap):
        n = 2*k - 1 - len(cols)
        if n == 0:
            assert slots == 0 and set(counts) == {k-1}
            gain = sum(1 if a == b else -1 for i, a in enumerate(cols)
                       if a.bit_count() == 3 for j, b in enumerate(cols)
                       if i != j and (a & b) == a)
            assert gain > 0
            scores[gain] += 1
            return
        # Columns have nonincreasing size, at least three. Sort ties
        # lexicographically by the row bits, starting at row zero.
        lower = max(3, (slots + n - 1)//n)
        for size in range(min(cap, slots - 3*(n-1)), lower-1, -1):
            for z in choices(groups, size):
                if cols and cap == size:
                    diff = cols[-1] ^ z
                    if (diff & -diff) & z:
                        continue
                if any(not (a & z) for a in cols):
                    continue
                ns = [x + ((z >> i) & 1) for i, x in enumerate(counts)]
                if max(ns) > k-1 or min(ns) < k-n:
                    continue
                # Each future column must meet each chosen column.
                if any(sum(k-1-ns[i] for i in range(7) if a >> i & 1) < n-1
                       for a in cols+[z]):
                    continue
                cells = tuple(t for g in groups for t in (g & z, g & ~z) if t)
                visit(cols+[z], ns, cells, slots-size, size)
    visit([], [0]*7, (127,), 7*(k-1), 7)
    print(f'k={k}: {sum(scores.values())} completed paths, gain counts {dict(scores)}')
    assert scores


def check_masks():
    # Use tuples of subsets, as opposed to the bit-parallel Lean recurrence.
    def size(a, b):
        return len(a & b)
    universe = range(12)
    domain = [frozenset(x) for x in combinations(universe, 6)]
    def cliques(cands, need):
        if need == 0:
            return 1
        return sum(cliques([b for b in cands[:i] if size(a,b) == 3], need-1)
                   for i, a in enumerate(cands) if i >= need-1)
    cases = []
    y = frozenset(range(7))
    for j in (3, 5, 6):
        z = frozenset(range(j)) | frozenset(range(7, 14-j))
        both = [x for x in domain if size(x,y) == size(x,z) == 3]
        for t in range(1, 4):
            group = [w for w in both if len(w & y & z) == t]
            if not group:
                continue
            # Fixing |y intersect z| and |y intersect z intersect w|
            # determines the four cell sizes of w, up to row permutations.
            w = group[0]
            candidates = [x for x in both if size(w,x)==3]
            assert cliques(candidates, 5) == 0
            print(f'j={j}, t={t}: {len(candidates)} candidates, no 5-clique')
            cases.append((j,t))
    assert cases == [(3,1), (5,1), (5,2), (5,3), (6,2), (6,3)]


if __name__ == '__main__':
    check_links(6)
    check_links(7)
    check_masks()
