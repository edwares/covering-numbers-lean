"""Independent check of the finite part of C(10,5,3) >= 17.

This script needs only Python. It uses no tables from the Lean files.
The pair fixed in the proof is x,y. Write y as point 8 in the link of x.
All other points are 0 through 7.
"""
from itertools import combinations, permutations, product
from math import comb

U = range(8)
pairs = list(combinations(U, 2))
triples = list(combinations(U, 3))
common = [(0,1,2), (0,3,4), (5,6,7)]
quads = list(combinations(U, 4))
big = list(combinations(U, 5))

def hits(blocks, requests):
    return [sum(1 << i for i, req in enumerate(requests)
                if set(req).issubset(b)) for b in blocks]

def union(values):
    total = 0
    for v in values:
        total |= v
    return total

# Testing every five-subset of the 70 possible four-sets avoids relying
# on the Lean branch order, its pruning or its 70 by 70 matrix.
def enumerate_links():
    p = hits(quads, pairs)
    need = (1 << 28) - 1 - union(hits(common, pairs))
    assert need.bit_count() == 19
    for a,b,c,d,e in combinations(range(70), 5):
        if (p[a]|p[b]|p[c]|p[d]|p[e]) & need == need:
            yield tuple(quads[i] for i in (a,b,c,d,e))

def relabelings(link):
    """Every partner of degree three and every labeling of the common rows."""
    rows = [frozenset((*c,8)) for c in common] + list(map(frozenset,link))
    for y in range(9):
        through = [b-{y} for b in rows if y in b]
        if len(through) != 3:
            continue
        off = [b for b in rows if y not in b]
        for a,b,c in permutations(through):
            if not a&b:
                continue
            assert len(a&b)==1 and not (a|b)&c
            for l,r,t in product(permutations(a-b),permutations(b-a),permutations(c)):
                order = (*sorted(a&b),*l,*r,*t)
                index = {v:i for i,v in enumerate(order)}
                yield tuple(sorted(tuple(sorted(index[v] for v in z)) for z in off))

def check():
    links = set(enumerate_links())
    print(f'Tested all {comb(70,5):,} five-subsets. Found {len(links):,} completions.')
    assert len(links) == 1302
    remaining = links.copy()
    reps = []
    while remaining:
        x = min(remaining)
        orbit = set(relabelings(x))
        assert x in orbit and orbit <= remaining
        remaining.difference_update(orbit)
        reps.append(x)
    assert len(reps) == 17
    print(f'Classified the marked links into {len(reps)} orbits by explicit relabeling.')

    # Use the order yielded by itertools, which differs from the Lean ranks.
    five = hits(big, triples)
    final = [five[a]|five[b]|five[c] for a,b,c in combinations(range(56),3)]
    assert len(final) == 27720
    by_triple = [int(''.join('1' if word >> k & 1 else '0' for word in final),2)
                 for k in range(56)]
    mask = (1 << len(final)) - 1
    need = (1 << 56) - 1 - union(hits(common, triples))
    rows = dict(zip(quads,hits(quads,triples)))
    def residue(link):
        return need & ~union(rows[q] for q in link)
    other = [residue(y) for y in links]
    tested = 0
    for x in reps:
        left = residue(x)
        for right in other:
            missing = left & right
            live = mask
            while missing and live:
                bit = missing & -missing
                live &= by_triple[bit.bit_length()-1]
                missing ^= bit
            assert not live
            tested += 1
    print(f'Checked {tested:,} pairs of links against {len(final):,} possible final triples of blocks each.')
    print('No full covering with 16 blocks survived.')

if __name__ == '__main__':
    check()
