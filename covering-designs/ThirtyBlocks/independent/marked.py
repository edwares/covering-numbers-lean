"""Python 3.10+. Exhaustive local checks, independent of coordinate formula (2).
Run with assertions enabled. No input files."""
from collections import Counter, defaultdict
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O")

FULL = (1 << 14) - 1
pop = int.bit_count
def submasks(n, k):
    for t in combinations(range(n), k):
        yield sum(1 << i for i in t)

def is_affine(blocks):
    # Check that the fourteen columns are seven complementary pairs. Choose
    # the level containing row zero and code it by zero in each coordinate.
    columns = {sum(((b >> j) & 1) << i for i,b in enumerate(blocks)) for j in range(14)}
    assert len(columns) == 14 and all((x ^ 255) in columns for x in columns)
    forms = [x for x in columns if not x & 1]
    assert len(forms) == 7 and all(pop(x) == 4 for x in forms)
    rows = {sum(((x >> i) & 1) << j for j,x in enumerate(forms)) for i in range(8)}
    assert len(rows) == 8 and all(x ^ y in rows for x,y in product(rows, repeat=2))
    # An eight-element binary subspace has dimension three. Its seven
    # distinct nonzero coordinates are precisely the seven nonzero forms.

O = tuple(sum(1 << (2*(u-1) + (pop(u & v) % 2)) for u in range(1,8))
          for v in range(8))
is_affine(O)
candidates = [x for x in submasks(14,7) if all(x & a & b for a,b in combinations(O,2))]
assert len(candidates) == 64 and set(O) <= set(candidates)

def cliques(current, remaining):
    # An affine octet must be an eight-clique at intersection exactly three.
    if len(current) == 8:
        yield tuple(current)
        return
    for i, x in enumerate(remaining):
        if len(current) + len(remaining) - i < 8:
            return
        yield from cliques(current+[x], [y for y in remaining[i+1:] if pop(x & y) == 3])

alternatives = []
ncliques = 0
for octet in cliques([],candidates):
    ncliques += 1
    union = set(octet) | set(O)
    if not all(x & y & z for x,y,z in combinations(union,3)):
        continue
    is_affine(octet)
    if len(union) > 8:
        assert len(union) == 12
        alternatives.append(octet)
assert len(alternatives) == 14
assert all(min(pop(x & y) for x in a for y in b) < 3
           for a,b in combinations(alternatives,2))
print(f"All 3432 masks tested, {len(candidates)} compatible masks, {ncliques} eight-cliques, "
      f"{len(alternatives)} alternatives, 91 pair obstructions.")

# Every link containing O is either unsplit, or consists of m copies of O
# and 4-m copies of one of the alternatives. Keep all labels on positions.
links = [Counter(O*4)] + [Counter(O*m + a*(4-m)) for m in (1,2,3) for a in alternatives]
assert len(links) == 43
marks = Counter()
pencils = 0
for sizes in links:
    assert sum(sizes.values()) == 32
    assert all(sum(n for s,n in sizes.items() if s >> j & 1)==16 for j in range(14))
    for marked, count in sizes.items():
        marks[count] += 1
        common, private = marked, FULL ^ marked
        # Sorted multiset of private masks by common trace, retaining copies.
        groups = defaultdict(list)
        for s,n in sizes.items():
            if s != marked:
                groups[s & common].extend([s & private]*n)
        g3 = {t for t in groups if pop(t) == 3}
        g4 = {t for t in groups if pop(t) == 4}
        assert g3 | g4 == set(groups)
        assert len(g3)==7 and all(pop(t & u) == 1 for t,u in combinations(g3,2))
        assert all(sum((t >> i) & 1 for t in g3) == 3 for i in range(14) if common >> i & 1)
        if count < 4:
            # These groups and the matching to 4-traces are intrinsic in A,
            # so every possible identification of the two marked links preserves them.
            heavy = {t for t in g3 if len(groups[t])==4}
            assert len(heavy) == 4 and all(len(groups[t])==count for t in g3-heavy)
            assert len(g4)==4 and all(len(groups[t])==4-count for t in g4)
            match = {t:[u for u in g4 if u & t == t] for t in heavy}
            assert all(len(us)==1 for us in match.values())
            assert {us[0] for us in match.values()} == g4
            for t in heavy:
                for u in set(groups) - {t}:
                    expected = (3,0) if u == match[t][0] else (1,2)
                    assert all((pop(t & u),pop(x & y))==expected
                               for x,y in product(groups[t],groups[u]))
                assert all(pop(t & common) == 3 and x & (marked & private) == 0
                           for x in groups[t])
            continue

        assert not g4 and all(len(v)==4 for v in groups.values())
        assert all(pop(x & y) <= 3 for t,u in combinations(g3,2)
                   for x,y in product(groups[t],groups[u]))
        good = {t for t in g3 if all(pop(x & y)==2 for u in g3-{t}
                                   for x,y in product(groups[t],groups[u]))}
        first_pencil = False
        for i in range(14):
            if not common >> i & 1:
                continue
            pencil = {t for t in g3 if t >> i & 1}
            assert len(pencil)==3
            # At least one pencil works for all triples in a first link.
            if pencil <= good and not any(x & y & z for x,y,z in product(*(groups[t] for t in pencil))):
                first_pencil = True
            # Any first-link pencil maps to one of the seven pencil centers
            # in a second link. Search for I and the two pairs directly.
            def witness():
                for line in pencil & good:
                    j,k = pencil-{line}
                    for a,b in product(combinations(groups[j],2),combinations(groups[k],2)):
                        if all(not (x & y & z) for x,y,z in product(groups[line],a,b)):
                            return True
                return False
            assert witness()
            pencils += 1
        assert first_pencil
assert sum(marks.values())==512
print(f"{len(links)} weighted links, {sum(marks.values())} marks by size {dict(sorted(marks.items()))}, "
      f"{pencils} second-link pencil checks.")

# Independent finite numerical checks on the terminal contradictions.
# Case I: All four selected D-traces are 4-subsets of one set of size <=5.
# Enlarging that set to five positions only adds possibilities.
sets = list(submasks(5,4))
min_row = min(max(sum(pop(x & y) for y in rows) for x in rows)
              for rows in product(sets,repeat=4))
assert min_row == 13
assert all(min_row+3*4*2+3*a*2+4*(a-1)+(4-a)*(4+3*2)==73 for a in (1,2,3))
# Case II: on I, every position is used twice. Test all sorted 4-row
# multisets satisfying this, then explicitly test all 70 possibilities
# for the first chosen row R and any prospective second row S.
from itertools import combinations_with_replacement
sets = list(submasks(8,4))
balanced = 0
for rows in combinations_with_replacement(sets,4):
    if rows[0] ^ rows[1] ^ rows[2] ^ rows[3]:
        continue
    if rows[0] & rows[1] & rows[2] & rows[3]:
        continue
    # Even, not four, and total weight 16 implies precisely twice per position.
    balanced += 1
    for r in sets:
        if not all(pop(x & r)==2 for x in rows):
            continue
        # For S to work it must contain the union of all x & r.
        union = 0
        for x in rows:
            union |= x & r
        assert union == r
        assert [s for s in sets if union & s == union] == [r]
        assert not any(all(x & (1 << i) for x in rows) for i in range(8) if r >> i & 1)
assert balanced > 0
print(f"Case I minimum maximum row sum {min_row} on 625 ordered masks, giving 73 > 68.")
print(f"Case II {balanced} balanced I multisets checked. Every suitable R is forced on the opposite chosen pair.")
