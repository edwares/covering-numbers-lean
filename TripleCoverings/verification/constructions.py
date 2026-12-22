"""Finite witnesses, a sharp counterexample, and a construction for all m >= 9."""
from itertools import combinations_with_replacement

# A point mask records the block positions containing that point.
# Witness provenance for m=6,7,8 is given in README.md.
small = {
    5: [183, 347, 621, 1230, 3388, 7649, 7794, 7833, 7943, 7082, 5076],
    6: [127, 911, 3223, 5291, 5573, 5842, 7753, 6884, 3938, 6961, 2552, 1852, 6430],
    7: [127, 1927, 2489, 6347, 7729, 6347, 7729, 1881, 3756, 2914, 3286, 4894, 4894, 5604, 5604],
    8: [127, 1927, 6553, 6826, 7777, 3532, 5074, 5300, 5074, 3532, 127, 5913, 127, 7777, 7431, 3754, 2868],
}

H = [5461, 9830, 10601, 6746, 10901, 6566, 5801, 9626]
seeds = {
    9: H + H[:7] + [63, 10190, 11768, 12179],
    10: 2*H + [63, 4053, 5801, 6566, 6746],
    11: (3*H)[:-1],
    12: 3*H + [H[0]],
}


def widths(B, r):
    return [sum((p >> j) & 1 for p in B) for j in range(r)]


def check(B, r, k):
    assert all(0 < p < (1 << r) for p in B)
    assert all(x & y & z for x, y, z in combinations_with_replacement(set(B), 3))
    assert max(widths(B, r)) <= k


def build(m):
    """Return a covering by sets of point indices 0 through 2m, padding short rows."""
    assert m >= 5
    if m <= 8:
        B = small[m]
        r = 13
    else:
        j, u = divmod(m-9, 4)
        B = seeds[9+u] + j*H
        r = 14
    rows = []
    for i in range(r):
        covered = [z for z, p in enumerate(B) if (p >> i) & 1]
        missing = [z for z, p in enumerate(B) if not ((p >> i) & 1)]
        rows.append(frozenset(covered + missing[:m+1-len(covered)]))
    assert all(len(row) == m+1 for row in rows)
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    for m, B in small.items():
        assert len(B) == 2*m+1 and widths(B, 13) == [m+1]*13
        assert len(set(build(m))) == 13
        check(B, 13, m+1)
        low = sum(p.bit_count() == 6 for p in B)
        if m == 5:
            assert low == 4
        print('m', m, '13 rows, degree-six points', low)
    assert len(H) == 8 and widths(H, 14) == [4]*14
    for m, B in seeds.items():
        assert len(B) == 2*m+1 and set(H) <= set(B)
        check(B, 14, m+1)
        print('m', m, '14 rows, seed widths', widths(B, 14))
    print('PASS. Every increment adds 8 points, 4 per row, and no new type.')
