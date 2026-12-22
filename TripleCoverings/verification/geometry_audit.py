"""Supplementary checks of the two hand arguments, separate from verify.py."""
from itertools import combinations_with_replacement, product, combinations


def three():
    # Positions 0..2 all common, 3..5 / 6..8 / 9..11 private, 12 residual.
    marks = [7 | (7 << k) for k in (3, 6, 9)]
    support = [p for p in range(8192) if p.bit_count() >= 6 and p & 7 and
               all((p & z).bit_count() == 3 for z in marks)]
    one = [p for p in support if (p & 7).bit_count() == 1]
    two = [p for p in support if (p & 7).bit_count() == 2]
    assert len(one) + len(two) == len(support)
    assert all(p.bit_count() == 6 and p & 4096 for p in two)
    pairs = 0
    for u, v in product(one, two):
        if u & 4096 and not (u & v & 7) and all(u & v & z for z in marks):
            pairs += 1
            assert (u & v).bit_count() >= 4
    print("h 3 types", len(one), len(two), "forbidden pairs checked", pairs)


def one():
    # All possible omission type sets. Enumerating directly avoids using Hall.
    six = [206, 316, 481, 626, 665, 775]
    options = [set(a) for k in range(2, 7) for a in combinations(six, k)]
    checks = 0
    for a, b, c in combinations_with_replacement(options, 3):
        if min(len(a|b), len(a|c), len(b|c)) < 3 or len(a|b|c) < 5:
            continue
        checks += 1
        assert any((p & q & r) == 0 for p, q, r in product(a, b, c))
    print("h 1 omission patterns checked", checks)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    three()
    one()
    print("PASS. Both local arguments double-checked.")
