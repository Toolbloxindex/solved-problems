#!/usr/bin/env python3
"""Replay height controls, thin block gradings, and the genus-two filter."""

from collections import Counter
from math import comb
from time import perf_counter


def add(*polynomials):
    result = Counter()
    for polynomial in polynomials:
        result.update(polynomial)
    return {degree: coeff for degree, coeff in result.items() if coeff}


def multiply(left, right):
    terms = Counter()
    for i, a in left.items():
        for j, b in right.items():
            terms[i + j] += a * b
    return add(terms)


def euler(generators):
    return add(*({a: (-1) ** (m % 2)} for a, m in generators))


def conjugate(generators):
    return sorted((-a, m - 2 * a) for a, m in generators)


def torus_euler(n):
    return {a: (-1) ** ((n - a) % 2) for a in range(-n, n + 1)}


def thin_square(n, level):
    """Petkova §5, p=2, tau=0, n>0. Entries are (N, A')."""
    t = level
    low = [(1 + t, -2 - 2*t), (t, -1 - 2*t),
           (t, -2*t), (t - 1, 1 - 2*t)]
    high = [(1 - 2*n + 3*t, 2*n - 1 - 2*t),
            (-2*n + 3*t, 2*n - 2*t),
            (-2 - 2*n + 3*t, 2*n + 1 - 2*t),
            (-3 - 2*n + 3*t, 2*n + 2 - 2*t)]
    return [sorted((a - n, parity + 2*(a - n)) for parity, a in block)
            for block in (low, high)]


def height_bound(p, q, essential_height):
    return (p * essential_height + (p - 1) * (abs(q) - 1) + 1) // 2


def cable_intervals(p, q, first_peg, last_peg):
    """Integer support endpoints from doubled companion peg coordinates."""
    intervals = []
    for i in range(p):
        shift = (p - 1 - 2*i) * q
        lo = p * first_peg + shift
        hi = p * last_peg + shift
        assert lo % 2 == hi % 2 == 1
        intervals.append(((lo - 1)//2, (hi + 1)//2))
    return sorted(intervals)


def run_controls():
    # HW23 Fig. 5, K1. The input trefoil staircase has A=-1,0,1.
    assert height_bound(2, 1, 2) == 2
    print("HW Fig. 5: right trefoil (2,1) cable, h0=4, g(J)>=2")
    # HKPS Prop. 3.1 and §3: companion has flat essential curve and one square.
    # Outer A values from Prop. 3.1 are independent tabulated checks for p=7.
    published = [(-7, 1), (-6, 2), (-5, 3), (-4, 4),
                 (-3, 5), (-2, 6), (-1, 7)]
    assert cable_intervals(7, -1, -1, 1) == published
    print("HKPS Prop. 3.1: (7,-1) figure-eight cable supports", published)
    for q, expected in [(1, [(-2, 1), (-1, 2)]), (3, [(-3, 0), (0, 3)])]:
        intervals = cable_intervals(2, q, -1, 1)
        assert intervals == expected
        h0 = 2 * height_bound(2, q, 0)
        min_height = min(hi - lo for lo, hi in intervals)
        assert min_height == 3
        genus_one = h0 == 2 and all(max(-lo, hi) > 1 for lo, hi in intervals)
        print(f"Figure-eight (2,{q}) h0={h0} h_min={min_height} "
              f"inessential_intervals={intervals} "
              f"genus_one={'essential trefoil only' if genus_one else 'excluded'}")


def run_thin_audit():
    count = 0
    for n in range(1, 201):
        for t in range(-100, 101):
            low, high = thin_square(n, t)
            support = [(block[0][0], block[-1][0]) for block in (low, high)]
            expected = cable_intervals(2, 2*n + 1, -2*t-1, -2*t+1)
            assert support == expected
            assert conjugate(low) == thin_square(n, -t)[1]
            assert conjugate(high) == thin_square(n, -t)[0]
            box = {2*(-t-1): -1, -2*t: 2, 2*(-t+1): -1}
            box = {a: c * (-1)**(t % 2) for a, c in box.items()}
            assert add(euler(low), euler(high)) == multiply(box, torus_euler(n))
            for block in low, high:
                if max(-block[0][0], block[-1][0]) <= n + 1 and block[-1][0] == n + 1:
                    assert block == low and t == -n
                    assert len([a for a, _ in block if a == n + 1]) == 1
            count += 1
    print(f"Verified {count} thin square (n,level) pairs against peg endpoints, "
          "bigraded conjugation and Alexander multiplication")


def run_thick_witness():
    positive = thin_square(1, -1)[0]
    negative = conjugate(positive)
    shifted = [(a, m + 1) for a, m in positive]
    pool = (positive, negative, shifted, conjugate(shifted))
    assert add(*(euler(block) for block in pool)) == {}
    assert Counter(sum(pool, [])) == Counter(conjugate(sum(pool, [])))
    assert max(abs(a) for block in pool for a, _ in block) == 2
    # Each selected rectangle even has an abstract F2[U,V]-lift.
    # Use the order (source, U-target, V-target, common target).
    ordered = [positive[i] for i in (1, 3, 0, 2)]
    for parity_shift in (0, 1):
        rectangle = [(a, m + parity_shift) for a, m in ordered]
        for reflect in (False, True):
            u, v = 2, 1
            if reflect:
                rectangle = [(-a, m - 2*a) for a, m in rectangle]
                rectangle[1], rectangle[2] = rectangle[2], rectangle[1]
                u, v = v, u
            arrows = {
                0: ((1, u, 0), (2, 0, v)),
                1: ((3, 0, v),),
                2: ((3, u, 0),),
                3: (),
            }
            for source, terms in arrows.items():
                a, m = rectangle[source]
                paths = Counter()
                for target, i, j in terms:
                    b, k = rectangle[target]
                    assert b - i + j == a and k - 2*i == m - 1
                    for end, r, s in arrows[target]:
                        paths[end, i+r, j+s] += 1
                assert all(count % 2 == 0 for count in paths.values())
    print("Synthetic four-summand witness (A,M):", pool)
    print("Synthetic rectangles pass degree and d^2=0 checks over F2[U,V]")


def benchmark(total, thick):
    """Count label subsets for identical profiles and their conjugates.

    First half is the set of blocks with top Alexander 2. The second half
    consists of their conjugates. For thick each side splits by Euler sign.
    """
    half = total // 2
    mask = (1 << half) - 1
    sign_mask = (1 << (half // 2)) - 1
    by_rank = Counter()
    start = perf_counter()
    for choice in range(1, 1 << total):
        right = choice & mask
        left = choice >> half
        size = right.bit_count()
        if size != left.bit_count():
            continue
        if not thick:
            continue
        if (right & sign_mask).bit_count() != (left & sign_mask).bit_count():
            continue
        if 2 * (right & sign_mask).bit_count() == size:
            by_rank[size] += 1
    elapsed = perf_counter() - start
    expected = (sum(comb(half//2, r)**4 for r in range(1, half//2+1))
                if thick else 0)
    assert sum(by_rank.values()) == expected
    return elapsed, expected


if __name__ == "__main__":
    run_controls()
    run_thin_audit()
    run_thick_witness()
    print("pool,components,nonempty_subsets,elapsed_seconds,survivors")
    for size in (8, 12, 16, 20, 24):
        for thick in (False, True):
            seconds, survivors = benchmark(size, thick)
            print(f"{'mixed' if thick else 'thin'},{size},{2**size - 1},"
                  f"{seconds:.6f},{survivors}")
