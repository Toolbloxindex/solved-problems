"""Exact controls and a bounded census of odd-order abelian-kernel constructions."""

import argparse
from collections import Counter
from itertools import combinations, product
from math import gcd, lcm


def conjugacy_sizes(elements, mul, inv):
    unseen = set(elements)
    sizes = Counter()
    conjugators = [(g, inv(g)) for g in elements]
    while unseen:
        x = next(iter(unseen))
        orbit = {mul(mul(g, x), gi) for g, gi in conjugators}
        assert orbit <= unseen
        unseen.difference_update(orbit)
        sizes[len(orbit)] += 1
    assert sum(size * count for size, count in sizes.items()) == len(elements)
    return dict(sorted(sizes.items()))


def split_group(moduli, order, action):
    zero = (0,) * len(moduli)
    vectors = list(product(*(range(n) for n in moduli)))
    powers = [dict(zip(vectors, vectors, strict=True))]
    for j in range(1, order):
        powers.append({v: action(w) for v, w in powers[j - 1].items()})
    assert all(action(powers[-1][v]) == v for v in vectors)
    assert action(zero) == zero
    elements = list(product(vectors, range(order)))

    def mul(left, right):
        v, j = left
        w, k = right
        x = tuple((a + b) % n for a, b, n in zip(v, powers[j][w], moduli, strict=True))
        return x, (j + k) % order

    def inv(element):
        v, j = element
        exponent = (-j) % order
        return tuple(-a % n for a, n in zip(powers[exponent][v], moduli, strict=True)), exponent

    assert any(action(v) != v for v in vectors)
    return elements, mul, inv


def scalar_action(moduli, effective_orders):
    units = [
        next(a for a in range(2, n)
             if pow(a, d, n) == 1 and all(pow(a, i, n) != 1 for i in range(1, d)))
        for n, d in zip(moduli, effective_orders, strict=True)
    ]
    return lambda v: tuple(x * a % n for x, a, n in zip(v, units, moduli, strict=True))


def direct_product(left, right):
    left_elements, lm, li = left
    right_elements, rm, ri = right

    def mul(x, y):
        return lm(x[0], y[0]), rm(x[1], y[1])

    def inv(x):
        return li(x[0]), ri(x[1])

    return list(product(left_elements, right_elements)), mul, inv


def controls():
    frobenius_groups = {}
    for q, p in ((7, 3), (13, 3), (19, 3), (31, 5)):
        group = split_group((q,), p, scalar_action((q,), (p,)))
        sizes = conjugacy_sizes(*group)
        assert sizes == {1: 1, p: (q - 1) // p, q: p - 1}
        print(f"Frobenius C{q}:C{p} order {q*p}, k={sum(sizes.values())}, histogram={sizes}")
        frobenius_groups[q] = group

    for q, c in ((7, 3), (13, 3), (7, 5), (7, 9)):
        cyclic = (list(range(c)), lambda x, y: (x + y) % c, lambda x: -x % c)
        sizes = conjugacy_sizes(*direct_product(frobenius_groups[q], cyclic))
        assert sizes == {1: c, 3: c*(q-1)//3, q: 2*c}
        print(f"Direct product (C{q}:C3)xC{c}, k={sum(sizes.values())}, histogram={sizes}")

    sizes = conjugacy_sizes(*split_group((5, 5), 3, lambda v: (-v[1] % 5, (v[0]-v[1]) % 5)))
    assert sizes == {1: 1, 3: 8, 25: 2}
    print(f"Frobenius C5^2:C3, k={sum(sizes.values())}, histogram={sizes}")

    sizes = conjugacy_sizes(*split_group((7, 19), 9, scalar_action((7, 19), (3, 9))))
    assert sum(sizes.values()) == 9 + 6 + 2 + 12
    print(f"Non-Frobenius (C7xC19):C9, k={sum(sizes.values())}, histogram={sizes}")

    sizes = conjugacy_sizes(*split_group((3, 3), 3, lambda v: ((v[0]+v[1]) % 3, v[1])))
    assert sizes == {1: 3, 3: 8}
    print(f"Modular (C3^2):C3, k={sum(sizes.values())}, histogram={sizes}")


def smallest_prime_factors(limit):
    spf = list(range(limit + 1))
    for p in range(2, len(spf)):
        if p*p > limit:
            break
        if spf[p] != p:
            continue
        for n in range(p*p, len(spf), p):
            if spf[n] == n:
                spf[n] = p
    return spf


def prime_powers(n, spf):
    while n > 1:
        p = spf[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        yield p, exponent


def possible_size(n, action_order, spf):
    return all(pow(p, exponent, action_order) == 1 for p, exponent in prime_powers(n, spf))


def scan(limit, cap):
    spf = smallest_prime_factors(cap * limit)
    targets = {t for t in range(5, limit + 1, 2) if spf[t] == t}
    prime_complement = {}
    cyclic_frobenius = {}
    abelian_frobenius = {}
    two_components = {}
    for d in range(3, cap + 1, 2):
        for t in sorted(targets):
            if t <= d:
                continue
            n = 1 + d*(t-d)
            if spf[d] == d and spf[n] == n:
                prime_complement.setdefault(t, (d, n))
            if all(p % d == 1 for p, _ in prime_powers(n, spf)):
                cyclic_frobenius.setdefault(t, (d, n))
            if possible_size(n, d, spf):
                abelian_frobenius.setdefault(t, (d, n))

        proper_orders = [e for e in range(3, d, 2) if d % e == 0]
        if not proper_orders:
            continue
        component_sizes = {
            e: [n for n in range(1 + 2*e, d*limit + 1, 2*e)
                if gcd(n, d) == 1 and possible_size(n, e, spf)]
            for e in [*proper_orders, d]
        }
        for e, f in combinations(component_sizes, 2):
            if lcm(e, f) != d:
                continue
            for x in component_sizes[e]:
                for y in component_sizes[f]:
                    if x*y > d*limit:
                        break
                    count = d + (x-1)*(d//e)//e + (y-1)*(d//f)//f + (x-1)*(y-1)//d
                    if count in targets:
                        two_components.setdefault(count, (d, e, x, f, y))
    cyclic_bridges = sorted(cyclic_frobenius.keys() - prime_complement.keys())
    noncyclic_bridges = sorted(abelian_frobenius.keys() - cyclic_frobenius.keys())
    split_bridges = sorted(two_components.keys() - abelian_frobenius.keys())
    remaining = sorted(targets - (abelian_frobenius.keys() | two_components.keys()))
    print(f"prime targets {len(targets)} up to {limit}, complement cap {cap}")
    print(f"prime/prime hits {len(prime_complement)}, cyclic-kernel Frobenius hits {len(cyclic_frobenius)}, abelian Frobenius hits {len(abelian_frobenius)}")
    print(f"two-component coprime non-Frobenius hits {len(two_components)}")
    print(f"additional cyclic-kernel hits {len(cyclic_bridges)}; first 10 {[(t, cyclic_frobenius[t]) for t in cyclic_bridges[:10]]}")
    print(f"additional noncyclic-kernel hits {len(noncyclic_bridges)}; first 10 {[(t, abelian_frobenius[t]) for t in noncyclic_bridges[:10]]}")
    print(f"additional split hits outside abelian Frobenius {len(split_bridges)}; first 10 {[(t, two_components[t]) for t in split_bridges[:10]]}")
    print(f"uncovered by both enlarged families {len(remaining)}; first 10 {remaining[:10]}")



def frontier_control():
    """Confirm bounds and explicit witnesses by integer trial division."""
    def trial_prime(n):
        if n < 2:
            return False
        d = 2
        while d*d <= n:
            if n % d == 0:
                return False
            d += 1
        return True

    t = 25_183_979
    assert trial_prime(t)
    for p in range(3, 1049, 2):
        if trial_prime(p):
            assert not trial_prime(p*(t-p) + 1)
    assert trial_prime(1049) and trial_prime(26_416_893_571)
    assert 1049*(t-1049) + 1 == 26_416_893_571
    n = 75_551_929
    assert n == 3*(t-3) + 1 == 31 * 2_437_159
    assert trial_prime(31) and trial_prime(2_437_159)
    unit = 45_230_524
    assert pow(unit, 3, n) == 1
    assert all(gcd(1 - pow(unit, i, n), n) == 1 for i in (1, 2))
    print(f"frontier t={t}: least prime/prime complement 1049, q=26416893571; "
          f"R2 d=3, N={n}, unit={unit}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10_001)
    parser.add_argument("--cap", type=int, default=31)
    args = parser.parse_args()
    if args.limit < 5 or args.cap < 3:
        parser.error("limit must be >= 5 and cap >= 3")
    controls()
    scan(args.limit, args.cap)
    frontier_control()
