"""Reproduce the two benchmark families with exact arithmetic."""
from itertools import permutations, product
from json import dumps
from math import lcm, prod
from time import process_time


def p_prime(n, p):
    while n % p == 0:
        n //= p
    return n


def orbits(elements, moves):
    remaining = set(elements)
    while remaining:
        start = remaining.pop()
        orbit = [start]
        for x in orbit:
            for move in moves:
                y = move(x)
                if y in remaining:
                    remaining.remove(y)
                    orbit.append(y)
        yield start, len(orbit)


def sl2(p):
    def upper(x):
        a, b, c, d = x
        return ((a+c) % p, (b+d-a-c) % p, c, (d-c) % p)

    def lower(x):
        a, b, c, d = x
        return ((a-b) % p, b, (a+c-b-d) % p, (b+d) % p)

    elements = [x for x in product(range(p), repeat=4) if (x[0]*x[3]-x[1]*x[2]) % p == 1]
    classes = list(orbits(elements, [upper, lower]))
    # In defining characteristic a matrix is p-regular iff semisimple.
    # A repeated eigenvalue gives a semisimple matrix exactly for the scalars.
    regular = [(x, size) for x, size in classes
               if ((x[0]+x[3])**2-4) % p or (x[1] == x[2] == 0 and x[0] == x[3])]
    order = p * (p*p-1)
    assert len(elements) == order == sum(size for _, size in classes)
    assert len(regular) == p
    degrees = list(range(1, p+1))
    faithful = degrees[1::2]
    largest_square = faithful[-1]**2
    exact_sum = sum(d*d for d in faithful)
    target = (p*p-1)//2
    assert largest_square >= target
    return dict(p=p, group=f"SL2({p})", order=order, classes=len(classes),
                regular_classes=len(regular), degrees=degrees, faithful_degrees=faithful,
                faithful_largest_square=largest_square, faithful_square_sum=exact_sum,
                target=target)


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def cycle_type(g):
    todo = set(range(len(g)))
    lengths = []
    while todo:
        i = todo.pop()
        j = g[i]
        length = 1
        while j != i:
            todo.remove(j)
            j = g[j]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths, reverse=True))


def conjugation(g):
    g_inv = inverse(g)
    return lambda x: compose(g, compose(x, g_inv))


def a5():
    elements = [g for g in permutations(range(5)) if (5-len(cycle_type(g))) % 2 == 0]
    # All even permutations as conjugators provide a direct independent class count.
    classes = sorted((lcm(*cycle_type(x)), size) for x, size in
                     orbits(elements, [conjugation(g) for g in elements]))
    assert classes == [(1, 1), (2, 15), (3, 20), (5, 12), (5, 12)]
    # Atlas/GAP A5 table, independently checked against rank-one defining characteristic and
    # the ordinary restrictions in the cyclic-defect case (see REPORT.md).
    atlas_degrees = {2: [1, 2, 2, 4], 3: [1, 3, 3, 4], 5: [1, 3, 5]}
    results = []
    for p, degrees in atlas_degrees.items():
        regular = [(order, size) for order, size in classes if order % p]
        assert len(degrees) == len(regular)
        square_sum = sum(d*d for d in degrees)
        assert square_sum >= p_prime(60, p)
        results.append(dict(p=p, group="A5", degrees=degrees, regular_classes=regular,
                            square_sum=square_sum, target=p_prime(60, p)))
    return results


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timing", action="store_true")
    args = parser.parse_args()
    rank_one = []
    for p in (3, 5, 7, 11, 23, 47, 97) if args.timing else (3, 5, 7, 11):
        start = process_time()
        if args.timing:
            row = sl2(p)
            row["cpu_seconds"] = round(process_time()-start, 6)
        else:
            row = sl2(p)
        rank_one.append(row)
    print(dumps({"alternating": a5(), "rank_one": rank_one}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
