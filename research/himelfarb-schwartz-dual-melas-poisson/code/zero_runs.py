"""Compare the exact reciprocal-pair maximum with direct Melas window counts."""
import argparse
import csv
from math import gcd
from pathlib import Path

from verify import extend_linear, powers, trace_polynomial, window_maps


def exact_degrees(order, degree):
    """Count elements by exact subfield degree in a cyclic subgroup."""
    counts = {}
    for e in range(1, degree + 1):
        if degree % e == 0:
            counts[e] = gcd(order, (1 << e) - 1) - sum(
                count for subdegree, count in counts.items() if e % subdegree == 0
            )
    return counts[degree]


def pair_types(d):
    if d == 1:  # X is excluded, and X+1 is self-reciprocal.
        return 0
    irreducibles = exact_degrees((1 << d) - 1, d)
    self_reciprocal = exact_degrees((1 << (d//2)) + 1, d) if d % 2 == 0 else 0
    total = irreducibles - self_reciprocal
    assert total >= 0 and total % (2 * d) == 0
    return total // (2 * d)


def maxima(limit):
    best = [1] + [0] * (limit - 1)
    for d in range(1, limit):
        for _ in range(min(pair_types(d), (limit-1)//d)):
            previous = best.copy()
            for cost, product in enumerate(previous):
                if not product:
                    continue
                for multiplicity, used in enumerate(range(cost+d, limit, d), 1):
                    best[used] = max(best[used], (multiplicity+1) * product)
    return [max((m-cost)*best[cost] for cost in range(m)) for m in range(1, limit+1)]


def direct(k, polynomial):
    q, n = 1 << k, (1 << k) - 1
    power = powers(k, polynomial)
    trace = extend_linear([trace_polynomial(1 << j, k, polynomial) for j in range(k)])
    log, first, inverse = window_maps(k, power, trace, (1, -1))
    max_extra = min(3, k - 1)
    counts = [[0] * q for _ in range(max_extra+1)]
    for e, x in enumerate(power):
        y = inverse[first[x]]
        assert y
        second_exp = log[y]
        c = power[(e + second_exp) % n]
        counts[0][c] += 1
        for extra in range(1, max_extra+1):
            j = k + extra - 1
            if trace[power[(e+j) % n] ^ power[(second_exp-j) % n]]:
                break
            counts[extra][c] += 1
    return [max(row) for row in counts]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    args = parser.parse_args()
    with args.scan.open(newline="") as stream:
        fields = sorted({(int(row["k"]), int(row["modulus"])) for row in csv.DictReader(stream)
                         if row["family"] == "melas"})
    values = maxima(max(k for k, _ in fields))
    print("k,modulus,s,zero_run_max,dynamic_program_max")
    for k, polynomial in fields:
        for s, computed in enumerate(direct(k, polynomial)):
            expected = values[k-s-1]
            assert computed == expected
            print(f"{k},{polynomial},{s},{computed},{expected}")
