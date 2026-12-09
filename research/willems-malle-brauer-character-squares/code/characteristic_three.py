"""Certify core intervals up to the analytic cutoff and locate finite spin gaps."""
from itertools import combinations
from functools import lru_cache
from json import dumps
from math import factorial, isqrt, prod
from pathlib import Path
from time import process_time


@lru_cache(maxsize=None)
def small_factorial(n):
    return factorial(n)


@lru_cache(maxsize=None)
def class_target(n):
    v3 = 0
    m = n
    while m:
        m //= 3
        v3 += m
    return factorial(n)//(2 * 3**v3)


def core_lattice(limit):
    bound = isqrt(limit)+2
    best = {}
    for a in range(-bound, bound+1):
        for b in range(-bound, bound+1):
            c = -a-b
            n = 3*(a*a+b*b+c*c)//2+b+2*c
            if not 5 <= n <= limit:
                continue
            shift = -min(a, b, c)
            beta = sorted(3*j+i for i,t in enumerate((a,b,c)) for j in range(shift+t))
            while beta and beta[0] == 0:
                beta = [x-1 for x in beta[1:]]
            shape = [x-i for i,x in enumerate(beta)][::-1]
            assert sum(shape) == n
            numerator = factorial(n)*prod(y-x for x,y in combinations(beta,2))
            degree, remainder = divmod(numerator, prod(small_factorial(x) for x in beta))
            assert remainder == 0
            if len(shape) == shape[0] and shape == [sum(x > i for x in shape) for i in range(len(shape))]:
                assert degree % 2 == 0
                degree //= 2
            if n not in best or degree > best[n][0]:
                best[n] = degree, shape
    return best


def alternating_18_sums():
    result = {}
    for line in Path("data/alternating-gap.txt").read_text().splitlines():
        if line.startswith(("ROW A 18 3 ", "ROW 2.A 18 3 ")):
            parts = line.split()
            result[parts[1]] = int(parts[6])
    assert set(result) == {"A", "2.A"}
    return result


def finite_ordinary(sums):
    cores = core_lattice(665)
    failures = []
    lattice_cases = 0
    for n in range(19, 651):
        threshold = class_target(n)
        if sums["A"] >= threshold:
            continue
        if not any((d // (small_factorial(m)//small_factorial(n)) if m > n else d)**2 >= threshold
                   for m, (d, _) in cores.items() if m <= n+15):
            failures.append(n)
        else:
            lattice_cases += 1
    assert not failures
    # In each intervening gap the big degree at the left endpoint gives
    # a decreasing ratio to the target. The divided degree from the right
    # gives an increasing squared ratio since n^2/n_{3'} >= 1.
    for k in range(26, 44):
        n, num, den = core_factors(k, "A")
        end, next_num, next_den = core_factors(k+1, "A")
        d = factorial(n)*num//den
        lo, hi = n, end
        while lo < hi:
            mid = (lo+hi)//2
            if d*d >= class_target(mid):
                lo = mid+1
            else:
                hi = mid
        if lo < end:
            assert (factorial(lo)*next_num)**2 >= class_target(lo)*next_den**2
    return dict(first=19, last=1892, lattice_witnesses=lattice_cases,
                mixed_staircase_intervals=18)


def core_factors(k, kind, residue=1):
    if kind == "A":
        n = k*(k-1)
        return n, 3**(n//2)*prod(small_factorial(i) for i in range(k)), prod(
            small_factorial(3*i) for i in range(k))
    parts = tuple(3*i+residue for i in range(k))
    n = sum(parts)
    split = (n-k) % 2 == 0
    numerator = 2**((n-k)//2) * prod(b-a for a,b in combinations(parts,2))
    denominator = (2 if split else 1) * prod(a+b for a,b in combinations(parts,2)) * prod(
        small_factorial(a) for a in parts)
    return n, numerator, denominator


def spin_degree(k, residue):
    n, num, den = core_factors(k, "2.A", residue)
    degree, remainder = divmod(factorial(n)*num, den)
    assert remainder == 0
    return n, degree


def finite_spin(sums):
    cores = sorted(spin_degree(k,r) for k in range(2, 22) for r in (1,2))
    failures = []
    for n in range(19, 501):
        threshold = class_target(n)
        if sums["2.A"] >= threshold:
            continue
        if not any((d // (small_factorial(m)//small_factorial(n)) if m > n else d)**2 >= threshold
                   for m,d in cores if m <= n+15):
            failures.append(n)
    # At n=20 use both defect-zero spin characters of 2.A22 from the
    # even strict partition (10,7,4,1), and the index-squared transfer.
    assert 20 in failures
    m, source_degree = spin_degree(4, 1)
    assert m == 22 and (m-4) % 2 == 0
    assert 2*source_degree**2 >= class_target(20)*(22*21)**2

    # Fayers–Morotti, discussion after Conjecture 3.7 and Lemma 6.6:
    # adding 3a to the largest part of a 3-bar core gives a
    # homogeneous spin module. With no part divisible by 3 its
    # ordinary spin constituents for 2.A_n stay simple (Proposition 3.2).
    assert set(failures) == {20, 30, 31, 46}
    witnesses = []
    for k, residue, a, ns in ((4, 2, 1, (30,31)), (5, 2, 2, (46,))):
        parts = [3*i+residue for i in range(k)]
        parts[-1] += 3*a
        m, d = spin_degree_of_parts(parts)
        for n in ns:
            assert m <= n and d*d >= class_target(n)
        witnesses.append(dict(parts=parts[::-1], degree=d, source_n=m, target_ns=ns))
    return dict(unresolved_without_extra_witnesses=failures, extra_witnesses=witnesses,
                n20_source_degree=source_degree, n20_source_multiplicity=2)


def spin_degree_of_parts(parts):
    n = sum(parts)
    d, remainder = divmod(
        factorial(n)*2**((n-len(parts))//2)*prod(b-a for a,b in combinations(parts,2)),
        prod(factorial(a) for a in parts)*prod(b+a for a,b in combinations(parts,2)),
    )
    assert remainder == 0
    return n, d//2 if (n-len(parts)) % 2 == 0 else d


def tail_intervals(kind):
    if kind == "A":
        params = [(k, 0) for k in range(44, 258)]
    else:
        params = [(k, r) for k in range(18, 257) for r in (1,2)][1:]
    sizes_and_factors = [core_factors(k, kind, r) for k,r in params]
    finite_endpoint = 1892 if kind == "A" else 500
    assert sizes_and_factors[0][0] <= finite_endpoint+1 <= sizes_and_factors[1][0]
    base_target = 1
    old_source = 0
    checked = 0
    for (n, num, den), (next_n, _, _) in zip(sizes_and_factors, sizes_and_factors[1:]):
        base_target *= prod_p_prime(old_source+1, n+1)
        # Cancel one n!_{3'} from both sides of the endpoint comparison.
        v3 = 0
        m = n
        while m:
            m //= 3
            v3 += m
        assert (2*base_target * 3**(2*v3) * num**2
                >= prod_p_prime(n+1, next_n)*den**2), (kind, n, next_n)
        old_source = n
        checked += 1
    return dict(intervals=checked, first=sizes_and_factors[0][0],
                last=sizes_and_factors[-1][0]-1)


def prod_p_prime(first, stop):
    result = 1
    for a in range(first, stop):
        while a % 3 == 0:
            a //= 3
        result *= a
    return result


if __name__ == "__main__":
    start = process_time()
    sums = alternating_18_sums()
    result = {"ordinary_finite": finite_ordinary(sums), "spin_finite": finite_spin(sums)}
    for group in ("A", "2.A"):
        before = process_time()
        result[group] = tail_intervals(group)
        result[group]["cpu_seconds"] = round(process_time()-before, 6)
    result["total_cpu_seconds"] = round(process_time()-start, 6)
    print(dumps(result, indent=2))
