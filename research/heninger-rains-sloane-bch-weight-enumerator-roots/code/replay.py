"""Exact dual-inclusion and weight-enumerator checks for narrow-sense BCH."""
import argparse
import functools
import json
import math
from pathlib import Path
import subprocess
import time

# Monic polynomials encoded with the coefficient of X**i at bit i.
MODULI = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101,
          6: 0b1000011, 7: 0b10000011, 8: 0x11d, 9: 0x211}


def field_tables(m):
    """Certify primitivity by the full cycle of the residue of X."""
    n = 1 << m
    modulus = MODULI[m]
    powers = []
    a = 1
    for _ in range(n - 1):
        powers.append(a)
        a <<= 1
        if a & n:
            a ^= modulus
    if a != 1 or set(powers) != set(range(1, n)):
        raise ValueError(f"modulus is not primitive for m={m}")
    logs = {a: i for i, a in enumerate(powers)}
    return powers, logs


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return pivots


def anf_degree(word, m):
    """In-place Boolean Möbius transform, packed by monomial support."""
    n = 1 << m
    for bit in range(m):
        step = 1 << bit
        sources = sum(((1 << step) - 1) << i for i in range(0, n, 2 * step))
        word ^= (word & sources) << step
    return max((i.bit_count() for i in range(n) if (word >> i) & 1), default=-1)


def cyclic_generator(exponents, powers, logs):
    """Form the generator from the distinct roots after Frobenius closure."""
    order = len(powers)
    roots = set()
    for j in exponents:
        while j not in roots:
            roots.add(j)
            j = (2 * j) % order
    coeff = [1]
    for j in sorted(roots):
        root_times_coeff = [powers[(j + logs[a]) % order] if a else 0 for a in coeff]
        coeff = [a ^ b for a, b in zip(root_times_coeff + [0], [0] + coeff)]
    if not set(coeff) <= {0, 1}:
        raise AssertionError("generator coefficients are not binary")
    generator = sum(a << i for i, a in enumerate(coeff))
    if generator.bit_length() != len(roots) + 1:
        raise AssertionError("cyclic generator has wrong degree")
    return generator


def rows_for_code(m, t, powers, logs):
    n = 1 << m
    exponents = range(1, 2 * t - 1)
    dual = [(1 << n) - 1]
    for j in exponents:
        values = [powers[(j * logs[a]) % (n - 1)] for a in range(1, n)]
        dual.extend(sum(((value >> bit) & 1) << a for a, value in enumerate(values, 1))
                    for bit in range(m))
    dual_basis = list(echelon(dual).values())
    generator = cyclic_generator(exponents, powers, logs)
    primal_basis = []
    for shift in range(n - generator.bit_length()):
        word = sum(1 << powers[i] for i in range(n - 1) if (generator << shift) >> i & 1)
        primal_basis.append(word | (word.bit_count() & 1))
    if len(dual_basis) + len(primal_basis) != n:
        raise AssertionError("cyclic-generator and parity-check dimensions disagree")
    if any((u & v).bit_count() & 1 for u in dual_basis for v in primal_basis):
        raise AssertionError("cyclic generator fails parity checks")
    return primal_basis, dual_basis


@functools.lru_cache(maxsize=None)
def change_of_basis(n):
    rows = []
    for w in range(n + 1):
        # Coefficients of (1+x)**(n-w) (1-x)**w via its binomial expansion.
        rows.append([sum((-1)**j * math.comb(w, j) * math.comb(n-w, i-j)
                         for j in range(max(0, i+w-n), min(w, i)+1))
                     for i in range(n+1)])
    return rows


def macwilliams(histogram):
    n = len(histogram) - 1
    cardinality = sum(histogram)
    out = [0] * (n + 1)
    for count, weights in zip(histogram, change_of_basis(n)):
        if count:
            for i, value in enumerate(weights):
                out[i] += count * value
    if any(a < 0 or a % cardinality for a in out):
        raise AssertionError("MacWilliams transform gave invalid coefficients")
    return [a // cardinality for a in out]


def reduce_row(row, pivots):
    while row:
        pivot = row.bit_length() - 1
        if pivot not in pivots:
            return row
        row ^= pivots[pivot]
    return 0


def translate(word, direction, n):
    step = 1 << (direction.bit_length() - 1)
    if direction != step:
        raise ValueError("use a coordinate generator of the translation group")
    mask = sum(((1 << step) - 1) << i for i in range(0, n, 2 * step))
    return ((word & mask) << step) | ((word >> step) & mask)


def orbit_cosets(basis, n):
    """Use shifts and complementation on a 16-position coordinate subspace."""
    window = 16
    mask = (1 << window) - 1
    directions = (1, 2, 4, 8)
    pivots = echelon(basis)
    ones = (1 << n) - 1
    if reduce_row(ones, pivots) or any(
        reduce_row(translate(row, d, n), pivots) for row in basis for d in directions
    ):
        raise AssertionError("coset partition requires complement and translation symmetry")

    lifts = {}
    kernel = []
    for row in basis:
        while row & mask:
            lead = (row & mask).bit_length() - 1
            if lead not in lifts:
                lifts[lead] = row
                break
            row ^= lifts[lead]
        else:
            kernel.append(row)
    if len(kernel) + len(lifts) != len(basis) or len(echelon(kernel)) != len(kernel):
        raise AssertionError("restriction split has wrong rank")

    patterns = {0: 0}
    for lift in lifts.values():
        extension = {p ^ (lift & mask): word ^ lift for p, word in patterns.items()}
        patterns.update(extension)
    pending = set(patterns)
    seeds = []
    for pattern in sorted(patterns):
        if pattern not in pending:
            continue
        orbit = {pattern}
        for d in directions:
            orbit.update(translate(p, d, window) for p in tuple(orbit))
        complement = {p ^ mask for p in orbit}
        if not (orbit | complement) <= pending:
            raise AssertionError("restriction orbit exceeds projection or meets a previous orbit")
        pending.difference_update(orbit | complement)
        reflected = 0 if orbit == complement else len(complement)
        seeds.append((len(orbit), reflected, patterns[pattern]))
    return kernel, seeds


@functools.lru_cache(maxsize=None)
def histogram(binary, basis, n, orbit_threshold):
    ones = (1 << n) - 1
    reduced = list(echelon([ones, *basis]).values())
    if len(reduced) != len(basis) or reduced[0] != ones:
        raise AssertionError("all-ones word is absent")
    if len(basis) < orbit_threshold or n < 16:
        vectors, seeds = reduced[1:], [(1, 1, 0)]
    else:
        vectors, seeds = orbit_cosets(basis, n)
    mask = (1 << 64) - 1
    inputs = [f"{n} {len(vectors)}"]
    inputs.extend(f"{row & mask:x} {row >> 64:x}" for row in vectors)
    inputs.extend(f"{mult} {reflect} {row & mask:x} {row >> 64:x}"
                  for mult, reflect, row in seeds)
    started = time.monotonic()
    process = subprocess.run([binary], input="\n".join(inputs), text=True,
                             capture_output=True, check=True)
    elapsed = time.monotonic() - started
    counts = list(map(int, process.stdout.split()))
    if len(counts) != n+1 or sum(counts) != (1 << len(basis)) or counts[0] != 1:
        raise AssertionError("invalid enumerator")
    return counts, elapsed


def verify_row(m, t, powers, logs, binary, cap, orbit_threshold):
    n = 1 << m
    d_prime = 1 << (2*t-1).bit_length()
    k = d_prime.bit_length() - 1
    primal, dual = rows_for_code(m, t, powers, logs)
    degree = max(anf_degree(word, m) for word in dual)
    if degree > k-1:
        raise AssertionError(f"dual inclusion fails for {(m, t)}")
    row = dict(m=m, t=t, d_prime=d_prime, dual_dimension=len(dual),
               primal_dimension=len(primal), dual_anf_degree=degree)
    timings = {}
    histograms = {}
    if binary:
        for name, basis in (("dual", dual), ("primal", primal)):
            if len(basis) <= cap:
                histograms[name], timings[name] = histogram(binary, tuple(basis), n, orbit_threshold)
    if histograms:
        if "dual" in histograms:
            weights = macwilliams(histograms["dual"])
        else:
            weights = histograms["primal"]
        if "primal" in histograms and weights != histograms["primal"]:
            raise AssertionError("primal and transformed dual enumerators disagree")
        if "dual" in histograms and macwilliams(weights) != histograms["dual"]:
            raise AssertionError("inverse MacWilliams check failed")
        if weights[0] != 1 or sum(weights) != 1 << len(primal) or any(weights[1:2*t]):
            raise AssertionError("size, zero-word, or designed distance check failed")
        modulus = 2 * n // d_prime
        for w, count in enumerate(weights):
            expected = 0 if w % d_prime else math.comb(n // d_prime, w // d_prime)
            if (count - expected) % modulus:
                raise AssertionError(f"congruence failed at {(m, t, w)}")
        row.update(enumerated=list(histograms), weights=weights)
    return row, timings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--cap", type=int, default=43)
    parser.add_argument("--min-m", type=int, default=1)
    parser.add_argument("--max-m", type=int, default=7)
    parser.add_argument("--orbit-threshold", type=int, default=28)
    parser.add_argument("--only-t", type=int, help="check a single designed-distance parameter")
    parser.add_argument("--measure", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve() if args.binary else None
    if not 1 <= args.min_m <= args.max_m <= (7 if binary else max(MODULI)):
        parser.error("supported m is 1–7 with enumeration, 1–9 for dimension scan")
    if not 0 <= args.cap <= 62:
        parser.error("cap must be between 0 and 62")
    for m in range(args.min_m, args.max_m + 1):
        powers, logs = field_tables(m)
        for t in range(1, (1 << (m-1)) + 1):
            if args.only_t is not None and t != args.only_t:
                continue
            row, timings = verify_row(m, t, powers, logs, binary, args.cap,
                                      args.orbit_threshold)
            if args.measure and timings:
                row["seconds"] = timings
            print(json.dumps(row, separators=(",", ":"), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
