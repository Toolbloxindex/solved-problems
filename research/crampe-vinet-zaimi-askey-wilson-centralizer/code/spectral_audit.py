"""Enumerate allowed simple spectra without evaluating the Laurent polynomials."""

from itertools import combinations_with_replacement, product
import argparse
import json
import time

from probe import couple, multiplicities


def exponents(a, b, c, d):
    return sorted((a + b, abs(a - b), c + d, abs(c - d)))


def audit(cutoff):
    triples = sectors = candidates = 0
    for spins in combinations_with_replacement(range(cutoff + 1), 3):
        triples += 1
        a, b, c = spins
        for k, expected_dimension in multiplicities(spins).items():
            sectors += 1
            targets = (exponents(a+1, b+1, c+1, k+1),
                       exponents(b+1, c+1, a+1, k+1),
                       exponents(a+1, c+1, b+1, k+1))
            allowed = []
            genuine = []
            for first, second, third in ((a, b, c), (b, c, a), (a, c, b)):
                physical = {r for r in couple(first, second) if k in couple(r, third)}
                genuine.append(min(physical))
                # Test even the enlarged set that allows a zero difference
                # regardless of whether an actual zero-difference edge exists.
                if k in couple(first, second):
                    physical.add(k)
                allowed.append(physical)
            found = []
            for dimension in range(1, min(map(len, allowed)) + 1):
                starts = [[r for r in sorted(channel)
                           if all(r + 2*i in channel for i in range(dimension))]
                          for channel in allowed]
                for x, y, z in product(*starts):
                    candidates += 1
                    u, v, w = x+dimension, y+dimension, z+dimension
                    if (exponents(dimension, u, v, w),
                        exponents(dimension, v, w, u),
                        exponents(dimension, w, u, v)) == targets:
                        found.append((dimension, x, y, z))
            if found != [(expected_dimension, *genuine)]:
                raise ArithmeticError((spins, k, allowed, found))
    return {"twice_spin_cutoff": cutoff, "triples": triples, "sectors": sectors,
            "candidate_spectra_examined": candidates}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, default=12)
    start = time.process_time()
    result = audit(parser.parse_args().cutoff)
    result["cpu_seconds"] = time.process_time() - start
    print(json.dumps(result))
