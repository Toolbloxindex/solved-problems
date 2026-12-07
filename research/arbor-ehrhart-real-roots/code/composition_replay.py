"""Second finite-census implementation using subsets, Lagrange and rational Sturm."""
import argparse
from functools import cache
from hashlib import sha256
from math import comb

from arbor import divide, multiply, primitive, sign_signature, sturm, value, variations
from composition_families import subset_count


def cut_masks(n):
    for mask in range(1 << (n - 1)):
        boundaries = (0, *(j for j in range(1, n) if mask & (1 << (j - 1))), n)
        yield tuple(b - a for a, b in zip(boundaries, boundaries[1:]))


@cache
def lagrange_bases(n):
    bases = []
    for m in range(n + 1):
        p = ((-1) ** (n - m) * comb(n, m),)
        for j in range(n + 1):
            if j != m:
                p = multiply(p, (-j, 1))
        bases.append(p)
    return bases


def polynomial(parts):
    n = sum(parts)
    values = [subset_count(parts, m) for m in range(n + 1)]
    return primitive(tuple(
        sum(v * basis[k] for v, basis in zip(values, lagrange_bases(n)))
        for k in range(n + 1)
    ))


def verify(p):
    assert len(p) > 1 and p[0] > 0
    q, remainder = divide(p, (1, 1))
    # Every composition has a simple root at -1.
    assert not remainder and value(q, -1) != 0
    chain = sturm(q)
    if len(chain[-1]) > 1:
        q, remainder = divide(q, chain[-1])
        assert not remainder
        chain = sturm(q)
    left = sign_signature(chain, -1)
    right = sign_signature(chain, 0)
    assert variations(left) - variations(right) == len(q) - 1


def replay(start, end):
    for n in range(start, end + 1):
        certificate = sha256()
        total = 0
        for parts in cut_masks(n):
            p = polynomial(parts)
            assert len(p) == n + 1
            verify(p)
            certificate.update(f"{parts}:{p}\n".encode("ascii"))
            total += 1
        assert total == 2 ** (n - 1)
        print(f"size {n}: {total} compositions passed, SHA-256 {certificate.hexdigest()}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    args = parser.parse_args()
    replay(args.start, args.end)
