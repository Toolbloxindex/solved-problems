"""Find a connected nonbinary nine-point host beyond earlier results."""
from itertools import combinations, permutations
from pathlib import Path


def bits(mask):
    return [1 << i for i in range(9) if mask & (1 << i)]


def describe(mask):
    return "".join(str(bit.bit_length() - 1) for bit in bits(mask))


path = Path(__file__).resolve().parents[1] / "data/stage10/census.tsv"
connected_count = 0
binary_count = 0
witness = None
for row in path.read_text().splitlines():
    host, _, count, *rest = map(int, row.split())
    bases = rest[:count]
    basis_set = set(bases)
    points = rest[count:-1]
    rank = [max((s & b).bit_count() for b in bases) for s in range(512)]
    connected = all(rank[s] + rank[511 ^ s] > 5 for s in range(1, 511))
    connected_count += connected
    minor = None
    for contract in range(512):
        if contract.bit_count() != 3 or rank[contract] != 3:
            continue
        for quartet in combinations(bits(511 ^ contract), 4):
            if all(rank[contract | u | v] == 5 for u, v in combinations(quartet, 2)):
                minor = (contract, sum(quartet))
                break
        if minor:
            break
    binary_count += minor is None
    if not (connected and minor) or witness:
        continue
    for a, b in combinations(bases, 2):
        left = bits(a & ~b)
        right = bits(b & ~a)
        if all(any(a ^ u ^ v not in basis_set or b ^ u ^ v not in basis_set
                   for u, v in zip(left, order)) for order in permutations(right)):
            triangle = next((s for s in range(512) if s.bit_count() == 3 and rank[s] == 2), None)
            if triangle is None:
                continue
            allowed = [
                "".join(describe(v) for v in right if (a ^ u ^ v in basis_set and b ^ u ^ v in basis_set))
                for u in left
            ]
            obstruction = next((subset, set().union(*(set(allowed[i]) for i in subset)))
                               for k in range(1, len(left) + 1)
                               for subset in combinations(range(len(left)), k)
                               if len(set().union(*(set(allowed[i]) for i in subset))) < k)
            witness = host, points, count, minor, triangle, a, b, left, allowed, obstruction
            break

assert witness is not None
host, points, count, minor, triangle, a, b, left, allowed, (subset, neighbors) = witness
print(f"connected={connected_count}; no U2,4 minor={binary_count}")
print(f"host={host}; points={points}; bases={count}; triangle={describe(triangle)}")
print(f"contract={describe(minor[0])}; keep={describe(minor[1])} (U2,4)")
print(f"basis pair {describe(a)} / {describe(b)}; maps {dict(zip(map(describe, left), allowed))}")
print(f"Hall failure for {[describe(left[i]) for i in subset]} -> {sorted(neighbors)}")
