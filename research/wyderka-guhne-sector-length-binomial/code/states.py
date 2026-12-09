"""Exact Pauli arithmetic and deterministic graph/tensor-product probes."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

from sector_lp import dot, purity_rows, shadow_rows


def pauli_expectations(n, amplitudes):
    norm = sum(a*a for a in amplitudes.values())
    for x, z in product(range(2**n), repeat=2):
        numerator = sum((-1)**((j & z).bit_count()) * a * amplitudes.get(j ^ x, 0)
                        for j, a in amplitudes.items())
        phase = (x & z).bit_count() % 4
        # All input amplitudes are real integers. Odd phases have zero numerator.
        if phase % 2:
            assert numerator == 0
        yield x, z, Q(numerator * (-1)**(phase // 2), norm)


def marginal_purities(n, amplitudes):
    norm = sum(a*a for a in amplitudes.values())
    out = []
    for mask in range(2**n):
        groups = {}
        for j, a in amplitudes.items():
            groups.setdefault(j & ~mask, []).append((j & mask, a))
        marginal = Counter()
        for group in groups.values():
            for (i, a), (j, b) in product(group, repeat=2):
                marginal[i, j] += a*b
        out.append(Q(sum(a*a for a in marginal.values()), norm**2))
    return out


def verify_pauli(n, amplitudes):
    norm = sum(a*a for a in amplitudes.values())
    paulis = list(pauli_expectations(n, amplitudes))
    sectors = [Q(0)] * (n + 1)
    reconstructed = Counter()
    for x, z, value in paulis:
        sectors[(x | z).bit_count()] += value**2
        if value:
            phase = (x & z).bit_count() % 4
            assert phase % 2 == 0
            for j in range(2**n):
                reconstructed[j ^ x, j] += value * (-1)**(phase//2 + (j & z).bit_count())
    for i, j in product(range(2**n), repeat=2):
        assert Q(reconstructed[i, j], 2**n) == Q(amplitudes.get(i, 0)*amplitudes.get(j, 0), norm)
    assert sum(sectors) == 2**n
    purities = marginal_purities(n, amplitudes)
    summed = [Q(0)] * (n + 1)
    shadows_from_reductions = [Q(0)] * (n + 1)
    all_sites = 2**n - 1
    for mask, purity in enumerate(purities):
        weight = mask.bit_count()
        assert purity == purities[all_sites ^ mask]
        summed[weight] += purity
        for t in range(2**n):
            shadows_from_reductions[t.bit_count()] += (-1)**((mask & ~t).bit_count()) * purity
    mac = [summed[m] - summed[n-m] for m in range(n + 1)]
    assert all(value == 0 for value in mac)
    assert all(dot(row, sectors) == 0 for row in purity_rows(n))
    shadows = [Q(dot(row, sectors), 2**n) for row in shadow_rows(n)]
    assert shadows == shadows_from_reductions and min(shadows) >= 0
    return {'sectors': list(map(str, sectors)), 'M': list(map(str, mac)), 'B': list(map(str, shadows))}


def adjacency(n, edges):
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    return neighbors


def graph_sectors(neighbors, kmax):
    """The stabilizer indexed by S has support S union Odd(S)."""
    sectors = [1] + [0] * kmax

    def visit(start, support, odd, size):
        for j in range(start, len(neighbors)):
            extended = support | (1 << j)
            parity = odd ^ neighbors[j]
            weight = (extended | parity).bit_count()
            if weight <= kmax:
                sectors[weight] += 1
            # The support union can shrink if future neighbors cancel, so only
            # the number of selected vertices is available for pruning.
            if size < kmax:
                visit(j + 1, extended, parity, size + 1)

    visit(0, 0, 0, 1)
    return tuple(sectors)


def convolve(a, b, kmax):
    return tuple(sum(a[j]*b[k-j] for j in range(k + 1) if j < len(a) and k-j < len(b))
                 for k in range(min(kmax, len(a)+len(b)-2) + 1))


def graph_families(n):
    pairs = list(combinations(range(n), 2))
    yield 'empty', []
    yield 'complete', pairs
    yield 'path', [(i, i+1) for i in range(n-1)]
    yield 'cycle', [(i, (i+1) % n) for i in range(n)]
    yield 'star', [(0, i) for i in range(1, n)]
    yield 'wheel', [(i, i % (n-1)+1) for i in range(1, n)] + [(0, i) for i in range(1, n)]
    for left in range(2, n//2 + 1):
        yield f'bipartite-{left}', [(i, j) for i, j in pairs if i < left <= j]
    for steps in ((1, 2), (1, 3), (2, 3), (1, 2, 3)):
        yield f'circulant-{steps}', [(i, j) for i, j in pairs
                                     if min(j-i, n-j+i) in steps]
    for probability in (10, 25, 50, 75, 90):
        for sample in range(3):
            rng = Random(10000*n+100*probability+sample)
            yield f'random-{probability}-{sample}', [edge for edge in pairs if rng.randrange(100) < probability]


def partitions(n, least=1):
    if n == 0:
        yield ()
    for size in range(least, n+1):
        for tail in partitions(n-size, size):
            yield (size, *tail)


def ghz_sectors(n):
    return tuple((comb(n, k) if k % 2 == 0 else 0) + (2**(n-1) if k == n else 0)
                 for k in range(n+1))


def graph_probe(n, kmax=6):
    values = {name: graph_sectors(adjacency(n, edges), kmax)
              for name, edges in graph_families(n)}
    # Cache GHZ, Bell, product, AME5 and AME6 block enumerators. At sizes 5 and
    # 6 allow either a GHZ block or an AME block, including repeated blocks.
    pool = {size: [('GHZ'+str(size), ghz_sectors(size)[:kmax+1])]
            for size in range(1, n+1)}
    pool[5].append(('AME5', (1, 0, 0, 10, 15, 6)))
    pool[6].append(('AME6', (1, 0, 0, 0, 45, 0, 18)))
    for parts in partitions(n):
        for blocks in product(*(pool[size] for size in parts)):
            labels = '*'.join(sorted(name for name, _ in blocks))
            if labels not in values:
                enumerator = (1,)
                for _, polynomial in blocks:
                    enumerator = convolve(enumerator, polynomial, kmax)
                values[labels] = enumerator
    summary = {}
    for k in range(4, kmax+1):
        score = max(a[k] for a in values.values())
        summary[k] = {'max': score, 'binomial': comb(n,k),
                      'violations': sum(a[k] > comb(n,k) for a in values.values()),
                      'example': next(name for name, a in values.items() if a[k] == score)}
    return values, summary
