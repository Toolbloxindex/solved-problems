"""Exact controls for Hardin cuts using the literal four-direction cell order."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def literal_cuts(height, width, hardin=True):
    """Return all cut shapes and their numbers of complete filling histories."""
    area = height * width
    neighbors = [(0, -1), (-1, 0)]
    if hardin:
        neighbors.extend([(-1, -1), (-1, 1)])
    predecessors = []
    for row in range(height):
        for col in range(width):
            predecessors.append(sum(
                1 << ((row + dr) * width + col + dc)
                for dr, dc in neighbors
                if 0 <= row + dr < height and 0 <= col + dc < width
            ))
    layers = [{0: 1}]
    transitions = {}
    for _ in range(area):
        following = Counter()
        for mask, count in layers[-1].items():
            successors = [
                mask | (1 << i) for i, need in enumerate(predecessors)
                if not mask & (1 << i) and mask & need == need
            ]
            transitions[mask] = successors
            for successor in successors:
                following[successor] += count
        layers.append(following)

    full = (1 << area) - 1
    suffixes = {full: 1}
    for layer in reversed(layers[:-1]):
        for mask in layer:
            suffixes[mask] = sum(suffixes[child] for child in transitions[mask])
    row_mask = (1 << width) - 1
    cuts = [{
        tuple(((mask >> (i * width)) & row_mask).bit_count()
              for i in range(height)): count * suffixes[mask]
        for mask, count in layer.items()
    } for layer in layers]
    assert all(sum(layer.values()) == suffixes[0] for layer in cuts)
    return suffixes[0], cuts


def site_data(sites, width, p):
    q = 1 - p
    rank = sum(sites)
    binomial = prod(comb(width, x) for x in sites) * p**rank * q**(len(sites)*width-rank)
    vandermonde = prod((a-b)**2 for a, b in combinations(sites, 2))
    denominator = prod((a+b)*(2*width-a-b) for a, b in combinations(sites, 2))
    return binomial * vandermonde, denominator


def control_width(width):
    counts = [literal_cuts(s, width) for s in range(1, min(width+1, 6)+1)]
    controls = 0
    for p in map(Fraction, ("1/6", "9/20", "1/2", "11/20", "5/6")):
        q = 1-p
        previous = None
        for height, (total, cuts) in enumerate(counts, 1):
            area = height * width
            pair_count = comb(height, 2)
            hook = factorial(area) * prod(
                Fraction(factorial(i), factorial(width+i)) for i in range(height)
            )
            scale = Fraction(4**pair_count, hook)
            common = 4**pair_count * prod(comb(width+i, i) for i in range(height))
            strict, top_full, bottom_empty = 0, 0, 0
            for j, layer in enumerate(cuts):
                rank_mass = comb(area, j) * p**j * q**(area-j)
                for shape, count in layer.items():
                    weight = rank_mass * count
                    if shape[0] == width:
                        top_full += weight
                    if shape[-1] == 0:
                        bottom_empty += weight
                    if len(set(shape)) == height:
                        vand_weight, den = site_data(shape, width, p)
                        assert scale * weight == common * vand_weight / den
                        strict += scale * weight
                        controls += 1
                    else:
                        assert shape[0] == width or shape[-1] == 0
            sites = list(combinations(range(width+1), height))
            strict_ranks = {sum(x) for x in sites}
            literal_ranks = {j for j, layer in enumerate(cuts)
                             if any(len(set(shape)) == height for shape in layer)}
            assert strict_ranks == literal_ranks == set(range(pair_count, area-pair_count+1))
            normalizer = sum(site_data(x, width, p)[0] for x in sites)
            norm_product = prod(
                (p*q)**i * factorial(i) * (factorial(width)//factorial(width-i))
                for i in range(height)
            )
            assert normalizer == norm_product
            tilt_prefactor = common * norm_product / width**(2*pair_count)
            mean_pair_product = sum(
                weight / den for weight, den in (site_data(x, width, p) for x in sites)
            ) * width**(2*pair_count) / normalizer
            assert strict == tilt_prefactor * mean_pair_product
            if previous is not None:
                last_full, last_prefactor, last_pair_product, last_strict = previous
                shuffle = comb(area, width)
                assert top_full <= counts[height-2][0] * shuffle * p**width
                assert bottom_empty <= counts[height-2][0] * shuffle * q**width
                k = height-1
                quotient = (4*p*q)**k * Fraction(width+k, width) * prod(
                    1-Fraction(j*j, width*width) for j in range(1, k)
                )
                assert tilt_prefactor == quotient * last_prefactor
                assert mean_pair_product >= last_pair_product
                beta = (p**width+q**width)*4**k*comb(width+k,k)
                assert scale*total/strict <= 1+beta*last_full/(quotient*last_strict)
            previous = scale*total, tilt_prefactor, mean_pair_product, strict
    return controls


def moment_control():
    """Compare exact Krawtchouk moments to closed walks in the binomial Jacobi matrix."""
    n, r, p = 9, 4, Fraction(11, 20)
    q = 1-p
    center = n*p
    site_weights = {sites: site_data(sites, n, p)[0]
                    for sites in combinations(range(n+1), r)}
    total = sum(site_weights.values())
    moments = [sum(weight*sum((x-center)**m for x in sites)
                   for sites, weight in site_weights.items()) / (total*r)
               for m in range(7)]

    def closed_walks(start):
        states = {start: Fraction(1)}
        yield states[start]
        for _ in range(6):
            following = Counter()
            for j, weight in states.items():
                following[j] += weight*(q-p)*j
                if j:
                    following[j-1] += weight*p*q*j*(n-j+1)
                if j < n:
                    following[j+1] += weight
            states = following
            yield states[start]

    assert moments == [sum(entries)/r for entries in
                       zip(*(closed_walks(j) for j in range(r)))]
    return moments[2] / (4*n*r*p*q)


if __name__ == "__main__":
    print("Literal hardin strict cut/bias identities:", sum(map(control_width, range(2, 10))))
    p, q, t = Fraction(11, 20), Fraction(9, 20), Fraction(1, 8)
    endpoint = p**8 * (1+t)**9 / (t*p*q*(1-t*t))
    assert endpoint == Fraction(93206534790699, 117440512000000) < 1
    print("Worst central exponential base to the eighth power:", endpoint)
    total, ranks = literal_cuts(2, 3)
    assert total == 2 and ranks[3] == {(3, 0): 1, (2, 1): 1}
    print("Hardin 2 by 3 at rank 3:", sorted(ranks[3].items()))
    _, ordinary = literal_cuts(2, 3, hardin=False)
    assert ordinary[3] == {(3, 0): 1, (2, 1): 4}
    print("Ordinary 2 by 3 at rank 3:", sorted(ordinary[3].items()))
    print("Jacobi matrix versus direct site moments through degree six; scaled m2:", moment_control())
    print("PASS")
