"""Exact conjugation orbits and commuting-pair rank sums. Python 3.10+."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod
from time import process_time


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(g):
    result = [0] * len(g)
    for i, j in enumerate(g):
        result[j] = i
    return tuple(result)


def cycles(degree, *parts):
    result = list(range(degree))
    for cycle in parts:
        for i, point in enumerate(cycle):
            result[point - 1] = cycle[(i + 1) % len(cycle)] - 1
    return tuple(result)


def closure(identity, generators):
    elements = [identity]
    seen = {identity}
    for x in elements:
        for g in generators:
            y = compose(g, x)
            if y not in seen:
                elements.append(y)
                seen.add(y)
    return elements


def orbit_sizes(elements, generators):
    unseen = set(elements)
    inverse_generators = [inverse(g) for g in generators]
    sizes = []
    for rep in elements:
        if rep not in unseen:
            continue
        unseen.remove(rep)
        orbit = [rep]
        for x in orbit:
            for g, gi in zip(generators, inverse_generators):
                y = compose(compose(g, x), gi)
                if y in unseen:
                    unseen.remove(y)
                    orbit.append(y)
        sizes.append(len(orbit))
    assert not unseen and sum(sizes) == len(elements)
    return sorted(sizes)


def prime_powers(n):
    p = 2
    while p * p <= n:
        order = 1
        while n % p == 0:
            order *= p
            n //= p
        if order > 1:
            yield p, order
        p += 1
    if n > 1:
        yield n, n


def sylow(elements, p, order):
    identity = elements[0]
    generators = []
    subgroup = {identity}
    while len(subgroup) < order:
        for x in elements:
            if x in subgroup:
                continue
            power = x
            for _ in range(p - 1):
                power = compose(power, x)
            if power not in subgroup:
                continue
            xi = inverse(x)
            if any(compose(compose(x, g), xi) not in subgroup for g in generators):
                continue
            generators.append(x)
            extension = closure(identity, generators)
            assert len(extension) == p * len(subgroup)
            subgroup = set(extension)
            break
        else:
            raise ValueError(f"Sylow ascent failed for {p}")
    return generators, closure(identity, generators)


def commuting_class_number(elements):
    count = sum(compose(x, y) == compose(y, x) for x in elements for y in elements)
    result, remainder = divmod(count, len(elements))
    assert remainder == 0
    return result


def direct(name, generators, expected_order, expected=None, crosscheck=False):
    started = process_time()
    group = closure(tuple(range(len(generators[0]))), generators)
    assert len(group) == expected_order, (name, len(group), expected_order)
    sizes = orbit_sizes(group, generators)
    local = []
    for p, order in prime_powers(len(group)):
        pgens, subgroup = sylow(group, p, order)
        local_sizes = orbit_sizes(subgroup, pgens)
        if crosscheck:
            assert len(local_sizes) == commuting_class_number(subgroup)
        local.append((p, order, local_sizes))
    if crosscheck:
        assert len(sizes) == commuting_class_number(group)
    counts = tuple(len(s) for _, _, s in local)
    if expected is not None:
        assert (len(sizes), counts) == expected, (name, len(sizes), counts)
    rhs = prod(counts)
    print(f"{name}: order={len(group)} k={len(sizes)} product={rhs}"
          f" classes={sizes} sylows={local} ratio={Fraction(len(sizes), rhs)}", flush=True)
    print(f"  # cpu_seconds={process_time() - started:.6f}", flush=True)
    return len(sizes), rhs


def vectors(p, d):
    return list(product(range(p), repeat=d))


def action(p, rows, projective=False):
    basis = vectors(p, len(rows))
    if projective:
        basis = [v for v in basis if next((x for x in v if x), 0) == 1]
    positions = {v: i for i, v in enumerate(basis)}
    images = []
    for v in basis:
        image = tuple(sum(a * b for a, b in zip(row, v)) % p for row in rows)
        if projective:
            scalar = pow(next(x for x in image if x), -1, p)
            image = tuple(x * scalar % p for x in image)
        images.append(positions[image])
    assert len(set(images)) == len(basis)
    return tuple(images)


def linear2(p, diagonal=None, projective=False):
    matrices = [((1, 1), (0, 1)), ((0, -1), (1, 0))]
    if diagonal is not None:
        matrices.append(((diagonal, 0), (0, 1)))
    return [action(p, rows, projective) for rows in matrices]


def rank(columns, p, d):
    pivots = {}
    for c in columns:
        for i in range(d):
            x = c[i]
            if x == 0:
                continue
            if i not in pivots:
                inv = pow(x, -1, p)
                pivots[i] = tuple(a * inv % p for a in c)
                break
            c = tuple((a - x * b) % p for a, b in zip(c, pivots[i]))
        if len(pivots) == d:
            break
    return len(pivots)


def rank_histogram(elements, p, d, sign_block=False):
    basis = vectors(p, d)
    positions = {v: i for i, v in enumerate(basis)}
    units = [tuple(int(i == j) for j in range(d)) for i in range(d)]
    columns = {h: [tuple((a - b) % p for a, b in zip(basis[h[positions[v]]], v))
                   for v in units] for h in elements}
    if sign_block:
        assert (p, d) == (2, 2)
        odd = {h: sum(x > y for i, x in enumerate(h) for y in h[i + 1:]) % 2
               for h in elements}
    histogram = Counter()
    for i, x in enumerate(elements):
        for j in range(i + 1):
            y = elements[j]
            if j != i and compose(x, y) != compose(y, x):
                continue
            if sign_block:
                fixed = 1 if odd[x] or odd[y] else 2
            else:
                fixed = d - rank(columns[x] + columns[y], p, d)
            histogram[fixed] += 1 if j == i else 2
    return dict(sorted(histogram.items()))


def direct_affine(generators, p, d, copies, sign_block=False):
    basis = vectors(p, d)
    width = len(basis)
    positions = {v: i for i, v in enumerate(basis)}
    if sign_block:
        assert (p, d) == (2, 2)
        swap = action(2, ((0, 1), (1, 0)))
        identity = tuple(range(4))
        # The extra first block records H faithfully and has no translations.
        linear = [h + tuple(width * j + i for j in range(1, copies + 1)
                           for i in (swap if sum(x > y for i, x in enumerate(h)
                                                for y in h[i + 1:]) % 2 else identity))
                  for h in generators]
        block_start = 1
    else:
        linear = [tuple(width * j + i for j in range(copies) for i in h)
                  for h in generators]
        block_start = 0
    degree = width * (copies + block_start)
    for block in range(block_start, copies + block_start):
        for i in range(d):
            translation = list(range(degree))
            for j, v in enumerate(basis):
                w = v[:i] + ((v[i] + 1) % p,) + v[i + 1:]
                translation[block * width + j] = block * width + positions[w]
            linear.append(tuple(translation))
    return linear


def evaluate(histogram, p, copies, order):
    result, remainder = divmod(sum(n * p ** (fixed * copies)
                                   for fixed, n in histogram.items()), order)
    assert remainder == 0
    return result


def affine(name, generators, p, d, order, sign_block=False):
    started = process_time()
    h = closure(tuple(range(p ** d)), generators)
    assert len(h) == order
    local = [(q, power, *sylow(h, q, power)) for q, power in prime_powers(order)]
    t = next((elements for q, _, _, elements in local if q == p), [h[0]])
    h_hist = rank_histogram(h, p, d, sign_block)
    t_hist = rank_histogram(t, p, d, sign_block)
    other = [(q, power, len(orbit_sizes(elements, qgens)))
             for q, power, qgens, elements in local if q != p]
    m = prod(k for _, _, k in other)
    print(f"{name}: char={p} block_dim={d} |H|={order} |T|={len(t)}"
          f" hist_H={h_hist} hist_T={t_hist} other_sylows={other}")
    # Clear the denominators in m*k(V:T) - k(V:H), then set X=p**copies.
    coefficients = [m * order * t_hist.get(i, 0) - len(t) * h_hist.get(i, 0)
                    for i in range(d + 1)]
    # Coefficients in Y=X-p prove the inequality for every X >= p if nonnegative.
    shifted = [sum(comb(j, i) * p ** (j - i) * coefficients[j]
                   for j in range(i, d + 1)) for i in range(d + 1)]
    assert min(shifted) >= 0
    print(f"  cleared gap coefficients low-to-high={coefficients} shifted={shifted}")
    for copies in (1, 2, 3, 4, 8, 16, 32, 64):
        group_order = order * p ** (d * copies)
        k = evaluate(h_hist, p, copies, order)
        rhs = m * evaluate(t_hist, p, copies, len(t))
        print(f"  copies={copies} order={group_order} k={k} product={rhs}"
              f" ratio={Fraction(k, rhs)}")
        if (copies <= 2 and group_order <= 12000) or (copies == 3 and
                (name == "GL2(3) natural" or sign_block)):
            enumerated = direct(name + f" direct x{copies}",
                                direct_affine(generators, p, d, copies, sign_block),
                                group_order, crosscheck=group_order <= 100)
            assert enumerated == (k, rhs)
        if sign_block and copies == 3:
            assert (k, rhs) == (108, 132)
    print(f"  # cpu_seconds={process_time() - started:.6f}", flush=True)


def controls():
    direct("S4", [cycles(4, (1, 2)), cycles(4, (1, 2, 3, 4))], 24, (5, (5, 3)), True)
    direct("A5", [cycles(5, (1, 2, 3)), cycles(5, (1, 2, 3, 4, 5))], 60,
           (5, (4, 3, 5)), True)
    direct("SL2(3)", linear2(3), 24, (7, (5, 3)), True)
    direct("GL2(3)", linear2(3, -1), 48, (8, (7, 3)), True)


def simple():
    for q in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        primitive = next(a for a in range(2, q) if len({pow(a, i, q) for i in range(q-1)}) == q-1)
        order = q * (q * q - 1)
        direct(f"PSL2({q})", linear2(q, projective=True), order // 2, crosscheck=q <= 7)
        direct(f"PGL2({q})", linear2(q, primitive, projective=True), order, crosscheck=q <= 7)
    # ATLAS of Finite Group Representations, M11, standard generators.
    direct("M11", [cycles(11, (2, 10), (4, 11), (5, 7), (8, 9)),
                   cycles(11, (1, 4, 3, 8), (2, 5, 6, 9))], 7920)
    # ATLAS, M12G1-p12bB0, standard generators.
    direct("M12", [cycles(12, (2, 3), (5, 6), (8, 9), (11, 12)),
                    cycles(12, (1, 2, 4), (3, 5, 7), (6, 8, 10), (9, 11, 12))], 95040)


def affine_scan():
    s3 = linear2(2)
    s4 = [action(2, rows) for rows in (
        ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
        ((1, 0, 0), (0, 0, 1), (0, 1, 0)),
        ((1, 0, 0), (0, 1, 1), (0, 0, 1)),
    )]
    gl3 = [action(2, rows) for rows in (
        ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
        ((0, 1, 0), (0, 0, 1), (1, 0, 0)),
    )]
    for name, g, p, d, order in (
        ("S3 natural", s3, 2, 2, 6),
        ("SL2(3) natural", linear2(3), 3, 2, 24),
        ("GL2(3) natural", linear2(3, -1), 3, 2, 48),
        ("S4 natural parabolic", s4, 2, 3, 24),
        ("GL3(2) natural", gl3, 2, 3, 168),
        ("GL2(5) natural", linear2(5, 2), 5, 2, 480),
    ):
        affine(name, g, p, d, order)
    affine("S3 inflated swap", s3, 2, 2, 6, sign_block=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["controls", "simple", "affine"])
    {"controls": controls, "simple": simple, "affine": affine_scan}[parser.parse_args().suite]()
