"""Independent checks for RESULT-2, using intersections of dual hyperplanes.

A point is encoded by its base-q coordinate digits. For GF(4) the digits are
polynomials modulo x^2+x+1. Flat dimensions are read from their cardinalities.
No stage-2 replay code is imported.
"""
from collections import Counter
from itertools import combinations, product
from random import Random


class Geometry:
    def __init__(self, q, d):
        self.q = q
        self.d = d
        self.vectors = list(product(range(q), repeat=d))
        self.ids = {v: i for i, v in enumerate(self.vectors)}
        self.full = (1 << len(self.vectors)) - 1
        self.hyperplanes = []
        for normal in self.vectors[1:]:
            if next(c for c in normal if c) != 1:
                continue
            mask = 0
            for i, v in enumerate(self.vectors):
                value = 0
                for a, b in zip(normal, v):
                    value = self.add(value, self.mul(a, b))
                if value == 0:
                    mask |= 1 << i
            self.hyperplanes.append(mask)
        levels = [{self.full}]
        for _ in range(d):
            levels.append({flat & h for flat in levels[-1]
                           for h in self.hyperplanes if flat & h != flat})
        self.flats = [flat for level in levels for flat in sorted(level)]
        self.dimensions = {q**i: i for i in range(d + 1)}
        self.lines = levels[d - 1]
        # Independent Gaussian binomial count tests enumeration completeness.
        for codim, level in enumerate(levels):
            numerator = denominator = 1
            for j in range(codim):
                numerator *= q**(d-j) - 1
                denominator *= q**(codim-j) - 1
            assert len(level) * denominator == numerator

    def add(self, a, b):
        return a ^ b if self.q == 4 else (a + b) % self.q

    def mul(self, a, b):
        if self.q != 4:
            return a * b % self.q
        out = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return out ^ 7 if out & 4 else out

    def difference(self, a, b):
        if self.q in (2, 4):
            return 1 << (a ^ b)
        coordinates = tuple((x - y) % self.q
                            for x, y in zip(self.vectors[a], self.vectors[b]))
        return 1 << self.ids[coordinates]

    def span(self, generators):
        flat = self.full
        for hyperplane in self.hyperplanes:
            if hyperplane & generators == generators:
                flat &= hyperplane
        return flat

    def direction(self, points):
        return self.span(self.differences(points))

    def differences(self, points):
        if not points:
            return 0
        return sum({self.difference(points[0], p) for p in points})

    def dim(self, flat):
        return self.dimensions[flat.bit_count()]

    def fibration(self, points):
        return [[self.difference(x, y) for y in points[:i]]
                for i, x in enumerate(points)]

    @staticmethod
    def fibers(flat, differences):
        sizes = []
        labels = []
        for row in differences:
            label = next((labels[j] for j, diff in enumerate(row) if flat & diff),
                         len(sizes))
            labels.append(label)
            if label == len(sizes):
                sizes.append(0)
            sizes[label] += 1
        return sizes, labels

    @staticmethod
    def capture(sizes):
        return sum(sorted(sizes, reverse=True)[:3])

    def four(self, points, differences):
        for line in sorted(self.lines):
            sizes, labels = self.fibers(line, differences)
            if self.capture(sizes) >= 7:
                break
        else:
            return "uniform", [(self.full, 6)]
        representatives = [points[labels.index(i)] for i in range(len(sizes))]
        if len(sizes) == 4:
            large = [p for p, count in zip(representatives, sizes) if count >= 3]
            if len(large) == 2:
                return "four_pair", [(self.full, 4), (line, 4),
                                     (self.span(line | self.differences(large)), 2)]
            return "four_no_pair", [(self.full, 4), (line, 6)]
        assert len(sizes) == 5
        repeated = [p for p, count in zip(representatives, sizes) if count > 1]
        lift = self.span(line | self.differences(repeated))
        quotient_rank = self.dim(lift)-1
        if quotient_rank == 0:
            return "five_single", [(self.full, 4), (line, 4)]
        if quotient_rank == 1:
            return "five_repeated_rank1", [(self.full, 4), (lift, 4)]
        assert quotient_rank == 2
        return "five_repeated_rank2", [(self.full, 4), (lift, 2), (line, 2)]

    def five(self, points):
        # A point is in a relation's support iff deleting it leaves full span.
        core = [p for i, p in enumerate(points)
                if self.direction(points[:i] + points[i+1:]) == self.full]
        direction = self.direction(core)
        size = len(core)
        if size <= 6:
            return size, [(self.full, 2), (direction, 6)]
        differences = self.fibration(core)
        threshold = 7 if size == 7 else 6
        heavy = [line for line in self.lines if line & direction == line
                 and self.capture(self.fibers(line, differences)[0]) >= threshold]
        generators = 0
        for line in heavy:
            generators |= line
        span = self.span(generators)
        assert self.dim(span) <= (1 if size == 7 else 2)
        if size == 7:
            return (size, self.dim(span)), [(self.full, 2), (direction, 4), (span, 2)]
        if size == 8:
            return (size, self.dim(span)), [(self.full, 2), (direction, 3), (span, 1)]
        return (size, self.dim(span)), [(self.full, 4), (span, 2)]

    def check(self, points):
        assert len(set(points)) == 9 and self.direction(points) == self.full
        differences = self.fibration(points)
        name, weights = (self.four(points, differences) if self.d == 4
                         else self.five(points))
        assert sum(w * self.dim(space) for space, w in weights) <= 24
        tight = 0
        for flat in self.flats:
            capture = self.capture(self.fibers(flat, differences)[0])
            allowance = 6 + sum(w * self.dim(space & flat) for space, w in weights)
            assert 2 * capture <= allowance, (self.q, self.d, points, flat, weights)
            tight += capture > 3 and 2 * capture == allowance
        return str(name), tight

    def basis(self):
        return {0, *(self.q**i for i in range(self.d))}

    def fixtures(self):
        b = self.basis()
        remaining = sorted(set(range(len(self.vectors))) - b)
        if self.q == 2:
            yield from (sorted(b.union(extra)) for extra in combinations(remaining, 8-self.d))
            return
        rng = Random(231 + self.q + self.d)
        configurations = set()
        if self.d == 4:
            # Fibers of the first axis above affine-basis/circuit quotient labels.
            four = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
            for last in [(1, 1, 0), (2, 0, 0), (2, 1, 1), (0, 0, 2)]:
                for labels in [four, four + [last]]:
                    for extra in combinations(range(len(labels) * (self.q - 1)),
                                              9 - len(labels)):
                        counts = Counter(index // (self.q - 1) for index in extra)
                        if len(counts) > 3:
                            continue
                        cloud = {self.ids[(a, *p)] for i, p in enumerate(labels)
                                 for a in range(counts[i] + 1)}
                        configurations.add(tuple(sorted(cloud)))
        else:
            # Embed two binary fixtures: an eight-point core with two heavy
            # directions and a full-support core with one heavy direction.
            if self.q == 4:
                for extra in ((3, 5, 10), (3, 5, 24)):
                    cloud = set(b)
                    for x in extra:
                        cloud.add(self.ids[tuple((x >> i) & 1 for i in range(4, -1, -1))])
                    configurations.add(tuple(sorted(cloud)))
            # Vary relation support size by holding exterior basis directions fixed.
            for u in range(1, 6):
                low_flat = [x for x in remaining if x < self.q**u]
                if len(low_flat) < 3:
                    continue
                for _ in range(24):
                    configurations.add(tuple(sorted(b.union(rng.sample(low_flat, 3)))))
        for _ in range(48):
            configurations.add(tuple(sorted(b.union(rng.sample(remaining, 8-self.d)))))
        yield from sorted(configurations)


def check_compression():
    # Up to axis-wise relabelling, grow shapes by allowing each new point to use
    # at most one previously unused label in each coordinate.
    shapes = {((0, 0, 0),)}
    minima = []
    for size in range(1, 7):
        bound = 3 * size
        for shape in shapes:
            sizes = [len({p[:i] + p[i+1:] for p in shape}) for i in range(3)]
            bound = min(bound, sum(sizes))
            assert size * size <= sizes[0] * sizes[1] * sizes[2]
            if size * size == sizes[0] * sizes[1] * sizes[2]:
                assert size == len(set(p[0] for p in shape)) * len(set(p[1] for p in shape)) * len(set(p[2] for p in shape))
        minima.append(bound)
        if size < 6:
            extended = set()
            for shape in shapes:
                ranges = [range(2 + max(p[i] for p in shape)) for i in range(3)]
                for p in product(*ranges):
                    if p not in shape:
                        # Keep only shapes whose sum might improve the required
                        # minimum at size six, including all minimizers at every smaller size.
                        expanded = tuple(sorted((*shape, p)))
                        total = sum(len({x[:i]+x[i+1:] for x in expanded}) for i in range(3))
                        if total <= 11:
                            extended.add(expanded)
            shapes = extended
    assert minima == [3, 5, 7, 8, 10, 11], minima
    print("Three-axis projection minima for sizes 1..6:", minima, flush=True)


def check_grid():
    q, gamma, s, n = 101, 2, 8, 11
    points = [pow(gamma, i, q) for i in range(s*n)]
    assert len(set(points)) == s*n
    blocks = [points[i:i+s] for i in range(0, s*n, s)]
    for k in (s+1, 2*s+1, 3*s+1, 5*s+1):
        m = (k-1)//s
        ii = sum(blocks[:m], [])
        jj = sum(blocks[m:2*m], [])
        def product_at(x, roots):
            value = 1
            for root in roots:
                value = value * (x-root) % q
            return value
        pairs = list(product(range(3), repeat=2))
        words = [tuple(tuple((a*product_at(x, ii) + b*product_at(x, jj)) % q
                              for x in block) for block in blocks) for a, b in pairs]
        assert len(set(words)) == 9
        table = [{w[i] for j, w in enumerate(words) if i < 2*m
                  or pairs[j][0] == (i-2*m) % 3} for i in range(n)]
        assert max(map(len, table)) == 3
        hits = min(sum(symbol in table[i] for i, symbol in enumerate(w)) for w in words)
        assert hits == 2*m+(n-2*m)//3
        print(f"Grid GF({q}), s={s}, n={n}, k={k}: minimum hits {hits}", flush=True)


if __name__ == "__main__":
    check_grid()
    check_compression()
    for q, d in ((2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4)):
        geometry = Geometry(q, d)
        cases = Counter()
        tight = 0
        for points in geometry.fixtures():
            name, equality = geometry.check(points)
            cases[name] += 1
            tight += equality
        print(f"GF({q}), d={d}: {sum(cases.values())} sets, "
              f"{len(geometry.flats)} kernels per set, {tight} nontrivial equalities, "
              f"cases={dict(sorted(cases.items()))}", flush=True)
