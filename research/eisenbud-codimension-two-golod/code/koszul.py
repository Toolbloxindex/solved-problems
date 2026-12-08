"""Sparse exact Koszul linear algebra over Q or a prime field."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product


@cache
def monomials(n, degree):
    if degree < 0:
        return ()
    if n == 1:
        return ((degree,),)
    return tuple((a,) + tail for a in range(degree + 1)
                 for tail in monomials(n - 1, degree - a))


class Field:
    def __init__(self, p):
        self.p = p

    def inverse(self, number):
        if self.p:
            return pow(number, -1, self.p)
        return Fraction(1, number)

    def add_scaled(self, dst, src, scale):
        for key, value in src.items():
            total = dst.get(key, 0) + scale * value
            if self.p:
                total %= self.p
            if total:
                dst[key] = total
            else:
                dst.pop(key, None)


class Elimination:
    """Track column combinations as well as a normalized image basis."""
    def __init__(self, field):
        self.field = field
        self.pivots = {}

    def reduce(self, column):
        remaining, remainder, coordinates = dict(column), {}, {}
        while remaining:
            pivot = max(remaining)
            if pivot not in self.pivots:
                remainder[pivot] = remaining.pop(pivot)
                continue
            scaled_column, preimage = self.pivots[pivot]
            coefficient = remaining[pivot]
            self.field.add_scaled(remaining, scaled_column, -coefficient)
            self.field.add_scaled(coordinates, preimage, coefficient)
        return remainder, coordinates

    def insert(self, column, index):
        remainder, coordinates = self.reduce(column)
        relation = {index: 1}
        self.field.add_scaled(relation, coordinates, -1)
        if not remainder:
            return relation
        pivot = max(remainder)
        inverse = self.field.inverse(remainder[pivot])
        reduced, preimage = {}, {}
        self.field.add_scaled(reduced, remainder, inverse)
        self.field.add_scaled(preimage, relation, inverse)
        self.pivots[pivot] = reduced, preimage
        return None


class Quotient:
    """Use actual monomials as the chosen basis of each homogeneous piece."""
    def __init__(self, field, n, image):
        self.field, self.n, self.image = field, n, image

    @cache
    def piece(self, degree):
        elimination = Elimination(self.field)
        basis = []
        coordinates = {}
        projective_classes = set()
        for monomial in monomials(self.n, degree):
            image = self.image(monomial)
            if image:
                scalar = self.field.inverse(image[max(image)])
                normalized = {}
                self.field.add_scaled(normalized, image, scalar)
                projective_classes.add(tuple(sorted(normalized.items())))
            idx = len(basis)
            relation = elimination.insert(image, idx)
            if relation is None:
                basis.append(monomial)
                coordinates[monomial] = {idx: 1}
            else:
                # The dependency's pivot candidate (idx) is not in the basis.
                del relation[idx]
                coordinates[monomial] = {}
                self.field.add_scaled(coordinates[monomial], relation, -1)
        return basis, coordinates, len(projective_classes)

    @cache
    def multiply_monomials(self, a, b):
        exponents = tuple(x + y for x, y in zip(a, b))
        return self.piece(sum(exponents))[1][exponents]


def monomial_quotient(field, n, generators):
    def image(a):
        if any(all(u <= v for u, v in zip(g, a)) for g in generators):
            return {}
        return {a: 1}
    return Quotient(field, n, image)


def arrangement_quotient(field, maps):
    # A signed entry +/-j sends a variable to +/-y_j. Zero sends it to 0.
    n = len(maps[0])

    def image(a):
        column = {}
        for component, assignment in enumerate(maps):
            if any(exponent and not j for exponent, j in zip(a, assignment)):
                continue
            powers = [0] * (n - 2)
            sign = 1
            for exponent, j in zip(a, assignment):
                if j:
                    powers[abs(j) - 1] += exponent
                    if j < 0 and exponent % 2:
                        sign = -sign
            column[component, tuple(powers)] = sign % field.p if field.p else sign
        return column

    return Quotient(field, n, image)


@cache
def wedge_product(a, b):
    if a & b:
        return 0
    inversions = sum((b & ((1 << j) - 1)).bit_count()
                     for j in range(a.bit_length()) if a & (1 << j))
    return (-1) ** inversions


class Koszul:
    def __init__(self, quotient):
        self.ring = quotient
        self.field, self.n = quotient.field, quotient.n
        self.variables = tuple(tuple(int(i == j) for i in range(self.n))
                               for j in range(self.n))
        self.wedges = {i: tuple(sum(1 << j for j in indices)
                                for indices in combinations(range(self.n), i))
                       for i in range(self.n + 1)}

    @cache
    def basis(self, i, degree):
        return tuple((wedge, m) for wedge in self.wedges.get(i, ())
                     for m in range(len(self.ring.piece(degree - i)[0])))

    @cache
    def differential_column(self, i, degree, basis_term):
        wedge, m = basis_term
        out = {}
        sign = 1
        for j in range(self.n):
            bit = 1 << j
            if wedge & bit:
                monomial = self.ring.piece(degree - i)[0][m]
                terms = self.ring.multiply_monomials(monomial, self.variables[j])
                self.field.add_scaled(out, {(wedge ^ bit, k): c for k, c in terms.items()}, sign)
                sign = -sign
        return out

    def differential(self, i, degree, chain):
        out = {}
        for term, c in chain.items():
            self.field.add_scaled(out, self.differential_column(i, degree, term), c)
        return out

    @cache
    def differentials(self, i, degree):
        elimination = Elimination(self.field)
        cycles = []
        for term in self.basis(i, degree):
            relation = elimination.insert(self.differential_column(i, degree, term), term)
            if relation is not None:
                cycles.append(relation)
        return elimination, cycles

    @cache
    def homology(self, i, degree):
        boundaries, _ = self.differentials(i + 1, degree)
        _, cycles = self.differentials(i, degree)
        classes = Elimination(self.field)
        representatives = []
        for cycle in cycles:
            assert not self.differential(i, degree, cycle)
            remainder, _ = boundaries.reduce(cycle)
            if classes.insert(remainder, len(representatives)) is None:
                representatives.append(cycle)
        return representatives

    def multiply(self, degree_a, a, degree_b, b):
        out = {}
        first = self.ring.piece(degree_a)[0]
        second = self.ring.piece(degree_b)[0]
        for (u, m), c in a.items():
            for (v, n), d in b.items():
                sign = wedge_product(u, v)
                if sign:
                    terms = self.ring.multiply_monomials(first[m], second[n])
                    self.field.add_scaled(out, {(u | v, k): s for k, s in terms.items()}, sign * c * d)
        return out

    def lift(self, i, degree, chain):
        assert not self.differential(i, degree, chain)
        remainder, primitive = self.differentials(i + 1, degree)[0].reduce(chain)
        if not remainder:
            assert self.differential(i + 1, degree, primitive) == chain
        return remainder, primitive

    def analyze(self, top_degree):
        reps = defaultdict(list)
        betti = {}
        for i in range(1, self.n + 1):
            for degree in range(i + 1, top_degree(i) + 1):
                classes = self.homology(i, degree)
                if classes:
                    reps[i].extend((degree, chain) for chain in classes)
                    betti[f"{i},{degree}"] = len(classes)
        pd = max(reps, default=0)
        pairs_tested = 0
        triple_tested = 0
        degree_forced_triples = 0
        pair_failures = {}
        triple_failures = {}
        primitives = {}
        for i, j in product(range(1, pd + 1), repeat=2):
            for a, (u, first) in enumerate(reps[i]):
                for b, (v, second) in enumerate(reps[j]):
                    if i + j > pd:
                        continue
                    key = f"{i}:{a} {j}:{b}"
                    chain = self.multiply(u - i, first, v - j, second)
                    remainder, primitive = self.lift(i + j, u + v, chain)
                    pairs_tested += 1
                    if remainder:
                        pair_failures[key] = chain_json(remainder)
                    if i == 1 and j == 1:
                        primitives[a, b] = primitive
        if not pair_failures and pd == 4:
            for a, b, c in product(range(len(reps[1])), repeat=3):
                u, first = reps[1][a]
                v, _ = reps[1][b]
                w, third = reps[1][c]
                if not any(degree == u + v + w for degree, _ in reps[4]):
                    degree_forced_triples += 1
                    continue
                # d(ab primitive * c + a * bc primitive) = abc - abc.
                chain = self.multiply(u + v - 3, primitives[a, b], w - 1, third)
                self.field.add_scaled(chain, self.multiply(u - 1, first, v + w - 3,
                                                           primitives[b, c]), 1)
                remainder, _ = self.lift(4, u + v + w, chain)
                triple_tested += 1
                if remainder:
                    triple_failures[f"{a} {b} {c}"] = chain_json(remainder)
        return {"betti": betti, "pd": pd, "pairs_tested": pairs_tested,
                "triple_tested": triple_tested, "degree_forced_triples": degree_forced_triples, "nonzero_pairs": pair_failures,
                "nonzero_triples": triple_failures}


def chain_json(chain):
    return [[wedge, monomial, str(c)] for (wedge, monomial), c in sorted(chain.items())]


def clear_caches():
    Quotient.piece.cache_clear()
    Quotient.multiply_monomials.cache_clear()
    Koszul.basis.cache_clear()
    Koszul.differential_column.cache_clear()
    Koszul.differentials.cache_clear()
    Koszul.homology.cache_clear()
