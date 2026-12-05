"""Independent exact red-team checks. Run from the campaign root with Python 3."""

from itertools import product
from math import isqrt


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Group:
    def __init__(self, elements, identity, multiply):
        elements = [identity] + sorted(set(elements) - {identity})
        self.index = {element: i for i, element in enumerate(elements)}
        self.table = [[self.index[multiply(x, y)] for y in elements] for x in elements]
        self.n = len(elements)
        self.full = frozenset(range(self.n))
        self.inverse = [row.index(0) for row in self.table]
        self.conjugacy = [
            [self.table[self.table[g][x]][self.inverse[g]] for x in range(self.n)]
            for g in range(self.n)
        ]

    def generate(self, generators):
        seen = {0}
        queue = [0]
        for x in queue:
            for g in generators:
                y = self.table[x][g]
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return frozenset(seen)

    def subgroups(self, bound):
        trivial = frozenset({0})
        generators = {trivial: ()}
        queue = [trivial]
        for subgroup in queue:
            if subgroup == bound:
                continue
            for x in bound - subgroup:
                gens = (*generators[subgroup], x)
                larger = self.generate(gens)
                if larger not in generators:
                    generators[larger] = gens
                    queue.append(larger)
        return generators

    def order(self, x):
        y = x
        result = 1
        while y:
            y = self.table[y][x]
            result += 1
        return result

    def normalizer(self, subgroup, bound):
        return frozenset(g for g in bound if all(self.conjugacy[g][x] in subgroup for x in subgroup))

    def centralizer(self, subgroup, bound):
        return frozenset(g for g in bound if all(self.conjugacy[g][x] == x for x in subgroup))

    def class_reps(self, subgroups, bound):
        left = set(subgroups)
        while left:
            subgroup = min(left, key=lambda p: (len(p), sorted(p)))
            yield subgroup
            for g in bound:
                left.discard(frozenset(self.conjugacy[g][x] for x in subgroup))

    def automorphism_count(self, subgroup, generators):
        image_options = [sorted(x for x in subgroup if self.order(x) == self.order(g)) for g in generators]
        count = 0
        for images in product(*image_options):
            # Propagate every candidate assignment along the labelled Cayley graph.
            mapping = {0: 0}
            queue = [0]
            consistent = True
            for x in queue:
                for g, image in zip(generators, images):
                    y = self.table[x][g]
                    predicted = self.table[mapping[x]][image]
                    if y not in mapping:
                        mapping[y] = predicted
                        queue.append(y)
                    elif mapping[y] != predicted:
                        consistent = False
                        break
                if not consistent:
                    break
            if consistent and len(set(mapping.values())) == len(subgroup):
                count += 1
        return count

    def quotient(self, normal, whole):
        labels = {}
        for g in sorted(whole):
            if g not in labels:
                for p in normal:
                    labels[self.table[g][p]] = g
        return Group(
            set(labels.values()), 0,
            lambda x, y: labels[self.table[x][y]],
        ), labels


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            lead = vector.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = vector
                break
            vector ^= pivots[lead]
    return len(pivots)


class BinaryCenter:
    def __init__(self, group):
        self.group = group
        classes = set()
        for x in range(group.n):
            classes.add(sum(1 << y for y in {row[x] for row in group.conjugacy}))
        self.classes = sorted(classes)
        self.idempotents = self._find_idempotents()

    def multiply(self, left, right):
        result = 0
        for x in bits(left):
            for y in bits(right):
                result ^= 1 << self.group.table[x][y]
        return result

    def _find_idempotents(self):
        # e^2+e=0 is linear on the center in characteristic 2. Carry column
        # provenance through elimination to obtain a kernel basis directly.
        pivots = {}
        space = [0]
        for class_sum in self.classes:
            vector = self.multiply(class_sum, class_sum) ^ class_sum
            preimage = class_sum
            while vector:
                lead = vector.bit_length() - 1
                if lead not in pivots:
                    pivots[lead] = (vector, preimage)
                    break
                old_vector, old_preimage = pivots[lead]
                vector ^= old_vector
                preimage ^= old_preimage
            if not vector:
                space += [old ^ preimage for old in space]
        return space

    def blocks(self):
        return [e for e in self.idempotents if e and not any(
            d != e and self.multiply(d, e) == d for d in self.idempotents if d
        )]

    def principal(self):
        # Augmentation to F2 singles out one rational primitive block, which
        # stays primitive over the closure because its center has residue F2.
        principal, = [e for e in self.blocks() if e.bit_count() % 2]
        return principal

    def projective_dimensions(self, cutout):
        degrees = []
        for e in self.blocks():
            if self.multiply(e, cutout) != e:
                continue
            # A block has defect zero iff Br_Q(e)=0 for every nontrivial
            # 2-subgroup Q. This is equivalent to odd centralizers on its
            # coefficient support. Testing rational blocks is valid because
            # scalar extension permutes their geometric blocks transitively.
            if any(sum(row[x] == x for row in self.group.conjugacy) % 2 == 0 for x in bits(e)):
                continue
            degree_field = rank(self.multiply(e, c) for c in self.classes)
            algebra_dim = rank(self.multiply(e, 1 << x) for x in range(self.group.n))
            degree = isqrt(algebra_dim // degree_field)
            assert algebra_dim == degree_field * degree**2
            degrees.extend([degree] * degree_field)
        return sorted(degrees)


def wreathed(m):
    def multiply(x, y):
        a, b, t = x
        c, d, u = y
        if t:
            c, d = d, c
        return ((a+c) % m, (b+d) % m, t ^ u)

    g = Group(product(range(m), range(m), range(2)), (0, 0, 0), multiply)
    a, b, t, z, half = [g.index[x] for x in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (m//2, 0, 0)]]
    base, r, other = (g.generate(gens) for gens in ((a, b), (z, half, t), (z, half, g.table[a][t])))
    subgroups = g.subgroups(g.full)
    odd_aut = set()
    profiles = {}
    for p in g.class_reps(subgroups, g.full):
        if g.centralizer(p, g.full) <= p:
            auto_count = g.automorphism_count(p, subgroups[p])
            if auto_count & (auto_count - 1):
                odd_aut.add(p)
            profiles[p] = auto_count
    for p in (base, r, other):
        assert len(g.normalizer(p, g.full)) == 2 * len(p)
    orbit = lambda p: {frozenset(row[x] for x in p) for row in g.conjugacy}
    assert len(odd_aut) == 2 and odd_aut <= orbit(base) | orbit(r)
    rrep = next(p for p in orbit(r) if p in profiles)
    trep = next(p for p in orbit(other) if p in profiles)
    assert max(map(g.order, r)) == m and max(map(g.order, other)) == 2*m
    assert len(g.generate([g.table[x][x] for x in g.full])) * 4 == g.n
    print(f'wreath m={m}: {len(subgroups)} subgroups, {len(profiles)} self-centralizing classes, '
          f'|Aut|(S,A,R,T)=({profiles[g.full]},{profiles[base]},{profiles[rrep]},{profiles[trep]})')


def q9_add(x, y):
    return ((x % 3 + y % 3) % 3) + 3 * ((x // 3 + y // 3) % 3)


def q9_mul(x, y):
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return (a*c-b*d) % 3 + 3*((a*d+b*c) % 3)


def unitary_3():
    def conj(x):
        return x % 3 + 3 * (-(x // 3) % 3)

    def dot(u, v):
        return q9_add(q9_mul(conj(u[0]), v[0]), q9_mul(conj(u[1]), v[1]))

    units = [v for v in product(range(9), repeat=2) if dot(v, v) == 1]
    matrices = [(*u, *v) for u, v in product(units, repeat=2) if dot(u, v) == 0]

    def multiply(x, y):
        a, c, b, d = x
        return tuple(v for r, s in (y[:2], y[2:]) for v in (
            q9_add(q9_mul(a, r), q9_mul(b, s)), q9_add(q9_mul(c, r), q9_mul(d, s))))

    g = Group(matrices, (1, 0, 0, 1), multiply)
    assert g.n == 96
    return g, [g.index[x] for x in [(3, 0, 0, 1), (1, 0, 0, 3), (0, 1, 1, 0)]]


def odd_extension():
    def determinant(x):
        a, b, c, d = x
        return (a*d-b*c) % 5

    matrices = [x for x in product(range(5), repeat=4) if determinant(x)]

    def multiply(x, y):
        a, b, c, d, i = x
        e, f, h, k, j = y
        sign = -1 if determinant(x[:4]) in (2, 3) else 1
        return ((a*e+b*h) % 5, (a*f+b*k) % 5, (c*e+d*h) % 5, (c*f+d*k) % 5, (i+sign*j) % 3)

    g = Group(((*x, i) for x in matrices for i in range(3)), (1, 0, 0, 1, 0), multiply)
    assert g.n == 1440
    return g, [g.index[x] for x in [(2, 0, 0, 1, 0), (1, 0, 0, 2, 0), (0, 1, 1, 0, 0)]]


def local_profiles(name, g, xyz):
    a, b, t = xyz
    sylow = g.generate(xyz)
    assert len(sylow) == g.n & -g.n == 32
    assert g.order(a) == g.order(b) == 4 and g.order(t) == 2
    assert g.table[a][b] == g.table[b][a] and g.conjugacy[t][a] == b
    base = g.generate([a, b])
    r = g.generate([g.table[a][b], g.table[a][a], t])
    principal = BinaryCenter(g).principal()
    reps = list(g.class_reps(g.subgroups(sylow), g.full))
    result = []
    for p in reps:
        normalizer = g.normalizer(p, g.full)
        local, labels = g.quotient(p, normalizer)
        projected = 0
        for x in bits(principal):
            if all(g.conjugacy[x][u] == u for u in p):
                projected ^= 1 << local.index[labels[x]]
        dimensions = BinaryCenter(local).projective_dimensions(projected)
        if dimensions:
            candidate = {sylow: 'S', base: 'A', r: 'R'}
            types = {candidate[q] for row in g.conjugacy if (q := frozenset(row[x] for x in p)) in candidate}
            label, = types
            result.append((label, dimensions))
    squares = g.generate(set(g.table[x][x] for x in g.full))
    assert g.n // len(squares) == 2
    assert sorted(result) == [('R', [2]), ('S', [1])]
    print(f'{name}: |G|={g.n}, classes={len(reps)}, r=1, projected={sorted(result)}')


if __name__ == '__main__':
    wreathed(4)
    wreathed(8)
    local_profiles('GU2(3)', *unitary_3())
    local_profiles('C3 semidirect GL2(5), determinant action', *odd_extension())
