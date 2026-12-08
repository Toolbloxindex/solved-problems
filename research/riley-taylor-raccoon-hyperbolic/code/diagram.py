"""Oriented shadow maps, Riley–Taylor diagram checks, and exact state sums."""

from collections import Counter, defaultdict
from functools import lru_cache
from math import comb


def turn(dart, step):
    return (dart & ~3) + ((dart + step) & 3)


def cycles(permutation):
    unseen = set(range(len(permutation)))
    result = []
    while unseen:
        dart = min(unseen)
        cycle = []
        while dart in unseen:
            unseen.remove(dart)
            cycle.append(dart)
            dart = permutation[dart]
        result.append(cycle)
    return result


def braid(strands, word):
    """CCW slots NW, SW, SE, NE. A positive generator is NW over SE."""
    if set(abs(g) for g in word) != set(range(1, strands)):
        raise ValueError("each neighboring pair must occur")
    top = [-1] * strands
    last = [-1] * strands
    mate = [-1] * (4 * len(word))
    for crossing, generator in enumerate(word):
        d = 4 * crossing
        i = abs(generator) - 1
        for strand, upper, lower in [(i, d, d + 1), (i + 1, d + 3, d + 2)]:
            if last[strand] == -1:
                top[strand] = upper
            else:
                mate[last[strand]], mate[upper] = upper, last[strand]
            last[strand] = lower
    for upper, lower in zip(top, last):
        mate[upper], mate[lower] = lower, upper
    return tuple(mate), tuple(int(g < 0) for g in word)


class Shadow:
    def __init__(self, mate):
        self.mate = tuple(mate)
        self.n = len(self.mate) // 4
        if not self.n or len(self.mate) % 4:
            raise ValueError("expected four darts per crossing")
        if any(m == d or self.mate[m] != d for d, m in enumerate(self.mate)):
            raise ValueError("invalid edge involution")
        self.faces = cycles([turn(m, 1) for m in self.mate])
        self.face = [None] * len(self.mate)
        for f, darts in enumerate(self.faces):
            for d in darts:
                self.face[d] = f
        self.edges = [(d, m) for d, m in enumerate(self.mate) if d < m]
        self.dual_edges = [(self.face[d], self.face[m]) for d, m in self.edges]
        if len(self.faces) != self.n + 2:
            raise ValueError("expected a connected spherical map")
        self.prime = len(set(tuple(sorted(e)) for e in self.dual_edges)) == 2 * self.n
        self.prime &= all(a != b for a, b in self.dual_edges)

    def alternating(self):
        parity = [None] * self.n
        parity[0] = 0
        stack = [0]
        while stack:
            v = stack.pop()
            for d in range(4 * v, 4 * v + 4):
                m = self.mate[d]
                w = m // 4
                required = parity[v] ^ ((d ^ m) & 1) ^ 1
                if parity[w] is None:
                    parity[w] = required
                    stack.append(w)
                elif parity[w] != required:
                    raise ValueError("shadow has no alternating assignment")
        if None in parity:
            raise ValueError("disconnected shadow")
        return tuple(parity)

    def components(self):
        unused = set(range(4 * self.n))
        result = []
        while unused:
            d = min(unused)
            strand = []
            while d in unused:
                m = self.mate[d]
                unused.remove(d)
                unused.remove(m)
                strand.append(d)
                d = turn(m, 2)
            result.append(strand)
        return result

    def audit(self, over):
        is_over = [(d & 1) == over[d // 4] for d in range(4 * self.n)]
        bad = [(d, m, is_over[d]) for d, m in self.edges if is_over[d] == is_over[m]]
        nonalt = defaultdict(list)
        for d, m, _ in bad:
            nonalt[self.face[d]].append(self.face[m])
            nonalt[self.face[m]].append(self.face[d])
        square = bool(nonalt) and all(len(neighbors) == 2 for neighbors in nonalt.values())
        unseen = set(nonalt)
        regions = []
        while unseen:
            stack = [min(unseen)]
            region = set()
            while stack:
                f = stack.pop()
                if f in unseen:
                    unseen.remove(f)
                    region.add(f)
                    stack.extend(nonalt[f])
            regions.append(region)
        centers = [v for v in range(self.n) if all(
            self.face[d] in nonalt for d in range(4 * v, 4 * v + 4)
        )]
        # Check the topology of each closed region in the actual spherical map.
        # At a pinched vertex the two opposite sectors are present and the
        # other two absent. A connected unpinched region with chi=0 is an annulus.
        shapes = []
        for region in regions:
            vertices = edges = 0
            pinched = False
            for v in range(self.n):
                corners = [self.face[d] in region for d in range(4 * v, 4 * v + 4)]
                vertices += any(corners)
                pinched |= corners in ([True, False, True, False], [False, True, False, True])
            for f, g in self.dual_edges:
                edges += f in region or g in region
            chi = vertices - edges + len(region)
            shapes.append("pinched" if pinched else {0: "annulus", 1: "disk"}.get(chi, f"chi={chi}"))
        patches = shapes.count("disk")
        critical = {d // 4 for d, m, o in bad if not o} | {
            m // 4 for d, m, o in bad if not o
        }
        over_endpoints = {d // 4 for d, m, o in bad if o} | {
            m // 4 for d, m, o in bad if o
        }
        boundary = critical | over_endpoints
        bar_sources = defaultdict(set)
        for v in critical - over_endpoints:
            for d in range(4 * v + over[v], 4 * v + 4, 2):
                w = self.mate[d] // 4
                if w not in critical:
                    bar_sources[w].add(v)
        vertices = [{d // 4 for d in row} for row in self.faces]
        r1 = True
        touches = Counter()
        violations3 = []
        violations4 = []
        for d, m in self.edges:
            f, g = self.face[d], self.face[m]
            if is_over[d] == is_over[m]:
                continue
            if f in nonalt and g in nonalt:
                r1 = False
            elif f in nonalt or g in nonalt:
                touches[g if f in nonalt else f] += 1
            else:
                if any(x != y for x in vertices[f] & boundary for y in vertices[g] & boundary):
                    violations3.append((d, m))
                endpoints = {d // 4, m // 4}
                for x in vertices[f] & bar_sources.keys():
                    for y in vertices[g] & bar_sources.keys():
                        if x != y and not (bar_sources[x] & bar_sources[y] & endpoints):
                            violations4.append((d, m, x, y))
        return dict(prime=bool(self.prime), square=square, patches=patches,
                    region_sizes=sorted(map(len, regions)), region_shapes=sorted(shapes), centers=centers,
                    R1=r1, R2=all(n == 1 for n in touches.values()),
                    R3=not violations3, R4=not violations4,
                    R3_violations=violations3, R4_violations=violations4)

    def state(self, over, bits):
        """Return circles and the number of crossing arcs joining a circle to itself."""
        label = [-1] * (4 * self.n)
        count = 0
        for d in range(4 * self.n):
            if label[d] != -1:
                continue
            p = d
            while label[p] == -1:
                m = self.mate[p]
                label[p] = label[m] = count
                b = (bits >> (m // 4)) & 1
                p = m ^ (1 if (b ^ over[m // 4]) else 3)
            count += 1
        return count, sum(label[d] == label[d ^ 2] for d in range(0, 4 * self.n, 4))

    def bracket(self, over):
        poly = Counter()
        for bits in range(1 << self.n):
            circles, _ = self.state(over, bits)
            add_state(poly, self.n - 2 * bits.bit_count(), circles)
        return clean(poly)

    def tait(self, alternating):
        edges = [(self.face[4 * v + o], self.face[4 * v + o + 2])
                 for v, o in enumerate(alternating)]
        ids = {x: i for i, x in enumerate(sorted(set(x for e in edges for x in e)))}
        return len(ids), [(ids[a], ids[b]) for a, b in edges]


@lru_cache(maxsize=None)
def delta_power(power):
    return [(4 * j - 2 * power, (-1) ** power * comb(power, j))
            for j in range(power + 1)]


def add_state(poly, exponent, circles):
    for shift, coefficient in delta_power(circles - 1):
        poly[exponent + shift] += coefficient


def clean(poly):
    return dict(sorted((e, c) for e, c in poly.items() if c))


def span(poly):
    return max(poly) - min(poly)


def graph_bracket(vertices, edges, flipped):
    """Independent plane-Tait subgraph count using regular neighborhood boundaries."""
    poly = Counter()
    n = len(edges)
    for bits in range(1 << n):
        parent = list(range(vertices))

        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i

        components = vertices
        for i, (a, b) in enumerate(edges):
            if bits & (1 << i):
                a, b = root(a), root(b)
                if a != b:
                    parent[a] = b
                    components -= 1
        circles = bits.bit_count() - vertices + 2 * components
        add_state(poly, n - 2 * (bits ^ flipped).bit_count(), circles)
    return clean(poly)


def determinant(vertices, edges, flipped):
    """Absolute signed spanning-tree sum from an exact Laplacian cofactor."""
    matrix = [[0] * vertices for _ in range(vertices)]
    for i, (a, b) in enumerate(edges):
        w = -1 if flipped & (1 << i) else 1
        matrix[a][a] += w
        matrix[b][b] += w
        matrix[a][b] -= w
        matrix[b][a] -= w
    n = vertices - 1
    divisor = 1
    for j in range(n - 1):
        if matrix[j][j] == 0:
            row = next((i for i in range(j + 1, n) if matrix[i][j]), None)
            if row is None:
                return 0
            matrix[j], matrix[row] = matrix[row], matrix[j]
        pivot = matrix[j][j]
        for a in range(j + 1, n):
            for b in range(j + 1, n):
                value = matrix[a][b] * pivot - matrix[a][j] * matrix[j][b]
                matrix[a][b], remainder = divmod(value, divisor)
                assert remainder == 0
        divisor = pivot
    return abs(matrix[n - 1][n - 1]) if n else 1
