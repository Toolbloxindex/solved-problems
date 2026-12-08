"""Exact graph toric and geometric vertex decomposition routines."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from operator import itemgetter


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def support(monomial):
    return sum(1 << i for i, exponent in enumerate(monomial) if exponent)


def divides(divisor, monomial):
    return all(a <= b for a, b in zip(divisor, monomial))


def minimal_masks(masks):
    result = []
    for mask in sorted(set(masks), key=lambda mask: (mask.bit_count(), mask)):
        if not any(mask & small == small for small in result):
            result.append(mask)
    return tuple(result)


def facets(active, forbidden):
    """Maximal allowed supports via the complements of minimal hitting sets."""
    covers = (0,)
    for mask in forbidden:
        covers = minimal_masks(
            candidate
            for cover in covers
            for candidate in (
                (cover,) if cover & mask else tuple(cover | (1 << i) for i in bits(mask))
            )
        )
    return tuple(sorted(active ^ cover for cover in covers))


def incidence(n, edges, monomial):
    degree = [0] * n
    for (u, v), exponent in zip(edges, monomial):
        degree[u] += exponent
        degree[v] += exponent
    return tuple(degree)


def incidence_rank(n, edges, mask):
    """Rank over Q, which gives the dimension of the associated semigroup ring."""
    neighbors = [[] for _ in range(n)]
    for i in bits(mask):
        u, v = edges[i]
        neighbors[u].append(v)
        neighbors[v].append(u)
    colors = [None] * n
    rank = n
    for u in range(n):
        if colors[u] is not None:
            continue
        colors[u] = 0
        stack = [u]
        bipartite = True
        while stack:
            v = stack.pop()
            for w in neighbors[v]:
                if colors[w] is None:
                    colors[w] = 1 - colors[v]
                    stack.append(w)
                elif colors[w] == colors[v]:
                    bipartite = False
        rank -= bipartite
    return rank


def is_bipartite_connected(n, edges):
    return incidence_rank(n, edges, (1 << len(edges)) - 1) == n - 1


def graph6(line):
    n = ord(line[0]) - 63
    if not 0 <= n <= 62 or len(line) != 1 + (n * (n - 1) // 2 + 5) // 6:
        raise ValueError(f"Invalid short graph6 record {line!r}")
    flags = (int(bit) for char in line[1:] for bit in f"{ord(char) - 63:06b}")
    edges = tuple((u, v) for v in range(n) for u in range(v) if next(flags))
    return n, edges


class GraphIdeal:
    def __init__(self, n, edges):
        self.n = n
        self.edges = edges
        self.m = len(edges)
        self.active = (1 << self.m) - 1
        self.zero = (0,) * self.m
        self.fibers = self._fibers()

    def _fibers(self):
        # The Graver bound is n-2 for n >= 4. Primitive walks visit
        # each vertex at most twice, counting multiplicities.
        if self.n < 4:
            return ()
        table = defaultdict(list)
        counts = [0] * self.n
        monomial = [0] * self.m

        def extend(start, degree):
            if degree >= 2:
                table[tuple(counts)].append(tuple(monomial))
            if degree == self.n - 2:
                return
            for i in range(start, self.m):
                u, v = self.edges[i]
                if counts[u] == 2 or counts[v] == 2:
                    continue
                counts[u] += 1
                counts[v] += 1
                monomial[i] += 1
                extend(i, degree + 1)
                monomial[i] -= 1
                counts[u] -= 1
                counts[v] -= 1

        extend(0, 0)
        return tuple(sorted(((sum(fiber[0]), tuple(fiber))
                             for fiber in table.values() if len(fiber) > 1),
                            key=lambda item: item[0]))

    def cubic_or_quartic_circuit(self):
        for degree, fiber in self.fibers:
            if degree > 4:
                break
            if degree < 3:
                continue
            for a, b in combinations(fiber, 2):
                left, right = support(a), support(b)
                union = left | right
                if not left & right and incidence_rank(self.n, self.edges, union) == union.bit_count() - 1:
                    return a, b
        return None

    def toric_lex(self, order, active=None):
        """Use all non-minimum heads in bounded fibers, then minimize."""
        if active is None:
            active = self.active
        key = itemgetter(*order) if order else lambda _: ()
        rules = {}
        # The two masks of a head record positive and squared variables.
        earlier = []
        same_degree = []
        previous_degree = None
        for degree, fiber in self.fibers:
            if degree != previous_degree:
                earlier.extend(same_degree)
                same_degree = []
                previous_degree = degree
            if active != self.active:
                fiber = tuple(m for m in fiber if support(m) & active == support(m))
            if len(fiber) < 2:
                continue
            tail = min(fiber, key=key)
            for head in fiber:
                if head == tail:
                    continue
                left, squared = support(head), sum(1 << i for i, a in enumerate(head) if a == 2)
                if any(left & d == d and squared & s == s
                       for d, s in earlier):
                    continue
                same_degree.append((left, squared))
                rules[head] = tail
        return tuple(sorted(rules.items()))


def fixed_order(active, generators, order):
    """Test every fixed-order branch. Return the first impure initial complex."""
    visited = 0

    @cache
    def visit(remaining, heads):
        nonlocal visited
        visited += 1
        face_list = facets(remaining, heads)
        if len({s.bit_count() for s in face_list}) > 1:
            return (), face_list
        if not remaining or heads == (0,):
            return None
        index = len(order) - remaining.bit_count()
        bit = 1 << order[index]
        rest = remaining ^ bit
        deletion = tuple(h for h in heads if not h & bit)
        contraction = minimal_masks(h & ~bit for h in heads)
        for link, child in ((False, deletion), (True, contraction)):
            failed = visit(rest, child)
            if failed is not None:
                steps, bad_faces = failed
                return (link,) + steps, bad_faces
        return None

    obstruction = visit(active, generators)
    return visited, obstruction


def squarefree_heads(basis):
    return all(max(head, default=0) <= 1 for head, _ in basis)


def normal_form(monomial, basis):
    while monomial is not None:
        for head, tail in basis:
            if divides(head, monomial):
                monomial = (None if tail is None else
                            tuple(x - a + b for x, a, b in zip(monomial, head, tail)))
                break
        else:
            return monomial
    return None


def buchberger(generators, order):
    """Pure differences and monomials only, using exact signed unit coefficients."""
    key = itemgetter(*order) if order else lambda _: ()
    basis = []

    def reduce_pair(a, b):
        a, b = normal_form(a, basis), normal_form(b, basis)
        if a == b:
            return None
        if a is None or (b is not None and key(a) < key(b)):
            a, b = b, a
        return a, b

    for a, b in generators:
        reduced = reduce_pair(a, b)
        if reduced is not None:
            basis.append(reduced)
    i = 0
    while i < len(basis):
        a, b = basis[i]
        for j in range(i):
            c, d = basis[j]
            if not any(x and y for x, y in zip(a, c)):
                continue
            lcm = tuple(max(x, y) for x, y in zip(a, c))
            first = None if b is None else tuple(x - y + z for x, y, z in zip(lcm, a, b))
            second = None if d is None else tuple(x - y + z for x, y, z in zip(lcm, c, d))
            reduced = reduce_pair(first, second)
            if reduced is not None:
                basis.append(reduced)
        i += 1

    minimal = [(head, tail) for head, tail in basis
               if not any(other != head and divides(other, head) for other, _ in basis)]
    return tuple(sorted((head, normal_form(tail, minimal)) for head, tail in minimal))


def split_generators(basis, edge):
    """Return N and C generators, or None if this edge cannot define a split."""
    if any(head[edge] > 1 or (tail is not None and tail[edge])
           for head, tail in basis):
        return None
    deletion = tuple((head, tail) for head, tail in basis if not head[edge])
    link = deletion + tuple((head[:edge] + (0,) + head[edge+1:], None)
                            for head, _ in basis if head[edge])
    return deletion, link


def support_primes(active, generators):
    """Inclusion-maximal supports of minimal primes of I_H + monomials."""
    monomials = minimal_masks(support(a) for a, b in generators if b is None)
    if monomials == (0,):
        return ()
    relations = {(support(a), support(b)) for a, b in generators if b is not None}
    if not monomials:
        return (active,)
    if not relations:
        return facets(active, monomials)
    @cache
    def maximal(allowed):
        conflict = next((f for f in monomials if allowed & f == f), None)
        if conflict is None:
            for a, b in relations:
                a_present, b_present = allowed & a == a, allowed & b == b
                if a_present != b_present:
                    conflict = a if a_present else b
                    break
        if conflict is None:
            return (allowed,)
        deleted = minimal_masks(
            allowed ^ face
            for i in bits(conflict)
            for face in maximal(allowed ^ (1 << i))
        )
        return tuple(sorted(allowed ^ d for d in deleted))

    return maximal(active)


def all_edge_gvd(graph, order):
    """Decide GVD by branching over all candidate variables at each node."""
    root = graph.toric_lex(order)

    @cache
    def visit(active, canonical_basis):
        primes = support_primes(active, canonical_basis)
        ranks = {incidence_rank(graph.n, graph.edges, prime) for prime in primes}
        if len(ranks) > 1:
            return False, ("non-equidimensional", primes)
        if all(tail is None and sum(head) <= 1 for head, tail in canonical_basis):
            return True, ("base",)
        used = 0
        for head, tail in canonical_basis:
            used |= support(head)
            if tail is not None:
                used |= support(tail)
        if used != active:
            ok, proof = visit(used, canonical_basis)
            return ok, ("omit free variables", active ^ used, proof)
        available = tuple(i for i in order if active & (1 << i))
        failures = []
        for edge in available:
            rest = tuple(i for i in available if i != edge)
            y_first = buchberger(canonical_basis, (edge,) + rest)
            children = split_generators(y_first, edge)
            if children is None:
                failures.append((edge, "no split", y_first))
                continue
            certificates = []
            for generators in children:
                child = buchberger(generators, rest)
                ok, proof = visit(active ^ (1 << edge), child)
                certificates.append((ok, proof))
                if not ok:
                    break
            if len(certificates) == 2 and all(r[0] for r in certificates):
                return True, (edge, certificates)
            failures.append((edge, certificates))
        return False, tuple(failures)

    gvd, certificate = visit(graph.active, root)
    return gvd, visit.cache_info().misses, certificate


def branch_ideal(graph, order, basis, path):
    active = graph.active
    for edge, link in zip(order, path):
        children = split_generators(basis, edge)
        if children is None:
            raise ValueError(f"Invalid squarefree branch at edge {edge}")
        active ^= 1 << edge
        basis = buchberger(children[link], tuple(i for i in order if active & (1 << i)))
    return active, basis
