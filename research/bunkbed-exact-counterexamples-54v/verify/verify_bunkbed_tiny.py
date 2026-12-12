#!/usr/bin/env python3
"""Exact bunkbed certificates. Python 3.9+, standard library only."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod

# A,B,C stand for the three hubs. Each run gives consecutive path vertices
# and the list of their neighbors off the path.
CASES = (
    ("H54", 1, 2, 54, 130, "10AC 6C 4BC 6B 10AB 5B 5BC 5C"),
    ("P57", 1, 2, 57, 131, "9AC 9C 1BC 8B 9AB 7B 5BC 6C"),
    ("H54s", 7, 13, 54, 129, "10AC 6C 4BC 6B 9AB 6B 5BC 5C"),
    ("P57s", 7, 13, 57, 130, "9AC 9C 1BC 9B 8AB 7B 5BC 6C"),
)
HUBS = "ABC"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def expand(code):
    result = []
    for run in code.split():
        number = run.rstrip(HUBS)
        letters = run[len(number):]
        require(letters and len(set(letters)) == len(letters), "bad spokes")
        result.extend([letters] * int(number))
    return tuple(result)


def edges(rows):
    path = [(i, i+1) for i in range(len(rows)-1)]
    return path + [(i, c) for i, row in enumerate(rows) for c in row]


def adjacency(vertices, links):
    adj = {v: set() for v in vertices}
    for v, w in links:
        require(v != w and w not in adj[v], "loop or parallel edge")
        adj[v].add(w)
        adj[w].add(v)
    seen, queue = {0}, [0]
    for v in queue:
        for w in adj[v] - seen:
            seen.add(w)
            queue.append(w)
    require(len(seen) == len(adj), "disconnected base graph")
    return adj


def planar_certificate(adj):
    # A rotation of the incident edges at each vertex.
    rot = {"A": sorted(adj["A"]), "B": sorted(adj["B"], reverse=True),
           "C": [*range(18, -1, -1), *range(43, 47), *range(53, 46, -1)]}
    for i in range(54):
        order = [i-1, "C", "B", i+1, "A"]
        if i >= 43:
            order = [i-1, "B", i+1, "C"] if i < 47 else [i-1, "B", "C", i+1]
        rot[i] = [v for v in order if v in adj[i]]
    darts = {(v, w) for v in adj for w in adj[v]}
    for v in adj:
        require(len(rot[v]) == len(adj[v]) and set(rot[v]) == adj[v], "rotation")
    m = len(darts)//2
    faces = 0
    while darts:
        start = v, w = next(iter(darts))
        faces += 1
        while True:
            darts.remove((v, w))
            v, w = w, rot[w][(rot[w].index(v)+1) % len(rot[w])]
            if (v, w) == start:
                break
    require(len(adj) - m + faces == 2, "positive genus")
    return faces


def nonplanar_certificate(adj):
    left, right = (18, 30, 45), (19, "B", 31)
    paths = [[18, 19], [18, "B"], [*range(18, 8, -1), "A", 31],
             list(range(30, 18, -1)), [30, "B"], [30, 31],
             [*range(45, 51), "C", 19], [45, "B"], list(range(45, 30, -1))]
    used = set(left + right)
    for (a, b), path in zip(product(left, right), paths):
        require((path[0], path[-1]) == (a, b), "subdivision endpoints")
        for u, v in zip(path, path[1:]):
            require(v in adj[u], "missing subdivision edge")
        for v in path[1:-1]:
            require(v not in used, "subdivision overlap")
            used.add(v)
    require(len(paths) == 9, "incomplete K3,3")


# First algorithm. The slots are A+,A-,B+,B-,C+,C-,source,current+,current-.
# Each slot is labeled by the least slot in its connected component.
@cache
def unite(s, i, j):
    a, b = s[i], s[j]
    if a == b:
        return s
    if a > b:
        a, b = b, a
    return tuple(a if x == b else x for x in s)


@cache
def replace_slot(s, i):
    # Integrate out the old endpoint, leaving a fresh isolated one in its slot.
    if s[i] != i:
        return s[:i] + (i,) + s[i+1:]
    if i not in s[i+1:]:
        return s
    second = s.index(i, i+1)
    return s[:i+1] + tuple(second if x == i else x for x in s[i+1:])


def process(d, i, j, opened, closed):
    nxt = defaultdict(int)
    # A path edge advances one of the slots. An open one simply passes on
    # its block. A closed one replaces the old endpoint by a singleton.
    shift = opened.bit_length()-1 if opened > 1 and opened & (opened-1) == 0 else None
    if shift is not None and j is None:
        for s, w in d.items():
            nxt[s] += w << shift
            nxt[replace_slot(s, i)] += w * closed
    elif shift is not None:
        for s, w in d.items():
            nxt[s] += w * closed
            nxt[unite(s, i, j)] += w << shift
    elif j is None:
        for s, w in d.items():
            nxt[s] += w * opened
            nxt[replace_slot(s, i)] += w * closed
    else:
        for s, w in d.items():
            nxt[s] += w * closed
            nxt[unite(s, i, j)] += w * opened
    return nxt


def force_hubs(d, mask):
    for i in range(3):
        if mask & (1 << i):
            nxt = defaultdict(int)
            for s, w in d.items():
                nxt[unite(s, 2*i, 2*i+1)] += w
            d = nxt
    return d


def frontier(rows, opened, closed, forced=7, vertical=None, signed=False, integrate=False):
    # None for vertical means no random verticals along the path.
    s = (0, 1, 2, 3, 4, 5, 6, 6, 8)
    d = {s: 1}
    if signed:
        # Subtract the layer reflection. This doubles the final difference.
        d[(0, 1, 2, 3, 4, 5, 6, 7, 6)] = -1
    d = force_hubs(d, forced)
    for index, row in enumerate(rows):
        if index:
            d = process(d, 7, None, opened, closed)
            d = process(d, 8, None, opened, closed)
        if vertical is not None:
            d = process(d, 7, 8, vertical, 1)
        for c in row:
            hub = 2*HUBS.index(c)
            d = process(d, 7, hub, opened, closed)
            d = process(d, 8, hub+1, opened, closed)
        if integrate:
            for c in row:
                if all(c not in later for later in rows[index+1:]):
                    h = 2*HUBS.index(c)
                    d = process(d, h, h+1, vertical, 1)
                    nxt = defaultdict(int)
                    for s, w in d.items():
                        nxt[replace_slot(replace_slot(s, h), h+1)] += w
                    d = nxt
        if signed:
            # Remove exact cancellations and states with a lost source.
            d = {s: t for s, t in d.items() if t and (s[6] != 6 or 6 in s[7:])}
    return d


def counts(d):
    return tuple(sum(w for s, w in d.items() if s[6] == s[slot]) for slot in (7, 8))


def random_posts(rows, a, b, separate=False):
    # Pack the polynomial by number of open posts into one integer.
    # Optionally keep the three hub verticals separate for all eight masks.
    n, m = len(rows)+3, len(edges(rows))
    total = b**(2*m)
    bits = total.bit_length()+n+2
    base = 1 << bits
    d = frontier(rows, a, b-a, forced=0, vertical=base, signed=True, integrate=not separate)
    by_mask = []
    coeff = [0]*(n+1)
    for mask in range(8 if separate else 1):
        plus, minus = counts(force_hubs(d, mask))
        require(plus == -minus, "layer reflection")
        # In the signed transfer the plus count already is the difference.
        extra = bin(mask).count("1")
        z = plus
        values = []
        for j in range((len(rows) if separate else n)+1):
            t = (z+base//2) % base - base//2
            require(abs(t) <= total*comb(n, j), "digit out of bounds")
            z = (z-t) >> bits
            values.append(t)
            coeff[j+extra] += t
        require(z == 0, "packing overflow")
        by_mask.append(values)
    return coeff, by_mask


# Second algorithm. Sum over the maximal runs of open edges in a single
# path. Retain the partition on the three hubs, the start and the end, using
# bit sets. No two-layer transfer or frontier state is needed here.
@cache
def combine(blocks, group):
    if not group:
        return blocks
    untouched = []
    for block in blocks:
        if group & block:
            group |= block
        else:
            untouched.append(block)
    return tuple(sorted(untouched + [group]))


def one_layer(rows, a, b):
    n = len(rows)
    q = b-a
    prefix = [{(1, 2, 4, 8, 16): 1}]
    for end in range(n):
        d = defaultdict(int)
        degrees = [0, 0, 0]
        for start in range(end, -1, -1):
            for c in rows[start]:
                degrees[HUBS.index(c)] += 1
            base = a**(end-start) * (q if start else 1)
            spoke = [(q**k, b**k-q**k) for k in degrees]
            for mask in range(8):
                weight = base*prod(v[(mask >> i) & 1] for i, v in enumerate(spoke))
                if not weight:
                    continue
                group = mask | (8 if start == 0 else 0) | (16 if end == n-1 else 0)
                for blocks, count in prefix[start].items():
                    d[combine(blocks, group)] += count*weight
        prefix.append(d)
    require(sum(d.values()) == b**len(edges(rows)), "single-layer mass")
    return d


def join_layers(layer):
    same = other = 0
    for upper, x in layer.items():
        for lower, y in layer.items():
            # The three low bits are the shared hubs. Rename the two
            # lower path endpoints from bits 3 and 4 to bits 5 and 6.
            groups = upper + tuple((t & 7) | ((t & 24) << 2) for t in lower)
            seen = 8
            while True:
                previous = seen
                for block in groups:
                    if block & seen:
                        seen |= block
                if seen == previous:
                    break
            same += x*y*bool(seen & 16)
            other += x*y*bool(seen & 64)
    return same, other


def fixed_counts(rows, a, b):
    d = frontier(rows, a, b-a)
    require(sum(d.values()) == b**(2*len(edges(rows))), "two-layer mass")
    pair = counts(d)
    require(pair == join_layers(one_layer(rows, a, b)), "fixed-post disagreement")
    return pair


def fixed_polynomial(rows):
    m2 = 2*len(edges(rows))
    bits = m2+1
    base = 1 << bits
    d = frontier(rows, base, 1)
    require(sum(d.values()) == (base+1)**m2, "horizontal packing")
    x, y = counts(d)
    return [((x >> (j*bits)) % base) - ((y >> (j*bits)) % base)
            for j in range(m2+1)]


def interval_proof(coeff, low, high):
    # Clear the positive denominator after substituting
    # p=(a+c*t)/(b+d*t) with low=a/b, high=c/d.
    (a, b), (c, d) = low, high
    require(0 < a < b and a*d < c*b and c < d, "bad interval")
    def linear(poly, r, s):
        return [r*x+s*y for x, y in zip(poly+[0], [0]+poly)]
    h, g = [coeff[-1]], [1]
    for f in reversed(coeff[:-1]):
        g = linear(g, b-a, d-c)
        h = [x+f*y for x, y in zip(linear(h, a, c), g)]
    require(all(x < 0 for x in h), "interval sign")
    return h


# Independent all-post computation at p=1/2. Guess exactly the component
# containing the upper source, tracking only its unfinished pieces. Slot
# numbers 0..5 denote the hubs and bits 64,128 the current path vertices.
@cache
def marked_edge(state, i, j):
    a = next((x for x in state if x & i), 0)
    b = next((x for x in state if x & j), 0)
    if a == b:
        return (state, state)  # either both outside, or already joined
    if not a or not b:
        return (state,)       # boundary edge must be closed
    merged = tuple(sorted([x for x in state if x not in (a, b)]+[a | b]))
    return (state, merged)


@cache
def marked_step(state, bit):
    # Guess membership of the next vertex, then integrate the path edge.
    piece = next((x for x in state if bit & x), 0)
    if not piece:
        inside = tuple(sorted(state+(bit,)))
        return (state, state, inside)
    if piece == bit:
        # Closing would strand this piece before reaching the target.
        return (state,)
    gone = tuple(sorted(x & ~bit for x in state))
    return (state, gone, tuple(sorted(gone+(bit,))))


def change(d, operation, *args):
    out = defaultdict(int)
    for state, w in d.items():
        for key in operation(state, *args):
            out[key] += w
    return out


def marked_counts(rows):
    d = {tuple(1 << i for i in range(8) if mask & (1 << i)): 1
         for mask in range(256) if mask & 64}
    for pos, row in enumerate(rows):
        if pos:
            d = change(d, marked_step, 64)
            d = change(d, marked_step, 128)
        for c in row:
            bit = 1 << (2*HUBS.index(c))
            d = change(d, marked_edge, 64, bit)
            d = change(d, marked_edge, 128, bit << 1)
        d = change(d, marked_edge, 64, 128)
    # Force the specified hub pairs together. A forced edge crossing the
    # marked boundary makes that guess invalid.
    out = [0]*8
    for state, w in d.items():
        chosen = sum(state)
        if (chosen & 192) not in (64, 128):
            continue
        sign = 1 if chosen & 64 else -1
        for mask in range(8):
            blocks = state
            for i in range(3):
                if mask & (1 << i):
                    pair = 3 << (2*i)
                    if (chosen & pair) not in (0, pair):
                        break
                    blocks = marked_edge(blocks, 1 << (2*i), 2 << (2*i))[-1]
            else:
                if len(blocks) == 1:
                    out[mask] += sign*w
    return out


CORE = "9AC 8C 1BC 7B 9AB 6B 7BC 7C"
GROUPS = ((12,)*6+(13,)*2, (13,)*2+(14,)*4, (13,)*11+(14,))


def full_graph():
    # Each hub gets one private center. The groups at that hub are disjoint
    # cliques of new vertices. Every member sees both hub and center.
    rows = expand(CORE)
    links = edges(rows)
    start = len(rows)
    for h, groups in zip(HUBS, GROUPS):
        center = start
        start += 1
        links.append((h, center))
        for n in groups:
            members = range(start, start+n)
            start += n
            links.extend(combinations(members, 2))
            links.extend(product((h, center), members))
    adj = adjacency([*range(start), *HUBS], links)
    require(len(adj) == 397 and len(links) == 2831, "full graph sizes")
    require(all(j in adj[i] for i, j in combinations(range(55, 60), 2)), "K5")
    return adj


# Four terminal bits stand for hub+, hub-, center+, center-. Partition
# blocks are disjoint nonempty bit masks.
def partitions(bits):
    if not bits:
        yield ()
        return
    a = bits & -bits
    for pi in partitions(bits ^ a):
        yield (a,)+pi
        for i, x in enumerate(pi):
            yield tuple(sorted(pi[:i]+(x | a,)+pi[i+1:]))


PARTS = tuple(partitions(15))
BACKBONE = (3, 12, 5, 10)


def kind(block):
    return int(bool(block & 1))+int(bool(block & 4)), int(bool(block & 2))+int(bool(block & 8))


def refines(rho, pi):
    return all(any(x & y == x for y in pi) for x in rho)


def internal_edges(x, y, t):
    return comb(x+t, 2)+comb(y+t, 2)


class CliqueTables:
    """Labeled subset convolutions. Each t denotes contracted vertical pairs."""

    def __init__(self, limit):
        # The last split is always (whole, empty). All proper subsets
        # of a triple occur before it in this order.
        self.splits = {}
        for t in range(limit+1):
            for x, y in product(range(limit-t+1), repeat=2):
                self.splits[x, y, t] = [
                    ((i, j, k), (x-i, y-j, t-k), comb(x, i)*comb(y, j)*comb(t, k))
                    for i in range(x+1) for j in range(y+1) for k in range(t+1)]
        self.all = {}
        for a, b in product(range(3), repeat=2):
            self.all[a, b] = {(x, y, t): 1 << (internal_edges(x, y, t)+a*(x+t)+b*(y+t))
                              for x, y, t in self.splits}
        self.connected = {}
        self.laws = {(): self.all[0, 0]}
        self.compatible = {(): self.all[0, 0]}

    def refinement_counts(self, groups):
        # F(P + S) * M_empty = F(P) * M_S, where * is subset convolution.
        if groups not in self.compatible:
            old = self.refinement_counts(groups[:-1])
            single = self.all[groups[-1]]
            empty = self.all[0, 0]
            table = {}
            for s, splits in self.splits.items():
                table[s] = old[s] + sum(c*(old[i]*single[j]-table[i]*empty[j])
                                         for i, j, c in splits[:-1])
            self.compatible[groups] = table
        return self.compatible[groups]

    def connected_counts(self, a, b):
        # Second method. Choose one distinguished terminal, determine the
        # vertices of its component and count the complementary graph freely.
        if (a, b) not in self.connected:
            u, v = (1, 0) if a else (0, 1)
            table = {}
            choices = []
            for h in range(u, a+1):
                for l in range(v, b+1):
                    if (h, l) != (a, b):
                        ways = comb(a-u, h-u)*comb(b-v, l-v)
                        choices.append((ways, self.connected_counts(h, l), self.all[a-h, b-l]))
            for s, splits in self.splits.items():
                value = self.all[a, b][s]
                value -= sum(c * table[i] * self.all[0, 0][j] for i, j, c in splits[:-1])
                for ways, component, outside in choices:
                    value -= ways * sum(c*component[i]*outside[j] for i, j, c in splits)
                require(value >= 0, "negative connected count")
                table[s] = value
            self.connected[a, b] = table
        return self.connected[a, b]

    def partition_counts(self, groups):
        if groups not in self.laws:
            left = self.partition_counts(groups[:-1])
            last = self.connected_counts(*groups[-1])
            self.laws[groups] = {s: sum(c*left[i]*last[j] for i, j, c in splits)
                                 for s, splits in self.splits.items()}
        return self.laws[groups]

    def block(self, n):
        def sum_verticals(table):
            return sum(comb(n, t)*table[n-t, n-t, t] for t in range(n+1))
        compatible, law = {}, {}
        for pi in PARTS:
            sig = tuple(sorted(kind(group) for group in pi))
            compatible[pi] = sum_verticals(self.refinement_counts(sig))
            law[pi] = sum_verticals(self.partition_counts(sig))
        require(sum(law.values()) == 1 << (n*n+4*n), "clique mass")
        for pi in PARTS:
            require(compatible[pi] == sum(w for rho, w in law.items() if refines(rho, pi)),
                    "clique methods disagree")
        return compatible, law


def hub_counts(sizes, tables):
    # First method. Multiply counts compatible with each terminal partition.
    fail = 0
    for pi in PARTS:
        if any((v & 3) == 3 for v in pi):
            continue
        free = sum((x & edge) == edge for x in pi for edge in BACKBONE)
        good = (1 << free) * prod(tables[n][0][pi] for n in sizes)
        fail += {2: 1, 3: -1, 4: 2}[len(pi)]*good
    total = 1 << (4+sum(n*n+4*n for n in sizes))
    # Second method. Join the exact random partitions from the blocks.
    singletons = (1, 2, 4, 8)
    d = {singletons: 1}
    laws = [{singletons: 1, combine(singletons, e): 1} for e in BACKBONE]
    for law in laws+[tables[n][1] for n in sizes]:
        nxt = defaultdict(int)
        for pi, x in d.items():
            for rho, y in law.items():
                result = pi
                for block in rho:
                    result = combine(result, block)
                nxt[result] += x*y
        d = nxt
    require(sum(d.values()) == total, "hub mass")
    check = sum(w for pi, w in d.items() if not any((v & 3) == 3 for v in pi))
    require(check == fail and 0 < fail < total, "hub disagreement")
    return fail, total-fail


def all_post_result(tables, show=False):
    adj = full_graph()
    r = expand(CORE)
    # No vertical at the core hubs yet. All other core edges are random.
    d = frontier(r, 1, 1, forced=0, vertical=1)
    core_bits = 2*len(edges(r))+len(r)
    require(sum(d.values()) == 1 << core_bits, "random core mass")
    pairs = [counts(force_hubs(d, mask)) for mask in range(8)]
    gaps = [x-y for x, y in pairs]
    require(gaps == marked_counts(r), "component calculation disagrees")
    hubs = [hub_counts(sizes, tables) for sizes in GROUPS]
    multiplicity = [prod(h[(s >> i) & 1] for i, h in enumerate(hubs)) for s in range(8)]
    total = sum(multiplicity) << core_bits
    require(total == 1 << (2*2831+397), "full bunkbed edge count")
    plus, minus = [sum(w*pair[j] for w, pair in zip(multiplicity, pairs)) for j in (0, 1)]
    delta = Fraction(plus-minus, total)
    # Evaluate the mixture again with rational probabilities.
    check = 0
    for mask, gap in enumerate(gaps):
        weight = prod(Fraction(h[(mask >> i) & 1], sum(h)) for i, h in enumerate(hubs))
        check += weight*gap
    require(check == delta*(1 << core_bits) and delta < 0, "full bunkbed gap")
    if show:
        print("Core differences", *gaps, sep="\n")
        print("Hub failure counts", *(x for x, y in hubs), sep="\n")
    return delta, adj


def brute_reachable(graph, start):
    visited = {start}
    work = [start]
    for v in work:
        for w in graph[v]:
            if w not in visited:
                work.append(w)
                visited.add(w)
    return visited


def brute_configurations(n, optional, forced=()):
    for mask in range(1 << len(optional)):
        graph = [[] for _ in range(n)]
        for x, y in forced:
            graph[x].append(y)
            graph[y].append(x)
        for i, (x, y) in enumerate(optional):
            if (mask >> i) & 1:
                graph[x].append(y)
                graph[y].append(x)
        yield mask, graph


def check_small_paths():
    # Build two ordinary adjacency lists explicitly and visit every state.
    for rows in (("AC", "BC"), ("A", "B", "AC"), ("A", "C", "B", "A")):
        length = len(rows)
        idx = {x: j for j, x in enumerate([*range(length), *HUBS])}
        base = edges(rows)
        horiz = [(2*idx[i]+s, 2*idx[j]+s) for i, j in base for s in (0, 1)]
        vert = [(2*i, 2*i+1) for i in range(len(idx))]
        poly = [0]*(len(horiz)+1)
        same = other = 0
        for mask, g in brute_configurations(2*len(idx), horiz, vert[length:]):
            seen = brute_reachable(g, 0)
            k = bin(mask).count("1")
            w = 7**k * 6**(len(horiz)-k)
            x, y = 2*length-2 in seen, 2*length-1 in seen
            same += w*x
            other += w*y
            poly[k] += x-y
        require(fixed_counts(rows, 7, 13) == (same, other), "brute fixed")
        require(poly == fixed_polynomial(rows), "brute horizontal polynomial")
    rows = ("AC", "BC")
    # Two positions, three hubs, ten horizontal plus five vertical edges.
    hist = [0]*6
    conditional = [0]*8
    for mask, g in brute_configurations(10, tiny_bunkbed_edges(), ()):
        seen = brute_reachable(g, 0)
        diff = (2 in seen) - (3 in seen)
        hist[bin(mask >> 10).count("1")] += diff
        conditional[mask >> 12] += diff
    require(hist == random_posts(rows, 1, 2)[0], "brute vertical polynomial")
    by_count, by_mask = random_posts(rows, 1, 2, separate=True)
    require(hist == by_count and conditional == list(map(sum, by_mask)), "brute hub masks")
    require(conditional == marked_counts(rows), "brute source components")


def tiny_bunkbed_edges():
    # Path 0,1. Hubs A,B,C have indices 2,3,4.
    return ([(2*x+s, 2*y+s) for x, y in ((0, 1), (0, 2), (0, 4), (1, 3), (1, 4))
             for s in range(2)] + [(2*i, 2*i+1) for i in range(5)])


def check_small_cliques(tables):
    for n in (1, 2):
        links = [(2*i+s, 2*j+s) for i, j in combinations(range(n+2), 2)
                 if j >= 2 for s in range(2)]
        links += [(2*j, 2*j+1) for j in range(2, n+2)]
        law = {pi: 0 for pi in PARTS}
        for mask, g in brute_configurations(2*n+4, links):
            blocks = {sum(1 << j for j in brute_reachable(g, i) if j < 4)
                      for i in range(4)}
            law[tuple(sorted(blocks))] += 1
        require(law == tables[n][1], "brute component law")
    links = [(2*i+s, 2*j+s) for i, j in combinations(range(4), 2)
             if (i, j) != (2, 3) for s in range(2)]
    links += [(2*i, 2*i+1) for i in range(4)]
    success = sum(1 in brute_reachable(g, 0) for _, g in brute_configurations(8, links))
    require(success == hub_counts((1, 1), tables)[1], "brute hub assembly")


def evaluate(coeff, a, b):
    return sum(c * a**i * (b-a)**(len(coeff)-1-i) for i, c in enumerate(coeff))


def sign_data(f):
    terms = [(i, v) for i, v in enumerate(f) if v]
    changes = [i for (_, x), (i, y) in zip(terms, terms[1:]) if x*y < 0]
    require(len(changes) == 2 and terms[0][1] == 1 and terms[-1][1] == 8,
            "Descartes certificate")
    # Isolate both changes of sign in p using a grid of rational endpoints.
    def bracket(left, right, left_sign):
        while right-left > 1:
            mid = (right+left)//2
            val = evaluate(f, mid, 10000)
            require(val != 0, "root on grid")
            if val*left_sign > 0:
                left = mid
            else:
                right = mid
        require(evaluate(f, left, 10000)*left_sign > 0 and
                evaluate(f, right, 10000)*left_sign < 0, "root bracket")
        return left, right
    return (terms[0][0], *changes, terms[-1][0]), bracket(0, 5250, 1), bracket(5250, 10000, -1)


def check_deletions(rows, a, b):
    # A missing path edge or interior vertex gives zero by a layer swap
    # on the portion to the right of that cut.
    def test(new):
        x, y = counts(frontier(new, a, b-a))
        require(x > y, "deletion retained a negative or zero gap")
    for j, letters in enumerate(rows):
        for c in letters:
            test(rows[:j]+(letters.replace(c, ""),)+rows[j+1:])
    for c in HUBS:
        test(tuple(row.replace(c, "") for row in rows))


def verify_fixed(case):
    name, a, b, n, m, code = case
    rows = expand(code)
    adj = adjacency([*range(n-3), *HUBS], edges(rows))
    require(len(rows) == n-3 and len(edges(rows)) == m, "wrong sizes")
    if name.startswith("P"):
        faces = planar_certificate(adj)
        planarity = f"planar, {faces} faces"
    else:
        nonplanar_certificate(adj)
        planarity = "nonplanar, K3,3 subdivision"
    x, y = fixed_counts(rows, a, b)
    f = fixed_polynomial(rows)
    require(evaluate(f, a, b) == x-y < 0, "gap sign or polynomial")
    require((sum(f) < 0) == (a == 1) and sum(f) != 0, "half check")
    interval_proof(f, (1, 2) if a == 1 else (13, 25), (7, 13))
    data = sign_data(f)
    check_deletions(rows, a, b)
    delta = Fraction(x-y, b**(2*m))
    print(f"{name}   n={n}   m={m}   |T|=3   {planarity}   p={a}/{b}")
    print(f"  delta = {delta}")
    print(f"  at 1/2, numerator over 2^{2*m} = {sum(f)}")
    print("  coefficient ranges and root brackets with divisor 10000", data, flush=True)
    return adj


def verify_random(case):
    name, a, b, n, m, code = case
    hist, _ = random_posts(expand(code), a, b)
    require(all(v > 0 for v in hist[:-3]) and hist[-3:] == [0]*3, "random-post signs")
    num = evaluate(hist, a, b)
    require(num > 0, "all-post sign at q=p")
    print(f"{name}   p={a}/{b}   delta > 0 for 0 <= q < 1 and zero at q=1", flush=True)


def print_adjacency(name, adj):
    def order(v):
        return (int(isinstance(v, str)), v)
    print(f"[{name}]")
    for v in sorted(adj, key=order):
        print(v, *sorted(adj[v], key=order))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("fixed", "random", "full"),
                        help="run just the selected part (default runs all three)")
    parser.add_argument("--adjacency", action="store_true", help="print the adjacency lists")
    parser.add_argument("--details", action="store_true", help="show intermediate full-model counts")
    args = parser.parse_args()
    require(len(PARTS) == len(set(PARTS)) == 15, "terminal partitions")
    check_small_paths()
    print("Small path brute force passed.", flush=True)
    if args.only in (None, "fixed"):
        for case in CASES:
            graph = verify_fixed(case)
            if args.adjacency:
                print_adjacency(case[0], graph)
    if args.only in (None, "random"):
        for case in CASES:
            verify_random(case)
    if args.only in (None, "full"):
        blocks = CliqueTables(max(map(max, GROUPS)))
        tables = {n: blocks.block(n) for n in {1, 2}.union(*GROUPS)}
        check_small_cliques(tables)
        print("Clique checks passed.", flush=True)
        del blocks
        delta, adj = all_post_result(tables, args.details)
        print("U397   n=397   m=2831   nonplanar, K5   p=q=1/2")
        print(f"  delta = {delta}")
        if args.adjacency:
            print_adjacency("U397", adj)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
