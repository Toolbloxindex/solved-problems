"""Replay the stage-2 bases and cycle-branch identities by incidence-map elimination."""

import json
from itertools import combinations, product

from probe import exponent_vector
from toric import buchberger, incidence, incidence_rank, split_generators, squarefree_heads
from verify import elimination


def paths(edges, start, end):
    neighbors = {}
    for i, (u, v) in enumerate(edges):
        neighbors.setdefault(u, []).append((v, i))
        neighbors.setdefault(v, []).append((u, i))

    def visit(u, seen, walked):
        if u == end:
            yield walked
            return
        for v, i in neighbors[u]:
            if v not in seen:
                yield from visit(v, seen | {v}, walked + (i,))

    return tuple(visit(start, {start}, ()))


def check(name, base, lengths, same_part, present=True):
    u, v, w = 0, 1, 2
    edge_uv = (u, v)
    core = tuple(base)
    edges = list(core)
    if present and edge_uv not in edges:
        edges.append(edge_uv)
    n = 1 + max(vertex for edge in edges for vertex in edge)
    groups = {root: [] for root in (w, u, v)}
    for root, group in zip((u, v, w), lengths):
        for length in group:
            vertices = (root, *range(n, n + length - 1), root)
            n += length - 1
            first = len(edges)
            edges.extend(tuple(sorted(pair)) for pair in zip(vertices, vertices[1:]))
            group_edges = tuple(range(first, first + length))
            groups[root].append((group_edges[::2], group_edges[1::2]))
    blocks = [(root, a, b) for root, group in groups.items() for a, b in group]
    front = tuple(edge for _, a, _ in blocks for edge in a)
    m = len(edges)
    order = front + tuple(i for i in range(m) if i not in front)
    direct = elimination(n, edges, order)
    assert squarefree_heads(direct) == present
    if not present:
        return {'case': name, 'edges': m, 'basis_size': len(direct), 'square_free': False}

    def mono(indices):
        return exponent_vector(m, tuple(indices))

    def pad(indices, basis):
        padded = []
        for a, b in basis:
            padded.append((mono(i for i, k in zip(indices, a) for _ in range(k)),
                           mono(i for i, k in zip(indices, b) for _ in range(k))))
        return padded

    base_size = len(core) + int(not same_part and edge_uv not in core)
    base_indices = tuple(range(base_size))
    base_graph = tuple(edges[i] for i in base_indices)
    core_basis = pad(base_indices, elimination(n, base_graph, tuple(range(len(base_graph)))))
    t = edges.index(edge_uv)
    oriented = [(a + d, b + c) for group in groups.values()
                for (a, b), (c, d) in combinations(group, 2)]
    for root, other in combinations(groups, 2):
        if groups[root] and groups[other]:
            bridge = edges.index(tuple(sorted((root, other))))
            oriented.extend((a + c, b + d + (bridge, bridge))
                            for (a, b), (c, d) in product(groups[root], groups[other]))
    from_u, from_v = [], []
    if same_part:
        for path in paths(core, u, v):
            p, q = path[::2], path[1::2]
            from_u.append(p)
            from_v.append(q)
            oriented.extend((a + q, b + (t,) + p) for a, b in groups[u])
            oriented.extend((a + p, b + (t,) + q) for a, b in groups[v])
    if groups[w]:
        p, q = edges.index((u, w)), edges.index((v, w))
        oriented.extend((a + (t,), b + (p, q)) for a, b in groups[w])
    proposed = [(mono(a), mono(b)) for a, b in oriented] + core_basis
    assert all(incidence(n, edges, a) == incidence(n, edges, b) for a, b in proposed)
    assert all(tuple(a[i] for i in order) > tuple(b[i] for i in order) for a, b in proposed)
    assert buchberger(proposed, order) == direct
    assert all(any(all(x <= y for x, y in zip(a, head)) for a, _ in proposed)
               for head, _ in direct)

    remaining = order
    basis = direct
    block_links = []
    for index, (root, odd, _) in enumerate(blocks):
        future = blocks[index + 1:]
        expected = [b if root == other else a for other, a, b in future]
        if root == w:
            expected.append((t,))
        elif same_part:
            expected.extend(from_v if root == u else from_u)
        link = basis
        split_order = remaining
        for step, y in enumerate(odd, start=1):
            deletion_rules, link_rules = split_generators(link, y)
            split_order = tuple(i for i in split_order if i != y)
            link = buchberger(link_rules, split_order)
            deletion = buchberger(deletion_rules, split_order)
            if step == 1:
                deleted_edges = tuple(i for i in remaining if i != y)
                local_order = tuple(deleted_edges.index(i) for i in split_order)
                local_basis = elimination(n, [edges[i] for i in deleted_edges], local_order)
                assert deletion == tuple(sorted(pad(deleted_edges, local_basis)))
                deletion_basis = deletion
            prefix_ideal = deletion_basis + tuple((mono(odd[step:] + a), None) for a in expected)
            assert link == buchberger(prefix_ideal, split_order)
        assert link == buchberger(core_basis + [(mono(a), None) for a in expected], split_order)
        block_links.append({'odd_edges': len(odd), 'link_basis_size': len(link)})
        basis, remaining = deletion_basis, split_order
    assert basis == buchberger(core_basis, remaining)
    return {'case': name, 'edges': m, 'basis_size': len(direct), 'square_free': True,
            'height': m - incidence_rank(n, edges, (1 << m) - 1), 'blocks': block_links}


def main():
    k33 = tuple(product((0, 1, 5), (2, 3, 4)))
    asymmetric = ((0, 2), (1, 2), (1, 3), (3, 4), (2, 4))
    opposite = ((0, 1), (0, 2), (1, 3), (2, 3))
    cases = (
        ('same-part shared paths K3,3', k33, ((3,), (3,), ()), True, True),
        ('same-part overlapping paths with a longer odd cycle', asymmetric, ((5, 3), (3,), ()), True, True),
        ('opposite-part distinguished edge', opposite, ((3,), (5, 3), ()), False, True),
        ('triangle roots on a shared core', asymmetric, ((3,), (3,), (5, 3)), True, True),
        ('no connecting edge, shortest path even', asymmetric, ((3,), (3,), ()), True, False),
        ('no connecting edge, shortest path odd', ((0, 2), (2, 3), (1, 3)), ((3,), (3,), ()), False, False),
    )
    for case in cases:
        print(json.dumps(check(*case), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
