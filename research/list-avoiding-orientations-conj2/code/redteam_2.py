"""Independent finite attack; enumerate orientations and Eulerian subsets directly."""
from collections import Counter
from itertools import combinations, product


def attainable(vertices, edges):
    """Out-degree lower bounds attained by AT orientations of all subgraphs."""
    bounds = set()
    for choices in product(range(3), repeat=len(edges)):
        arcs = [(u, v) if choice == 1 else (v, u)
                for (u, v), choice in zip(edges, choices) if choice]
        out = Counter(u for u, _ in arcs)
        vector = tuple(out[v] for v in vertices)
        if vector in bounds:
            continue
        signed = 0
        for mask in range(1 << len(arcs)):
            balance = [0] * len(vertices)
            for i, (u, v) in enumerate(arcs):
                if mask >> i & 1:
                    balance[u] += 1
                    balance[v] -= 1
            if not any(balance):
                signed += (-1) ** mask.bit_count()
        if signed:
            bounds.update(product(*(range(d + 1) for d in vector)))
    return bounds


def main():
    for n in range(1, 5):
        vertices = tuple(range(n))
        possible_edges = tuple(combinations(vertices, 2))
        single = multi = strict = 0
        for flags in product(range(2), repeat=len(possible_edges)):
            edges = tuple(e for e, flag in zip(possible_edges, flags) if flag)
            bounds = attainable(vertices, edges)
            degrees = Counter(v for edge in edges for v in edge)
            for k in range(1, n + 1):
                for block in product(range(k), repeat=n):
                    if len(set(block)) != k:
                        continue
                    outgoing = Counter(
                        u if block[u] < block[v] else v for u, v in edges
                        if block[u] != block[v])
                    cuts = []
                    for mask in range(1, 1 << n):
                        subset = tuple(v for v in vertices if mask >> v & 1)
                        if len({block[v] for v in subset}) != 1:
                            continue
                        label = block[subset[0]]
                        incident = sum(block[u] == block[v] == label
                                       and (u in subset or v in subset)
                                       for u, v in edges)
                        cuts.append((subset, incident))
                    for p in product(*(range(degrees[v] + 1) for v in vertices)):
                        deficit = tuple(max(0, p[v] - outgoing[v]) for v in vertices)
                        a = tuple(d + bool(d) for d in deficit)
                        margin = max(sum(a[v] for v in x) - i for x, i in cuts)
                        if margin <= 1:
                            assert p in bounds, (edges, block, p)
                            if k == 1:
                                single += 1
                            else:
                                multi += 1
                            strict += margin == 1
        print(f'n={n}: one block={single}, ordered multiblock={multi}, '
              f'extra Hall slot required={strict}')


if __name__ == '__main__':
    main()
