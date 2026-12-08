"""Independent finite checks for the Stage 8 exact-score and two-root claims."""
from itertools import combinations, product


def components(vertices, edges):
    parts = [{vertex} for vertex in vertices]
    for u, v in edges:
        left = next(part for part in parts if u in part)
        right = next(part for part in parts if v in part)
        if left is not right:
            parts.remove(right)
            left.update(right)
    return parts


def exact_witness(edges, demand):
    for kept in combinations(edges, sum(demand)):
        signed_count = 0
        for reversals in product((False, True), repeat=len(kept)):
            degree = [0] * len(demand)
            for (u, v), reverse in zip(kept, reversals):
                degree[v if reverse else u] += 1
            if degree == demand:
                signed_count += (-1) ** sum(reversals)
        if signed_count:
            return True
    return False


def check_scores():
    cases = local = 0
    for order in range(3, 6):
        vertices = set(range(order))
        pairs = tuple(combinations(range(order), 2))
        for present in product((False, True), repeat=len(pairs)):
            edges = tuple(edge for edge, keep in zip(pairs, present) if keep)
            degree = [sum(v in edge for edge in edges) for v in range(order)]
            if len(components(vertices, edges)) != 1:
                continue
            demand = [(d - 1) // 2 for d in degree]
            for root in vertices:
                parts = components(vertices - {root}, (e for e in edges if root not in e))
                if len(parts) < 2:
                    continue
                assert exact_witness(edges, demand), (edges, root)
                cases += 1
                for part in parts:
                    branch = sorted(part | {root})
                    internal = tuple((branch.index(u), branch.index(v))
                                     for u, v in edges if u in branch and v in branch)
                    root_index = branch.index(root)
                    root_degree = sum(root_index in e for e in internal)
                    odd = sum(degree[v] % 2 for v in part)
                    cap = max(0, (root_degree + 2 - odd) // 2)
                    target = [demand[v] for v in branch]
                    for score in range(cap + 1):
                        target[root_index] = score
                        assert exact_witness(internal, target), (edges, root, part, score)
                        local += 1
    print(f'{cases} labelled cut-vertex instances, {local} local score choices')


def check_two_roots():
    vertices = set(range(4))
    pairs = tuple(combinations(sorted(vertices), 2))
    cases = nontrivial = 0
    for choices in product((0, 1, 2), repeat=len(pairs)):
        arcs = tuple(edge if choice == 1 else edge[::-1]
                     for edge, choice in zip(pairs, choices) if choice)
        balanced = []
        for mask in range(1 << len(arcs)):
            balance = [0] * len(vertices)
            for j, (u, v) in enumerate(arcs):
                if mask >> j & 1:
                    balance[u] += 1
                    balance[v] -= 1
            if not any(balance):
                balanced.append(mask)
        for size in range(len(arcs) + 1):
            good = []
            for deleted in combinations(range(len(arcs)), size):
                mask = sum(1 << j for j in deleted)
                if sum((-1) ** e.bit_count() for e in balanced if not (e & mask)):
                    good.append(deleted)
            if good:
                break
        for a, b in pairs:
            for deleted in good:
                parts = components(vertices, (arcs[j] for j in deleted))
                if len(parts) == len(vertices) - size and not any(
                    a in part and b in part for part in parts
                ):
                    break
            else:
                raise AssertionError((arcs, a, b))
            nontrivial += bool(size)
            cases += 1
    print(f'{cases} orientation/root-pair cases on four vertices, '
          f'{nontrivial} requiring a nonempty minimum deletion')


if __name__ == '__main__':
    check_scores()
    check_two_roots()
