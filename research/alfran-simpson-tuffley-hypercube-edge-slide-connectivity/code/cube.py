"""Finite models for the cube edge-slide probe. Coordinates are one-hot bits."""

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def signatures(n):
    """Enumerate exactly the nondecreasing irreducible signatures of Q_n."""
    total = (1 << n) - 1

    def visit(prefix, remaining):
        i = len(prefix)
        if i == n - 1:
            if not prefix or remaining >= prefix[-1]:
                yield (*prefix, remaining)
            return
        lo = max(prefix[-1] if prefix else 1, (1 << (i + 1)) - (total - remaining))
        for value in range(lo, remaining // (n - i) + 1):
            yield from visit((*prefix, value), remaining - value)

    yield from visit((), total)


def water_fill(signature):
    bottom = list(signature[:-1])
    target = (1 << len(bottom)) - 1
    for _ in range(sum(bottom) - target):
        i = max(range(len(bottom)), key=bottom.__getitem__)
        bottom[i] -= 1
    counts = tuple(a - d for a, d in zip(signature, bottom))
    return tuple(bottom), counts, signature[-1] - 1


def assignments(allowed, counts):
    """Enumerate assignments in input position order by residual quotas."""
    quotas = dict(counts)
    result = []

    def visit(i):
        if i == len(allowed):
            yield tuple(result)
            return
        for color in allowed[i]:
            if quotas[color] == 0:
                continue
            quotas[color] -= 1
            result.append(color)
            yield from visit(i + 1)
            result.pop()
            quotas[color] += 1

    yield from visit(0)


def sampled_assignment(allowed, counts, rng):
    """Construct exact quotas via augmenting paths in a shuffled slot graph."""
    slots = [label for label, count in counts.items() for _ in range(count)]
    options = [
        [j for j, label in enumerate(slots) if label in labels] for labels in allowed
    ]
    owners = [-1] * len(slots)
    for choices in options:
        rng.shuffle(choices)
    positions = list(range(len(allowed)))
    rng.shuffle(positions)

    def augment(i, seen):
        for slot in options[i]:
            if slot in seen:
                continue
            seen.add(slot)
            if owners[slot] < 0 or augment(owners[slot], seen):
                owners[slot] = i
                return True
        return False

    for i in positions:
        if not augment(i, set()):
            raise ValueError("infeasible quotas")
    labels = [None] * len(allowed)
    for slot, i in enumerate(owners):
        labels[i] = slots[slot]
    return tuple(labels)


def top_options(n):
    return [(0, *bits(v)) for v in range(1, 1 << (n - 1))]


def top_counts(counts, h):
    return {0: h, **{1 << i: r for i, r in enumerate(counts)}}


def edges(section):
    return frozenset((v ^ c, v) for v, c in enumerate(section, 1))


def is_tree(edge_set, n):
    parent = list(range(1 << n))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    if len(edge_set) != len(parent) - 1:
        return False
    for a, b in edge_set:
        x, y = root(a), root(b)
        if x == y:
            return False
        parent[x] = y
    return True


def translate(edge, direction):
    return tuple(sorted((edge[0] ^ direction, edge[1] ^ direction)))


def move1(a, i, j, k):
    """Four slides for the pattern A_j:j, A_ij:i, A_jk:j, A_ijk:k."""
    return (
        ((a, a | j), i),
        ((a | i, a | i | j), k),
        ((a | i | j, a | i | j | k), i),
        ((a | k, a | j | k), k),
    )


def replay(edge_set, slide_sequence, n):
    edge_set = set(edge_set)
    for edge, direction in slide_sequence:
        new_edge = translate(edge, direction)
        assert edge in edge_set and new_edge not in edge_set
        assert (edge[0] ^ edge[1]) != direction
        edge_set.remove(edge)
        edge_set.add(new_edge)
        assert is_tree(edge_set, n)
    return frozenset(edge_set)
