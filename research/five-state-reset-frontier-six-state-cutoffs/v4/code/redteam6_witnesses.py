"""Rebuild reviewed witnesses from their descriptions and test forward words."""
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path


def bfs(alphabet, start):
    seen = {frozenset(start): 0}
    queue = deque(seen)
    while queue:
        image = queue.popleft()
        if len(image) == 1:
            return seen[image]
        for letter in alphabet:
            successor = frozenset(letter[x] for x in image)
            if successor not in seen:
                seen[successor] = seen[image] + 1
                queue.append(successor)
    return None


def apply_word(start, letters):
    image = frozenset(start)
    images = []
    for letter in letters:
        image = frozenset(letter[x] for x in image)
        images.append(image)
    return images


def decode(number, n):
    letter = []
    for _ in range(n):
        number, value = divmod(number, n)
        letter.append(value)
    assert number == 0
    return tuple(reversed(letter))


def read_ids(path, n, *, little_endian=False):
    identifiers = [int(token) for token in Path(path).read_text().split()]
    assert len(set(identifiers)) == len(identifiers)
    alphabet = {decode(identifier, n) for identifier in identifiers}
    return {letter[::-1] for letter in alphabet} if little_endian else alphabet


def check_pair_witnesses(maps, q):
    leaves = set(q) - {5}
    first_targets = leaves - {4}
    sync = {
        f for f in maps
        if (f[5] == 5 and f[0] in first_targets and set(f[:5]) <= leaves)
        or (f[5] in first_targets and all(f[x] == 5 for x in first_targets) and f[4] != f[5])
    }
    star = {f for f in maps if all(5 in (f[x], f[5]) and f[x] != f[5] for x in leaves)}
    assert len(sync) == 2519 and len(star) == 3129
    assert sync == read_ids('data/stage6/pairs-exact-sync.ids', 6)
    assert star == read_ids('data/stage6/pairs-exact-all.ids', 6)
    histogram = Counter(bfs(sync, p) for p in combinations(q, 2))
    assert histogram == {1: 10, 2: 1, 3: 3, 4: 1}
    assert bfs(sync, (0, 5)) == bfs(sync, q) == 4
    assert bfs(star, (0, 5)) is None and bfs(star, q) is None
    for start, ids in [((0, 5), (7781, 5189, 46621, 5)), (q, (9335, 5189, 46621, 5))]:
        word = [decode(i, 6) for i in ids]
        assert set(word) <= sync and len(apply_word(start, word)[-1]) == 1
    # Star is closed on its edges even with one arbitrary omission. Its
    # 3130th map can be chosen to collapse an edge and reset in one letter.
    constant = (0,) * 6
    assert constant not in star and bfs(star | {constant}, q) == 1
    print(f'pair witness {len(sync)}, pair distances {sorted(histogram.items())}; star {len(star)}')


def check_frontiers(maps, q):
    all_high = {f for f in maps if len(set(f)) >= 5}
    unary = tuple(max(x-1, 0) for x in q)
    assert len(all_high) == 11519 and unary in all_high
    assert bfs(all_high, q) == bfs({unary}, q) == 5
    assert len({f for f in maps if len(set(f)) >= 2}) == 46649
    assert len(maps) == 46655
    # De Bondt 2019, printed p. 12, distinguished states 5 and 4.
    db = {
        f for f in maps
        if (len(set(f)) == 6 and f[5] in {4, 5})
        or (set(f) == set(q) - {5} and f[4] == f[5])
    }
    assert len(db) == 359 and bfs(db, q) == 13
    z = 5
    optimizer = {f for f in maps if len(set(f)) == 6}
    for f in all_high - optimizer:
        pair = next((i, j) for i, j in combinations(q, 2) if f[i] == f[j])
        if z not in pair and (f[z] == z or f[pair[0]] == z):
            optimizer.add(f)
    assert len(optimizer) == 3119 and bfs(optimizer, q) == 6
    assert sum(len(set(f)) == 5 for f in optimizer) == 2400
    a = tuple(max(x-1, 0) if x != z else z for x in q)
    b = tuple(z if x == 1 else 1 if x == z else x for x in q)
    assert {a,b} <= optimizer and bfs({a,b}, q) == 6
    # The published cutoff does not claim that 3499 attains six. These
    # endpoint witnesses supply the finite lower bounds and interpolation.
    print('frontier endpoints: 359 at 13; 3119 at 6 (binary support); 11519 at 5 (unary support)')


def check_inherited_witnesses():
    cases = [(5, 3, 2219), (5, 4, 1319), (5, 5, 407), (5, 6, 203),
             (6, 3, 35027), (6, 4, 15551), (6, 5, 5039)]
    for n, length, size in cases:
        alphabet = read_ids(f'data/stage3/n{n}-t{length}-k{size}.ids', n, little_endian=True)
        states = tuple(range(n))
        assert len(alphabet) == size and states not in alphabet
        assert bfs(alphabet, states) == length
    print(f'inherited witnesses: {len(cases)} exact BFS checks')


if __name__ == '__main__':
    q = tuple(range(6))
    maps = set(product(q, repeat=6)) - {q}
    check_pair_witnesses(maps, q)
    check_frontiers(maps, q)
    check_inherited_witnesses()
