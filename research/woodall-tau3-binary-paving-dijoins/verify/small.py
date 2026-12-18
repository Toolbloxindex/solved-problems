"""Finite line systems. Bit i denotes the ith proposed solution."""
from itertools import combinations
from functools import reduce
from operator import or_


def matchings(x):
    if not x:
        yield []
        return
    a = min(x)
    for b in sorted(x - {a}):
        for rest in matchings(x - {a, b}):
            yield [(a, b)] + rest


def templates(E, D):
    for q in combinations(sorted(E), 3):
        q = frozenset(q)
        fixed = D - q
        for pairs in matchings((E - D) ^ q):
            choices = [frozenset(fixed)]
            for pair in pairs:
                choices = [a | {b} for a in choices for b in pair]
            assert all(len(a) == 3 for a in choices)
            yield [q] + choices


def check(n):
    E = set(range(n))
    D = set(range(9 - n))
    T = list(templates(E, D))
    full = (1 << len(T)) - 1
    modes = [sum(1 << i for i, t in enumerate(T) if (x in t[0]) == state)
             for x in sorted(E) for state in (True, False)]
    fails = {}
    for i, t in enumerate(T):
        for triple in set(t):
            fails[triple] = fails.get(triple, 0) | (1 << i)
    lines = [frozenset(l) for k in (3, 4, 5) for l in combinations(sorted(E), k)
             if k + len(set(l) & D) <= 5]
    lines.sort(key=lambda l: (-len(l), -len(l & D), sorted(l)))
    masks = [full ^ reduce(or_, (fails.get(frozenset(t), 0) for t in combinations(l, 3)), 0)
             for l in lines]
    after = [sum(1 << j for j in range(i + 1, len(lines)) if len(lines[j] & a) <= 1)
             for i, a in enumerate(lines)]
    def test(active, selected):
        if not all(active & mode for mode in modes):
            raise ValueError(n, [sorted(lines[j]) for j in selected],
                             [i for i, mode in enumerate(modes) if not active & mode])
    test(full, [])
    def extend(options, active, selected):
        if not options:
            test(active, selected)
            return 1
        total = 0
        while options:
            b = options & -options
            options ^= b
            i = b.bit_length() - 1
            total += extend(options & after[i], active & masks[i], selected + [i])
        return total
    done = set()
    count = 0
    for i, l in enumerate(lines):
        tag = len(l), len(l & D)
        if tag in done:
            continue
        done.add(tag)
        count += extend(after[i], masks[i], [i])
    print('Rank three', n, 'points', len(T), 'templates', count, 'terminal lists')


if __name__ == '__main__':
    for n in range(5, 10):
        check(n)
