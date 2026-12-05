#!/usr/bin/env python3
"""Whole-family shortening witnesses using only positive Artin moves in B4."""
from collections import deque
from itertools import product

D = '123121'
GENS = '123'
REL = (('13', '31'), ('121', '212'), ('232', '323'))


def neighbors(word):
    for a, b in REL:
        for u, v in ((a, b), (b, a)):
            for i in range(len(word) - len(u) + 1):
                if word[i:i+len(u)] == u:
                    yield word[:i] + v + word[i+len(u):]


def orbit(word):
    parent = {word: None}
    queue = deque([word])
    while queue:
        u = queue.popleft()
        for v in neighbors(u):
            if v not in parent:
                parent[v] = u
                queue.append(v)
    return parent


def path(end, parents):
    result = [end]
    while (prev := parents[result[-1]]) is not None:
        result.append(prev)
    result.reverse()
    assert all(v in set(neighbors(u)) for u, v in zip(result, result[1:]))
    return result


def permutation(w):
    p = list(range(4))
    for c in w:
        i = int(c) - 1
        p[i], p[i+1] = p[i+1], p[i]
    return p


def main():
    assert permutation(D) == [3, 2, 1, 0]
    assert permutation(D+D) == list(range(4))
    for i, flipped in zip(GENS, reversed(GENS)):
        assert flipped+D in orbit(D+i)
        assert i+D+D in orbit(D+D+i)
    parents = orbit(D+D)
    print('centrality checked on all generators; full-twist Artin orbit:', len(parents))
    prefixes = [''.join(t) for t in product(GENS, repeat=3) if t[1] != t[2]]
    witnesses = {}
    for p in prefixes:
        w = next(u for u in parents if u.startswith(p))
        seq = path(w, parents)
        assert len(w) == 12 and len(w[3:]) == 9
        witnesses[p] = w[3:]
        print(f'{p}: {w[3:]} ({len(seq)-1} Artin moves)')
    print('TEST original-letters shortened-letters (uppercase=inverse)')
    for b in ('1' * 7 + '2' * 5 + '3' * 5,
              '33213323211313321', '1' * 8 + '3' * 9,
              '123' * 4 + '21232'):
        assert len(b) == 17
        p = permutation(b)
        i = 0
        for k in range(1, 5):
            i = p[i]
            if i == 0:
                break
        if k != 4:
            print('SKIPNONKNOT', b)
            continue
        for k in (len(b)-2, *range(len(b))):
            rot = b[k:] + b[:k]
            if rot[:3] in witnesses:
                break
        prefix, rest = rot[:3], rot[3:]
        long = b + (D+D)[::-1].translate(str.maketrans('123', 'ABC'))
        short = witnesses[prefix][::-1].translate(str.maketrans('123', 'ABC')) + rest
        assert (len(long), len(short)) == (29, 23)
        print('TEST', long, short)


if __name__ == '__main__':
    main()
