#!/usr/bin/env python3
"""Independent integer check for the exact printed theorem's certificates.

Uses forward scalar convergents (not the author checker or its Fraction path).
"""
from itertools import product
from math import gcd
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]


def convergents(word):
    p0, p1, q0, q1 = 1, 0, 0, 1
    for digit in word:
        p0, p1 = p1, digit * p1 + p0
        q0, q1 = q1, digit * q1 + q0
    return p1, q1, p0, q0


def canonical(p, q):
    emitted = []
    while p:
        d, r = divmod(q, p)
        emitted.append(d)
        p, q = r, p
    return tuple(emitted), q


def s1(word):
    return (len(word) >= 2 and min(word) >= 1 and max(word) <= 5
            and word[0] in (2, 3, 4) and word[-1] in (2, 3, 4))


def fold(word):
    *u, x = word
    return (*u, x + 1, x - 1, *reversed(u))


def evaluate(word):
    p, q, prev_p, prev_q = convergents(word)
    sign = -1 if len(word) % 2 else 1
    assert q * prev_p - p * prev_q == sign
    assert 0 < p < q and gcd(p, q) == 1
    assert canonical(p, q) == (word, 1)
    return p, q, sign


def step(word, p, q, sign):
    v = fold(word)
    assert len(v) == 2 * len(word) and (v[0], v[-1]) == (word[0], word[0])
    assert s1(v)
    a, b, next_sign = evaluate(v)
    assert (a, b, next_sign) == (p * q + sign, q * q, 1)
    return v, a, b, next_sign


def recorded_seed(text, c):
    para, = re.findall(rf'^For \$c={c}\$, take .*?(?=^```text$)', text, re.M | re.S)
    pat = (r'take \$A_\{\d+,0\}=(\d+)\$.*?denominator is \$(\d+)=7\^\{(\d+)\}\$'
           r'\. The length is (\d+) and the endpoints are \$\((\d+),(\d+)\)\$')
    fields, = re.findall(pat, para, re.S)
    a, q_text, c_text, length, f, x = map(int, fields)
    assert c == c_text
    digits, = re.findall(rf'^For \$c={c}\$, take .*?^```text\n([1-5\n]+)^```',
                         text, re.M | re.S)
    word = tuple(map(int, ''.join(digits.split())))
    assert (len(word), word[0], word[-1]) == (length, f, x)
    return a, q_text, word


def main():
    text = (ROOT / 'RESULT-2.md').read_text()
    old = (ROOT / 'RESULT.md').read_text()
    earlier, = re.findall(r'^```text\n([1-5\n]+)^```', old, re.M)
    for c in (43, 45):
        a0, q0, word = recorded_seed(text, c)
        if c == 45:
            assert word == tuple(map(int, ''.join(earlier.split())))
            assert str(a0) in old
        assert s1(word) and max(word) == 5
        a, q, sign = evaluate(word)
        assert (a, q) == (a0, q0) and q0 == 7**c
        print(f'PASS seed c={c}: {a}/{q}; L={len(word)}, ends={word[0], word[-1]}')
        for j in range(1, 8):
            assert sign == (-1 if c == 45 and j == 1 else 1)
            word, a, q, sign = step(word, a, q, sign)
            assert q == 7 ** (c * 2**j)
        print(f'PASS seven folds c={c}: n={c * 2**7}, L={len(word)}, ends={word[0], word[-1]}')

    count = 0
    for n in range(2, 8):
        for f, x in product((2, 3, 4), repeat=2):
            for m in product(range(1, 6), repeat=n-2):
                w = (f, *m, x)
                step(w, *evaluate(w))
                count += 1
    assert count == 35154
    print(f'PASS {count} short S1 words (every length 2–7 and endpoint pair)')

    assert fold((2, 2)) == (2, 3, 1, 2)
    assert fold((4, 4)) == (4, 5, 3, 4)
    assert fold((2, 1))[2] == 0
    assert max(fold((2, 5))) == 6
    assert max(fold((5, 3))) == 5 and max(fold(fold((5, 3)))) == 6
    for w in ((2,), (1, 3)):
        v = fold(w)
        assert v[-1] == 1 and canonical(*convergents(v)[:2])[0] != v
    assert not s1((2, 1)) and not s1((2, 5)) and not s1((5, 3))
    print('PASS seam extremes and out-of-hypothesis boundary controls')


if __name__ == '__main__':
    main()
