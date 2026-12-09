"""Exact controls and independent finite checks of the Mod_5 construction."""
from fractions import Fraction
from itertools import product
from math import comb, sqrt
from time import process_time


def norm3(counts):
    a, b, c = counts
    return (a - c) ** 2 + (b - c) ** 2 - (a - c) * (b - c)


def norm5(counts):
    """Return coordinates of 2|S|² in the basis (1, sqrt(5))."""
    real = 2 * sum(c * c for c in counts)
    radical = 0
    for i, a in enumerate(counts):
        for j in range(i + 1, 5):
            real -= a * counts[j]
            radical += (1 if (j - i) in (1, 4) else -1) * a * counts[j]
    return real, radical


def greater(first, second):
    a, b = first[0] - second[0], first[1] - second[1]
    if b == 0:
        return a > 0
    if b > 0:
        return a >= 0 or 5 * b * b > a * a
    return a > 0 and a * a > 5 * b * b


def signed_layers(n, modulus, is_negative):
    counts = [0] * modulus
    for w in range(n + 1):
        counts[w % modulus] += comb(n, w) * (-1 if is_negative(w) else 1)
    return counts


def cube_word(n, is_negative):
    return [int(is_negative(x)) for x in range(1 << n)]


def anf(word, n):
    coefficients = list(word)
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                coefficients[x] ^= coefficients[x ^ bit]
    return [x for x, value in enumerate(coefficients) if value]


def controls():
    masks = [x for x in range(16) if x.bit_count() <= 2]
    all_scores = []
    for coefficients in range(1 << len(masks)):
        counts = [0] * 3
        for x in range(16):
            p = sum((x & m) == m for k, m in enumerate(masks) if coefficients >> k & 1)
            counts[x.bit_count() % 3] += (-1) ** (p % 2)
        all_scores.append(norm3(counts))
    assert len(all_scores) == 2048 and max(all_scores) == 97
    assert norm3(signed_layers(4, 3, lambda w: comb(w, 2) % 2)) == 97

    def symmetric_scores(cap):
        for selection in product((0, 1), repeat=cap):
            yield norm3(signed_layers(5, 3, lambda w: sum(
                c * comb(w, k) for k, c in enumerate(selection, 1)) % 2))
    assert max(symmetric_scores(2)) == 363
    assert max(symmetric_scores(3)) == 381
    assert norm3(signed_layers(5, 3, lambda w: comb(w, 3) % 2)) == 381
    print("n=4 d<=2 mod=3 full=2048 normalized=1024 max=97/256")
    print("n=5 mod=3 symmetric d<=2 max=363/1024; d<=3 max=381/1024")


def example8():
    n = 8
    negative_residues = {3, 4}
    word = cube_word(n, lambda x: (x.bit_count() % 5 in negative_residues) ^ (x == 3))
    coefficients = anf(word, n)
    assert max(c.bit_count() for c in coefficients) == 7
    assert word[3] != word[5]
    witness_counts = [0] * 5
    for x, value in enumerate(word):
        witness_counts[x.bit_count() % 5] += (-1) ** value
    best, count, ties = (-1, 0), 0, []
    for signs in product((0, 1), repeat=n + 1):
        if sum(comb(n, k) * signs[k] for k in range(n + 1)) % 2:
            continue
        count += 1
        score = norm5(signed_layers(n, 5, signs.__getitem__))
        if greater(score, best):
            best, ties = score, []
        if score == best:
            ties.append("".join(map(str, signs)))
    assert count == 256
    witness_score = norm5(witness_counts)
    assert greater(witness_score, best)
    print(f"n=8 d=7 mod=5 symmetric={best} over {count} functions, signs={ties}")
    print(f"n=8 witness counts={witness_counts} score={witness_score} monomials={len(coefficients)}")
    print(f"n=8 correlations symmetric={sqrt((best[0]+sqrt(5)*best[1])/2)/256:.12f} "
          f"witness={sqrt((witness_score[0]+sqrt(5)*witness_score[1])/2)/256:.12f}")


def check_family():
    f = Fraction
    assert f(81, 100) ** 30 < f(1, 500)
    assert f(1, 2) ** 30 < f(1, 1000)
    assert f(161, 100) ** 30 > 400
    fg = 4 * f("3.61") / 5 * f("2.61") * f(".198") - f("7.24") * f(".202")
    gh = 4 * f("2.22") * f(".999") / 5 * f("2.61") * f(".198") - 2 * f("2.24") * f(".202")
    assert min(fg, gh) > f(1, 100)
    print(f"family rational margins F-G={fg} G-H={gh} in squared norm divided by A*T")

    for n in range(30, 301, 30):
        counts = [sum(comb(n, k) for k in range(r, n + 1, 5)) for r in range(5)]
        assert [x % 2 for x in counts] == [0, 1, 1, 1, 1]
        f0 = [-counts[0], -counts[1], *counts[2:]]
        cand = f0.copy()
        cand[2] -= 2
        repairs = []
        for r in range(5):
            repair = f0.copy()
            repair[r] += 2 if r in (0, 1) else -2
            repairs.append(repair)
        endpoint = repairs[0]
        first = [x * (-1 if r in (1, 2) else 1) for r, x in enumerate(counts)]
        second = [x * (-1 if r in (2, 3) else 1) for r, x in enumerate(counts)]
        competitors = [first, second] + [repair for r, repair in enumerate(repairs) if r != 2]
        assert cand == repairs[2]
        assert all(greater(norm5(cand), norm5(other)) for other in competitors)
        if n == 30:
            print(f"n=30 residue counts={counts}; candidate={norm5(cand)}; "
                  f"endpoint={norm5(endpoint)}; even patterns={norm5(first)}, {norm5(second)}")
    print("family reduced comparisons replayed exactly for n=30,60,...,300")


if __name__ == "__main__":
    start = process_time()
    controls()
    example8()
    check_family()
    print(f"cpu_seconds={process_time()-start:.6f}")
