"""Replay small-tree identities and enclose both exponent excesses exactly."""

from fractions import Fraction
from itertools import groupby, product


def derivative(word):
    runs = [sum(1 for _ in group) for _, group in groupby(word)]
    if any(length > 2 for length in runs):
        return None
    begin = int(bool(runs) and runs[0] == 1)
    end = len(runs) - int(bool(runs) and runs[-1] == 1)
    return tuple(runs[begin:end])


def smooth(word):
    while word:
        word = derivative(word)
        if word is None:
            return False
    return True


def primitive(word, first):
    runs = ((first if index % 2 == 0 else 3 - first,) * length
            for index, length in enumerate((1, *word, 1)))
    return tuple(letter for run in runs for letter in run)


def reciprocal_moment(level):
    return sum(Fraction(1, (len(word) + 4)**2) for word in level) / len(level)


def check_tree():
    levels = [[()]]
    for height in range(1, 9):
        level = []
        for word in levels[-1]:
            for first in (1, 2):
                child = primitive(word, first)
                assert derivative(child) == word
                level.append(child)
        assert len(set(level)) == 2**height
        levels.append(level)

    r = Fraction(3, 2)
    for level, next_level in zip(levels[1:], levels[2:]):
        predicted = []
        for word, sibling in zip(level[::2], level[1::2]):
            assert tuple(3 - letter for letter in word) == sibling
            x = len(word) + 4
            rel = (word.count(2) - Fraction(len(word), 2)) / (r * x)
            scale = (1 + rel**2) / (1 - rel**2)**2
            predicted.append(scale / (r * x)**2)
        assert sum(predicted) / len(predicted) == reciprocal_moment(next_level)

    for length in range(13):
        direct = sum(smooth(word) for word in product((1, 2), repeat=length))
        counted = 1 + length + sum(max(0, length - len(word) - 1)
                                   for level in levels for word in level)
        assert direct == counted
    print("literal inverse-square identity through height 8, complexity identity through length 12")


def log_bounds(value):
    z = (value - 1) / (value + 1)
    assert 0 < z < 1
    terms = 20
    partial = 2 * sum(z**(2 * index + 1) / (2 * index + 1)
                      for index in range(terms))
    remainder = 2 * z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z*z))
    return partial, partial + remainder


def check_exponents():
    r = Fraction(3, 2)
    alpha = Fraction(1, 18750)
    t = alpha**2
    assert (r * (1 - alpha))**2 > 2
    assert t / (1 - t) + t / 2 < Fraction(151, 100) * t
    assert Fraction(2, 5) - Fraction(151, 100) * t > Fraction(39, 100)
    analytic_cap = Fraction(151, 100) * Fraction(7, 10) * t
    analytic_cap /= Fraction(2, 5) * Fraction(39, 100)
    assert analytic_cap < Fraction(2, 10**8)

    log_r_lo, log_r_hi = log_bounds(r)
    log_2_lo, log_2_hi = log_bounds(Fraction(2))
    log_one_plus_t_lo, log_one_plus_t_hi = log_bounds(1 + t)
    d_lo, d_hi = log_bounds(1 / (1 - t))
    earlier_gap = log_bounds(1 / (1 - alpha))
    new_gap = d_lo + log_one_plus_t_lo / 2, d_hi + log_one_plus_t_hi / 2

    for (gap_lo, gap_hi), (claimed_lo, claimed_hi) in (
            (earlier_gap, (Fraction("0.00022489"), Fraction("0.00022490"))),
            (new_gap, (Fraction("0.000000017989"), Fraction("0.000000017990")))):
        excess_lo = gap_lo * log_2_lo / (log_r_hi * (log_r_hi - gap_lo))
        excess_hi = gap_hi * log_2_hi / (log_r_lo * (log_r_lo - gap_hi))
        assert claimed_lo < excess_lo < excess_hi < claimed_hi
        print(f"exponent excess in ({float(claimed_lo):.12f}, {float(claimed_hi):.12f})")


if __name__ == "__main__":
    check_tree()
    check_exponents()
