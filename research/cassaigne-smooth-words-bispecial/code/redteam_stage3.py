"""Independent finite controls for the Stage 3 written proof."""

import re
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache


ALPHABET = "12"
RUNS = re.compile(r"1+|2+")
SWAP = str.maketrans("12", "21")


def finite_derivative(word):
    lengths = [len(run) for run in RUNS.findall(word)]
    if any(length > 2 for length in lengths):
        return None
    if lengths and lengths[-1] == 1:
        lengths.pop()
    if lengths and lengths[0] == 1:
        del lengths[0]
    return "".join(map(str, lengths))


@cache
def depth(word):
    if not word:
        return 0
    image = finite_derivative(word)
    if image is None:
        return None
    assert len(image) < len(word)
    derivative_depth = depth(image)
    if derivative_depth is not None:
        return derivative_depth + 1
    return None


def check_extension_graph(max_length):
    language = [{""}]
    for _ in range(max_length):
        candidates = (prefix + letter for prefix in language[-1] for letter in ALPHABET)
        language.append({word for word in candidates if depth(word) is not None})

    generations = defaultdict(set)
    strong_by_length = Counter()
    for length in range(max_length - 1):
        following = language[length + 2]
        for word in language[length]:
            extensions = {left + word + right for left in ALPHABET for right in ALPHABET}
            if extensions <= following:
                strong_by_length[length] += 1
                generations[depth(word)].add(word)
        second_difference = len(following) - 2 * len(language[length + 1]) + len(language[length])
        assert strong_by_length[length] == second_difference

    for length in range(max_length + 1):
        predicted = 1 + length + sum(
            (length - size - 1) * count
            for size, count in strong_by_length.items()
            if size < length - 1
        )
        assert predicted == len(language[length])

    assert generations[0] == {""}
    # Each primitive has length at most 2m+2, so h <= 5 is completely
    # covered for max_length == 64, including its two-sided extensions.
    for height in range(1, 6):
        children = defaultdict(set)
        for word in generations[height]:
            parent = finite_derivative(word)
            children[parent].add(word)
            assert len(word) == 2 + len(parent) + parent.count("2")
        assert children.keys() == generations[height - 1]
        for siblings in children.values():
            assert len(siblings) == 2
            left, right = sorted(siblings)
            assert left.translate(SWAP) == right
        assert len(generations[height]) == 2**height

        if height > 1:
            r = Fraction(3, 2)
            for parent, first_children in children.items():
                sibling = parent.translate(SWAP)
                x = len(parent) + 4
                delta = Fraction(parent.count("2") - parent.count("1"), 2)
                d = delta / (r * x)
                observed = sum(
                    Fraction(1, (len(word) + 4) ** 2)
                    for child_set in (first_children, children[sibling])
                    for word in child_set
                ) / 4
                assert observed == (1 + d * d) / ((1 - d * d) * r * x) ** 2

    print(f"extension graph: strong-bispecial counts through length {max_length - 2}")
    print(f"complexity identity through n={max_length}, p({max_length})={len(language[-1])}")
    print("derivative fibers, complementation and reciprocal-square controls through height 5")


def log_interval(value, terms=80):
    # -log(1-z) = sum z^k/k, with the rest dominated by a geometric series.
    z = 1 - 1 / value
    assert 0 < z < 1
    lower = sum(z**k / k for k in range(1, terms + 1))
    upper = lower + z**(terms + 1) / ((terms + 1) * (1 - z))
    return lower, upper


def exponent_excess(loss_lower, loss_upper):
    base_lower, base_upper = log_interval(Fraction(3, 2))
    log_two_lower, log_two_upper = log_interval(Fraction(2))
    assert 0 < loss_lower <= loss_upper < base_lower
    return (
        log_two_lower * loss_lower / (base_upper * (base_upper - loss_lower)),
        log_two_upper * loss_upper / (base_lower * (base_lower - loss_upper)),
    )


def check_exponent_intervals():
    alpha = Fraction(1, 18750)
    t = alpha * alpha
    loss_lower, loss_upper = log_interval((1 + t) / (1 - t) ** 2)
    revised = exponent_excess(loss_lower / 2, loss_upper / 2)
    earlier = exponent_excess(*log_interval(1 / (1 - alpha)))
    # A sensitivity check for substituting Rao's depth-33 ratio into the
    # prior theorem, allowing slack for its strict liminf hypothesis.
    phi = Fraction("0.000079687")
    assert Fraction(455920839, 911696379) - Fraction(1, 2) < phi
    refined = exponent_excess(*log_interval(1 / (1 - 2 * phi / 3)))

    for label, interval, endpoints in (
        ("CH", earlier, ("0.00022489", "0.00022490")),
        ("CH formula with Rao slope and strict slack", refined, ("0.00022400", "0.00022403")),
        ("reciprocal moment", revised, ("0.000000017989", "0.000000017990")),
    ):
        lower, upper = interval
        start, end = endpoints
        assert Fraction(start) < lower < upper < Fraction(end)
        print(f"{label}: exponent excess in ({start}, {end})")


if __name__ == "__main__":
    check_extension_graph(64)
    check_exponent_intervals()
