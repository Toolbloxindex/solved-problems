"""Generate and screen a bounded family inspired by the symmetry in DMP §7.1."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from string import digits

from words import first_failure, fixed_prefix, image, iterate, palindrome_tree_count, phi


BINARY = ("0", "01", "011")
A, B, C, D = "00101101", "001", "00202202", "002"
TERNARY = (A, A + D, A + C, A + C * 2, A + C * 2 + B + C * 2)
QUATERNARY = ("0", "01", "011", "02", "022", "022322", "0223223322322")
WU = ("01", "011", "0", "02", "0232", "023432", "02343223432",
      "0234344343343443432", "023434434334344343234344343343443432")


def exponent_interval(k, steps=60):
    """E*(u_(2k+1)) from the root of x^k(x-2)=1, bracketed exactly."""
    left, right = Fraction(2), Fraction(3)
    for _ in range(steps):
        middle = (left + right) / 2
        if middle**k * (middle - 2) < 1:
            left = middle
        else:
            right = middle
    return 1 + 1 / (3 - left), 1 + 1 / (3 - right)


def symmetry_completion(base, permutation):
    """Try S(pi(phi^n(last))) = pi(phi^(k+n)(0)), following DMP (6)."""
    k = len(base) - 1
    morphism = phi(2 * k + 1)
    last = str(2 * k)
    translate = str.maketrans(digits[:len(permutation)], permutation)

    def antimorphism(word):
        return word[::-1].translate(translate)

    last_image = antimorphism(image(base, iterate(morphism, "0", k)))
    projection = list(base)
    for n in range(1, k):
        source = iterate(morphism, last, n)
        target_prefix = iterate(morphism, "0", k + n)[:-1]
        desired = antimorphism(image((*projection, *("" for _ in range(k - n)), last_image), source))
        prefix = image(projection, target_prefix)
        if not desired.startswith(prefix):
            return None
        projection.append(desired[len(prefix):])
    projection.append(last_image)
    return tuple(projection)


def marker_zero(projection):
    return (len(set(projection)) == len(projection)
            and all(part.startswith("0") and "0" not in part[1:]
                    and part[1:] == part[:0:-1] for part in projection))


def long_power(word, threshold):
    """Find a forbidden factor by exact bitwise matching for each period."""
    # A bit for the first letter remains the least significant bit.
    planes = [int("".join(str((int(c) >> bit) & 1) for c in reversed(word)), 2)
              for bit in range(max(map(int, word)).bit_length())]
    n = len(word)
    for period in range(1, n * threshold.denominator // threshold.numerator + 1):
        need = (threshold.numerator * period - 1) // threshold.denominator + 1 - period
        matches = (1 << (n - period)) - 1
        for plane in planes:
            matches &= ~(plane ^ (plane >> period))
        span = 1
        # Intersect blocks of lengths 1, 2, 4, ... to construct a run of 'need'.
        starts = matches
        placed = 0
        while need and starts:
            if need & 1:
                starts &= matches >> placed
                placed += span
            need >>= 1
            if need:
                matches &= matches >> span
                span *= 2
        if starts:
            start = (starts & -starts).bit_length() - 1
            return start, placed + period, period
    return None


def screen_symmetric_quinary(length_bound=6, prefix_length=8192):
    k = 4
    alphabet = digits[:k + 1]
    morphism = phi(2 * k + 1)
    threshold = Fraction(1029643, 500000)
    assert exponent_interval(k)[1] < threshold
    first = ("0", "01")
    tails = [""]
    for length in range(1, length_bound):
        for letters in product(alphabet[1:], repeat=(length + 1) // 2):
            half = "".join(letters)
            tails.append(half + half[:length // 2][::-1])
    choices = [f"0{tail}" for tail in tails
               if first_failure(f"0{tail}0", threshold) is None]
    involutions = ["".join(p) for p in permutations(alphabet)
                   if p[0] != "0" and all(p[int(p[i])] == c for i, c in enumerate(alphabet))]
    prefixes = [iterate(morphism, "0", level) for level in range(k + 1)]
    counts = [0] * (k + 1)
    reached = []
    outcomes = Counter()
    survivors = []
    raw = fixed_prefix(morphism, prefix_length)

    def visit(base, word):
        level = len(base) - 1
        counts[level] += 1
        if level < k:
            for part in choices:
                if part in base:
                    continue
                new = (*base, part)
                projected = image(new, prefixes[level + 1]) + "0"
                if first_failure(projected, threshold, len(word)) is None:
                    visit(new, projected)
            return
        for symmetry in involutions:
            projection = symmetry_completion(base, symmetry)
            if projection is None:
                outcomes["failed_symmetry_equations"] += 1
            elif not marker_zero(projection):
                outcomes["failed_marker"] += 1
            elif set("".join(projection)) != set(alphabet):
                outcomes["not_surjective"] += 1
            else:
                projected = image(projection, raw)[:prefix_length]
                count = palindrome_tree_count(projected)
                power = long_power(projected, threshold)
                record = {"projection": projection, "involution": symmetry,
                          "palindromes": count, "power": power}
                reached.append(record)
                if count == prefix_length + 1 and power is None:
                    survivors.append(record)
                    outcomes["passed_prefix"] += 1
                else:
                    outcomes["failed_prefix"] += 1

    initial = image(first, prefixes[1]) + "0"
    assert first_failure(initial, threshold) is None
    visit(first, initial)
    return {"size_bound_first_five": length_bound, "prefix_length": prefix_length,
            "threshold": str(threshold), "choices": len(choices), "base_counts": counts,
            "involutions": involutions, "outcomes": dict(outcomes),
            "completed": reached, "survivors": survivors}
