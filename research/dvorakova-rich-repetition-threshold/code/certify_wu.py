"""Independent exact-arithmetic replay of Wu's five-letter projection (Theorem 2).

The finite bispecial decomposition follows Wu §§2–4. A recurrence invariant
certifies the infinite tails without numerical complex roots.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from time import process_time

from projections import WU
from words import image, iterate, lcp, lcs, parikh, phi

ALPHABET = "012345678"
PHI = phi(len(ALPHABET))
WEIGHTS = tuple(map(len, WU))


def root_bracket():
    lo, hi = Fraction(2), Fraction(3)
    for _ in range(256):
        x = (lo + hi) / 2
        if x**4 * (x - 2) < 1:
            lo = x
        else:
            hi = x
    return lo, hi


def comparison(a, b):
    """Integer sign test for a/b < q, with q = 1/(3-Lambda)."""
    if not a:
        return True
    s = 3 * a - b
    return s**4 * (s - 2 * a) < a**5


def dot(vector, other):
    return sum(a * b for a, b in zip(vector, other, strict=True))


def morph_vector(vector):
    return (sum(vector), *vector[:-2], vector[-2] + 2 * vector[-1])


def finite_extensions(text, factor):
    return [(text[i - 1], text[i + len(factor)]) for i in positions(text, factor)
            if 0 < i < len(text) - len(factor)]


def positions(text, factor):
    assert factor
    start = text.find(factor)
    while start != -1:
        yield start
        start = text.find(factor, start + 1)


def left_letters(pairs):
    return {a for a, _ in pairs}


def right_letters(pairs):
    return {b for _, b in pairs}


def bispecial(pairs):
    return len(left_letters(pairs)) >= 2 and len(right_letters(pairs)) >= 2


def check_rich_extension(palindrome, pairs):
    assert bispecial(pairs)
    order = len(pairs) - len(left_letters(pairs)) - len(right_letters(pairs)) + 1
    assert order == (sum(a == b for a, b in pairs) - 1 if palindrome else 0)


def source_children(pairs):
    for left, right in product((False, True), repeat=2):
        lifted = set()
        for a, b in pairs:
            pre, post = PHI[int(a)], PHI[int(b)]
            if (left and not pre.endswith("8")) or (right and post[1] != "8"):
                continue
            lifted.add((pre[-2] if left else pre[-1], (post + "0")[2 if right else 1]))
        if bispecial(lifted):
            yield ("8" if left else ""), ("8" if right else ""), frozenset(lifted)


def projected_affixes(pairs):
    """All bispecial offspring, indexed by affixes at the first and last 0."""
    left = {lcs(WU[int(a)], WU[int(b)]) for a, b in combinations(left_letters(pairs), 2)}
    right = {lcp(WU[int(a)] + "0", WU[int(b)] + "0")[1:]
             for a, b in combinations(right_letters(pairs), 2)}
    for x, y in sorted(product(left, right)):
        lifted = set()
        for a, b in pairs:
            pre, post = WU[int(a)], WU[int(b)] + "0"
            if pre.endswith(x) and post.startswith("0" + y):
                lifted.add((pre[-len(x) - 1], post[len(y) + 1]))
        if bispecial(lifted):
            yield x, y, lifted


def projected_unmarked():
    extensions = {}
    for block in (word + "0" for word in WU):
        for first in range(1, len(block)):
            for last in range(first, len(block)):
                extensions.setdefault(block[first:last], set()).add((block[first - 1], block[last]))
    return {text: pairs for text, pairs in extensions.items() if bispecial(pairs)}


def all_returns(text, word, cover):
    starts = list(positions(text, word))
    assert len(starts) >= 2
    avoiding = max(starts[0] + len(word) - 1, len(text) - starts[-1] - 1,
                   max(b - a + len(word) - 2 for a, b in zip(starts, starts[1:])))
    # Every window of length avoiding+1 contains word. Therefore an entire
    # complete return has length at most avoiding+2, within the coverage.
    assert avoiding + 2 <= cover
    returns = sorted({text[a:b] for a, b in zip(starts, starts[1:])})
    return returns, avoiding + 2


def shortest_return(text, word, cover):
    starts = list(positions(text, word))
    pair = min(zip(starts, starts[1:]), key=lambda ab: ab[1] - ab[0])
    distance = pair[1] - pair[0]
    assert len(word) + distance <= cover
    return distance


def periodic_constants(forcing):
    """Solve c[n+5]-2*c[n+4]-c[n]=forcing[n] on Z/8."""
    rows = [[Fraction(0)] * 8 + [Fraction(value)] for value in forcing]
    for i, row in enumerate(rows):
        row[(i + 5) % 8] += 1
        row[(i + 4) % 8] -= 2
        row[i] -= 1
    for i in range(8):
        pivot = next(j for j in range(i, 8) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [value / rows[i][i] for value in rows[i]]
        for j in range(8):
            if j != i:
                rows[j] = [a - rows[j][i] * b for a, b in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def multiply(first, second):
    out = [Fraction(0)] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            out[i + j] += a * b
    return out


def residual_test(a, b, constants):
    """Check that the recurrence for H = q*b-a-c loses its Lambda root."""
    # P5(x)/(x-Lambda) = x^4 + (Lambda-2)(x^3+Lambda*x^2+...+Lambda^3).
    # Multiply its evaluation on H by (3-Lambda) before reducing mod P5.
    value = [Fraction(0)] * 6
    coefficients = ([0, 0, 0, -2, 1], [0, 0, -2, 1], [0, -2, 1], [-2, 1], [1])
    for n, coefficient in enumerate(coefficients):
        corrected = a[n] + constants[n]
        for j, term in enumerate(multiply(coefficient, [b[n] - 3 * corrected, corrected])):
            value[j] += term
    high = value.pop()
    value[4] += 2 * high
    value[0] += high
    return not any(value)


def chain_affixes(seed, initial_pairs, steps):
    vector = parikh(seed, ALPHABET)
    palindrome = seed == seed[::-1]
    pairs = initial_pairs
    projected_lengths = []
    states = []
    for _ in range(steps):
        offspring = list(projected_affixes(pairs))
        assert len(offspring) == 1
        x, y, projected_pairs = offspring[0]
        check_rich_extension(palindrome and x == y[::-1], projected_pairs)
        projected_lengths.append(dot(WEIGHTS, vector) + len(x) + 1 + len(y))
        (left, right, child_pairs), = source_children(pairs)
        states.append((pairs, palindrome, left, right))
        palindrome = palindrome and left == right
        updated = list(morph_vector(vector))
        updated[0] += 1
        updated[-1] += len(left) + len(right)
        vector, pairs = tuple(updated), child_pairs
    assert all(state == states[index % 8] for index, state in enumerate(states))
    return projected_lengths


def check_row_recurrence():
    # Testing on unit vectors proves h*(M^5-2*M^4-I)=0 on every Parikh vector.
    for i in range(len(ALPHABET)):
        vector = tuple(int(i == j) for j in range(len(ALPHABET)))
        initial = dot(WEIGHTS, vector)
        for _ in range(4):
            vector = morph_vector(vector)
        assert dot(WEIGHTS, morph_vector(vector)) == 2 * dot(WEIGHTS, vector) + initial


def uniform_cover(morphism, level):
    # Every factor up to min tile length+1 lies within two consecutive tiles.
    # All source bigrams occur in phi^9(0), checked in certify().
    return 1 + min(len(image(morphism, iterate(PHI, letter, level))) for letter in ALPHABET)


def short_language(base):
    alphabet = "01234"
    text = image(WU, image(PHI, base))
    assert uniform_cover(WU, 1) >= 3
    result = {}
    for length in (2, 3):
        factors = {text[i:i + length] for i in range(len(text) - length + 1)}
        stabilizer = []
        for permutation in map("".join, permutations(alphabet)):
            translate = str.maketrans(alphabet, permutation)
            if {factor.translate(translate) for factor in factors} == factors:
                stabilizer.append(permutation)
        result[str(length)] = {"factors": sorted(factors), "stabilizer": stabilizer}
    assert result["2"]["stabilizer"] == ["01234", "34201"]
    assert result["3"]["stabilizer"] == ["01234"]
    differences = sorted(set(result["3"]["factors"]) -
                         {word.translate(str.maketrans(alphabet, "34201"))
                          for word in result["3"]["factors"]})
    assert "223" in differences and "220" not in result["3"]["factors"]
    result["witness_against_nonidentity"] = "223"
    return result


def certify():
    start = process_time()
    split = 60
    steps = split + 5
    lo, hi = root_bracket()
    qlo, qhi = (1 / (3 - x) for x in (lo, hi))
    assert (hi - 2) * sum(hi**i for i in range(4)) < 1
    check_row_recurrence()
    assert len(set(WU)) == len(PHI)
    assert all(word.startswith("0") and "0" not in word[1:] and word[1:] == word[:0:-1] for word in WU)
    base = iterate(PHI, "0", 9)
    bigrams = frozenset(zip(base, base[1:]))
    assert bigrams == {("0", i) for i in ALPHABET[1:]} | {(i, "0") for i in ALPHABET[1:]} | {("8", "8")}
    source = iterate(PHI, base, 12)
    projection = image(WU, source)
    source_cover = uniform_cover(tuple(ALPHABET), 12)
    projected_cover = uniform_cover(WU, 12)
    root8 = frozenset(finite_extensions(image(PHI, base), "8"))
    assert root8 == {("0", "0"), ("0", "8"), ("8", "0")}
    pending = [("", bigrams), ("8", root8)]
    seeds = []
    exceptional = projected_unmarked()
    unmarked_count = len(exceptional)
    multi_count = 0
    while pending:
        word, pairs = pending.pop()
        if len(left_letters(pairs)) == len(right_letters(pairs)) == 2:
            seeds.append((word, pairs))
            continue
        multi_count += 1
        for x, y, extensions in projected_affixes(pairs):
            factor = x + image(WU, word) + "0" + y
            assert factor not in exceptional
            exceptional[factor] = extensions
        for x, y, child_pairs in source_children(pairs):
            pending.append((x + image(PHI, word) + "0" + y, child_pairs))
    finite_bounds = []
    for word, pairs in sorted(exceptional.items()):
        check_rich_extension(word == word[::-1], pairs)
        distance = shortest_return(projection, word, projected_cover) if word else 1
        assert comparison(len(word), distance)
        finite_bounds.append((word, distance))
    chain_log = []
    for seed, pairs in sorted(seeds):
        returns, cover_used = all_returns(source, seed, source_cover)
        a = chain_affixes(seed, pairs, steps)
        constants = periodic_constants([-a[i + 5] + 2 * a[i + 4] + a[i] for i in range(8)])
        assert all(-a[i + 5] + 2 * a[i + 4] + a[i] ==
                   constants[(i + 5) % 8] - 2 * constants[(i + 4) % 8] - constants[i % 8]
                   for i in range(steps - 5))
        for word in returns:
            vector = parikh(word, ALPHABET)
            b = []
            for _ in range(steps):
                b.append(dot(WEIGHTS, vector))
                vector = morph_vector(vector)
            assert all(comparison(a[n], b[n]) for n in range(steps))
            tail = [(qlo * b[n] - a[n] - constants[n % 8], qhi * b[n] - a[n] - constants[n % 8])
                    for n in range(split, steps)]
            if all(low >= max(0, -min(constants)) for low, _ in tail):
                invariant = "positive"
                margin = min(low - max(0, -min(constants)) for low, _ in tail)
            else:
                assert residual_test(a, b, constants)
                maximum = max(max(abs(low), abs(high)) for low, high in tail)
                assert maximum < min(constants)
                invariant = "contractive"
                margin = min(constants) - maximum
            chain_log.append({"seed": seed, "return_word": word, "coverage_used": cover_used,
                              "constants": list(map(str, constants)), "invariant": invariant,
                              "margin_exceeds": str(Fraction((margin * 10**6).__floor__(), 10**6))})
    assert any(item["invariant"] == "contractive" for item in chain_log)
    return {"projection": WU, "source_length": len(source), "projected_length": len(projection),
            "source_cover": source_cover, "projected_cover": projected_cover,
            "source_sha256": sha256(source.encode()).hexdigest(),
            "projected_sha256": sha256(projection.encode()).hexdigest(),
            "unmarked_count": unmarked_count, "multi_count": multi_count,
            "seed_count": len(seeds), "exceptional": finite_bounds, "chains": chain_log,
            "short_language": short_language(base), "split": split,
            "cpu_seconds": process_time() - start}
