"""Independent checks for the fixed-twist Jones exclusion.

Uses literal positive Artin equivalence on small words, free-group
automorphisms for the witness identity, and a descending-link skein
recursion for HOMFLYPT. Imports no campaign code.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import json
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
POSITIVE = "123"
NEGATIVE = "abc"
RELATIONS = ("13", "31"), ("121", "212"), ("232", "323")
HALF = "123121"
SIGNED = "aba" * 3 + "3ba" + "3" * 15
MEMBER = "32112332111323" + "3" * 15


def strands(word):
    """Trace source labels in remaining physical strand slots."""
    labels = [0, 1, 2, 3]
    for letter in word:
        i = (POSITIVE if letter in POSITIVE else NEGATIVE).index(letter)
        labels[i], labels[i + 1] = labels[i + 1], labels[i]
    return tuple(labels)


def components(perm):
    seen = set()
    count = 0
    for start in range(len(perm)):
        if start not in seen:
            count += 1
        while start not in seen:
            seen.add(start)
            start = perm[start]
    return count


def translations(word):
    for old, new in (*RELATIONS, *((b, a) for a, b in RELATIONS)):
        for i in range(len(word) - len(old) + 1):
            if word.startswith(old, i):
                yield word[:i] + new + word[i + len(old):]


def word_classes(length):
    pending = {"".join(word) for word in product(POSITIVE, repeat=length)}
    while pending:
        seed = pending.pop()
        component = {seed}
        queue = [seed]
        for word in queue:
            for neighbor in translations(word):
                if neighbor in pending:
                    pending.remove(neighbor)
                    component.add(neighbor)
                    queue.append(neighbor)
        yield component


def simple_spellings():
    """Recognize simple words by tracing physical strands through crossings."""
    result = defaultdict(set)
    for length in range(1, 7):
        for letters in product(POSITIVE, repeat=length):
            labels = list(range(4))
            crossings = set()
            for letter in letters:
                i = POSITIVE.index(letter)
                pair = frozenset(labels[i:i + 2])
                if pair in crossings:
                    break
                crossings.add(pair)
                labels[i], labels[i + 1] = labels[i + 1], labels[i]
            else:
                result[tuple(labels)].add("".join(letters))
    return result


def short_shards(length, simples, right):
    """Count components by the longest possible edge factor and knot status."""
    ids = {perm: index for index, perm in enumerate(sorted([tuple(range(4)), *simples]))}

    def edge(word, size):
        return word[-size:] if right else word[:size]

    shards = defaultdict(Counter)
    spellings = set().union(*simples.values())
    for words in word_classes(length):
        maximum = next(size for size in range(min(6, length), 0, -1)
                       if any(edge(word, size) in spellings for word in words))
        choices = {strands(edge(word, maximum)) for word in words
                   if edge(word, maximum) in spellings}
        assert len(choices) == 1, (words, choices)
        edge_perm, = choices
        perm = strands(next(iter(words)))
        assert all(strands(word) == perm for word in words)
        shards[ids[edge_perm]]["forms"] += 1
        shards[ids[edge_perm]]["knots"] += components(perm) == 1
    return shards


def check_shards(left, right, simples):
    for length in (5, 6, 7, 9):
        counts = {}
        for reverse, binary in enumerate((left, right)):
            expected = short_shards(length, simples, reverse)
            actual_total = Counter()
            for shard, counter in sorted(expected.items()):
                # Vary twist as well as length. Keep one step across the cutoff,
                # one exactly on it, and simple initial factors of every length.
                output = subprocess.check_output(
                    [binary, str(length), str((length + shard) % 3), str(shard)],
                    text=True,
                )
                match = re.search(r"forms=(\d+) knots=(\d+) hits=(\d+)\n$", output)
                assert match, output
                forms, knots, hits = map(int, match.groups())
                assert (forms, knots) == (counter["forms"], counter["knots"]), output
                assert len(output.splitlines()) == hits + 1
                actual_total.update(counter)
            counts[reverse] = actual_total
        assert counts[0] == counts[1]
        print(f"Literal Artin classes n={length}: {dict(counts[0])}, both shardings")

    # Length 15 keeps nonempty completions on both sides. Besides the totals,
    # ensure both scan paths actually recognize an expected unit-Jones knot.
    known_unknot = action(HALF * 2 + "123")
    for binary in (left, right):
        output = subprocess.check_output([binary, "15", "1", "23"], text=True)
        hits = [line.removeprefix("hit ") for line in output.splitlines()[:-1]]
        assert any(action(word) == known_unknot for word in hits), binary
    print("Both scans report the braid Delta^2 * 123 as a hit with one negative full twist")


def check_arithmetic():
    for a, modulus in ((2, 1_000_000_007), (3, 2_147_483_647)):
        assert modulus % 2 and all(modulus % q for q in range(3, isqrt(modulus) + 1, 2))
        delta = (-a * a - pow(a, -2, modulus)) % modulus
        assert delta
        bracket = pow(-a**3, 5, modulus)
        if a == 2:
            assert bracket == 999967239
        else:
            scalar = (delta**4 - 3 * delta**2 + 1) * a**5
            assert (delta * bracket - scalar) % modulus == 1640312430
    print("Both primes, delta inversions and writhe-five targets verified independently")


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def reduced(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == -letter:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def action(word):
    """Artin action on a free basis, composed by substitution."""
    images = [(i,) for i in range(1, 5)]
    for letter in word:
        i = (POSITIVE if letter in POSITIVE else NEGATIVE).index(letter)
        x, y = images[i:i + 2]
        if letter in POSITIVE:
            images[i:i + 2] = [reduced(x + y + inverse(x)), x]
        else:
            images[i:i + 2] = [y, reduced(inverse(y) + x + y)]
    return images


def check_artin(simples):
    # Direct presentations certify that all permitted length-3 cyclic
    # prefixes of a positive length-17 knot word left-divide the full twist.
    delta_spellings = simples[(3, 2, 1, 0)]
    two_letter_prefixes = {word[:2] for word in delta_spellings}
    assert two_letter_prefixes == {"".join(pair) for pair in product(POSITIVE, repeat=2)
                                   if pair[0] != pair[1]}
    tau = str.maketrans("123", "321")
    for x in POSITIVE:
        assert action(HALF + x) == action(x.translate(tau) + HALF)
        u = next(word[1:] for word in delta_spellings if word.startswith(x))
        for yz in sorted(two_letter_prefixes):
            v = next(word[2:] for word in delta_spellings if word.startswith(yz))
            assert action(x + yz + v + u.translate(tau)) == action(HALF * 2)
    assert action(HALF * 4 + SIGNED) == action(MEMBER)
    assert len(SIGNED) == 27 and len(MEMBER) == 29
    assert components(strands(SIGNED)) == 1
    print("All 18 twist-prefix tests and the length-27 witness identity passed")


def shift(poly, v, z, sign=1):
    return Counter({(a + v, b + z): sign * value for (a, b), value in poly.items()})


def combine(*terms):
    total = Counter()
    for term in terms:
        total.update(term)
    return {key: value for key, value in total.items() if value}


def homfly(word):
    """Evaluate the normalized skein polynomial by descending diagrams.

    Each branch identifier is the incoming left or right side of a crossing.
    The after array gives the next incoming branch on the same slot (with
    closure). Smoothing follows the slot, crossing switches it.
    """
    next_on_slot = [-1] * (2 * len(word))
    first = [None] * 4
    last = first.copy()
    negatives = 0
    for c, letter in enumerate(word):
        is_negative = letter in NEGATIVE
        i = (NEGATIVE if is_negative else POSITIVE).index(letter)
        negatives |= int(is_negative) << c
        for branch in range(2):
            slot = i + branch
            node = 2 * c + branch
            if first[slot] is None:
                first[slot] = node
            else:
                next_on_slot[last[slot]] = node
            last[slot] = node
    for slot in range(4):
        if first[slot] is not None:
            next_on_slot[last[slot]] = first[slot]
    untouched = first.count(None)

    @cache
    def resolve(smoothed, negative):
        visited = set()
        passed = set()
        circles = untouched
        for start in range(2 * len(word)):
            if start in visited:
                continue
            circles += 1
            node = start
            while node not in visited:
                visited.add(node)
                crossing, side = divmod(node, 2)
                bit = 1 << crossing
                if smoothed & bit:
                    node = next_on_slot[node]
                    continue
                sign = bool(negative & bit)
                if crossing not in passed:
                    passed.add(crossing)
                    if side != sign:
                        switched = resolve(smoothed, negative ^ bit)
                        smooth = resolve(smoothed | bit, negative & ~bit)
                        if sign:
                            return combine(shift(switched, -2, 0), shift(smooth, -1, 1, -1))
                        return combine(shift(switched, 2, 0), shift(smooth, 1, 1))
                node = next_on_slot[node ^ 1]
        unlink = {(0, 0): 1}
        for _ in range(circles - 1):
            unlink = combine(shift(unlink, -1, -1), shift(unlink, 1, -1, -1))
        return unlink

    return resolve(0, negatives)


def witness():
    assert homfly("123") == {(0, 0): 1}
    assert homfly("11123") == {(2, 2): 1, (2, 0): 2, (4, 0): -1}
    mirror = "aaa23"
    assert homfly(mirror) == {(-2, 2): 1, (-2, 0): 2, (-4, 0): -1}
    head = "aba" * 3 + "3ba"
    two_back, previous = homfly(head), homfly(head + "3")
    for _ in range(2, 16):
        # Skein at the last of two positive adjacent crossings. The switched
        # branch cancels by RII and the smoothed branch deletes one crossing.
        two_back, previous = previous, combine(shift(two_back, 2, 0), shift(previous, 1, 1))
    submitted = json.loads((ROOT / "data/stage2/witness.json").read_text())
    assert previous == {(v, z): value for v, z, value in submitted["polynomial"]}
    v_degrees = sorted({v for v, z in previous})
    z_degree = max(z for v, z in previous)
    leading = {v: value for (v, z), value in previous.items() if z == z_degree}
    assert (v_degrees, z_degree, leading) == ([2, 4, 6, 8], 24, {6: -1})
    print(f"Independent descending skein matches all {len(previous)} coefficients")
    print(f"v degrees {v_degrees}, z degree {z_degree}, top z coefficient {leading}")


def main():
    simples = simple_spellings()
    assert len(simples) == 23
    check_arithmetic()
    check_artin(simples)
    witness()
    if len(sys.argv) == 3:
        check_shards(*sys.argv[1:], simples)


if __name__ == "__main__":
    main()
