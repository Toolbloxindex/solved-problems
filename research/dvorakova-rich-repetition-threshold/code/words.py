"""Finite-word primitives and the bookended repetition test of DMP §4."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate, combinations, takewhile
from string import digits


def phi(size):
    return tuple("0" + str(min(i + 1, size - 1)) * (1 + (i == size - 1))
                 for i in range(size))


def image(morphism, word):
    return "".join(morphism[int(letter)] for letter in word)


def iterate(morphism, word, count):
    for _ in range(count):
        word = image(morphism, word)
    return word


def fixed_prefix(morphism, length):
    word = "0"
    while len(word) < length:
        word = image(morphism, word)
    return word[:length]


def lcp(first, second):
    return "".join(a for a, _ in takewhile(lambda pair: pair[0] == pair[1], zip(first, second)))


def lcs(first, second):
    return lcp(first[::-1], second[::-1])[::-1]


def common_prefix(images):
    prefix = images[0]
    for word in images[1:]:
        prefix = lcp(prefix, word)
    return prefix


def palindromes(word):
    result = {""}
    for center in range(2 * len(word) - 1):
        left, right = center // 2, (center + 1) // 2
        while left >= 0 and right < len(word) and word[left] == word[right]:
            result.add(word[left:right + 1])
            left -= 1
            right += 1
    return result


def rich(word):
    # A finite word is rich iff each prefix has a unioccurrent palindromic suffix.
    for end in range(1, len(word) + 1):
        if not rich_extension(word[:end]):
            return False
    return True


def rich_extension(word):
    for start in range(len(word) - 1, -1, -1):
        suffix = word[start:]
        if suffix == suffix[::-1] and word.find(suffix) == start:
            return True
    return False


def palindrome_tree_count(word):
    """Count distinct palindromes, including empty, by suffix links."""
    lengths = [-1, 0]
    suffix_links = [0, 0]
    children = [{}, {}]
    last = 1

    def parent(node, end, letter):
        while end - 1 - lengths[node] < 0 or word[end - 1 - lengths[node]] != letter:
            node = suffix_links[node]
        return node

    for end, letter in enumerate(word):
        previous = parent(last, end, letter)
        if letter not in children[previous]:
            node = len(lengths)
            children[previous][letter] = node
            lengths.append(lengths[previous] + 2)
            suffix_links.append(1 if lengths[node] == 1 else
                                children[parent(suffix_links[previous], end, letter)][letter])
            children.append({})
        last = children[previous][letter]
    return len(lengths) - 1


def power_suffix(word, threshold):
    """Return a forbidden suffix (start, period) or None."""
    n = len(word)
    for period in range(1, n * threshold.denominator // threshold.numerator + 1):
        needed = (threshold.numerator * period - 1) // threshold.denominator + 1 - period
        if word[n - needed:n] == word[n - needed - period:n - period]:
            return n - needed - period, period
    return None


def first_failure(word, threshold, start=0):
    """Check all newly appended prefixes after an already checked prefix."""
    for end in range(start + 1, len(word) + 1):
        prefix = word[:end]
        if not rich_extension(prefix):
            return "defect", end, None
        witness = power_suffix(prefix, threshold)
        if witness is not None:
            return "power", end, witness
    return None


@dataclass(frozen=True)
class Bookend:
    g: str
    z: str
    h: str
    x: str

    def flanks(self):
        return self.x[-1], self.x[len(self.z) % len(self.x)]


def map_bookend(morphism, repetition):
    gprime, hprime = repetition.flanks()
    p = common_prefix(morphism)
    s = common_prefix(tuple(word[::-1] for word in morphism))[::-1]
    left = s + image(morphism, repetition.g)
    right = image(morphism, repetition.h) + p
    suffix = lcs(left, s + image(morphism, gprime))
    prefix = lcp(right, image(morphism, hprime) + p)
    period = image(morphism, repetition.x)
    if suffix:
        period = suffix + period[:-len(suffix)]
    return Bookend(left[:-len(suffix) or None][-1:],
                   suffix + image(morphism, repetition.z) + prefix,
                   right[len(prefix):len(prefix) + 1], period)


def parikh(word, alphabet):
    counts = Counter(word)
    return tuple(counts[letter] for letter in alphabet)


def ending_repetitions(word):
    """Maximally extended bookends ending at the last or penultimate position."""
    for end in range(len(word), max(0, len(word) - 2), -1):
        h = word[end:end + 1]
        for period in range(1, end + 1):
            if h and word[end - period] == h:
                continue
            start = end - period
            while start and word[start - 1] == word[start - 1 + period]:
                start -= 1
            yield Bookend(word[max(0, start - 1):start], word[start:end], h,
                          word[start:start + period])


class Persistence:
    """Exact Parikh recurrence for Algorithm 1 on maximally extended bookends."""

    def __init__(self, size, projection, threshold, limit=100):
        self.size = size
        self.alphabet = digits[:size]
        self.weights = tuple(map(len, projection))
        if self.weights != tuple(sorted(self.weights)) or not self.weights[0]:
            raise ValueError("Algorithm 1 requires positive nondecreasing image lengths")
        self.numerator = threshold.numerator
        self.denominator = threshold.denominator
        self.limit = limit
        self.cache = {}
        self.phi_steps = {}
        self.projected_extra = {}
        self.tested = 0
        self.misses = 0
        self.iterations = 0
        self.max_tipping = 0
        morphism = phi(size)
        p = common_prefix(projection)
        s = common_prefix(tuple(word[::-1] for word in projection))[::-1]
        for g in ("", *self.alphabet):
            for gp in self.alphabet:
                if g == gp:
                    continue
                left = image(morphism, g)
                left_period = image(morphism, gp)
                suffix = lcs(left, left_period)
                for h in ("", *self.alphabet):
                    for hp in self.alphabet:
                        if h == hp:
                            continue
                        right = image(morphism, h) + "0"
                        right_period = image(morphism, hp) + "0"
                        prefix = lcp(right, right_period)
                        flanks = (left[:len(left) - len(suffix)][-1:],
                                  left_period[-len(suffix) - 1],
                                  right[len(prefix):len(prefix) + 1],
                                  right_period[len(prefix)])
                        state = g, gp, h, hp
                        self.phi_steps[state] = flanks, parikh(suffix + prefix, self.alphabet)
                        self.projected_extra[state] = len(lcs(s + image(projection, g),
                                                              s + image(projection, gp))) + len(
                            lcp(image(projection, h) + p, image(projection, hp) + p))

    def test(self, repetition):
        gp, hp = repetition.flanks()
        state = (repetition.g, gp, repetition.h, hp)
        z = parikh(repetition.z, self.alphabet)
        x = parikh(repetition.x, self.alphabet)
        delta = tuple(self.denominator * a - self.numerator * b for a, b in zip(z, x))
        key = state, delta
        self.tested += 1
        if key not in self.cache:
            self.misses += 1
            self.cache[key] = self.solve(state, delta)
        return self.cache[key]

    def solve(self, state, delta):
        for level in range(self.limit + 1):
            self.iterations += 1
            if all(total >= 0 for total in accumulate(reversed(delta))):
                self.max_tipping = max(level, self.max_tipping)
                return "persistent", level
            weight = sum(a * b for a, b in zip(self.weights, delta))
            if weight + self.denominator * self.projected_extra[state] < 0:
                return "fails", level
            state, extra = self.phi_steps[state]
            transformed = (sum(delta), *delta[:-2], delta[-2] + 2 * delta[-1])
            delta = tuple(a + self.denominator * b for a, b in zip(transformed, extra))
        return "unresolved", self.limit

    def obstruction(self, word):
        for repetition in ending_repetitions(word):
            verdict, level = self.test(repetition)
            if verdict == "persistent":
                return repetition, level
        return None


def compatible(first, second, marker):
    first += marker
    second += marker
    return palindromes(first) & palindromes(second) <= palindromes(lcp(first, second))


def maximal_compatible(returns, marker):
    neighbors = {word: set() for word in returns}
    for a, b in combinations(returns, 2):
        if compatible(a, b, marker):
            neighbors[a].add(b)
            neighbors[b].add(a)

    def visit(clique, remaining, excluded):
        if not remaining and not excluded:
            yield tuple(sorted(clique))
            return
        pivot = max(sorted(remaining | excluded), key=lambda word: len(remaining & neighbors[word]))
        for word in sorted(remaining - neighbors[pivot]):
            yield from visit(clique | {word}, remaining & neighbors[word], excluded & neighbors[word])
            remaining.remove(word)
            excluded.add(word)

    yield from visit(set(), set(returns), set())
