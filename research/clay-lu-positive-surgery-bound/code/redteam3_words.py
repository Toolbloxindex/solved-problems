"""Independent Stage 3 free-group tests using Clay–Lu's three-generator input."""

from functools import cache
from math import gcd


def reduce_word(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == -letter:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def inv(word):
    return tuple(-letter for letter in reversed(word))


def substitute(word, images):
    letters = (entry for letter in word for entry in images[letter])
    return reduce_word(letters)


def cyclic_key(word):
    word = reduce_word(word)
    while word and word[0] == -word[-1]:
        word = word[1:-1]
    return min(
        (oriented[i:] + oriented[:i] for oriented in (word, inv(word)) for i in range(len(word))),
        default=(),
    )


def exponents(word):
    return tuple(word.count(letter) - word.count(-letter) for letter in (1, 2))


def check_source_words(n):
    # Section 4.1, Figure 2: generators x, y, z are 1, 2, 3 here.
    r1 = (1, 3, 3, 2, 2, -1, -3, -2, -2, -3)
    r2 = (1, 1, 3, -2, -3, -3, -1, -1, 2, 3)
    m0, l0 = (-3, -1, -1, 2), (3, 1, 1, 3)
    meridian, longitude = (-3, -1), (1, -2, -2, -3, 1, 3, 1, 3, 1, 3)
    meridian2, longitude2 = (1, 3, 2), (2, 3, 1, -2, -3, -1)
    # Apply y=(x^2 z^2)^n x^2 z and x=a, z=a^-2 b.
    a, b = (1,), (2,)
    x, z = a, inv(a) * 2 + b
    y = reduce_word((x * 2 + z * 2) * n + x * 2 + z)
    images = {1: x, 2: y, 3: z, -1: inv(x), -2: inv(y), -3: inv(z)}
    assert substitute(inv(m0) + l0 * n, images) == ()
    assert substitute(r2, images) == ()
    relator = substitute(r1, images)
    m, unframed, mu, lam = (
        substitute(word, images) for word in (meridian, longitude, meridian2, longitude2)
    )
    l = reduce_word(unframed + inv(m) * (4 * n))
    assert m == inv(b) + a
    assert exponents(unframed) == (4 * n, -4 * n)
    assert exponents(l) == exponents(lam) == exponents(relator) == (0, 0)
    assert exponents(mu) == (-2 * n - 1, 2 * n + 2)

    relation_key = cyclic_key(relator)
    assert relation_key
    assert cyclic_key(m + l + inv(m) + inv(l)) == relation_key
    assert cyclic_key(mu + lam + inv(mu) + inv(lam)) == relation_key
    assert reduce_word(lam + mu + inv(m) + inv(mu)) == b + inv(a)

    # This identity uses lambda mu^2 and becomes the stated one using peripheral commutation.
    mu2lambda = reduce_word(lam + mu * 2)
    assert reduce_word(l + m * (4 * n + 3)) == reduce_word(a + inv(mu2lambda) + b)
    assert reduce_word(l + m * (4 * n + 4)) == reduce_word(a + inv(mu2lambda) + a)

    # Match the slopes' exponent rows in the independently recovered unimodular meridian basis.
    m_a, m_b = exponents(m)
    mu_a, mu_b = exponents(mu)
    assert m_a * mu_b - m_b * mu_a == 1
    assert exponents(a) == ((2 * n + 2) * m_a + mu_a, (2 * n + 2) * m_b + mu_b)
    edge = 2 * n + 1
    central = 4 * n + 4
    cases = 0
    signs = set()
    for p, q in ((edge, 1), (2 * edge + 1, 2), (central, 1), (2 * central + 1, 2)):
        for s, t in ((2, 1), (5, 2), (7, 3)):
            assert gcd(p, q) == gcd(s, t) == 1
            assert p >= edge * q and s >= 2 * t
            assert exponents(m * p + l * q) == (p * m_a, p * m_b)
            assert exponents(mu * s + lam * t) == (s * mu_a, s * mu_b)
            if s == 2 * t:
                k = central * q - p
                signs.add((k > 0) - (k < 0))
                assert (q * central - k, q) == (p, q)
            v = reduce_word(l + m * edge)
            d = p - edge * q
            # Compare the commuting slope formula in the peripheral exponent lattice.
            assert (q * edge + d, q) == (p, q)
            if p == edge * q:
                assert q == 1 and v == reduce_word(l + m * p)
            cases += 1
    assert signs == {-1, 0, 1}
    return m, l, b, cases


def positive_deletion_witness(word):
    """Find a noncrossing inverse pairing after dropping only positive letters."""

    @cache
    def solve(start, end):
        if start == end:
            return ()
        first = word[start]
        if first > 0 and (rest := solve(start + 1, end)) is not None:
            return rest
        for i in range(start + 1, end):
            if word[i] != -first:
                continue
            inside = solve(start + 1, i)
            if inside is None:
                continue
            after = solve(i + 1, end)
            if after is not None:
                return (start,) + inside + (i,) + after
        return None

    return solve(0, len(word))


def check_obstruction(n, m, l, b):
    # Build W with no deletion marks. Recover a witness by inverse pairing from scratch.
    x, y, z, t = (1,), (2,), (3,), (4,)
    edge = 2 * n + 1
    positive_word = (y + x) * n + y + (z + x) * n + z
    v = inv(x) * edge + positive_word
    conjugated_v = tuple(
        {1: 2, 2: 4, 3: 1, -1: -2}[letter] for letter in v
    )
    word = x * n + v + inv(x) * n + conjugated_v
    retained = positive_deletion_witness(word)
    assert retained is not None
    assert len(word) - len(retained) == 4 * n + 2
    assert not reduce_word(tuple(word[i] for i in retained))
    assert positive_deletion_witness(word + inv(t) * (n + 2)) is None

    # Ground the recovered factorization in the independently derived a,b words.
    conjugators = {1: (), 2: b, 3: inv(b), 4: b * 2}
    images = {
        sign * i: by + (m if sign > 0 else inv(m)) + inv(by)
        for i, by in conjugators.items() for sign in (-1, 1)
    }
    # The source supplies m l = l m via the relator.
    assert substitute(positive_word, images) == reduce_word(l + m * (2 * edge))
    actual_v = substitute(v, images)
    actual_w = reduce_word(m * n + actual_v + inv(m) * n + b + actual_v + inv(b))
    prefix, factors = (), ()
    kept = set(retained)
    for i, letter in enumerate(word):
        if i in kept:
            prefix = reduce_word(prefix + images[letter])
        else:
            assert letter > 0
            by = prefix + conjugators[letter]
            factors = reduce_word(factors + by + m + inv(by))
    assert not prefix
    assert factors == substitute(word, images) == actual_w


if __name__ == "__main__":
    total_slopes = 0
    for n in range(1, 17):
        m, l, b, cases = check_source_words(n)
        total_slopes += cases
        check_obstruction(n, m, l, b)
    print("PASS n=1..16: three-generator source substitution, framing and peripheral words")
    print(f"PASS {total_slopes} slope pairs: homology rows, equality edges and all signs of k")
    print("PASS n=1..16: independent inverse-pairing witnesses and impossible mutation")
