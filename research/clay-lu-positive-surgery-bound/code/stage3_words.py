"""Exact free-word audit for the Stage 3 written proof.

Lowercase letters denote generators and uppercase letters their inverses.
The a,b words are transcribed from Clay–Lu §4.1 (arXiv:2505.01564v1).
"""

import re

from words import exponent_sums, free_reduce, inverse


def commutator(first, second):
    return free_reduce(first + second + inverse(first) + inverse(second))


def cyclic_reduce(word):
    word = free_reduce(word)
    while word and word[0] == word[-1].swapcase():
        word = word[1:-1]
    return word


def check_relator(word, relator):
    word = cyclic_reduce(word)
    relator = cyclic_reduce(relator)
    assert len(word) == len(relator) and (
        word in relator * 2 or word in inverse(relator) * 2
    )


def audit(n):
    m = "Ba"
    longitude = "a" + "BBaa" * n + "BBB" + "aaBB" * n + "aa" + "Ab" * (4*n + 3)
    mu = "Abb" + "AAbb" * n
    lam = "b" + "AAbb" * n + "AAba" + "BBaa" * n + "BBa"
    lhs = "aaBB" * n + "aaBA" + "bbAA" * n + "bbb"
    rhs = "bbb" + "AAbb" * n + "ABaa" + "BBaa" * n
    relator = lhs + inverse(rhs)
    check_relator(commutator(m, longitude), relator)
    check_relator(commutator(mu, lam), relator)
    for word in (relator, longitude, lam):
        assert exponent_sums(word, ["a", "b"]) == [0, 0]
    ma, mb = exponent_sums(m, ["a", "b"])
    ua, ub = exponent_sums(mu, ["a", "b"])
    assert ma*ub - mb*ua == 1

    # Lemma 4.2's generation claim, using the product with inverses
    # on the right of mu*lambda.
    assert free_reduce(lam + mu) == free_reduce("bA" + mu + m)
    assert free_reduce(m + mu + m) == free_reduce("bAAb" * n + "a")

    x, y, z, t = m, "aB", "BBab", "baBB"
    assert free_reduce("b" + x + "B") == y
    assert free_reduce("B" + x + "b") == z
    assert free_reduce("b" + y + "B") == t
    expand = str.maketrans({
        "x": x, "y": y, "z": z, "t": t,
        "X": inverse(x), "Y": inverse(y),
    })

    positive_word = "yx" * n + "y" + "zx" * n + "z"
    assert free_reduce(positive_word.translate(expand)) == free_reduce(longitude + m * (4*n + 2))
    mu2lam = "bAA" + "bbAA" * n + "bbb" + "AAbb" * n
    assert free_reduce(lam + mu * 2) == free_reduce(mu2lam)
    assert free_reduce(longitude + m * (4*n + 3)) == free_reduce("a" + inverse(mu2lam) + "b")
    assert free_reduce(longitude + m * (4*n + 4)) == free_reduce("a" + inverse(mu2lam) + "a")

    # Asterisks mark retained letters. Every unmarked letter is deleted.
    tagged = (
        "*X" * (n + 1) + "y*x" * n + "*y" + "z*x" * n + "z"
        + "*X" * n + "*Y" * (2*n + 1) + "t*y" * n + "t"
        + "x*y" * n + "*x"
    )
    atoms = re.findall(r"\*?[A-Za-z]", tagged)
    word = tagged.replace("*", "")
    first = "X" * (n + 1) + positive_word + "X" * n
    v = ("X" * (2*n + 1) + positive_word).translate(expand)
    assert free_reduce(word.translate(expand)) == free_reduce(
        first.translate(expand) + "b" + v + "B"
    )

    prefix = ""
    factors = []
    for atom in atoms:
        letter = atom[-1]
        if atom.startswith("*"):
            prefix = free_reduce(prefix + letter)
        else:
            assert letter in "xyzt"
            factors.append(prefix + letter + inverse(prefix))
    assert prefix == ""
    assert len(factors) == 4*n + 2
    assert free_reduce("".join(factors)) == free_reduce(word)
    return len(factors)


if __name__ == "__main__":
    counts = [audit(n) for n in range(129)]
    print("PASS n=0..128: abelianization, peripheral commutation, generation and slope words")
    print(f"PASS n=0..128: {sum(counts)} conjugate factors across 129 exact word expansions")
