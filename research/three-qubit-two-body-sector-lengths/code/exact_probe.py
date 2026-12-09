"""Standard-library Pauli arithmetic for boundary and candidate certificates."""

from fractions import Fraction as F
from itertools import product
from math import isqrt

# Action sigma|bit> = i**phase |bit xor flip>.
FLIP = (0, 1, 1, 0)
PHASE = ((0, 0), (0, 0), (1, 3), (0, 2))
PAIRS = ((0, 1), (0, 2), (1, 2))  # AB, AC, BC
SECTORS = tuple(
    tuple(tuple(dict(zip(pair, ij)).get(k, 0) for k in range(3))
          for ij in product(range(1, 4), repeat=2))
    for pair in PAIRS
)


def action(word, j):
    i = j
    power = 0
    for bit, kind in zip((2, 1, 0), word):
        i ^= FLIP[kind] << bit
        power += PHASE[kind][(j >> bit) & 1]
    return i, power % 4


def vector(**entries):
    return [entries.get(f"v{j:03b}", 0) for j in range(8)]


def expectation(ensemble, word):
    """Ensemble entries are (rational probability, real part, imaginary part)."""
    total = F(0)
    for weight, real, imag in ensemble:
        trace = 0
        norm = sum(x*x + y*y for x, y in zip(real, imag))
        for j in range(8):
            i, power = action(word, j)
            x = real[i]*real[j] + imag[i]*imag[j]
            y = real[i]*imag[j] - imag[i]*real[j]
            trace += (x, -y, -x, y)[power]
        total += weight * F(trace, norm)
    return total


def tensor(ensemble):
    return [tuple(expectation(ensemble, w) for w in words) for words in SECTORS]


def lengths(ensemble):
    return tuple(sum(t*t for t in block) for block in tensor(ensemble))


def sqrt_interval(value, bits=80):
    scale = 1 << bits
    q = isqrt(value.numerator * scale**2 // value.denominator)
    lower = F(q, scale)
    upper = lower if lower**2 == value else F(q + 1, scale)
    return lower, upper


def violation_lower_bound(squared):
    ab, ac, bc = map(sqrt_interval, squared)
    return ab[0] + ac[0] - bc[1] - sqrt_interval(F(3))[1]


def rank_factor_lengths(real_columns, imag_columns):
    """Integer Gaussian columns encode LL† / Tr(LL†), with exact PSD and trace."""
    weights = [sum(x*x + y*y for x, y in zip(re, im))
               for re, im in zip(real_columns, imag_columns)]
    mass = sum(weights)
    if not mass:
        raise ValueError("the factor is zero")
    return lengths([(F(w, mass), re, im)
                    for w, re, im in zip(weights, real_columns, imag_columns) if w])


def w_state(a, c):
    return vector(v100=a, v010=a+c, v001=c)


def check():
    zero = vector()
    w_count = mix_count = separable_count = 0
    for a, c in product(range(9), range(9)):
        if a == c == 0:
            continue
        b = a + c
        norm = a*a + b*b + c*c
        scales = tuple(F(2*m, norm) for m in (a*b, a*c, b*c))
        expected = [tuple(s*sign for sign in signs)
                    for s, signs in zip(scales, ((1, 1, -1), (1, 1, 1), (1, 1, -1)))]
        state = (F(1), w_state(a, c), zero)
        for block, diag in zip(tensor([state]), expected):
            assert block == (diag[0], 0, 0, 0, diag[1], 0, 0, 0, diag[2])
        assert scales[0] - scales[1] + scales[2] == 1
        w_count += 1
    # a/c and a'/c' generate two arbitrary members on the same facet.
    # This samples the ray-mixing identity; the literal p -> 1-p
    # and its formula-domain intersection are checked in search.py.
    for a, c, d, e, q in product(range(1, 5), range(1, 5), range(1, 5),
                                 range(1, 5), (F(1, 7), F(1, 2), F(6, 7))):
        ensemble = [(q, w_state(a, c), zero), (1-q, w_state(d, e), zero)]
        blocks = tensor(ensemble)
        assert all(blocks[k][0] >= 0 for k in range(3))
        assert blocks[0][0] - blocks[1][0] + blocks[2][0] == 1
        assert lengths(ensemble) == tuple(3*block[0]**2 for block in blocks)
        mix_count += 1
    bell = [(F(1, 2), vector(v000=1, v110=1), zero),
            (F(1, 2), vector(v001=1, v111=1), zero)]
    assert lengths(bell) == (3, 0, 0)
    assert rank_factor_lengths([vector(v000=1)], [vector(v110=1)]) == (3, 0, 0)
    phased = [(F(1), vector(v000=1), vector(v110=1))]
    assert tensor(phased)[0] == (0, 1, 0, 1, 0, 0, 0, 0, 1)
    for p, (c, s) in product((F(1, 7), F(1, 2), F(5, 6)),
                             ((1, 0), (3, 4), (5, 12), (0, 1))):
        ensemble = [(p, vector(v000=1), zero),
                    (1-p, vector(v010=c, v011=s), zero)]
        ab, ac, bc = lengths(ensemble)
        assert ac + bc - ab == 1
        separable_count += 1

    # Check JSJ^-1=(-1)^weight S on every basis vector for all Pauli words.
    # J=(iY)^⊗3 K, iY takes |b> to (-1)^(1-b)|1-b>.
    def j_power(j):
        return 2*((3-j.bit_count()) % 2)

    for word in product(range(4), repeat=3):
        for j in range(8):
            i, p = action(word, j)
            k, q = action(word, 7-j)
            assert k == 7-i
            assert (j_power(i)-p-j_power(j)-q) % 4 == 2*(sum(x != 0 for x in word) % 2)
            assert (j_power(j ^ 7)-j_power(j)) % 4 == 2

    assert violation_lower_bound((F(1), F(1), F(0))) > 0  # synthetic lengths
    assert violation_lower_bound((F(3), F(0), F(0))) <= 0
    print(f"Exact Pauli checks passed: W states {w_count}, W mixtures {mix_count}, "
          f"Bell mixed state 1, separable states {separable_count}, spin flip 64×8.")


if __name__ == "__main__":
    check()
