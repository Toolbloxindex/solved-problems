"""Independent exact checks of the parameters printed in COUNTEREXAMPLE.md."""

from fractions import Fraction as F
from itertools import product


TRITS = range(3)
LOG_TWO_UPPER = F(6932, 10000)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def multiply(left, right):
    return [tuple(dot(row, col) for col in zip(*right)) for row in left]


def inverse(matrix):
    size = len(matrix)
    rows = [list(map(F, row)) + [F(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [value / rows[j][j] for value in rows[j]]
        for i in range(size):
            if i != j:
                rows[i] = [a - rows[i][j] * b for a, b in zip(rows[i], rows[j])]
    return [tuple(row[size:]) for row in rows]


def scaled(rows, scale):
    return [tuple(F(value, scale) for value in row) for row in rows]


def check_stochastic(rows):
    assert all(min(row) > 0 and sum(row) == 1 for row in rows)


def witness(scale, p, a, b, m):
    prior, = scaled([p], scale)
    a, b, transform = (scaled(rows, scale) for rows in (a, b, m))
    check_stochastic([prior, *a, *b])
    assert all(sum(row) == 1 for row in transform)
    joint = [tuple(prior[j] * a[j][s] * b[j][y] for j in TRITS)
             for s, y in product(TRITS, repeat=2)]
    auxiliary = [tuple(value / sum(row) for value in row) for row in joint]
    observed = multiply(joint, transform)
    assert sum(map(sum, observed)) == 1 and min(map(min, observed)) > 0
    sy = [tuple(sum(observed[3*s+y]) for y in TRITS) for s in TRITS]
    sz = [tuple(sum(observed[3*s+y][z] for y in TRITS) for z in TRITS)
          for s in TRITS]
    return auxiliary, transform, sy, sz


def less_noisy_vertices(vertices, transform, t):
    """Use covariance congruence so the sign test is affine in the input law."""
    channel = [tuple((1-t)*value + t/3 for value in row) for row in transform]
    tangent = [[channel[i][k] - channel[2][k] for i in range(2)]
               for k in range(2)]
    assert tangent[0][0]*tangent[1][1] != tangent[0][1]*tangent[1][0]
    check_stochastic(vertices)
    outputs = multiply(vertices, channel)
    check_stochastic(outputs)
    w0, w1 = list(zip(*channel))[:2]
    determinants = []
    for q, r in zip(vertices, outputs, strict=True):
        a = sum(qj * v**2 for qj, v in zip(q, w0)) - r[0]
        b = sum(qj * v * w for qj, v, w in zip(q, w0, w1))
        c = sum(qj * w**2 for qj, w in zip(q, w1)) - r[1]
        assert a > 0 and a*c > b*b
        determinants.append(a*c - b*b)
    return len(determinants), float(min(determinants))


def dual_lower_bound(w, sy, divisor):
    # Integrate 2/(1-u^2) to u=1/3 and bound the series tail after 3 terms.
    log_two_partial = 2 * sum(F(1, (2*k+1)*3**(2*k+1)) for k in range(3))
    log_two_tail = F(2, 7*3**7) * F(9, 8)
    assert log_two_partial + log_two_tail < LOG_TWO_UPPER
    d = max(map(abs, w))
    numerator = F(0)
    for row, weight in zip(sy, w, strict=True):
        x = -F(weight, divisor*d)
        log_lower = x - x*x/2 - abs(x)**3 / (3*(1-abs(x)))
        numerator += row[1] * log_lower
    assert numerator > 0
    return numerator / LOG_TWO_UPPER


def verify_base():
    q, transform, sy, sz = witness(
        100, (56, 32, 12),
        [(65, 26, 9), (50, 31, 19), (66, 24, 10)],
        [(71, 5, 24), (20, 70, 10), (68, 8, 24)],
        [(119, -7, -12), (-5, 105, 0), (8, 26, 66)],
    )
    for t in (F(0), F(1, 1000)):
        print('base comparison, t =', t, less_noisy_vertices(q, transform, t))
    z_marginal = list(map(sum, zip(*sz)))
    assert len(set(z_marginal)) > 1
    w = (3865711, -14005564, 12460661)
    assert multiply([w], sz) == [(0, 0, 35028)]
    assert multiply([w], sy)[0][1] == -F(263907, 50)
    assert multiply(inverse(sz), sy)[2][1] == -F(4189, 27800)

    d = max(map(abs, w))
    assert 2 * F(263907, 50*d)**2 / LOG_TWO_UPPER > F(28, 10**8)
    dual_floor = dual_lower_bound(w, sy, 300)
    assert dual_floor > F(80, 10**8)
    print('base Eve marginal:', z_marginal)
    print('independent directed dual floor:', float(dual_floor))


def verify_latent():
    q, transform, sy, sz = witness(
        1000, (567, 318, 115),
        [(594, 311, 95), (454, 406, 140), (568, 324, 108)],
        [(746, 71, 183), (232, 657, 111), (760, 75, 165)],
        [(1177, -66, -111), (-87, 1085, 2), (136, 177, 687)],
    )
    eve = scaled([(991, 6, 3), (2, 993, 5), (718, 216, 66)], 1000)
    aux = multiply(eve, inverse(transform))
    latent = multiply(q, inverse(aux))
    for rows in (eve, aux, latent):
        check_stochastic(rows)
    assert multiply(latent, aux) == q
    assert multiply(latent, eve) == multiply(q, transform)
    assert min(map(min, latent)) == F(359547715, 15557163573)
    for t in (F(0), F(1, 1000)):
        print('latent comparison, t =', t, less_noisy_vertices(aux, transform, t))
    negative = multiply(inverse(sz), sy)[2][1]
    assert negative == -F(58991749, 891039000)
    print('latent minimum barycentric coefficient and negative simulator entry:',
          min(map(min, latent)), negative)
    # A separate payoff/entropy check of the same strict positivity claim.
    w = (19800655229187, -158365396859063, 393952515107437)
    assert multiply([w], sz) == [(0, 0, F(8006207283711, 40))]
    assert multiply([w], sy)[0][1] == -F(530055553710501, 40000)
    dual_floor = dual_lower_bound(w, sy, 1000)
    assert dual_floor > 0
    print('independent latent dual floor:', float(dual_floor))


def verify_pgr():
    # Table 1 at scale 36, with Eve outputs 0, 1, erasure.
    joint = ((5, 0, 5), (2, 2, 4), (2, 2, 4), (0, 5, 5))
    kernel = [(F(7, 10), F(3, 10)), (F(3, 10), F(7, 10)), (F(1, 2), F(1, 2))]
    for transpose in (False, True):
        pairs = [(joint[2*a+b] if not transpose else joint[2*b+a])
                 for a, b in product(range(2), repeat=2)]
        xy = [tuple(sum(pairs[2*a+b]) for b in range(2)) for a in range(2)]
        xz = [tuple(pairs[2*a][z] + pairs[2*a+1][z] for z in TRITS) for a in range(2)]
        assert multiply(xz, kernel) == xy
    print('Pauwels–Gisin–Renner Table 1: both marginal simulations exact')


if __name__ == '__main__':
    verify_base()
    verify_latent()
    verify_pgr()
