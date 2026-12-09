"""Check the transfer identities and the inflection sign using exact arithmetic."""

import json
from fractions import Fraction
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from order_five_jets import Laurent, monomial, terminal_jet


def symbolic_identities():
    a, b, v, j, mu = (monomial(i) for i in range(5))
    one = Laurent(1)
    two = Laurent(2)
    delta = a - b
    m = mu * a + (one - mu) * b
    a_next = mu * (one - m)
    v_next = mu * mu * (mu * v + (one - mu) * j + one - m - a)
    b_provisional = -(mu * b)
    j_provisional = mu * mu * j
    t = v - two * a * a + a
    e0 = j + b * (one - a - b)
    e1 = (one - a) * j + b * (v + one - two * a)
    f0 = j - b * (a + b)
    f1 = a * j - b * v
    transfer_remainder = (one - a + (one - two * mu) * delta + two * mu * mu * delta * delta
                          + mu * (j - two * b * b + b))
    bound_for_positive_b = ((one - a) * (one - mu * delta) + (one - mu) * delta
                            + mu * (two * mu - one) * delta * delta)
    bound_for_negative_b = ((one - mu * delta) * (one - (two * mu - one) * delta)
                            + a * (mu - one + mu * delta))
    c_times_mu = one - mu + mu * mu * a + mu * (two - mu) * b
    j_minus_b_c_times_mu = mu * j - b * c_times_mu
    identities = (
        (a_next - b_provisional, mu * (one - mu * delta)),
        (v_next - two * a_next * a_next + a_next,
         mu * mu * mu * t + mu * (one - mu) * transfer_remainder),
        (transfer_remainder - mu * e0, bound_for_positive_b),
        (transfer_remainder - mu * f0, bound_for_negative_b),
        (j_provisional - b_provisional * (a_next + b_provisional),
         mu * mu * (e0 + b * (one - mu) * delta)),
        (a_next * j_provisional - b_provisional * v_next,
         mu * mu * mu * ((one - mu) * e0 + mu * e1)),
        (j_provisional + b_provisional * (one - a_next - b_provisional),
         mu * j_minus_b_c_times_mu),
        ((one - a_next) * j_provisional + b_provisional * (v_next + one - two * a_next),
         mu * mu * mu * mu * f1 + mu * (one - mu) * j_minus_b_c_times_mu),
    )
    for number, (left, right) in enumerate(identities, 1):
        assert left.terms == right.terms, (number, (left - right).terms)
    return len(identities)


def exact_checks():
    rng = Random(3495286)
    counts = {}
    for n in (3, 5, 7, 9, 12, 17):
        inflections = 0
        for _ in range(120):
            positive = lambda: Fraction(rng.randint(1, 25), rng.randint(1, 25))
            edges = [positive() for _ in range(n - 1)]
            losses = [positive() for _ in range(n)]
            z = (Fraction(1), Fraction(0), Fraction(0))
            k = (Fraction(0),) * 3
            for i, d in enumerate(losses):
                k = tuple(x + d * y for x, y in zip(k, z))
                linear, quadratic, cubic = z
                p, q, r = k
                sigma = (-1) ** i
                a = sigma * quadratic / linear**2
                b = sigma * q / (p * linear)
                v = cubic / linear**3
                j = r / (p * linear**2)
                assert 0 <= a < 1 and 0 <= a - b < 1
                t = v - 2 * a**2 + a
                assert t >= 0 and (t > 0 or i == 0)
                if b >= 0:
                    e0 = j + b * (1 - a - b)
                    e1 = (1 - a) * j + b * (v + 1 - 2 * a)
                    assert min(e0, e1) >= 0 and (min(e0, e1) > 0 or i == 0)
                if b <= 0:
                    assert j - b * (a + b) >= 0 and a * j - b * v >= 0
                if i == n - 1:
                    break
                edge = edges[i]
                next_linear = linear + p / edge
                next_quadratic = quadratic + q / edge - sigma * linear * next_linear
                next_cubic = cubic + r / edge - sigma * (linear * next_quadratic + quadratic * next_linear)
                z = next_linear, next_quadratic, next_cubic
                k_prefix = k
            direct = terminal_jet(edges, [1 / x for x in edges], losses, Fraction(0), Fraction(1))
            assert direct == tuple((-1) ** (n - 1) * x for x in k)
            if z[1] and -k_prefix[1] / z[1] > 0:
                losses[-1] = -k_prefix[1] / z[1]
                _, q, r = terminal_jet(edges, [1 / x for x in edges], losses, Fraction(0), Fraction(1))
                assert q == 0 and (-1) ** (n - 1) * r > 0
                inflections += 1
        counts[n] = inflections
    return counts


if __name__ == "__main__":
    print(json.dumps({"polynomial_identities": symbolic_identities(),
                      "rational_cases_per_order": 120,
                      "positive_outflow_inflections_by_order": exact_checks()}, separators=(",", ":")))
