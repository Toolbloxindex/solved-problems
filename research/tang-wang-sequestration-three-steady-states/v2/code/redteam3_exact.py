"""Independent exact spot checks of the all-odd-order sequestration proof."""

import json
from fractions import Fraction as Q
from random import Random


def product_coefficient(left, right, degree):
    return sum(left[index] * right[degree - index] for index in range(degree + 1))


def concentration_series(edges, losses, base):
    """Solve coefficients in each original mass-action row at a nonunit anchor."""
    series = [[base[0], Q(1), Q(0), Q(0)]]
    for i, edge in enumerate(edges):
        current = series[i]
        following = [base[i + 1], Q(0), Q(0), Q(0)]
        for degree in (1, 2, 3):
            previous_flux = (edges[i - 1] * product_coefficient(series[i - 1], current, degree)
                             if i else 0)
            latter_terms = edge * product_coefficient(current, following, degree)
            following[degree] = -(losses[i] * current[degree] + previous_flux + latter_terms) / (
                edge * current[0])
        assert all(losses[i] * current[k]
                   + (edges[i - 1] * product_coefficient(series[i - 1], current, k) if i else 0)
                   + edge * product_coefficient(current, following, k) == 0 for k in (1, 2, 3))
        series.append(following)
    return series


def loss_coefficient(series, edges, losses, i, degree):
    linear = losses[i] * series[i][degree]
    if i == 0:
        return linear
    return linear + edges[i - 1] * product_coefficient(series[i - 1], series[i], degree)


def cone(a, b, v, j, strict):
    assert 0 <= a < 1 and 0 <= a - b < 1
    assert v - 2 * a * a + a >= 0
    if strict:
        assert v - 2 * a * a + a > 0
    if b >= 0:
        lower = min(j + b * (1 - a - b), (1 - a) * j + b * (v + 1 - 2 * a))
        assert lower >= 0
        if strict:
            assert lower > 0
    if b <= 0:
        assert min(j - b * (a + b), a * j - b * v) >= 0


def check_prefixes():
    rng = Random(260391)
    counts = {}
    exact_prefixes = 0
    for order in (3, 5, 7, 9, 12, 17, 21):
        tuned_count = 0
        for trial in range(72):
            scale = (1, 3, 10, 100)[trial % 4]

            def positive():
                return Q(rng.randrange(1, 12) * scale ** rng.randrange(3),
                         rng.randrange(1, 12) * scale ** rng.randrange(3))

            edges = [positive() for _ in range(order - 1)]
            losses = [positive() for _ in range(order)]
            base = [positive() for _ in range(order)]
            series = concentration_series(edges, losses, base)
            for i, coordinate in enumerate(series):
                sign = (-1) ** i
                ell, q, r = (sign * coordinate[k] * base[0] ** k / base[i] for k in (1, 2, 3))
                p, quadratic, cubic = (sign * loss_coefficient(series, edges, losses, i, k)
                                       * base[0] ** k for k in (1, 2, 3))
                assert ell > 0 and p > 0
                cone(sign * q / ell**2, sign * quadratic / (p * ell), r / ell**3,
                     cubic / (p * ell**2), strict=i > 0)
                exact_prefixes += 1

            quadratic_term = series[-1][2]
            if quadratic_term:
                flux_quadratic = edges[-1] * product_coefficient(*series[-2:], 2)
                tuned_loss = -flux_quadratic / quadratic_term
                if tuned_loss > 0:
                    losses[-1] = tuned_loss
                    assert loss_coefficient(series, edges, losses, order - 1, 2) == 0
                    assert (-1) ** (order - 1) * loss_coefficient(series, edges, losses, order - 1, 3) > 0
                    tuned_count += 1
        counts[order] = tuned_count
    return exact_prefixes, counts


def check_boundary_vertices():
    """Exercise both cone faces and the b=0 mixing cut at exact rational inputs."""
    tests = crossings = flat_crossings = 0
    nearly_one = 1 - Q(1, 1024)
    for a in map(Q, (0, Q(1, 4), Q(1, 2), Q(3, 4), nearly_one)):
        for delta in map(Q, (0, Q(1, 4), Q(1, 2), Q(3, 4), nearly_one, a)):
            b = a - delta
            for v in (2 * a**2 - a, 2 * a**2 - a + 1, 2 * a**2 - a + 64):
                if b >= 0:
                    minimum = max(-b * (1 - a - b), -b * (v + 1 - 2 * a) / (1 - a))
                else:
                    minimum = b * (a + b)
                    if a:
                        minimum = max(minimum, b * v / a)
                for j in (minimum, minimum + Q(1, 4096), minimum + 1):
                    cone(a, b, v, j, strict=False)
                    strict_positive_face = b >= 0 and min(
                        j + b * (1 - a - b), (1 - a) * j + b * (v + 1 - 2 * a)) > 0
                    for mu in (Q(1, 1024), Q(1, 4), Q(1, 2), Q(3, 4), nearly_one):
                        # Reconstruct unscaled data with ell=P=1 at each parity.
                        for sign in (-1, 1):
                            edge = mu / (1 - mu)
                            ell_next = 1 + 1 / edge
                            q_next = sign * a + sign * b / edge - sign * ell_next
                            r_next = v + j / edge - sign * q_next - a * ell_next
                            a_next = -sign * q_next / ell_next**2
                            v_next = r_next / ell_next**3
                            assert v_next - 2 * a_next**2 + a_next > 0
                            for weight in (Q(1, 1024), Q(1, 2), nearly_one):
                                add_loss = (1 / weight - 1) / ell_next
                                p_next = 1 + add_loss * ell_next
                                b_next = -sign * (sign * b + add_loss * q_next) / (p_next * ell_next)
                                j_next = (j + add_loss * r_next) / (p_next * ell_next**2)
                                cone(a_next, b_next, v_next, j_next,
                                     strict=strict_positive_face or b_next != 0)
                                tests += 1
                            if b > 0:
                                add_loss = -sign * b / q_next
                                assert add_loss > 0
                                assert sign * b + add_loss * q_next == 0
                                height = j + add_loss * r_next
                                assert height >= 0
                                if strict_positive_face:
                                    assert height > 0
                                flat_crossings += height == 0
                                crossings += 1
    return tests, crossings, flat_crossings


def chain_point(edges, losses, inflows, t):
    """Solve each prefix row directly as a linear equation for the next coordinate."""
    x = [Q(t)]
    for i, edge in enumerate(edges):
        previous = edges[i - 1] * x[i - 1] if i else 0
        x.append((inflows[i] / x[i] - losses[i] - previous) / edge)
    assert all(value > 0 for value in x)
    return x


def residual(edges, losses, inflows, gain, t):
    x = chain_point(edges, losses, inflows, t)
    return inflows[-1] + gain * t - (losses[-1] + edges[-1] * x[-2]) * x[-1]


def check_rate_fixtures():
    # Journal Example 1, entered from the full positive rate vector.
    edges = list(map(Q, (2, 1, 6, 7)))
    losses = list(map(Q, ('1.006', 5, '.006', '.006', '.006')))
    inflows = list(map(Q, ('3.006', 8, '7.006', '13.006', '1.006')))
    brackets = [('0.999', '1.001'), ('1.697', '1.699'), ('1.928', '1.929')]
    for i, (lower, upper) in enumerate(brackets):
        direction = (-1) ** i
        assert direction * residual(edges, losses, inflows, 6, Q(lower)) > 0
        assert direction * residual(edges, losses, inflows, 6, Q(upper)) < 0

    # Campaign probe's fixed-rate degeneracy control, n=3 and m=20.
    edges = list(map(Q, (2, 4)))
    losses = list(map(Q, ('1/10', 1, '1/10')))
    inflows = list(map(Q, ('21/10', 7, '2253/800')))
    gain = 20 * Q(1027, 16000)
    for root, double in ((Q(1), True), (Q(840, 47), False)):
        assert residual(edges, losses, inflows, gain, root) == 0
        x = chain_point(edges, losses, inflows, root)
        series = concentration_series(edges, losses, x)
        slope = gain - loss_coefficient(series, edges, losses, 2, 1)
        if double:
            assert slope == 0
            assert loss_coefficient(series, edges, losses, 2, 2) != 0
        else:
            assert slope < 0
    return len(brackets), 2


if __name__ == '__main__':
    prefixes, tuned = check_prefixes()
    mix, crossings, flat_crossings = check_boundary_vertices()
    brackets, fixed = check_rate_fixtures()
    print(json.dumps({'original_equation_prefixes': prefixes, 'positive_tuned_losses': tuned,
                      'rational_boundary_mixes': mix, 'exact_zero_crossings_of_b': crossings,
                      'zero_heights_on_weak_cone_boundary': flat_crossings,
                      'journal_example_1_root_brackets': brackets, 'degenerate_fixture_roots': fixed},
                     sort_keys=True))
