#!/usr/bin/env python3
"""Exact scalar and spin-chain checks for the spin-1/2 K-operator."""

import argparse
import json
from fractions import Fraction as Q
from time import process_time


def matrix_product(left, right):
    size = len(left)
    result = [[0] * size for _ in range(size)]
    for i, row in enumerate(left):
        for k, entry in enumerate(row):
            if entry:
                for j, other in enumerate(right[k]):
                    if other:
                        result[i][j] += entry * other
    return result


def product(*matrices):
    result = matrices[0]
    for matrix in matrices[1:]:
        result = matrix_product(result, matrix)
    return result


def difference(left, right):
    return max(abs(a - b) for row_a, row_b in zip(left, right) for a, b in zip(row_a, row_b))


def embed(matrix, sites, legs):
    """Place a binary tensor operator on the listed legs, most significant first."""
    size = 1 << sites
    shifts = [sites - 1 - leg for leg in legs]
    mask = sum(1 << shift for shift in shifts)
    scattered = [sum(((state >> (len(legs) - 1 - k)) & 1) << shift
                     for k, shift in enumerate(shifts)) for state in range(len(matrix))]
    result = [[0] * size for _ in range(size)]
    for col in range(size):
        local = scattered.index(col & mask)
        for row, bits in enumerate(scattered):
            result[(col & ~mask) | bits][col] = matrix[row][local]
    return result


def c(x):
    return x - 1 / x


def r(q, u):
    a, b, d = c(q * u), c(u), c(q)
    return [[a, 0, 0, 0], [0, b, d, 0], [0, d, b, 0], [0, 0, 0, a]]


def boundary(q, u, ep, em, kp, km):
    return [[u * ep + em / u, kp * c(u**2) / c(q)],
            [km * c(u**2) / c(q), u * em + ep / u]]


def dressed(q, u, boundary_parameters, weights, aux, extra=0):
    sites = len(weights) + 1 + extra
    result = embed(boundary(q, u, *boundary_parameters), sites, (aux,))
    for leg, weight in enumerate(weights):
        result = product(embed(r(q, u * weight), sites, (leg, aux)), result,
                         embed(r(q, u / weight), sites, (leg, aux)))
    return result


def singlet_block(matrix, quantum_dim):
    return [[(matrix[4*i+1][4*j+1] - matrix[4*i+1][4*j+2]
              - matrix[4*i+2][4*j+1] + matrix[4*i+2][4*j+2]) * Q(1, 2)
             for j in range(quantum_dim)] for i in range(quantum_dim)]


def quantum_determinant(q, u, params, weights, reverse=False):
    n = len(weights)
    shift1, shift2 = (u*q, u) if reverse else (u, u*q)
    matrix = product(dressed(q, shift1, params, weights, n, extra=1),
                     embed(r(q, q*u*u), n+2, (n, n+1)),
                     dressed(q, shift2, params, weights, n+1, extra=1))
    return singlet_block(matrix, 1 << n)


def gamma_minus(q, u, ep, em, kp, km):
    return c(u**2) * (ep**2 + em**2 + ep*em*((u*q)**2 + (u*q)**-2)
                       - kp*km*(c((u*q)**2) / c(q))**2)


def reflection_error(q, u, v, params, weights):
    n = len(weights)
    ru = embed(r(q, u/v), n+2, (n, n+1))
    rv = embed(r(q, u*v), n+2, (n, n+1))
    ku = dressed(q, u, params, weights, n, extra=1)
    kv = dressed(q, v, params, weights, n+1, extra=1)
    return difference(product(ru, ku, rv, kv), product(kv, rv, ku, ru))


def evaluated_coaction(q, weight, current, previous, kp, km):
    old_size = len(previous)
    a, b = (kp / weight, km * weight) if current == 0 else (kp * weight, km / weight)
    diag = (q, 1/q) if current == 0 else (1/q, q)
    result = [[0] * (2 * old_size) for _ in range(2 * old_size)]
    for i, row in enumerate(previous):
        for j, entry in enumerate(row):
            for k, factor in enumerate(diag):
                result[2*i+k][2*j+k] = entry * factor
        result[2*i][2*i+1] = a
        result[2*i+1][2*i] = b
    return result


def intertwiner_error(q, u, params, weights):
    ep, em, kp, km = params
    ku = dressed(q, u, params, weights, len(weights))
    errors = []
    for current, value in enumerate((ep, em)):
        previous = [[value]]
        for weight in weights:
            # TT (4.41) uses the reciprocal of the evaluated coaction's weight.
            previous = evaluated_coaction(q, 1/weight, current, previous, kp, km)
        source = evaluated_coaction(q, 1/u, current, previous, kp, km)
        target = evaluated_coaction(q, u, current, previous, kp, km)
        errors.append(difference(product(ku, source), product(target, ku)))
    return errors


def scalar_matrix(value, size):
    return [[value if i == j else 0 for j in range(size)] for i in range(size)]


def determinant_dressing_factor(q, u, weight):
    return c(u*weight) * c(u*weight*q*q) * c(u/weight) * c(u/weight*q*q)


def coefficient_product(left, right, order):
    return [sum(left[k]*right[n-k] for k in range(n+1)) for n in range(order+1)]


def exp_series(logarithm):
    coeff = [Q(1)]
    for n in range(1, len(logarithm)):
        coeff.append(sum(k * logarithm[k] * coeff[n-k] for k in range(1, n+1)) / n)
    return coeff


def scalar_coaction_residual(q, weight, order):
    """Clear the dressing denominators in the determinant test of SIGMA (6.4)."""
    # h(u) = (1+q^-2*x^2)*exp(logarithm), with x = u^-2. The prefactor
    # and its shift cancel the two denominators in the determinant ratio.
    logarithm = [Q(0)] + [(q**(2*k)+q**(-2*k)) * (weight**(2*k)+weight**(-2*k))
                           / (k*(1+q**(2*k))) for k in range(1, order+1)]
    h_product = exp_series([coeff*(1+q**(-2*k)) for k, coeff in enumerate(logarithm)])
    for a in (weight**2, weight**-2, q**-4*weight**2, q**-4*weight**-2):
        h_product = coefficient_product(h_product, [1, -a] + [0]*(order-1), order)
    h_product[0] -= 1
    return h_product


def scalar_series(order):
    """Return normalized F(x), nu(x)/nu(0), residual at the brief's q=2 point."""
    q = Q(2)
    ep, em, kp, km = Q(1), Q(1, 3), Q(1, 2), Q(1, 5)
    # Eq. (2.90): divide x^2 times the bracket of (2.89) by q^2-q^-2*x^2.
    a = kp*km / c(q)**2
    numerator = [-a*q**4, ep*em*q**2, ep**2+em**2+2*a, ep*em/q**2, -a/q**4]
    determinant = []
    for n in range(order+1):
        coeff = numerator[n] if n < len(numerator) else 0
        if n >= 2:
            coeff += determinant[n-2] / q**2
        determinant.append(coeff / q**2)
    r_log = [Q(0)] + [(q**(2*k)+q**(-2*k)) / (1+q**(2*k)) / (k*q**(2*k))
                       for k in range(1, order+1)]
    normalized = coefficient_product([term / determinant[0] for term in determinant],
                                     exp_series(r_log), order)
    # Independent formulations of Eq. (3.5): convolution and log-linearization.
    shift = [q**(-2*k) for k in range(order+1)]
    inv_f = [Q(1)]
    for n in range(1, order+1):
        inv_f.append(-sum(normalized[k] * inv_f[n-k] for k in range(1, n+1)))
    nu = [Q(1)]
    log_nu = [Q(0)]
    for n in range(1, order+1):
        cross_terms = sum(shift[k]*nu[k]*nu[n-k] for k in range(1, n))
        nu.append((inv_f[n]-cross_terms)/(1+shift[n]))
        derivative = sum(k*normalized[k]*inv_f[n-k] for k in range(1, n+1))
        log_nu.append(-derivative/(n*(1+shift[n])))
    assert exp_series(log_nu) == nu
    check = coefficient_product(normalized, [n*s for n, s in zip(nu, shift)], order)
    residual = coefficient_product(check, nu, order)
    residual[0] -= 1
    assert residual == [0] * (order+1)
    return normalized, nu, residual


def exact_checks(max_sites, samples):
    q = Q(2)
    params = Q(1), Q(1, 3), Q(1, 2), Q(1, 5)
    weights = (Q(5, 4), Q(7, 5), Q(11, 6), Q(13, 7), Q(19, 9), Q(23, 10))
    points = [(Q(13+2*k, 9+k), Q(19+2*k, 11+k)) for k in range(samples)]
    rows = []
    for n in range(max_sites+1):
        start = process_time()
        for u, v in points:
            sites = weights[:n]
            assert reflection_error(q, u, v, params, sites) == 0
            assert intertwiner_error(q, u, params, sites) == [0, 0]
            gamma = gamma_minus(q, u, *params)
            for weight in sites:
                gamma *= determinant_dressing_factor(q, u, weight)
            expected = scalar_matrix(gamma, 1 << n)
            assert quantum_determinant(q, u, params, sites) == expected
            assert quantum_determinant(q, u, params, sites, reverse=True) == expected
        rows.append({"sites": n, "quantum_dim": 1 << n, "samples": samples,
                     "cpu_seconds": process_time() - start, "exact_residual": "0"})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sites", type=int, choices=range(7), default=2)
    parser.add_argument("--samples", type=int, default=3)
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    q, u, v = 1.23+0.19j, 1.08+0.12j, 0.83-0.18j
    params = 0.72+0.13j, 0.31-0.17j, 0.35+0.14j, 0.71-0.19j
    complex_re = reflection_error(q, u, v, params, ())
    complex_det = quantum_determinant(q, u, params, ())[0][0]/gamma_minus(q, u, *params)
    assert complex_re < 1e-12 and abs(complex_det - 1) < 1e-12
    print(json.dumps({"complex_inputs_q_u_v_ep_em_kp_km": [str(x) for x in (q, u, v, *params)],
                      "reflection_max_abs": complex_re,
                      "determinant_ratio": [complex_det.real, complex_det.imag],
                      "determinant_ratio_error": abs(complex_det-1)}), flush=True)
    for row in exact_checks(args.max_sites, args.samples):
        print(json.dumps(row), flush=True)
    for weight in (Q(5, 4), Q(7, 5)):
        residual = scalar_coaction_residual(Q(2), weight, 12)
        assert residual == [0] * 13
        print(json.dumps({"scalar_coaction_weight": str(weight), "series_order_in_u_minus_2": 12,
                          "residual_coefficients": list(map(str, residual))}), flush=True)
    for order in (6, 12, 24, 48, 96):
        start = process_time()
        normalized, nu, residual = scalar_series(order)
        elapsed = process_time()-start
        if order == 6:
            # A first-order countercheck of the stage brief's numerical series.
            brief_residual = normalized[1] + (1+Q(1, 4))*Q(3, 2)
            assert brief_residual == Q(17, 80)
            print(json.dumps({"brief_nu1": "3/2", "brief_first_exact_residual": str(brief_residual)}), flush=True)
        print(json.dumps({"series_order_in_u_minus_2": order, "cpu_seconds": elapsed,
                          "last_numerator_bits": nu[-1].numerator.bit_length(),
                          "last_denominator_bits": nu[-1].denominator.bit_length(),
                          "exact_residual": all(x == 0 for x in residual),
                          **({"F_over_F0": list(map(str, normalized)), "nu_over_nu0": list(map(str, nu)),
                              "residual_coefficients": list(map(str, residual))} if order == 6 else {})}), flush=True)


if __name__ == "__main__":
    main()
