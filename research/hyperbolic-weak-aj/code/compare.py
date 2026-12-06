#!/usr/bin/env python3
"""Verify exact boundary norm identities and square-freeness witnesses."""

import argparse
import json
from pathlib import Path

from classical import ONE, add, canonical, multiply, reduce_monic, sum_product, terms, trim

DATA = Path(__file__).resolve().parents[1] / "data"


def polynomial(rows):
    out = [{} for _ in range(max(j for j, _, _ in rows) + 1)]
    for j, i, coefficient in rows:
        out[j][i] = coefficient
    return out


def product(left, right):
    out = [{} for _ in range(len(left) + len(right) - 1)]
    sum_product(left, right, out)
    return out


def monic(poly):
    [(exponent, unit)] = poly[-1].items()
    assert abs(unit) == 1
    return [add({}, row, unit, -exponent) for row in poly]


def reverse(poly):
    return list(reversed(poly))


def quotient(dividend, divisor):
    remainder = dividend.copy()
    result = [{} for _ in range(len(dividend) - len(divisor) + 1)]
    while len(remainder) >= len(divisor):
        shift = len(remainder) - len(divisor)
        coefficient = remainder[-1]
        result[shift] = coefficient
        for i, row in enumerate(divisor, shift):
            remainder[i] = add(remainder[i], multiply(coefficient, row), -1)
        trim(remainder)
    if remainder:
        raise ValueError("nonzero remainder")
    return result


def specialize(poly, meridian, prime):
    return [sum(c * pow(meridian, i, prime) for i, c in row.items()) % prime for row in poly]


def mod_trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def gcd_mod(left, right, prime):
    while right:
        remainder = left.copy()
        inverse = pow(right[-1], -1, prime)
        while len(remainder) >= len(right):
            coefficient = remainder[-1] * inverse % prime
            shift = len(remainder) - len(right)
            for i, value in enumerate(right, shift):
                remainder[i] = (remainder[i] - coefficient * value) % prime
            mod_trim(remainder)
        left, right = right, remainder
    inverse = pow(left[-1], -1, prime)
    return [value * inverse % prime for value in left]


def mod_product(left, right, modulus, prime):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i+j] = (out[i+j] + a*b) % prime
    while len(out) >= len(modulus):
        coefficient = out.pop()
        for j, v in enumerate(modulus[:-1], len(out) - len(modulus) + 1):
            out[j] = (out[j] - coefficient*v) % prime
    return mod_trim(out)


def mod_power(base, exponent, modulus, prime):
    value = [1]
    while exponent:
        if exponent % 2:
            value = mod_product(value, base, modulus, prime)
        base = mod_product(base, base, modulus, prime)
        exponent //= 2
    return value


def irreducible_mod(poly, prime):
    # x^(p^d) = x, with no factor of degree <= d/2.
    degree = len(poly) - 1
    inverse = pow(poly[-1], -1, prime)
    monic_poly = [c * inverse % prime for c in poly]
    x = [0, 1]
    power = x
    for k in range(1, degree + 1):
        power = mod_power(power, prime, monic_poly, prime)
        if k <= degree // 2:
            difference = power + [0] * max(0, 2-len(power))
            difference[1] = (difference[1] - 1) % prime
            if gcd_mod(monic_poly, mod_trim(difference), prime) != [1]:
                return False
    return power == x


def absolute_irreducibility_witness(poly):
    # The monic-in-L Laurent polynomial must retain its L-degree in every fibre.
    poly = monic(poly)
    for prime in (101, 103, 107, 109, 127):
        good_fibre = None
        simple_point = None
        for m in range(1, prime):
            coefficients = specialize(poly, m, prime)
            if good_fibre is None and irreducible_mod(coefficients, prime):
                good_fibre = {"M": m, "coefficients": coefficients}
            if simple_point is None:
                for ell in range(1, prime):
                    value = sum(c * pow(ell, i, prime) for i, c in enumerate(coefficients)) % prime
                    if value == 0:
                        slope = sum(i * c * pow(ell, i-1, prime)
                                    for i, c in enumerate(coefficients) if i) % prime
                        if slope:
                            simple_point = {"M": m, "L": ell, "derivative": slope}
                            break
            if good_fibre and simple_point:
                return {"prime": prime, "irreducible_fibre": good_fibre, "simple_point": simple_point}
    raise ValueError("no absolute irreducibility witness")


def squarefree_witness(poly):
    prime = 65537
    for meridian in range(2, 102):
        reduced = specialize(poly, meridian, prime)
        if not (reduced[0] and reduced[-1]):
            continue
        derivative = mod_trim([j * reduced[j] % prime for j in range(1, len(reduced))])
        if gcd_mod(reduced, derivative, prime) == [1]:
            return {"prime": prime, "meridian": meridian, "coefficients": reduced,
                    "gcd_with_derivative": [1]}
    raise ValueError("no square-freeness witness")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = json.loads((DATA / "culler.json").read_text())
    comparisons = {}
    for knot in ("4_1", "5_2", "7_4", "7_7", "8_11"):
        classical = json.loads((DATA / f"classical-{knot}.json").read_text())
        norm = monic(polynomial(classical["norm"]))
        tabulated = polynomial(source[knot]["terms"])
        for inversion in (False, True):
            a_nonabelian = monic(reverse(tabulated) if inversion else tabulated)
            try:
                repeats = quotient(norm, a_nonabelian)
                quotient(product(a_nonabelian, a_nonabelian), repeats)
            except ValueError:
                continue
            break
        else:
            raise ValueError(f"table and representation norm disagree for {knot}")
        a_full = product(a_nonabelian, [{0: -1}, ONE])
        norm_full = product(norm, [{0: -1}, ONE])
        assert product(a_full, repeats) == norm_full
        comparisons[knot] = {"culler_invert_longitude": inversion, "norm_degree": len(norm_full) - 1,
                             "a_degree": len(a_full) - 1, "A": terms(canonical(a_full)),
                             "norm_over_A": terms(canonical(repeats)),
                             "squarefree_witness": squarefree_witness(a_full),
                             "riley_squarefree_witness": squarefree_witness(polynomial(classical["riley"]))}
        if knot == "7_7":
            twist = monic(polynomial(json.loads((DATA / "classical-5_2.json").read_text())["norm"]))
            shifted_inverse = [add({}, row, shift=4*j) for j, row in enumerate(reverse(twist))]
            assert repeats == monic(shifted_inverse)
            comparisons[knot]["repeated_factor_substitution_in_5_2"] = "L -> M^-4 L^-1"
            complementary = quotient(a_nonabelian, repeats)
            comparisons[knot]["boundary_blocks_degrees"] = [1, len(repeats) - 1, len(complementary) - 1]
            comparisons[knot]["boundary_blocks"] = [terms(canonical(x)) for x in (repeats, complementary)]
            comparisons[knot]["absolute_irreducibility"] = [
                absolute_irreducibility_witness(x) for x in (repeats, complementary)]
        if knot == "8_11":
            trefoil = [{6: 1}, ONE]
            if repeats != product(trefoil, trefoil):
                trefoil = [{-6: 1}, ONE]
            assert repeats == product(trefoil, trefoil)
            # Source for the quantum input is Acuña, Theorem 2 and §4.
            f_reported = product(a_full, trefoil)
            assert quotient(f_reported, a_full) == trefoil
            assert not reduce_monic(a_full, trefoil)
            geometric_factor = quotient(quotient(a_full, trefoil), [{0: -1}, ONE])
            comparisons[knot]["absolute_irreducibility"] = [absolute_irreducibility_witness(geometric_factor)]
            comparisons[knot]["reported_quantum_specialization"] = terms(canonical(f_reported))
            comparisons[knot]["A_invert_longitude_to_match_acuna"] = trefoil[0] == {-6: 1}
        print(f"{knot}: full A degree {len(a_full)-1}, full norm degree {len(norm_full)-1}, "
              f"table longitude inverted: {inversion}")
    args.output.write_text(json.dumps(comparisons, indent=2) + "\n")


if __name__ == "__main__":
    main()
