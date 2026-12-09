"""Ewald replay using Decimal and analytic integration on both sides of t=1."""

import argparse
from decimal import Decimal as D, localcontext
import json
import platform
import time

from probe import multiplicities


PI = D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058")


def phase(x, sine):
    period = 2 * PI
    x %= period
    if x > PI:
        x -= period
    if x < -PI:
        x += period
    term = x if sine else D(1)
    result = term
    power = 1 if sine else 0
    while term:
        term *= -x*x / ((power + 1) * (power + 2))
        updated = result + term
        if updated == result:
            break
        result = updated
        power += 2
    return result


def mellin_tail(d, square):
    """Integral of t**(d/2) exp(-square*t) from 1 to infinity."""
    z = D(square)
    exp = (-z).exp()
    if d % 2:
        # erf(sqrt(z)) power series before multiplication by 2/sqrt(pi).
        # Extra working digits guard cancellation in 1-erf for large z.
        term = z.sqrt()
        total = term
        k = 0
        while term:
            k += 1
            term *= -z / k
            updated = total + term / (2*k + 1)
            if updated == total:
                break
            total = updated
        gamma = PI.sqrt() - 2*total
        a = D("0.5")
    else:
        gamma = exp
        a = D(1)
    while a < D(d)/2 + 1:
        power = z**int(a) * (z.sqrt() if d % 2 else 1)
        gamma = a*gamma + power*exp
        a += 1
    return gamma / (z**int(a) * (z.sqrt() if d % 2 else 1))


def evaluate(d, x, y, kind, squared_radius, aliases):
    limit = int(D(squared_radius).sqrt())
    counts = multiplicities(d - 2, limit)
    direct_weights = [D(0)] + [mellin_tail(d, z) for z in range(1, squared_radius + 1)]
    cos_or_sin_x = [phase(n*x, kind == "off") for n in range(limit + 1)]
    cos_or_sin_y = [phase(n*y, kind == "off") for n in range(limit + 1)]
    direct_sum = D(0)
    for n in range(limit + 1):
        for m in range(limit + 1):
            if kind == "off":
                coefficient = -4*n*m
            else:
                coefficient = (n*n - m*m) * (2 if n else 1) * (2 if m else 1)
            if coefficient and n*n + m*m <= squared_radius:
                base = n*n + m*m
                tails = sum(count*direct_weights[base + s]
                            for s, count in counts.items() if base + s <= squared_radius)
                direct_sum += coefficient*cos_or_sin_x[n]*cos_or_sin_y[m]*tails

    dual_sum = D(0)
    period = 2*PI
    shifted_x = [x + period*k for k in range(-aliases, aliases + 1)]
    shifted_y = [y + period*k for k in range(-aliases, aliases + 1)]
    dual_counts = multiplicities(d - 2, aliases)
    for u in shifted_x:
        for v in shifted_y:
            numerator = u*v if kind == "off" else u*u - v*v
            if numerator:
                for s, count in dual_counts.items():
                    r2 = u*u + v*v + period*period*s
                    dual_sum -= count*numerator/r2*(-r2/4).exp()
    scale = PI**(d//2) * (PI.sqrt() if d % 2 else 1)
    return dual_sum + direct_sum/scale


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-d", type=int, default=5, choices=range(2, 6))
    args = parser.parse_args()
    output = {"python": platform.python_version(), "working_decimal_digits": 110,
              "squared_radii": [81, 100], "dual_cutoffs": [3, 4], "evaluations": []}
    with localcontext() as ctx:
        ctx.prec = output["working_decimal_digits"]
        for d in range(2, args.max_d + 1):
            cases = [("0.1", "off"), ("0.0001", "off"), ("pi", "difference")]
            if d == 2:
                cases.extend([("0.5", "off"), ("1.0", "off")])
            for description, kind in cases:
                start = time.process_time()
                y = +PI if description == "pi" else D(description)
                x = D(0) if kind == "difference" else y
                a = evaluate(d, x, y, kind, 81, 3)
                b = evaluate(d, x, y, kind, 100, 4)
                if abs(a - b) >= D("1e-27"):
                    raise ArithmeticError(f"Ewald cutoff stability failed for {d}, {description}")
                output["evaluations"].append({
                    "dimension": d, "kind": kind, "theta_radians": description,
                    "value": format(b, ".30f"), "cutoff_delta": format(abs(a - b), ".3E"),
                    "cpu_seconds": time.process_time() - start,
                })
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
