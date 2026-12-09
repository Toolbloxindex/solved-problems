"""Ewald multiplier scout; Python standard library only."""

import argparse
from collections import Counter
import json
import math
import platform
import time


# Positive nodes and corresponding weights of the 16-point Gauss rule.
GAUSS = (
    (0.09501250983763744, 0.18945061045506850),
    (0.28160355077925891, 0.18260341504492359),
    (0.45801677765722739, 0.16915651939500254),
    (0.61787624440264375, 0.14959598881657673),
    (0.75540440835500303, 0.12462897125553387),
    (0.86563120238783174, 0.09515851168249278),
    (0.94457502307323258, 0.06225352393864789),
    (0.98940093499164993, 0.02715245941175409),
)


def integrate(f, bounds):
    def panel(left, right):
        center = (left + right) / 2
        scale = (right - left) / 2
        return scale * math.fsum(
            w * (f(center - scale * x) + f(center + scale * x)) for x, w in GAUSS
        )

    return math.fsum(panel(lo, hi) for lo, hi in zip(bounds, bounds[1:]))


def multiplicities(dimension, cutoff):
    counts = Counter({0: 1})
    for _ in range(dimension):
        next_counts = Counter()
        for square, count in counts.items():
            for n in range(-cutoff, cutoff + 1):
                next_counts[square + n * n] += count
        counts = next_counts
    return counts


def direct(t, theta, order, cutoff=9):
    phase = math.sin if order == 1 else math.cos
    constant = 1 if order == 0 else 0
    return constant + 2 * math.fsum(
        n**order * math.exp(-t * n * n) * phase(n * theta)
        for n in range(1, cutoff + 1)
    )


def multiplier(d, x, y, kind, aliases=2, subdivisions=1):
    """Frequencies (x,y,0,...,0), in radians in [-pi,pi]."""
    passive = multiplicities(d - 2, aliases)
    aliases_x = [x + math.tau * k for k in range(-aliases, aliases + 1)]
    aliases_y = [y + math.tau * k for k in range(-aliases, aliases + 1)]
    small_terms = []
    for u in aliases_x:
        for v in aliases_y:
            numerator = u * v if kind == "off" else u * u - v * v
            if numerator:
                for s, count in passive.items():
                    r2 = u * u + v * v + math.tau**2 * s
                    small_terms.append(-count * numerator / r2 * math.exp(-r2 / 4))

    def integrand(t):
        if kind == "off":
            active = -direct(t, x, 1) * direct(t, y, 1)
        else:
            active = direct(t, x, 2) * direct(t, y, 0)
            active -= direct(t, x, 0) * direct(t, y, 2)
        return (t / math.pi)**(d / 2) * active * direct(t, 0, 0)**(d - 2)

    bounds = [1, 2, 4, 8, 16, 32, 64]
    panels = [
        lo + (hi - lo) * j / subdivisions
        for lo, hi in zip(bounds, bounds[1:])
        for j in range(subdivisions)
    ]
    return math.fsum(small_terms) + integrate(integrand, panels + [64])


def half_period_norm(d):
    """Independent quadrature of the positive formula in Theorem 1."""
    def integrand(t):
        if t < 2:
            q = math.fsum(math.exp(-math.pi**2 * k*k/t) for k in range(-9, 10))
            dq = math.fsum(
                math.pi**2 * k*k/t**2 * math.exp(-math.pi**2 * k*k/t)
                for k in range(-9, 10)
            )
            shifted = math.fsum(
                math.exp(-math.pi**2 * (k + 0.5)**2/t) for k in range(-9, 10)
            )
            return d * q**(d - 1) * dq * (1 - shifted / q)
        q = direct(t, 0, 0)
        dq = -direct(t, 0, 2)
        difference = 4 * math.fsum(math.exp(-t * k*k) for k in range(1, 10, 2))
        return d * (t / math.pi)**(d / 2) * q**(d - 2) * (dq + q / (2*t)) * difference

    return 1 + integrate(integrand, [0, 0.25, 0.5, 1, 2, 4, 8, 16, 32, 64])


def planar_half_period():
    # Summing the n1 coordinate first by the partial fraction for coth.
    return math.pi / 3 - 2 * math.pi * math.fsum(
        (-1)**n / math.sinh(math.pi * n)**2 for n in range(1, 32)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, default=128)
    parser.add_argument("--max-d", type=int, default=5)
    args = parser.parse_args()
    if args.grid < 2 or not 2 <= args.max_d <= 20:
        parser.error("require --grid >= 2 and 2 <= --max-d <= 20")
    output = {"python": platform.python_version(), "grid": args.grid, "dimensions": []}
    output["continuous"] = {"upper": "2|xy| <= x^2+y^2 <= |xi|^2", "ray_value": -0.5}
    output["brief_samples_d2"] = [
        {
            "theta": x,
            "brief": expected,
            "ewald": multiplier(2, x, x, "off", subdivisions=2),
        }
        for x, expected in ((0.1, -0.4991), (0.5, -0.4744), (1.0, -0.4010))
    ]
    output["planar_coth_series"] = planar_half_period()
    for d in range(2, args.max_d + 1):
        start = time.process_time()
        grid = [math.pi * j / args.grid for j in range(1, args.grid + 1)]
        grid += [1e-1, 1e-2, 1e-3, 1e-4]
        values = [(x, multiplier(d, x, x, "off")) for x in grid]
        x, m = max(values, key=lambda pair: abs(pair[1]))
        elapsed = time.process_time() - start
        difference = multiplier(d, 0, math.pi, "difference", subdivisions=2)
        alternate = half_period_norm(d)
        if abs(difference - alternate) >= 1e-11 * max(1, abs(difference)):
            raise ArithmeticError(f"The two diagonal formulas disagree in dimension {d}")
        output["dimensions"].append({
            "d": d,
            "off_diagonal_sampled_abs_max": abs(m),
            "off_diagonal_sampled_argmax_rad": x,
            "off_diagonal_quarter_period": multiplier(d, math.pi/2, math.pi/2, "off", subdivisions=2),
            "off_diagonal_near_origin": [{"theta": x, "multiplier": v} for x, v in values[-4:]],
            "off_diagonal_eval_count": len(grid),
            "off_diagonal_scan_cpu_seconds": elapsed,
            "diagonal_difference_ewald": difference,
            "diagonal_difference_positive_formula": alternate,
        })
    if abs(output["dimensions"][0]["diagonal_difference_ewald"] - planar_half_period()) >= 1e-13:
        raise ArithmeticError("The planar norm disagrees with the coth series")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
