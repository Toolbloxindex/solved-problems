"""Independent exact checks for the sign and floor boundaries in RESULT-1.md."""

from collections import defaultdict
from fractions import Fraction
from math import lcm


GRID = 10**32
LIMIT = 5000
RADIUS = Fraction(202, 203)


def atan_bounds(x):
    lower = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(24))
    return lower, lower + x**49 / 49


def scalar_bounds():
    # -log(202/203) = 2 atanh(1/405), and arg(z) = 2 atan(1/10).
    x = Fraction(1, 405)
    alpha_lower = 2 * sum(x**j / j for j in range(1, 20, 2))
    alpha_upper = alpha_lower + 2*x**21 / (21*(1-x*x))
    beta_lower, beta_upper = atan_bounds(Fraction(1, 10))
    a0, a1 = atan_bounds(Fraction(1, 5))
    b0, b1 = atan_bounds(Fraction(1, 239))
    # Machin's identity follows from the tangent addition formula with
    # 4 atan(1/5) - atan(1/239) in (0, pi/2).
    pi_lower, pi_upper = 16*a0-4*b1, 16*a1-4*b0
    return ((alpha_lower, alpha_upper), (2*beta_lower, 2*beta_upper),
            (pi_lower*pi_lower/6, pi_upper*pi_upper/6))


def primes_up_to(limit):
    flags = [True] * (limit+1)
    for candidate in range(2, limit+1):
        if flags[candidate]:
            yield candidate
            for multiple in range(candidate*candidate, limit+1, candidate):
                flags[multiple] = False


def weighted_power_sums():
    # 1+g(j) = product of (1-p) over the distinct primes dividing j.
    weights = [1] * (LIMIT+1)
    for prime in primes_up_to(LIMIT):
        for multiple in range(prime, LIMIT+1, prime):
            weights[multiple] *= 1-prime

    powers = [(GRID, GRID, 0)]
    for _ in range(2*LIMIT):
        radial, real, imag = powers[-1]
        powers.append((202*radial//203, (198*real-40*imag)//203,
                       (40*real+198*imag)//203))

    # Per step, the radial rounding error and the modulus of the complex
    # rounding error are each at most 2 grid units. Contraction gives at most
    # 406 units in each component and 3*406 in 2*w**j - w**(2*j).
    # Since |g(j)| <= j+1 <= 2*j, weighting by g(j)/j**2 magnifies this
    # error by at most 2. One more grid unit covers the final floor per term.
    totals = [0, 0, 0]
    for j in range(1, LIMIT+1):
        signed_weight = weights[j]-1
        for axis in range(3):
            component = 2*powers[j][axis] - powers[2*j][axis]
            totals[axis] += signed_weight*component // (j*j)
    error = LIMIT*(2*3*406+1)
    return [(Fraction(value-error, GRID), Fraction(value+error, GRID))
            for value in totals]


def product(left, right):
    endpoints = [a*b for a in left for b in right]
    return min(endpoints), max(endpoints)


def certify_limit():
    assert 198**2 + 40**2 == 202**2
    (a0, a1), (b0, b1), (s0, s1) = scalar_bounds()
    rsum, real, imag = weighted_power_sums()
    norm_low, norm_high = a0*a0+b0*b0, a1*a1+b1*b1
    contributions = [
        product((-s1-rsum[1], -s0-rsum[0]), (1/a1, 1/a0)),
        product((s0+real[0], s1+real[1]), (a0/norm_high, a1/norm_low)),
        product((-imag[1], -imag[0]), (b0/norm_high, b1/norm_low)),
    ]
    # In the omitted sum, |g(j)|/j**2 <= 2/j and the analytic
    # factor |2*T_j(1)-T_j(2)| is at most 6*r**j/alpha.
    tail = 12*RADIUS**(LIMIT+1)/(a0*(LIMIT+1)*(1-RADIUS))
    lower = sum(interval[0] for interval in contributions) - tail
    upper = sum(interval[1] for interval in contributions) + tail
    assert Fraction(69045218, 10**8) < lower <= upper < Fraction(69045220, 10**8)
    print("Independent rational enclosure: (0.69045218, 0.69045220)")


def floor_boundaries(k):
    n = 2**k
    mu = [1] * (n+1)
    for prime in primes_up_to(n):
        for multiple in range(prime, n+1, prime):
            mu[multiple] *= -1
        for multiple in range(prime*prime, n+1, prime*prime):
            mu[multiple] = 0

    # The indicator B(mx) turns on at odd multiples of 1/(2m) and off
    # at even multiples. Aggregate all simultaneous jumps before testing.
    denominator = lcm(*range(1, n+1))
    scale = 4*k*n
    split = Fraction(1, 2*n)
    half = Fraction(1, 2)
    step_changes = defaultdict(int, {0: 0, split: 0, half: 0, 1: 0})
    weighted_changes = defaultdict(int)
    for m in range(1, 4*n+1):
        weight = denominator + (m == 1)*scale*denominator
        if m <= n:
            weight -= scale*(denominator//m)*mu[m]
        for j in range(1, 2*m+1):
            x = Fraction(j, 2*m)
            direction = 1 if j % 2 else -1
            weighted_changes[x] += direction*weight
            step_changes[x] += direction

    count = total = 0
    minimum = minimum_at = 0
    middle_minimum = 4*n
    for x in sorted(step_changes):
        count += step_changes[x]
        total += weighted_changes[x]
        if total < minimum:
            minimum, minimum_at = total, x
        if split <= x < half:
            middle_minimum = min(middle_minimum, count)
        if x < split:
            assert total == denominator*count
    assert count == total == 0
    assert 3*middle_minimum >= 2*n
    print(f"k={k}: {len(step_changes)} breakpoints, middle min={middle_minimum}, "
          f"normalized Landau min={Fraction(minimum, scale*denominator)} at x={minimum_at}")


if __name__ == "__main__":
    certify_limit()
    for k in range(1, 6):
        floor_boundaries(k)
