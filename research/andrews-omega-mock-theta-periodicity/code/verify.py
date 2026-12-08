"""AI-assisted (Codex), 2026-12-08. Reproduce the controls and check the certificates."""
from pathlib import Path
import re
import struct
import sys


def factor(series, step, sign, inverse=False):
    """Multiply in place by (1 + sign*q^step), or its reciprocal."""
    if inverse:
        for i in range(step, len(series)):
            series[i] -= sign * series[i-step]
    else:
        for i in range(len(series)-1, step-1, -1):
            series[i] += sign * series[i-step]


def add_shift(destination, series, shift, scale=1):
    for i, value in enumerate(series[:len(destination)-shift]):
        destination[shift+i] += scale * value


def colored(degree, k, even_red, even_blue, odd_red):
    result = [0] * (degree+1)
    for minimum in range(1, degree+1, 2):
        limit = degree-minimum
        term = [1] + [0] * limit
        for part in range(minimum, limit+1, 2):
            factor(term, part, -1, inverse=True)
            factor(term, part, odd_red, inverse=True)
        for part in range(minimum+1, limit+1, 2):
            factor(term, part, even_red)
        for part in range(minimum+2*k-1, limit+1, 2):
            factor(term, part, even_blue)
        add_shift(result, term, minimum)
    return result


def omega_fine(degree):
    result = [0] * (degree+1)
    denominator_inverse = [1] + [0] * degree
    for n in range(degree):
        factor(denominator_inverse, 2*n+1, -1, inverse=True)
        add_shift(result, denominator_inverse, n+1)
    return result


def mock_f_at_8(degree):
    result = [0] * (degree+1)
    denominator_inverse = [1] + [0] * degree
    for n in range(degree+1):
        if 8*n*n > degree:
            break
        if n:
            factor(denominator_inverse, 8*n, 1, inverse=True)
            factor(denominator_inverse, 8*n, 1, inverse=True)
        add_shift(result, denominator_inverse, 8*n*n)
    return result


def euler_product(degree, exponents):
    result = [1] + [0] * degree
    for step, exponent in exponents.items():
        for part in range(step, degree+1, step):
            for _ in range(abs(exponent)):
                factor(result, part, -1, inverse=exponent < 0)
    return result


def check_controls():
    series = (
        colored(150, 3, 1, 1, -1),
        colored(150, 3, -1, -1, -1),
        colored(150, 3, -1, 1, 1),
    )
    expected = (
        [0, 1, 2, 5, 8, 14, 24, 39, 60, 95, 144, 214],
        [0, 1, 2, 3, 4, 6, 8, 9, 12, 15, 16, 20],
        [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0],
    )
    for name, computed, published in zip(("C3", "F3", "G3"), series, expected):
        assert computed[:12] == published
        assert all(value % 2 == (i % 6 in (1, 3)) for i, value in enumerate(computed))
        print(f"{name}: {computed[:12]}")
    assert all(value == (i % 6 in (1, 3)) for i, value in enumerate(series[2]))
    print("G3 integer pattern and C3,F3,G3 parity pattern agree through q^150.")

    degree = 150
    omega = omega_fine(degree)
    partial_theta = [0] * (degree+1)
    for n in range(degree):
        for index in (6*n*n+4*n+1, 6*n*n+8*n+3):
            if index <= degree:
                partial_theta[index] += (-1)**n
    infinity = colored(degree, degree+1, 1, 1, -1)
    assert all((a-b) % 2 == (a-c) % 2 == 0
               for a, b, c in zip(omega, partial_theta, infinity))
    print("Corollary 3: W, qg and C agree modulo 2 through q^150.")

    # Watson in the form transcribed by Sun and Yao, Eq. (2.4).
    product = euler_product(degree, {1: 2, 4: 8, 2: -5, 8: -4})
    watson = mock_f_at_8(degree)
    add_shift(watson, [2*(-1)**n * a for n, a in enumerate(omega)], 0)
    for n in range((degree-3)//4+1):
        watson[4*n+3] -= 2*(-1)**n * omega[n+1]
    assert watson == product

    # Compare both sides of the odd-part identity over the integers.
    transformed = [0] * (degree+1)
    for n in range(1, degree+1, 2):
        transformed[n] = 2*omega[n]
    for n in range((degree-3)//4+1):
        transformed[4*n+3] += 2*(-1)**n * omega[n+1]
    expected_product = euler_product(degree-1, {16: 2, 4: 8, 2: -4, 8: -5})
    assert transformed == [0] + [2*a for a in expected_product]
    print("Watson's identity and its odd-part product agree over Z through q^150.")

    # Independently apply the derivative identity to the expanded product.
    sigma = [0] * degree
    for d in range(1, degree):
        for n in range(d, degree, d):
            sigma[n] += d
    logarithmic = [0] * degree
    for n in range(1, degree):
        logarithmic[n] = n*expected_product[n] - sum(
            logarithmic[k]*expected_product[n-k] for k in range(1, n)
        )
        if n % 4 == 2:
            assert logarithmic[n] == 8*sigma[n//2]
    print("Logarithmic derivative agrees at every degree 2r with r odd through q^149.")


def convolve_mod(left, right, prime):
    # Four bytes per coefficient prevent base-(2^32) carries in the convolution.
    max_coefficient = min(len(left), len(right)) * (prime-1)**2
    assert max_coefficient < 2**32
    left_integer = int.from_bytes(struct.pack(f"<{len(left)}I", *left), "little")
    right_integer = int.from_bytes(struct.pack(f"<{len(right)}I", *right), "little")
    length = len(left) + len(right) - 1
    packed_product = (left_integer * right_integer).to_bytes(4*length, "little")
    return [value % prime for (value,) in struct.iter_unpack("<I", packed_product)]


def watson_numerator(degree):
    """Return E_2(q)*q*omega(q) via Chen and Wang's Eq. (5.12)."""
    coefficients = [0] * (degree+1)
    n = 0
    while (start := 3*n*(n+1)+1) <= degree:
        sign = (-1)**n
        coefficients[start] += sign
        for index in range(start+2*n+1, degree+1, 2*n+1):
            coefficients[index] += 2*sign
        n += 1
    return coefficients


def euler_two(degree):
    coefficients = [0] * (degree+1)
    coefficients[0] = 1
    n = 1
    while n*(3*n-1) <= degree:
        coefficients[n*(3*n-1)] = (-1)**n
        if n*(3*n+1) <= degree:
            coefficients[n*(3*n+1)] = (-1)**n
        n += 1
    return coefficients


def verify_data(directory):
    log = (directory / "scan-50000.log").read_text()
    degree = 50000
    app = watson_numerator(degree)
    euler = euler_two(degree)
    exact_fine = omega_fine(150)
    for prime in (3, 5, 7, 11, 13):
        def read(suffix):
            values = (directory / f"p{prime}.{suffix}.u8").read_bytes()
            assert all(value < prime for value in values)
            return values

        sequence = read("omega")
        assert len(sequence) == degree+1
        assert sequence[:151] == bytes(a % prime for a in exact_fine)
        multiplied = convolve_mod(sequence, [c % prime for c in euler], prime)
        assert multiplied[:degree+1] == [c % prime for c in app]

        connection, witness = read("connection"), read("witness")
        length, prior_length = len(connection)-1, len(witness)-1
        assert connection[0] == witness[0] == 1
        assert f"p={prime} degree={degree} complexity={length}\n" in log
        n, recorded_length = map(int, re.search(
            rf"p={prime} witness_index=(\d+) witness_length=(\d+)", log
        ).groups())
        assert prior_length == recorded_length
        assert 0 <= prior_length <= n <= degree
        assert n+1-prior_length == length
        assert not any(convolve_mod(sequence, connection, prime)[length:degree+1])
        multiplied = convolve_mod(sequence[:n+1], witness, prime)
        assert not any(multiplied[prior_length:n]) and multiplied[n]
        print(f"p={prime}: all 50001 coefficients and complexity {length} verified "
              f"(witness at {n}, prior length {prior_length}).")


if __name__ == "__main__":
    check_controls()
    verify_data(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("data"))
