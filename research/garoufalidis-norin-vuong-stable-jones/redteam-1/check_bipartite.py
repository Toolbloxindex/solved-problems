"""Independent integer check of the induced-factor coefficients from Eq. (6.7)."""

from math import comb

DEGREE = 27
LAST_PART = 24


def mul(left, right):
    return [sum(left[i] * right[n - i] for i in range(n + 1))
            for n in range(DEGREE + 1)]


def logarithmic_derivative(unit):
    """Return q U'/U by solving U * (q U'/U) = q U'."""
    assert unit[0] == 1
    derivative = [0] * (DEGREE + 1)
    for n in range(1, DEGREE + 1):
        derivative[n] = n * unit[n] - sum(
            unit[i] * derivative[n - i] for i in range(1, n)
        )
    return derivative


def main():
    one = [1] + [0] * DEGREE
    partition_series = [one.copy()]
    for part in range(1, DEGREE + 1):
        row = partition_series[-1].copy()
        for n in range(part, DEGREE + 1):
            row[n] += row[n - part]
        partition_series.append(row)

    # For each i, retain the first j powers of 1/(q)_i by repeated convolution.
    powers = [one.copy() for _ in partition_series]
    derivatives = []
    for j in range(LAST_PART + 1):
        # Eq. (6.7) with the linear-in-j Euler prefactor removed.
        moment = [sum(powers[i][n - i] for i in range(n + 1))
                  for n in range(DEGREE + 1)]
        derivatives.append(logarithmic_derivative(moment))
        if j < LAST_PART:
            powers = [mul(power, series)
                      for power, series in zip(powers, partition_series)]

    for r in range(2, LAST_PART + 1):
        atom_derivative = [sum((-1) ** (r - j) * comb(r, j) * derivatives[j][n]
                               for j in range(r + 1))
                           for n in range(r + 2)]
        assert atom_derivative == [0] * (r + 1) + [r + 1], (r, atom_derivative)
    print(f"Exact derivative coefficients match for r=2..{LAST_PART}.")


if __name__ == "__main__":
    main()
