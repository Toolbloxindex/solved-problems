"""Independent exact checks of Conjecture 4.1 and the repaired blocks."""

from collections import Counter
from fractions import Fraction


def pair_weight_count(a, b, weight):
    # Count pairs of weights in [-a,a] and [-b,b] with prescribed sum.
    lower = max(-a, weight - b)
    upper = min(a, weight + b)
    return max(0, upper - lower + 1)


def pair_multiplicity(a, b, spin):
    return pair_weight_count(a, b, spin) - pair_weight_count(a, b, spin + 1)


def x_eigenvalue(r):
    # CFV (35) and (42), with parity given by weight drop from 2n.
    return (1 - (-1)**r * (2*r + 1)) // 2


def omega_eigenvalue(n, s):
    # CFV (35) and (43), with signs of the three individual factors positive.
    single_8q = 2*n + 1
    total_8q = (-1)**(3*n - s) * (2*s + 1)
    return single_8q * (single_8q + total_8q) // 2 - 1


def triple_multiplicity(n, s):
    return sum(pair_multiplicity(n, n, r) * pair_multiplicity(r, n, s)
               for r in range(2*n + 1))


def check_scalar(n, x, omega, expected_s, expected_size):
    # Check the three published polynomials by finding zero factors.
    assert 2*x*x == 3*x + omega  # All three equal generators in CFV (1).
    assert x in range(-2*n, 2*n + 1, 2)  # CFV (52).
    assert any(omega - (4*n + 1 - 2*index)*(2*n + 1) + 1 == 0
               for index in range(3*n + 1))  # CFV (53), k = -3n/2 + index.
    final = [s for s in range(3*n + 1) if omega_eigenvalue(n, s) == omega]
    assert final == [expected_s]
    # An explicit edge provides a zero factor in each polynomial (54).
    r, = (r for r in range(2*n + 1) if x_eigenvalue(r) == x)
    assert pair_multiplicity(n, n, r) == pair_multiplicity(r, n, expected_s) == 1
    assert triple_multiplicity(n, expected_s) == expected_size > 1
    # Compare the scalar's squared-Casimir sum to the signed tensor value.
    k = 3 * Fraction(2*x - 1, 2)**2
    tensor_k = Fraction(3*(2*n + 1)**2 + (2*expected_s + 1)**2 - 1, 4)
    assert k != tensor_k
    return r, k - tensor_k


def det_at(diagonal, edges, value):
    """Evaluate the characteristic determinant using leading principal minors."""
    earlier, previous = 0, 1
    for i, entry in enumerate(diagonal):
        edge = edges[i - 1] if i else 0
        earlier, previous = previous, (value - entry)*previous - edge*earlier
    return previous


def check_block(n, s, indices):
    a = [Fraction(2*x_eigenvalue(r) - 1, 2) for r in indices]
    t = omega_eigenvalue(n, s) + 1
    b = [Fraction(t, 2*value - 1) if value != -Fraction(1, 2)
         else -Fraction(t, 2) for value in a]
    signs = [left + right for left, right in zip(a, a[1:])]
    assert all(sign in (-1, 1) for sign in signs)
    # Take B's lower entries to be 1. Solve {B,C}=A+t from the
    # right boundary for the upper entries, without the draft's S formula.
    edges = [0] * (len(a) - 1)
    next_signed_edge = 0
    for i in range(len(a) - 1, 0, -1):
        signed_edge = (a[i] + t)/2 - b[i]**2 - next_signed_edge
        edges[i - 1] = signed_edge / signs[i - 1]
        next_signed_edge = signed_edge
    assert next_signed_edge + b[0]**2 == (a[0] + t)/2
    assert all(edges)
    # The remaining entries of {B,C} lie on the two outer bands.
    for i, sign in enumerate(signs):
        assert (1 + sign)*(b[i] + b[i + 1]) == 0
    assert all(left + right == 0 for left, right in zip(signs, signs[1:]))
    tensor_k = Fraction(3*(2*n + 1)**2 + (2*s + 1)**2 - 1, 4)
    padded = [0, *edges, 0]
    for i, value in enumerate(a):
        assert value**2 + 2*(b[i]**2 + padded[i] + padded[i + 1]) == tensor_k
        assert det_at(b, edges, value) == 0
    # C has the same diagonal and the same edge products as B.
    # In the zero corner, adding a dual number to B's first diagonal
    # changes its determinant by that parameter times the trailing minor.
    if indices[0] == 0:
        assert any(det_at(b[1:], edges[1:], value) != 0 for value in a)


def check_spin(n):
    paths = {s: [r for r in range(2*n + 1) if pair_multiplicity(n, n, r)
                 and pair_multiplicity(r, n, s)] for s in range(3*n + 1)}
    differences = Counter(x_eigenvalue(r) - omega_eigenvalue(n, s)
                          for s, indices in paths.items() for r in indices)
    assert set(differences.values()) == {1}
    assert sum((2*s + 1)*len(indices) for s, indices in paths.items()) == (2*n + 1)**3
    assert sum(len(indices)**2 for indices in paths.values()) == (n + 1)**4 - n**4
    assert set(omega_eigenvalue(n, s) for s in paths) == {
        (2*n + 1)*(4*n + 1 - 2*k) - 1 for k in range(3*n + 1)
    }
    for s, indices in paths.items():
        assert indices == list(range(abs(s - n), min(s + n, 2*n) + 1))
        check_block(n, s, indices)
    return len(paths)


if __name__ == "__main__":
    n_values = [*range(1, 14), 20, 32]
    count = sum(check_spin(n) for n in n_values)
    print(f"Verified {count} repaired rational blocks at n={n_values}")
    print(f"n=7, x=-2, omega=14: edge r and Casimir residual are {check_scalar(7, -2, 14, 6, 13)}")
    print(f"n=7, x=-4, omega=44: edge r and Casimir residual are {check_scalar(7, -4, 44, 4, 9)}")
    for m in range(1, 21):
        n = m*(4*m + 3)
        assert check_scalar(n, -2*m, 2*n, n - 1, 2*n - 1) == (2*m, 4*(m*m - n*n))
    print("Verified source-polynomial scalar witnesses for m=1 through 20")
