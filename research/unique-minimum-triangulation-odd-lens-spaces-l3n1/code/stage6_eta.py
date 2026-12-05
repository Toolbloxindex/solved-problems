#!/usr/bin/env python3
"""Check Stage 6 lens eta arithmetic exactly; no 3-/4-manifold verification."""
from fractions import Fraction as Q
from math import gcd


def cot_symbol(p):
    # In Q[t]/(t^p-1), solve (t-1)U=(t+1)-(2/p)*sum(t^j)
    # with augmentation zero; U(z)=(z+1)/(z-1) for every nontrivial pth root.
    rhs = [Q(j in (0, 1)) - Q(2, p) for j in range(p)]
    u = [Q(0)]
    for j in range(1, p):
        u.append(u[-1] - rhs[j])
    mean = sum(u) / p
    u = [v - mean for v in u]
    assert sum(u) == 0
    assert [u[j - 1] - u[j] for j in range(p)] == rhs
    return u


def eta(n, q):
    p = 3 * n
    assert gcd(p, q) == 1
    u = cot_symbol(p)
    # (cot(pi*k/p))^2, or the product at k,qk, has the negative
    # of the cyclic convolution U(t)U(t^q); the sign in (5) cancels that minus.
    con = [Q(0)] * p
    for i, a in enumerate(u):
        for j, b in enumerate(u):
            con[(i + q * j) % p] += a * b
    # Average z^ell over k=1 (mod 3): this is zero unless n|ell.
    # The three remaining terms evaluate in Q[omega]/(omega^2+omega+1).
    a, b, c = (con[k * n] for k in range(3))
    return a - c, b - c


def main():
    for n in (1, 2, 3, 5, 7, 9, 11, 13, 17, 23, 33, 41):
        q1, im1 = eta(n, 1)
        assert (q1, im1) == (1 - Q(4 * n, 3), 0)
        print(f"L({3*n},1) eta={q1}")
        if n % 2:
            q2, im2 = eta(n, 2)
            assert (q2, im2) == (1 - Q(2 * n, 3), 0)
            print(f"L({3*n},2) eta={q2}")
            if n >= 5:
                lower = Q(3, 4) * (-q2 - Q(5, 3))
                k = -(-lower.numerator // lower.denominator)
                assert k == (n - 3) // 2
                print(f"  -chi_3 >= {k}; matched t={3+3*k}")
    print("All identities verified in the rational cyclic group ring.")


if __name__ == '__main__':
    main()
