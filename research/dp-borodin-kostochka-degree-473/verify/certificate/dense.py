"""Small tests and rational bands for clique completion."""

from bounds import Q, S, A, H, R, CS, CC, ES, EC, F, up, loglo, loghi
from math import comb


def ls(p):
    return loghi(ES * Q * Q) + CS * (p + 2)


def B(i):
    return i * loghi(Q) - sum(loglo(j) for j in range(1, i + 1))


def small(p, r):
    m = max(2, p)
    a = p + 1 - (p == 1)
    f = (r - 1) * loglo(A * Q / (p + 1)) - loghi(r)
    g = r * loglo(A * Q / (p + 3))
    assert min(f, g) > 0 and p + 3 < Q and 2 <= r <= m
    n = (1 - S) * (Q + 1 - p) - R * Q
    for k in range(3, 40):
        h = loghi(F(27, 10) * EC * Q * Q) + CC * (1 + F(k * r + 18 * (p == 1), Q))
        colour = min(k * f - B(a), (k - 1) * g - B(a + 2) - loghi(k)) - h
        if colour > 0:
            break
    assert colour > 0 and 4 * k <= n and k >= 6
    assert k * (r - 1) >= a + 2 and (k - 1) * r >= a + 4
    if p == 1:
        assert k == 6 and 48 - 5 * k >= 18 and 18 >= 3 * k
        t = F(2, 5)
        z = S + (1 - S) * t
        # Conditional scan bound, with 5 accepted centres allowed.
        for count in range(41):
            tail = sum(
                comb(count, j) * (1 - S) ** j * S ** (count - j)
                for j in range(min(count, 5) + 1)
            )
            assert 3 * tail * t**5 <= z**count
        assert S * F(41, 36) < z and 3 * t**5 < 1
        l = 1 - S + S * z**3
        root = next(F(j, 10000) for j in range(10001) if j**3 >= l**8 * 10**12)
        rate = (
            loglo(3)
            - F(Q, 8) * loghi(1 - S + S * root)
            + (k - 1) * (loglo(t) + 9 * loglo(z))
        )
        t = F(1, 2)
        z = S + (1 - S) * t
        probe = -F(Q, 3) * loghi(1 - S * (1 - z**3)) + 47 * loglo(t)
        sel = min(rate - ls(p) - loghi(F(20, 19)), probe - ls(p) - loghi(20))
    else:
        pr = sum(comb(m, j) * S**j * (1 - S) ** (m - j) for j in range(r, m + 1))
        t = F(3, 10) if p == 2 else F(1, 5)
        z = S + (1 - S) * t
        sel = (
            -F(Q + 1 - p, 3) * loghi(1 - pr * (1 - z**3))
            + (k - 1) * (loglo(t) + 2 * r * loglo(z))
            - ls(p)
        )
    assert sel > 0 and ls(p) > 2, (p, k, int(1000 * sel))
    return k, sel, colour


def band(u, x):
    n = ((1 - S) * (1 - x) - R * (1 - x / 2 - x * x / 8)) * Q
    pi = max(20, u * Q)
    assert n > 75 and x + F(3, Q) < 1 and x * Q >= pi and loglo(x * Q) > 1
    target = loghi(ES * Q * Q) + CS * (1 - u + F(1, Q)) * (x * Q + 1)
    assert target > 2 and loglo(1 + A * Q / 2) > 1
    for i in range(619, 0, -1):
        h = F(i, 1000)
        selection = (S - h) ** 2 * 2 * n * pi / 3
        if selection > target:
            break
    assert selection > target and h < S
    rates = []
    for cuts in (2, 4):
        r = (h - F(cuts, n)) * pi
        assert r > 2
        if u < F(1, 6):
            L = loglo(A / (x + F(3, Q)))
            assert L > 0 and r * L > 1
            exponent = (r - 1) * L - loghi(x * Q)
        else:

            def J(y):
                z = max(0, y)
                return (
                    z
                    * z
                    / (2 * A * Q)
                    * (1 + z / (3 * A * Q) + z * z / (6 * A * A * Q * Q))
                )

            if cuts == 2:
                y = (A - x) * Q - 1
                exponent = J(r - 2 + y) - J(y) - loghi(1 + A * Q / 2)
            else:
                y = (A - x) * Q - 3
                exponent = J(r - 1 + y) - J(y)
        rates.append(exponent * n / 3)
    cost = (
        loghi(EC * Q * Q)
        + CC * (1 + n * x)
        + (n + x * Q + 1) * loghi(2)
        + loghi(2)
        + 4 * loghi(Q)
    )
    assert min(rates) > cost > 6, (x, h, int(1000 * (min(rates) - cost)))
    return selection - target, min(rates) - cost


def check():
    data = [small(p, max(2, p // 2)) for p in range(1, 20)]
    print("Small tests k", *(k for k, _, _ in data))
    print("Small margins x1000", *(int(1000 * min(r)) for r in list(zip(*data))[1:]))
    assert F(3, 2) + F(6, 5) == F(27, 10)
    assert F(20, Q) < F(43, 1000) and 1 - H + F(1, Q) <= F(315, 1000)
    bands = [band(0, F(43, 1000))]
    bands.extend(band(F(i, 1000), F(i + 1, 1000)) for i in range(43, 315))
    print(
        "Bands",
        len(bands),
        "margins x1000000",
        *(int(10**6 * min(r)) for r in zip(*bands))
    )


if __name__ == "__main__":
    check()
