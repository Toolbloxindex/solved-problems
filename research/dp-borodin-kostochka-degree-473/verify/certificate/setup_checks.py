"""Global constraints and sampling estimates."""

from bounds import Q, U, V, S, A, H, R, CS, CC, ES, EC, F, loglo, loghi
from sparse import T, E, RK, CE, M, root


def kl(x):
    return x * loglo(x / S) + (1 - x) * loglo((1 - x) / (1 - S))


def mode(x, y, n):
    a = x - 1 / n
    b = y + 1 / n
    assert 0 < a <= b < 1
    return F(514, 1000) * root(1 / (n * min(a * (1 - a), b * (1 - b))))


def expup(t):
    assert 2 < t < 50
    z = (1 + F(t, 4096)) ** (-4096)
    return F(int(z * 10**14) + 1, 10**14)


def selection():
    d = 1 + F(1, Q)
    assert loglo(F(514, 1000)) > -F(2, 3)
    v = F(Q) * kl(V)
    # The upper tail for Q+1 trials
    u = U / d
    a = F(Q + 1) * kl(u)
    pv = expup(v) * mode(V, V, F(Q)) * S * (1 - V) / (S - V)
    pu = expup(a) * mode(u, u, F(Q + 1)) * u * (1 - S) / (u - S)
    print("Vertex margin", int(100000 * (-loghi((pv + pu) * 22 * Q**2) - CS * d)))
    assert loghi((pv + pu) * 22 * Q**2) + CS * d < 0
    assert V < S < u < 1 and Q * kl(u) > 2
    # Lower bound on q times the coefficient of q in the clique exponent
    for limit, lo, hi, r in [(300, H, F(1), R)] + [
        (8000, F(j, 1000), F(j + 4, 1000), RK) for j in range(84, 692, 4)
    ]:
        x = S + r / root(hi)
        if x >= 1:
            continue
        b = Q * r * r * kl(x) / (x - S) ** 2
        y = S + r / (root(lo) - F(1, 10**5))
        factor = 1
        if y < F(94, 100):
            factor = min(factor, mode(x, y, Q * lo) * x * (1 - S) / (x - S))
        assert b > loghi(limit * Q * factor) + CS and b > 2, (
            lo,
            hi,
            int(b * 1000),
            int(loghi(limit * Q * factor) * 1000),
        )
    # At most one unselected in a specified part.
    l = T * Q
    t = -l * loghi(S)
    assert t > loghi((1 + l * (1 - S) / S) * 10000 * Q) + CS and t > 2
    # Comparison tests per medium clique.
    assert E > loghi(81 * 5000 * Q**3) + CS * (F(254, 1000) * Q)
    load = d / 22 + d / ES + F(1, 300) + F(37, 8000) + F(37, 10000) + 37 * d / 5000
    print("Load margin", int(100000 * (CS - load / F(999, 1000))))
    assert load < F(999, 1000) * CS
    assert 2 * (d - V) + 1 / F(Q) < F(999, 1000) * CC
    assert CC * U - loglo(2) < CE


def structural():
    # Universal vertices and the two outsiders.
    assert 2 * (5 - 2) > 5 and 2 * (6 - 2) > 6 and 2 * (7 - 2) > 6
    m = 10
    assert m - 4 >= 6 and m > 2 * 4 and (m - 5) + (m - 3) > m
    assert m - 2 >= (m - 3) - 1 + 2
    # The clique of size q.
    r = 9
    assert Q + 1 - 4 >= 6 and r - 1 + Q - 2 > Q and r - 3 + Q - 4 > Q - 2
    assert (64 - 1) // 3 >= 21 and (21 - 2) // 2 >= 6
    assert Q - 1 >= 64 and r - 2 >= 7 and Q - 63 > 14
    # Two positive roots in a neighbourhood.
    assert 16 * 8 >= 16 * 15 // 2 and 2 * (17 - 6) > 17 + 1
    # Clique representatives and variable counts.
    d = 1 + F(1, Q)
    assert T * Q > 12 and 2 * H * Q - Q - 2 >= 4
    assert 38 * (T - 1 / F(Q)) ** 2 > d * (T + 74 / F(Q))
    assert 1 + H / T < 10 and (1 + F(3, Q)) ** 2 / 4 < F(254, 1000)
    assert M * T == int(M * T) and T - F(1, M) > 0
    assert 4 * (1 - S) ** 2 * (T - F(1, M)) > RK**2
    assert 4 * (1 - S) ** 2 * H > R**2
    assert F(84, 1000) <= T < H <= F(692, 1000)
    assert 1 / F(Q**2) * 2 < F(1, 1000)
    assert 1 / (300 * F(Q)) < F(1, 1000)
    assert 1 - U - F(1, 2 * Q) >= A
    assert A * Q > 3 and 12 * A * (A * Q - 1) > F(1000, 3)
    assert F(2) * F(1, 3) ** 33 * F(9, 8) / 33 < F(1, 10**16)
    assert 81 * (F(1, 10**14) + F(1, 10**16)) < F(1, 10**11)
    assert F(Q, 2 * Q + 1) > F(499, 1000)
    assert 2 * loglo(Q) - F(499, 1000) > 3 + (1 / A - 1) / 2
    assert 4 * (1 - S) ** 2 * F(685, 1000) > R**2
    assert 4 * T * T > (T + F(1, Q)) ** 2 and T > 1 / F(Q)
    assert Q == 472 and EC == 1


def check():
    structural()
    selection()


if __name__ == "__main__":
    check()
