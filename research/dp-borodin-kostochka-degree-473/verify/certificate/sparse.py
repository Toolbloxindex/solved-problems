"""Upper losses and lower margins for the entire sparse grid."""

from bounds import A, H, Q, S, U, V, F, loglo, loghi, up, lru_cache
from math import isqrt

M = 1000
P = 10**8
T = F(85, 1000)
E = F(87, 2)
RK = F(113, 1000)
CE = F(53, 1000)


def root(z):
    return F(isqrt(int(z * 10**10)) + 1, 10**5)


@lru_cache(None)
def g(u):
    return up(P * (1 - F(10000, u) * loglo(1 + F(u, 10000)))) if u else 0


def loss(w, b):
    return g(up(10000 * w / b))


@lru_cache(None)
def corr(w):
    a = A + max(0, w - F(1, 2 * Q))
    assert A <= a <= 1
    return (1 + loghi(a * Q) / 2) / a - F(997, 1000) - loglo(Q) / 2 - F(499, 1000)


def dens(n, a):
    return min(
        n,
        max(
            F(33, Q),
            root(F(16, Q) * n + F(225, Q**2)) - F(2, Q),
            a - F(1, Q) + 4 * n / (a * Q + 1),
        ),
    )


@lru_cache(None)
def full(j):
    w = F(j, M)
    return loss(w, A) + up(P * corr(max(0, w - F(1, M))) / Q)


@lru_cache(None)
def residual(k, j):
    if k == 0:
        return 0
    z = F(k, M)
    d = dens(z, F(j, M))
    return k * (loss(d, A) + up(P * corr(0) / Q))


@lru_cache(None)
def start(w):
    u = 0
    for _ in range(6):
        x = w + u
        u = max(u, x * (1 - S) - RK * root(x))
    return u


def deviations(u, x):
    return root(3 * E * (1 - x + F(2, Q)) / (2 * Q * Q * (u - F(1, Q))))


def group(j, t):
    y = F(j, M)
    w = F(j - 1, M)
    u = start(w)
    if u <= F(1, Q):
        return full(j)
    # Six iterations suffice for the certificate. No fixed point assumption.
    for _ in range(6):
        x = w + u
        if x > H:
            return None
        r = deviations(u, x)
        v = (S - t + (1 - S) * w - r) / S
        if v <= u:
            break
        u = v
    x = w + u
    if x > H:
        return None
    d = 1 - x + F(2, Q)
    b = w + F(3, Q)
    e = (
        S / Q
        + root(d / Q) * b / (4 * w)
        + root(F(3 * E, 2 * Q**2) * d * (b / w**2 + 1 / (u - F(1, Q))))
    )
    c = 1 - t - F(1, 2 * Q) - A
    if e >= c:
        return full(j)
    f = loss(y, A)
    z = loss(y, A + c)
    saving = f - z + fee0(w) - fee0(w + c)
    assert saving >= 0
    return full(j) - int(saving * (c - e) / c)


@lru_cache(None)
def cutcost(j):
    w = F(j - 1, M)
    assert 4 * w >= A
    d = 1 / (4 * w) - A / (32 * w * w)
    return up(P * (d + 1 / (2 * A)) / Q)


@lru_cache(None)
def fee0(w):
    return up(P * corr(w) / Q)


@lru_cache(None)
def rep(t, j):
    w = max(0, F(j - 1, M))
    z = t - w
    return F(1) + Q / (2 * (1 - t)) * (
        z**2 / A + (t * t - z * z) / (A + max(0, w - F(1, 2 * Q)))
    )


def check():
    overall = (P * M,)
    l = int(T * M)
    assert T * M == l and V * M == 500 and up(U * M) == 738
    for i in range(int(V * M), up(U * M)):
        n = F(i, M)
        t = n + F(1, M)
        goal = (
            n
            + (1 - n) * loglo(1 - n)
            - (
                loghi(1 + t * t * Q / (2 * A * (1 - t)))
                + 2 * loghi(Q)
                + CE
                - loglo(1 - t) / 2
            )
            / Q
        )
        allowed = int(P * M * goal)
        assert allowed > 0
        fee = [0] * l
        for j in range(l, i + 2):
            c = group(j, t)
            if c is None:
                break
            fee.append(c)
        jmax = len(fee) - 1
        worst = (residual(i + 1, l), 0, 0)
        for j in range(l, jmax + 1):
            z = i + 2 - j
            ratio = F(int(10000 * rep(t, 0) / rep(t, j)), 10000)
            assert ratio >= 1
            cost = j * fee[j] - int(P * M * loglo(ratio) / Q)
            bound = residual(z, j)
            cut = (j + 2 * z) * cutcost(j)
            # The density estimate alone may already exclude this row.
            if cost + bound + cut <= worst[0]:
                continue
            rest = (residual(z, l), 0)
            for k in range(l, min(z, j) + 1):
                r = z + 1 - k
                f = k * fee[k] + residual(r, k) + (k + 2 * r) * cutcost(k)
                if f > rest[0]:
                    rest = (f, k)
            worst = max(worst, (cost + cut + min(bound, rest[0]), j, rest[1]))
        outcome = ((allowed - worst[0]) // M, i, worst[1], worst[2], jmax)

        overall = min(overall, outcome)
    assert overall[0] > 0, overall
    print("Sparse margin x100000000 and indices", overall)


if __name__ == "__main__":
    check()
