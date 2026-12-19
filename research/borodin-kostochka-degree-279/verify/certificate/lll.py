from common import *

M = D**4
rate = Q(148, 100)
full = Q(435, 100)
bound = 183


def price(n, p=0, D=D):
    q = D - 1
    M = D**4
    m = D - p
    s = 1 + q + q**2
    if not p:
        far = 1 + D * (s + q**3)
        near = 1 + D * s
    else:
        far = m * (1 + (p + 1) * s) + n * (1 + D * s)
        near = m * (1 + (p + 1) * (1 + q)) + n * (1 + D * D)
    x = (rate * far + (full - rate) * near) / M
    assert 0 < x < 5
    return Q(1000001, 1000000) * (1 - x / 2048) ** (-2048)
