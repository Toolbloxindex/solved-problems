from fractions import Fraction as F
from functools import lru_cache

Q = 472
S = F(620, 1000)
A = F(26094, 100000)


def up(x):
    return -(-x.numerator // x.denominator)


# Directed natural logarithms
@lru_cache(None)
def loglo(x):
    x = F(x)
    assert F(1, 2**80) <= x <= 2**80
    if x < 1:
        return -loghi(1 / x)
    if x > 2:
        i = (x.numerator // x.denominator).bit_length() - 1
        return i * loglo(2) + loglo(x / 2**i)
    y = (x - 1) / (x + 1)
    return F(int(10**14 * 2 * sum(y**j / j for j in range(1, 32, 2))), 10**14)


def loghi(x):
    return loglo(x) + F(1, 10**11)


H = F(6872, 10000)
U = F(738, 1000)
V = F(500, 1000)
R = F(105, 1000)
CS = F(99, 1000)
CC = F(101, 100)
ES = 30
EC = 1
