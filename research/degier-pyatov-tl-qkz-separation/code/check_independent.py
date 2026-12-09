"""Independent exact evaluations of the Type B identities and full-ansatz sharpness."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod


def source_word(size, index):
    """Grow the lower path by raising local minima until it meets the upper path."""
    valley = 2 * index - size % 2 - 1
    lower = [min(abs(i - valley) - 1, size - i) for i in range(size + 1)]
    upper = [size - i for i in range(size + 1)]
    word = []
    while lower != upper:
        corners = [i for i in range(size)
                   if lower[i] < upper[i] and lower[i + 1] > lower[i]
                   and (i == 0 or lower[i - 1] > lower[i])]
        i = min(corners, key=lambda a: (lower[a], -a))
        word.append((i, lower[i] + 2))
        lower[i] += 2
    return tuple(word)


def flip(x, i):
    return x[:i] + (-x[i],) + x[i + 1:]


def swap(x, i):
    return x[:i - 1] + x[i - 1:i + 1][::-1] + x[i + 1:]


def run(point, q, prime, check_masks):
    omega, delta, shift = 7, 3, 3

    def canonical(value):
        return value if prime is None else value % prime

    def divide(a, b):
        return Fraction(a, b) if prime is None else a * pow(b % prime, -1, prime) % prime

    @cache
    def bracket(u):
        if q == 1:
            return u
        return divide(pow(q, u, prime) - pow(q, -u, prime), q - pow(q, -1, prime))

    @cache
    def theta(z):
        return divide(bracket(z + (omega + delta) // 2) * bracket(z + (omega - delta) // 2),
                      bracket(2 * z) * bracket(omega + 1))

    @cache
    def scalar(c):
        return divide(bracket(c // 2) * bracket(omega + (c + 1) // 2),
                      bracket(c) * bracket(omega + 1))

    @cache
    def d(x):
        return canonical(prod(bracket(1 + a - b) for a, b in combinations(x, 2)))

    @cache
    def prefactor(x):
        return canonical(prod(bracket(shift + 1 + a + b) for a, b in combinations(x, 2)))

    def square_sum(x):
        return canonical(sum((2 * a + shift) ** 2 for a in x))

    @cache
    def tile(i, c, x):
        """Direct functional evaluation via source Eqs. (3.8), (3.12), (4.4)."""
        if i == 0:
            return theta(x[0]) - scalar(c), -theta(x[0]), flip(x, 0)
        z = x[i - 1] - x[i]
        exchange = -divide(bracket(1 + z), bracket(z))
        diagonal = -exchange - divide(bracket(c - 1), bracket(c))
        return diagonal, exchange, swap(x, i)

    def direct(word, f):
        @cache
        def value(j, x):
            if j == len(word):
                return canonical(d(x) * f(x))
            diagonal, exchange, y = tile(*word[j], x)
            return canonical(diagonal * value(j + 1, x) + exchange * value(j + 1, y))
        return value

    def row_weight(x, l, a):
        return canonical(prod(divide(bracket(z - x[a] - 1), bracket(z - x[a]))
                              for b, z in enumerate(x[:l]) if b != a)) if a < l else 0

    def signed(rows, f):
        @cache
        def value(j, x):
            if j == len(rows):
                return f(x)
            l, c = rows[j]
            t = c - l + 1
            ans = 0
            for a in range(l):
                weight = row_weight(x, l, a) - divide(bracket(t - 1), bracket(t)) * row_weight(x, l - 1, a)
                moved = (x[a],) + x[:a] + x[a + 1:]
                y = flip(x, a)
                gauge_ratio = divide(d(flip(moved, 0)), d(moved))
                ans += weight * ((theta(x[a]) - scalar(c)) * value(j + 1, x)
                                 - theta(x[a]) * gauge_ratio * value(j + 1, y))
            return canonical(ans)
        return value

    def base(x):
        z = square_sum(x)
        return canonical(prefactor(x) * (z**3 - 13 * z + 17))

    @cache
    def terminal_gauge(x):
        return canonical(prod(theta(z) for z in x) *
                         prod(divide(bracket(1 + a - b), bracket(a - b))
                              for a, b in combinations(x, 2)))

    def terminal_conjecture(x):
        @cache
        def permutation(i, y):
            if i == 0:
                z = flip(y, 0)
                return canonical(divide(d(y) * base(y), terminal_gauge(y[1:]))
                                 - divide(d(z) * base(z), terminal_gauge(z[1:])))
            return canonical(divide(permutation(i - 1, y), len(x) - i)
                             - permutation(i - 1, swap(y, i)))
        return canonical(terminal_gauge(x) * permutation(len(x) - 1, x)
                         - bracket(len(x)) * scalar(len(x)) * d(x) * base(x))

    def max_test(x, rows, word):
        r = len(rows)
        m = rows[-1][0]
        values = {square_sum(tuple(-z if mask & (1 << a) else z for a, z in enumerate(x)))
                  for mask in range(1 << len(x))}
        assert len(values) == 1 << len(x)
        for subset in combinations(range(m), r):
            target = square_sum(tuple(-z if a in subset else z for a, z in enumerate(x)))
            # Values of the Lagrange cardinal polynomial in the shifted square sum.
            def cardinal(y):
                return prefactor(y) if square_sum(y) == target else 0
            first = direct(word, cardinal)(0, x)
            second = canonical(d(x) * signed(rows, cardinal)(0, x))
            assert first == second and first != 0, (x, subset, first, second)
            yield 1

    tests = masks = terminal_tests = 0
    for n in range(1, len(point) + 1):
        x = point[:n]
        for k in range(1, (n + 1) // 2 + 1):
            r = (n + 1) // 2 - k + 1
            rows = tuple((n - r + 1 - s, n - 2 * s) for s in reversed(range(r)))
            word = source_word(n, k)
            first = direct(word, base)(0, x)
            assert first == canonical(d(x) * signed(rows, base)(0, x)), (n, k, first)
            tests += 1
            if r == 1:
                assert first == terminal_conjecture(x), ('terminal conjecture', n)
                terminal_tests += 1
            if check_masks:
                masks += sum(max_test(x, rows, word))
    print(f'q={q}, prime={prime}, x={point}, truncations={tests}, '
          f'terminal_conjecture_tests={terminal_tests}, maximal_cardinal_tests={masks}')


if __name__ == '__main__':
    assert source_word(1, 1) == ((0, 1),)
    assert source_word(2, 1) == ((1, 1), (0, 2))
    run((44, 11, 176, 88, 22, 352), 1, None, True)
    run((121, -17, 74, 31, -53, 225, -162, -269, 305), 4, 1_000_000_007, False)
