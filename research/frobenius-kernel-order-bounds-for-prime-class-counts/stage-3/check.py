"""Exact finite controls for the Stage 3 written proof."""

from itertools import product
from math import gcd, isqrt


def factor(number):
    factors = []
    divisor = 2
    while divisor * divisor <= number:
        exponent = 0
        while number % divisor == 0:
            number //= divisor
            exponent += 1
        if exponent:
            factors.append((divisor, exponent))
        divisor += 1
    if number > 1:
        factors.append((number, 1))
    return factors


def prime(number):
    return number >= 2 and all(number % r for r in range(2, isqrt(number) + 1))


def count_classes(elements, generators, multiply, inverse):
    remaining = set(elements)
    conjugators = [(g, inverse(g)) for g in generators]
    count = 0
    while remaining:
        pending = [remaining.pop()]
        count += 1
        while pending:
            x = pending.pop()
            for g, g_inverse in conjugators:
                y = multiply(multiply(g, x), g_inverse)
                if y in remaining:
                    remaining.remove(y)
                    pending.append(y)
    return count


def heisenberg_group(label, modulus, dimension, scalar):
    zero = (0,) * dimension

    def add(left, right):
        return tuple((a + b) % modulus for a, b in zip(left, right, strict=True))

    def action(kernel_element, exponent):
        a, b, c, module = kernel_element
        for _ in range(exponent % 3):
            module = scalar(module)
        return a * 2**exponent % 7, b * 2**exponent % 7, c * 4**exponent % 7, module

    def multiply(left, right):
        a, b, c, v, j = left
        u, w, z, q = action(right[:4], j)
        return (a + u) % 7, (b + w) % 7, (c + z + a * w) % 7, add(v, q), (j + right[4]) % 3

    def inverse(x):
        a, b, c, v, j = x
        kernel_inverse = (-a, -b, a * b - c, tuple(-u % modulus for u in v))
        return (*action(kernel_inverse, -j % 3), -j % 3)

    vectors = list(product(range(modulus), repeat=dimension))
    kernel = list(product(range(7), range(7), range(7), vectors))
    identity = (0, 0, 0, zero, 0)
    generators = [(1, 0, 0, zero, 0), (0, 1, 0, zero, 0)]
    generators.extend(
        (0, 0, 0, tuple(int(i == j) for i in range(dimension)), 0)
        for j in range(dimension)
    )
    for element in kernel:
        assert action(element, 0) == element
        assert multiply((*element, 0), inverse((*element, 0))) == identity
        if (*element, 0) != identity:
            assert all(action(element, exponent) != element for exponent in (1, 2))

    kernel_count = count_classes(((*x, 0) for x in kernel), generators, multiply, inverse)
    group_count = count_classes(
        ((*x, j) for x in kernel for j in range(3)),
        [*generators, (0, 0, 0, zero, 1)],
        multiply,
        inverse,
    )
    module_order = len(vectors)
    assert kernel_count == 55 * module_order
    assert group_count == (55 * module_order + 8) // 3
    print(f"{label}: order={3 * len(kernel)} k(kernel)={kernel_count} k(G)={group_count}")


def metacyclic_count(m, n, s):
    def multiply(left, right):
        a, i = left
        b, j = right
        return (a + pow(s, i, m) * b) % m, (i + j) % n

    def inverse(x):
        a, i = x
        return (-pow(s, -i, m) * a) % m, -i % n

    return count_classes(
        product(range(m), range(n)), [(1 % m, 0), (0, 1 % n)], multiply, inverse
    )


def order_profile_count(m, n, s):
    local_orders = []
    for p, exponent in factor(m):
        order = next(i for i in range(1, n + 1) if pow(s, i, p) == 1)
        local_orders.append((p**exponent, order))
    total = 0
    for i, j in product(range(n), repeat=2):
        fixed = 1
        for prime_power, order in local_orders:
            if i % order == j % order == 0:
                fixed *= prime_power
        total += fixed
    assert total % n == 0
    return tuple(local_orders), total // n


def check_metacyclic():
    checked = 0
    repeated = 0
    for d in range(3, 202, 2):
        for m in range(1, d + 1):
            if d % m or gcd(m, d // m) != 1:
                continue
            n = d // m
            seen = set()
            for s in range(m):
                if pow(s, n, m) != 1 % m or gcd(s - 1, m) != 1:
                    continue
                profile, count = order_profile_count(m, n, s)
                assert count == metacyclic_count(m, n, s), (m, n, s, count)
                repeated += profile in seen
                seen.add(profile)
                checked += 1
    print(f"metacyclic presentations through order 201: {checked}, repeated profiles={repeated}")


def check_local_masks():
    for norm_family in (False, True):
        checked = all_three = excluded = complement_three = 0
        for d in range(5 if norm_family else 3, 28, 2):
            for b in range(1, d + 1):
                bad = 330 * d * (d * b - 1)
                if norm_family:
                    bad *= d * (3 * b - 8) - 3
                assert bad != 0
                for r in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
                    if bad % r == 0:
                        excluded += 1
                        continue
                    modulus = r * r
                    inert = norm_family and r % 3 == 2
                    obstruction = r % d != 1
                    forbidden = 0
                    for t in range(modulus):
                        norm = 3 * t - 8
                        kernel = 1 + d * (t - b)
                        forbidden += (
                            t % r == 0
                            or (inert and norm % r == 0 and norm % modulus != 0)
                            or (obstruction and kernel % r == 0 and kernel % modulus != 0)
                        )
                    assert forbidden == r + (r - 1) * (inert + obstruction), (d, b, r)
                    checked += 1
                    all_three += inert and obstruction
                    complement_three += d == 3
        label = "norm-prime family" if norm_family else "all prime targets"
        print(
            f"{label} square-modulus counts: {checked}, all three constraints={all_three}, "
            f"complement 3={complement_three}, excluded={excluded}"
        )


def check_family():
    # The first member also has an abelian-kernel witness at complement 5.
    assert prime(131) and prime(1 + 5 * (131 - 5))
    # Find a member beyond the project's prior finite exhaustive interval.
    for u in range(1, 100):
        x, y = 3 + 54 * u, 1
        q = x * x - x * y + y * y
        t = (55 * q + 8) // 3
        assert t == 131 + 4950 * u + 53460 * u * u
        if t > 100_000_001 and prime(t):
            break
    else:
        raise AssertionError("no beyond-range fixture found")
    assert q % 54 == 7 and t % 18 == 5
    assert all(pow(p, e, 3) == 1 for p, e in factor(q))
    assert {p: e % 2 for p, e in factor(3 * t - 8)}[5] == 1
    assert {p: e % 2 for p, e in factor(3 * t - 8)}[11] == 1
    print(f"beyond prior range: t={t}, x={x}, y={y}, Q={q}, factors={factor(q)}, order={1029*q}")
    print("first family member t=131 also has prime/prime witness d=5, q=631")


if __name__ == "__main__":
    heisenberg_group("trivial module control", 1, 0, lambda v: v)
    heisenberg_group("C7 module", 7, 1, lambda v: (2 * v[0] % 7,))
    heisenberg_group("F25 module control", 5, 2, lambda v: (-v[1] % 5, (v[0] - v[1]) % 5))
    check_metacyclic()
    check_local_masks()
    check_family()
