"""Three controls from Liu–Prasad and an independent U3(F2) matrix check."""

from itertools import product
import json


def mul9(a, b):
    x, y = a
    u, v = b
    return ((x * u - y * v) % 3, (x * v + y * u) % 3)


def add9(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def sub9(a, b):
    return tuple((x - y) % 3 for x, y in zip(a, b))


def example_15():
    def graph(field):
        return {
            (x, y, sub9(mul9(mul9(x, x), x), x))
            for x, y in product(field, repeat=2)
        }

    def multiply(left, right):
        x, y, z = left
        a, b, c = right
        return (add9(x, a), add9(add9(y, b), mul9(x, c)), add9(z, c))

    prime = list(product(range(3), range(1)))
    extended = list(product(range(3), repeat=2))
    zero = (0, 0)
    over_prime = graph(prime)
    over_extended = graph(extended)
    assert over_prime == {(x, y, zero) for x, y in product(prime, repeat=2)}
    assert all(multiply(a, b) in over_extended for a, b in product(over_extended, repeat=2))
    first = next(elem for elem in over_extended if elem[:2] == ((1, 0), zero))
    second = next(elem for elem in over_extended if elem[:2] == ((0, 1), zero))
    commutator = sub9(multiply(first, second)[1], multiply(second, first)[1])
    assert commutator == (0, 1)
    return {"orders": [len(over_prime), len(over_extended)], "commutator_13": commutator}


def multiply2(a, b):
    return tuple(sum(a[2 * i + k] * b[2 * k + j] for k in range(2)) % 5
                 for i in range(2) for j in range(2))


def sl2_classes():
    def orbit(u):
        return {
            multiply2(multiply2(g, u), (g[3], -g[1], -g[2], g[0]))
            for g in group
        }

    group = [g for g in product(range(5), repeat=4) if (g[0]*g[3] - g[1]*g[2]) % 5 == 1]
    square, nonsquare = orbit((1, 1, 0, 1)), orbit((1, 2, 0, 1))
    assert len(group) == 120
    assert len(square) == len(nonsquare) == 12 and square.isdisjoint(nonsquare)
    # The span allowed by (10.1) must be constant on these two sets.
    return {"sizes": [len(square), len(nonsquare)], "overlap": len(square & nonsquare),
            "classes": [sorted(square), sorted(nonsquare)]}


def gl2_control():
    # Table A.1 of Rösner's thesis, cuspidal row, on I and (nonidentity) Jordan elements.
    character = [4, -1, -1, -1, -1]
    result = []
    for slope in range(5):
        coefficients = [0] * 5
        for x, value in enumerate(character):
            coefficients[(-slope * x) % 5] += value
        assert len(set(coefficients[1:])) == 1
        value, remainder = divmod(coefficients[0] - coefficients[1], 5)
        assert remainder == 0
        result.append(value)
    assert result == [0, 1, 1, 1, 1]
    return {"restriction_values": character, "multiplicities": result}


# F4 elements encoded by the coefficients of 1 and w, where w^2 + w + 1 = 0.
FIELD4 = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
IDENTITY = (1, 0, 0, 0, 1, 0, 0, 0, 1)


def product4(a, b):
    return tuple(FIELD4[a[3*i]][b[j]] ^ FIELD4[a[3*i+1]][b[3+j]]
                 ^ FIELD4[a[3*i+2]][b[6+j]] for i in range(3) for j in range(3))


def inverse4(a):
    return tuple(FIELD4[a[3*j+i]][a[3*j+i]] for i in range(3) for j in range(3))


def det4(a):
    return (FIELD4[FIELD4[a[0]][a[4]]][a[8]] ^ FIELD4[FIELD4[a[0]][a[5]]][a[7]]
            ^ FIELD4[FIELD4[a[1]][a[3]]][a[8]] ^ FIELD4[FIELD4[a[1]][a[5]]][a[6]]
            ^ FIELD4[FIELD4[a[2]][a[3]]][a[7]] ^ FIELD4[FIELD4[a[2]][a[4]]][a[6]])


def generated4(generators):
    known = {IDENTITY}
    queue = [IDENTITY]
    for a in queue:
        for b in generators:
            c = product4(a, b)
            if c not in known:
                known.add(c)
                queue.append(c)
    return known


def unitary_two():
    group = {a for a in product(range(4), repeat=9) if product4(a, inverse4(a)) == IDENTITY}
    special = {a for a in group if det4(a) == 1}
    swap = (1, 0, 0, 0, 0, 1, 0, 1, 0)
    assert swap in special and product4(swap, swap) == IDENTITY
    orbit = {product4(product4(a, swap), inverse4(a)) for a in special}
    normal = generated4(sorted(orbit))
    monomial = {a for a in special if all(sum(bool(x) for x in a[i:i+3]) == 1 for i in (0, 3, 6))}
    assert normal == monomial
    assert all(product4(product4(g, x), inverse4(g)) in normal
               for g, x in product(group, normal))
    # Construct one Sylow 2-subgroup containing swap and check its only involution.
    square_roots = sorted(a for a in special if product4(a, a) == swap)
    sylow = next(h for a, b in product(square_roots, repeat=2)
                 if len(h := generated4((a, b))) == 8)
    assert {a for a in sylow if a != IDENTITY and product4(a, a) == IDENTITY} == {swap}
    assert len(sylow & normal) == 2
    assert (len(group), len(special), len(normal), len(orbit)) == (648, 216, 54, 9)
    return {"unitary_order": len(group), "special_unitary_order": len(special),
            "normal_closure_order": len(normal), "involution_class_size": len(orbit),
            "sylow_order": len(sylow), "sylow_intersection_order": len(sylow & normal)}


if __name__ == "__main__":
    print(json.dumps({"example_1.5": example_15(), "remark_10.4": sl2_classes(),
                      "theorem_1.4": gl2_control(), "unitary_q2": unitary_two()}, indent=2))
