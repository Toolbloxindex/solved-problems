"""Independent class counts by counting commuting lifts in split models."""

from itertools import permutations, product


def basis(dimension):
    return [tuple(int(i == j) for i in range(dimension)) for j in range(dimension)]


def image_differences(h, act, vectors, modulus):
    return [tuple((a - b) % modulus for a, b in zip(act(h, vector), vector))
            for vector in vectors]


def image_size(generators, modulus, dimension):
    if modulus == 4:
        span = {tuple(0 for _ in range(dimension))}
        for vector in generators:
            if vector not in span:
                span = {tuple((a + multiple * b) % 4 for a, b in zip(w, vector))
                        for w in span for multiple in range(4)}
        return len(span)

    pivots = {}
    for vector in generators:
        while any(vector):
            index = next(i for i, value in enumerate(vector) if value)
            if index not in pivots:
                inverse = pow(vector[index], -1, modulus)
                pivots[index] = tuple(value * inverse % modulus for value in vector)
                break
            scale = vector[index]
            vector = tuple((a - scale * b) % modulus
                           for a, b in zip(vector, pivots[index]))
    return modulus ** len(pivots)


def class_counts(complement, sylow, multiply, act, dimension, modulus, prime, expected_kernel=1):
    vectors = basis(dimension)
    images = {h: image_differences(h, act, vectors, modulus) for h in complement}
    kernel_size = modulus ** dimension
    action_kernel = sum(not any(any(column) for column in image) for image in images.values())
    assert action_kernel == expected_kernel
    p_regular = {}
    identity = complement[0]
    for h in complement:
        power, order = h, 1
        while power != identity:
            power = multiply(power, h)
            order += 1
        p_regular[h] = order % prime != 0

    def count(subgroup):
        lifts = regular_pairs = 0
        for x, y in product(subgroup, repeat=2):
            if multiply(x, y) == multiply(y, x):
                size = image_size(images[x] + images[y], modulus, dimension)
                lifts += kernel_size // size
                regular_pairs += p_regular[x]
        total, rem = divmod(lifts, len(subgroup))
        assert rem == 0
        regular, rem = divmod(regular_pairs, len(subgroup))
        assert rem == 0
        return total, regular

    total, regular = count(complement)
    local, _ = count(sylow)
    assert total <= regular * local
    return total, regular, local


def signed_monomial(regular_summand):
    zero = (0, 0, 0)
    even = [bits for bits in product(range(2), repeat=3) if sum(bits) % 2 == 0]
    complement = list(product(list(product(range(3), repeat=3)), even, range(3)))
    klein = [(zero, bits, 0) for bits in even]
    permutation_basis = [h for h in complement if h[0] == zero] if regular_summand else []

    def multiply(left, right):
        a, b, j = left
        c, d, k = right
        return (tuple((a[i] + (-1)**b[i] * c[(i - j) % 3]) % 3 for i in range(3)),
                tuple(b[i] ^ d[(i - j) % 3] for i in range(3)), (j + k) % 3)

    def act(h, vector):
        a, b, j = h
        result = [0] * len(vector)
        for i in range(3):
            source = (i - j) % 3
            # Encode the three nonzero field elements as 1, alpha, alpha + 1.
            field = vector[2 * source] + 2 * vector[2 * source + 1]
            if field:
                exponent = (-1)**b[i] * (field - 1) + a[i]
                field = exponent % 3 + 1
            result[2 * i], result[2 * i + 1] = field % 2, field // 2
        for index, key in enumerate(permutation_basis):
            target = multiply((zero, b, j), key)
            result[6 + permutation_basis.index(target)] = vector[6 + index]
        return tuple(result)

    result = class_counts(complement, klein, multiply, act, 6 + len(permutation_basis), 2, 2)
    sylow_three = [h for h in complement if h[1] == zero]
    assert sum(multiply(x, y) == multiply(y, x) for x, y in product(sylow_three, repeat=2)) == 17 * 81
    return result


def nonsplit():
    klein = [(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)]
    cycle_powers = [(0, 1, 2, 3), (1, 2, 0, 3), (2, 0, 1, 3)]
    complement = [(tuple(t[i] for i in cycle_powers[j % 3]), j) for j in range(9) for t in klein]

    def multiply(left, right):
        t, j = left
        u, k = right
        return tuple(u[i] for i in t), (j + k) % 9

    # The action kernel consists of the central C3 in the chosen complement.
    return class_counts(complement, [h for h in complement if h[0] in cycle_powers], multiply,
                        lambda h, v: tuple(v[i] for i in h[0]), 4, 3, 3, expected_kernel=3)


def exponent_four():
    complement = list(product(range(3), range(2), range(2)))
    klein = [h for h in complement if h[0] == 0]

    def multiply(left, right):
        return tuple((a + b) % m for a, b, m in zip(left, right, (3, 2, 2)))

    def act(h, vector):
        rotations, swap, negate = h
        a, b, c, d = vector[2:] + vector[:2] if swap else vector
        for _ in range(rotations):
            a, b, c, d = -b, a - b, -d, c - d
        return tuple((-1)**negate * value % 4 for value in (a, b, c, d))

    vectors = basis(4)
    x = (1, 0, 0)
    assert image_size(image_differences(x, act, vectors, 4), 4, 4) == 256
    relations = [v for h in klein for v in image_differences(h, act, vectors, 4)]
    relation_size = image_size(relations, 4, 4)
    assert relation_size == 64
    assert image_size(relations + image_differences(x, act, vectors, 4), 4, 4) == 256
    return class_counts(complement, klein, multiply, act, 4, 4, 2), 256 // relation_size


def nonsolvable():
    complement = [perm for perm in permutations(range(5))
                  if sum(perm[i] > perm[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0]

    def multiply(left, right):
        return tuple(right[i] for i in left)

    identity = complement[0]
    klein = [h for h in complement if h[4] == 4 and multiply(h, h) == identity]
    assert len(klein) == 4
    return class_counts(complement, klein, multiply, lambda h, v: tuple(v[i] for i in h), 5, 2, 2)


if __name__ == "__main__":
    printed_model = signed_monomial(False)
    assert printed_model == (32, 11, 64)
    print("signed monomial (draft replay model):", printed_model)
    print("signed monomial (Section 4, m=1, with regular summand):", signed_monomial(True))
    printed_nonsplit = nonsplit()
    assert printed_nonsplit == (117, 2, 153)
    print("nonsplit over A4:", printed_nonsplit)
    print("exponent four, Sylow index 4, with nontrivial R on D:", exponent_four())
    print("nonsolvable, C2^5 extended by A5:", nonsolvable())
