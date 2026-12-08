"""Independent exact checks of the examples in RESULT-2.md."""

from collections import defaultdict
from itertools import product


ONE = {"": 1}


def words(length):
    return ["".join(letters) for letters in product("xy", repeat=length)]


def multiply(left, right, prime, top_projection):
    coefficients = defaultdict(int)
    for prefix, a in left.items():
        for suffix, b in right.items():
            word = prefix + suffix
            if len(word) < prime:
                coefficients[word] += a * b
            elif len(word) == prime:
                for basis_word, weight in top_projection[word].items():
                    coefficients[basis_word] += weight * a * b
    return {word: value % prime for word, value in coefficients.items() if value % prime}


def power(element, exponent, times):
    result = ONE
    for _ in range(exponent):
        result = times(result, element)
    return result


def commutator(left, right, times):
    # The p=5 example has exponent dividing 5, checked independently below.
    inverse_left = power(left, 4, times)
    inverse_right = power(right, 4, times)
    assert times(inverse_left, left) == times(left, inverse_left) == ONE
    assert times(inverse_right, right) == times(right, inverse_right) == ONE
    return times(times(times(inverse_left, inverse_right), left), right)


def check_sharpness(prime):
    top = {word: {} for word in words(prime)}
    top_word = "y" * prime
    top[top_word] = {top_word: 1}
    top["x" * (prime - 1) + "y"] = {top_word: -1}

    def times(left, right):
        return multiply(left, right, prime, top)

    y = {"": 1, "y": 1}
    basis = ["x", "y"]
    if prime == 3:
        basis += words(2) + ["yyy"]
    count = 0
    for coefficients in product(range(prime), repeat=len(basis)):
        element = {word: value for word, value in zip(basis, coefficients) if value}
        element[""] = 1
        nontrivial_power = power(element, prime, times) != ONE
        x_coefficient, y_coefficient = coefficients[:2]
        assert nontrivial_power == (x_coefficient == 0 and y_coefficient != 0)
        count += nontrivial_power
        if x_coefficient == y_coefficient == 0:
            assert power(times(element, y), prime, times) != ONE
    print(f"p={prime} sharp quotient: {count} nontrivial powers among {prime**len(basis)} tested units")


def check_extension_boundary():
    # UT(3, F4), with a^2+a+1=0 and binary coefficients in the basis 1,a.
    def field_multiply(left, right):
        result = 0
        for _ in range(2):
            if right & 1:
                result ^= left
            right >>= 1
            left <<= 1
            if left & 4:
                left ^= 7
        return result

    def times(left, right):
        a, b, c = left
        d, e, f = right
        return a ^ d, b ^ e, c ^ f ^ field_multiply(a, e)

    def generated_size(generators):
        reached = {(0, 0, 0)}
        frontier = list(reached)
        for element in frontier:
            for generator in generators:
                next_element = times(element, generator)
                if next_element not in reached:
                    reached.add(next_element)
                    frontier.append(next_element)
        return len(reached)

    for order, expected in [(2, (2, 4)), (4, (36, 64))]:
        elements = list(product(range(order), repeat=3))
        generators = [element for element in elements if times(element, element) != (0, 0, 0)]
        actual = len(generators), generated_size(generators)
        assert actual == expected
        print(f"UT(3,F{order}): {actual[0]} units with nonidentity square, Hughes order {actual[1]}")


def check_class_five():
    by_count = [[word for word in words(5) if word.count("x") == i] for i in range(6)]
    top = {}
    for block in by_count:
        pivot, *others = block
        top[pivot] = {word: -1 for word in others}
        top.update({word: {word: 1} for word in others})
        for coordinate in others:
            assert sum(top[word].get(coordinate, 0) for word in block) == 0

    def times(left, right):
        return multiply(left, right, 5, top)

    for a, b in product(range(5), repeat=2):
        assert power({"": 1, "x": a, "y": b}, 5, times) == ONE
    x, y = {"": 1, "x": 1}, {"": 1, "y": 1}
    c = commutator(y, x, times)
    d = commutator(c, x, times)
    witness = commutator(d, c, times)
    assert witness.get("xxyyx") == 1
    assert all(len(word) == 5 for word in witness if word)
    assert commutator(witness, x, times) == commutator(witness, y, times) == ONE
    print("Class-five quotient: direct group commutator =", sorted(witness.items()))

    # The modulus divides Phi_11 and has degree ord_11(5), hence is irreducible.
    modulus = (4, 1, 1, 4, 2, 1)
    remainder = [1] * 11
    for degree in range(10, 4, -1):
        coefficient = remainder[degree]
        for index, value in enumerate(modulus):
            target = degree - 5 + index
            remainder[target] = (remainder[target] - coefficient * value) % 5
    assert not any(remainder)
    assert next(k for k in range(1, 6) if pow(5, k, 11) == 1) == 5
    print("Order-eleven root: monic degree-five divisor of Phi_11 over F5", modulus)


if __name__ == "__main__":
    for characteristic in (3, 5, 7):
        check_sharpness(characteristic)
    check_extension_boundary()
    check_class_five()
