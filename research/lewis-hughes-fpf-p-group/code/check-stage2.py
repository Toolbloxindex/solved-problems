"""Check the weight-five example and the order-eleven arithmetic."""

from collections import defaultdict
from itertools import product


def bracket(left, right):
    coefficients = defaultdict(int)
    for first_word, first_coefficient in left.items():
        for second_word, second_coefficient in right.items():
            value = first_coefficient * second_coefficient
            coefficients[first_word + second_word] += value
            coefficients[second_word + first_word] -= value
    return {word: value % 5 for word, value in coefficients.items() if value % 5}


def main():
    x, y = {"x": 1}, {"y": 1}
    first_commutator = bracket(y, x)
    weight_five = bracket(bracket(first_commutator, x), first_commutator)
    assert all(len(word) == 5 and word.count("x") == 3 for word in weight_five)
    assert weight_five.get("xxxyy", 0) == 0
    assert weight_five["xxyyx"] == 1
    symmetric_words = ["".join(word) for word in product("xy", repeat=5) if word.count("x") == 3]
    assert len(symmetric_words) == 10
    assert len({weight_five.get(word, 0) for word in symmetric_words}) > 1
    print("Class-five control: the bracket is outside the symmetric top-degree relations.")
    print("Bracket coefficients modulo 5:", sorted(weight_five.items()))

    residues = [pow(5, exponent, 11) for exponent in range(1, 6)]
    assert residues == [5, 3, 4, 9, 1]
    assert (5 - 1) % 11 != 0
    f = len(residues)
    print("Order-five Frobenius orbit modulo 11:", residues)
    print("Minimum class, relator degree, rank cap, class cap:",
          f * 4 + 1, (f - 1) * 4 + 1, f + 11 - 1, 6 * (f + 11 - 1))


if __name__ == "__main__":
    main()
