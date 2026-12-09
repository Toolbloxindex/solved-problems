"""Exact relator and word-language replay, extracted from the original campaign probe."""
from collections import Counter
from itertools import product
import json


def suffix_transitions(alphabet, forbidden):
    """The state is the longest suffix that is a proper forbidden-word prefix."""
    states = sorted({""} | {word[:i] for word in forbidden for i in range(1, len(word))})
    transitions = {}
    for state, letter in product(states, alphabet):
        extension = state + letter
        if not any(extension.endswith(word) for word in forbidden):
            transitions[state, letter] = max(
                (prefix for prefix in states if extension.endswith(prefix)), key=len
            )
    return transitions


def coefficients(alphabet, weights, forbidden, cutoff):
    transitions = suffix_transitions(alphabet, forbidden)
    counts = [Counter() for _ in range(cutoff + 1)]
    counts[0][""] = 1
    for degree, layer in enumerate(counts):
        for state, count in layer.items():
            for letter in alphabet:
                target = transitions.get((state, letter))
                next_degree = degree + weights[letter]
                if target is not None and next_degree <= cutoff:
                    counts[next_degree][target] += count
    return [sum(layer.values()) for layer in counts]


def powered_adjoint(letter, other, depth):
    """Keep the off-diagonal parameter symbolic as its exponent."""
    terms = {(other, 0): 1}
    for step in range(depth):
        updated = Counter()
        for (word, power), scalar in terms.items():
            updated[letter + word, power] += scalar
            updated[word + letter, power + 1] -= (-1) ** step * scalar
        terms = {term: scalar for term, scalar in updated.items() if scalar}
    return terms


def growth_certificate(cutoff):
    forbidden = ("yy", "xxxx", "xxyxx")
    relators = (powered_adjoint("y", "x", 2), powered_adjoint("x", "y", 4))
    assert relators == (
        {("yyx", 0): 1, ("xyy", 2): -1},
        {("xxxxy", 0): 1, ("xxyxx", 2): -2, ("yxxxx", 4): 1},
    )
    for relator in relators:
        assert all(any(pattern in word for pattern in forbidden) for word, _ in relator)
    blocks = ("xy", "xxyxy")
    assert not any(a.startswith(b) for a, b in product(blocks, repeat=2) if a != b)
    transitions = suffix_transitions("xy", forbidden)
    reachable = {""}
    pending = [""]
    while pending:
        start = pending.pop()
        for block in blocks:
            state = start
            for letter in block:
                assert (state, letter) in transitions
                state = transitions[state, letter]
            if state not in reachable:
                reachable.add(state)
                pending.append(state)
    return {
        "forbidden": forbidden,
        "blocks": blocks,
        "block_boundary_states": sorted(reachable),
        "relators_word_parameter_power_coefficient": [
            [[word, power, coeff] for (word, power), coeff in sorted(relator.items())]
            for relator in relators
        ],
        "quotient_hilbert_coefficients": coefficients(
            "xy", {"x": 1, "y": 1}, forbidden, cutoff
        ),
    }


if __name__ == "__main__":
    print(json.dumps(growth_certificate(32), indent=2, sort_keys=True))
