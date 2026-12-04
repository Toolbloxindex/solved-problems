"""Replay the affine witness and compute a fresh stabilizer's rational H_1."""
import json
from collections import Counter
from math import gcd
from pathlib import Path


P, R = 29, 12
DEGREE = P * (P - 1)
WITNESS = "BBabbbbaBAbbABB"
RELATORS = ("aa", "b" * P, "ababab", ("b" * R + "a" + "B" * (2 * R) + "a") * 2)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def multiply(left, right):
    """Multiply monomial matrices, whose rows store a column and a degree."""
    return tuple(
        (right[column][0], degree + right[column][1])
        for column, degree in left
    )


def replay(path):
    data = json.loads(path.read_text())
    require((data["p"], data["r"]) == (P, R), "unexpected presentation")
    require(data["loop"] == {"word": WITNESS, "shift": 1}, "unexpected witness")
    require(len(data["permutations"]) == 2, "expected two generators")
    weights = data["weights"]
    require(len(weights) == 2 * DEGREE, "unexpected weight count")
    require(all(type(weight) is int for weight in weights), "non-integer weight")
    identity = tuple((index, 0) for index in range(DEGREE))
    matrices = {}
    for offset, (letter, permutation) in enumerate(zip("ab", data["permutations"])):
        require(all(type(point) is int for point in permutation), "non-integer column")
        require(sorted(permutation) == list(range(DEGREE)), "invalid permutation")
        rows = tuple(zip(permutation, weights[offset::2]))
        inverse = sorted((column, row, -degree) for row, (column, degree) in enumerate(rows))
        matrices[letter] = rows
        matrices[letter.upper()] = tuple((row, degree) for _, row, degree in inverse)

    def evaluate(word):
        result = identity
        for letter in word:
            result = multiply(result, matrices[letter])
        return result

    for index, word in enumerate(RELATORS, start=1):
        require(evaluate(word) == identity, f"relator {index} fails")
    require(evaluate(WITNESS)[0] == (0, 1), "witness does not act by t at row 0")
    print(f"Affine replay: four relators are identity in {DEGREE} rows, witness sends row 0 to t times itself")


def extension_action():
    """Compute on the non-rational elements of F_29[s]/(s^2-2)."""
    require(pow(2, (P - 1) // 2, P) == P - 1, "2 must be a nonsquare")
    points = [(x, y) for x in range(P) for y in range(1, P)]
    labels = {point: index for index, point in enumerate(points)}
    actions = {letter: [] for letter in "abB"}
    for x, y in points:
        inverse_norm = pow((x * x - 2 * y * y) % P, -1, P)
        actions["a"].append(labels[(-x * inverse_norm % P, y * inverse_norm % P)])
        actions["b"].append(labels[((x + 1) % P, y)])
        actions["B"].append(labels[((x - 1) % P, y)])
    return actions


def tree_edges(actions):
    tree = set()
    seen = {0}
    queue = [0]
    for point in queue:
        for index, letter in enumerate("ab"):
            destination = actions[letter][point]
            if destination not in seen:
                seen.add(destination)
                queue.append(destination)
                tree.add(2 * point + index)
    require(len(queue) == DEGREE, "action is not transitive")
    return tree


def cellular_rows(actions, tree):
    """Collapse the tree in the presentation cover and lift every 2-cell."""
    for word in RELATORS:
        for start in range(DEGREE):
            point = start
            row = Counter()
            for letter in word:
                destination = actions[letter][point]
                if letter == "B":
                    row[2 * destination + 1] -= 1
                else:
                    row[2 * point + (letter == "b")] += 1
                point = destination
            require(point == start, "relator fails on the independently built action")
            yield {edge: value for edge, value in row.items() if edge not in tree and value}


def rational_rank(rows):
    """Fraction-free elimination, with gcd normalization over the integers."""
    pivots = {}
    for row in sorted(rows, key=len):
        while row:
            column = min(row)
            pivot = pivots.get(column)
            if pivot is None:
                pivots[column] = row
                break
            a = row[column]
            b = pivot[column]
            common = gcd(a, b)
            numerator = {
                edge: (b // common) * row.get(edge, 0) - (a // common) * pivot.get(edge, 0)
                for edge in row.keys() | pivot.keys()
                if edge != column
            }
            divisor = gcd(*numerator.values())
            row = {edge: value // divisor for edge, value in numerator.items() if value}
    return len(pivots)


def main():
    require(R * R % P == P - 1, "r is not a square root of -1")
    campaign = Path(__file__).resolve().parents[1]
    replay(campaign / "data/G29.action.json")

    actions = extension_action()
    tree = tree_edges(actions)
    columns = 2 * DEGREE - len(tree)
    rows = list(cellular_rows(actions, tree))
    rank = rational_rank(rows)
    require(columns - rank == 2, "unexpected rational first Betti number")
    print(f"Fresh action: index {DEGREE}, {len(rows)} relator lifts, {columns} columns, rank {rank} over Q")
    print(f"Stabilizer: dim H_1(-; Q) = {columns - rank}, so G_29 is infinite")


if __name__ == "__main__":
    main()
