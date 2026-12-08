"""Replay the Hilbert-series arithmetic in the regularity-three result."""

from collections import defaultdict
from pathlib import Path
import re


def multiply(left, right):
    product = defaultdict(int)
    for i, a in left.items():
        for j, b in right.items():
            product[i + j] += a * b
    return dict(product)


def differences(q, b):
    hilbert = dict(enumerate((1, 3, 6 - q, b)))
    reversed_hilbert = {-i: value for i, value in hilbert.items()}
    difference_factor = {0: 1, -1: -1}
    euler = multiply(hilbert, reversed_hilbert)
    for _ in range(3):
        euler = multiply(euler, difference_factor)
    delta = {
        degree: hilbert.get(degree, 0) - hilbert.get(-3 - degree, 0)
        - euler.get(degree, 0)
        for degree in range(-6, 4)
    }
    assert all(value == -delta[-3 - degree] for degree, value in delta.items())
    assert delta[2] == delta[3] == 0
    values = tuple(delta[i] for i in (-1, 0, 1))
    return values, 3 * sum(hilbert.values()) - sum(map(abs, values))


def main():
    report = Path(__file__).resolve().parents[1] / "RESULT-2.md"
    row = re.compile(
        r"^\| (\d+) \| (\d+) \| \\\(\((-?\d+),(-?\d+),(-?\d+)\)\\\) "
        r"\| \\\((-?\d+)\\\) \|$",
        re.MULTILINE,
    )
    rows = [tuple(map(int, match)) for match in row.findall(report.read_text())]
    assert len(rows) == 9
    checked = set()
    for q, b, d1, d2, d3, room in rows:
        checked.add((q, b))
        assert differences(q, b) == ((d1, d2, d3), room)
        print(f"q={q}, b={b}: differences {(d1, d2, d3)}, remaining dimension {room}")
    assert checked == {
        (1, 1), (1, 5), (1, 6), (1, 7), (2, 0), (2, 5), (3, 1), (3, 3), (3, 4),
    }
    assert all(2 * 4 > differences(3, b)[1] for b in (1, 3))
    ci = multiply(multiply({0: 1, 1: 1}, {0: 1, 1: 1, 2: 1}), {0: 1, 1: 1, 2: 1})
    for b in (2, 3, 4):
        h = (1, 3, 5, b)
        p = tuple(ci[i] - (h[5 - i] if i >= 2 else 0) for i in range(6))
        assert p == (1, 3, 5 - b, 0, 0, 0)
    print("Verified 9 tangent rows, 2 socle tests and 3 short-link Hilbert vectors.")


if __name__ == "__main__":
    main()
