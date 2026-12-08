"""Replay the five-variable embedded-line illustration from the manuscript."""

import json

from replay import Macaulay, coordinate_powers, forms, order


if __name__ == "__main__":
    f = forms(5, 2, {"02": 1, "22": 1}, {"03": 1, "33": 1},
              {"04": 1, "44": 1},
              {"22": 1, "33": 1, "44": 1, "23": 2, "24": 2, "34": 2}, {})
    macaulay = Macaulay(5, 2)
    coefficients = macaulay.pencil(f, coordinate_powers(5, 2))
    assert coefficients[-1] == (-1) ** macaulay.degree
    assert order(coefficients) >= 5
    print(json.dumps({"f": f, "coefficients": coefficients, "order": order(coefficients)}))
