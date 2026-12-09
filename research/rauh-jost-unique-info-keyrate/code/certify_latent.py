"""Verify the second witness with a common ternary latent observation."""
from fractions import Fraction as F
import json
from pathlib import Path

from certify import certify_hull, product, signed_rows, verify


def right_solve(matrix, rhs):
    return list(zip(*signed_rows(list(zip(*matrix)), list(zip(*rhs)))))


def run(data):
    result = verify(data)
    prior = list(map(F, data["prior"]))
    s, y, matrix, eve = [[[F(v) for v in row] for row in data[key]]
                         for key in ("s_given_j", "y_given_j", "matrix", "latent_to_eve")]
    auxiliary = right_solve(matrix, eve)
    assert all(min(row) > 0 and sum(row) == 1 for row in eve + auxiliary)
    pair_rows = []
    for a in range(3):
        for b in range(3):
            mass = [prior[j]*s[j][a]*y[j][b] for j in range(3)]
            pair_rows.append([v/sum(mass) for v in mass])
    latent = right_solve(auxiliary, pair_rows)
    assert all(min(row) > 0 and sum(row) == 1 for row in latent)
    assert product(latent, auxiliary) == pair_rows
    assert product(latent, eve) == product(pair_rows, matrix)
    endpoint = [[(1-F(1,1000))*v+F(1,3000) for v in row] for row in matrix]
    return {"source": result, "triangle": certify_hull(auxiliary, endpoint, 0),
            "minimum_latent_probability": str(min(map(min,latent))),
            "auxiliary_given_latent": [[str(v) for v in row] for row in auxiliary]}


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    result = run(json.loads((root / "data/latent-candidate.json").read_text()))
    print(json.dumps(result, indent=2))
