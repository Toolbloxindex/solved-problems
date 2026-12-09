"""Check the replay scope and independent published coefficient vectors."""
import json
from pathlib import Path
import sys

# OEIS A085517, A010463, A109477 and A109486. Each lists even weights
# (every fourth power for A109477).
PUBLISHED = {
    (4, 3): (2, [1, 0, 0, 48, 30, 48, 0, 0, 1]),
    (5, 3): (2, [1, 0, 0, 992, 10540, 60512, 228160, 446400, 603942,
                 446400, 228160, 60512, 10540, 992, 0, 0, 1]),
    (5, 5): (4, [1, 0, 0, 496, 1054, 496, 0, 0, 1]),
    (6, 7): (2, [1, 0, 0, 0, 0, 0, 0, 8064, 30828, 631680, 1128960,
                 14022144, 14629440, 105057792, 65046016, 282933504,
                 106764966, 282933504, 65046016, 105057792, 14629440,
                 14022144, 1128960, 631680, 30828, 8064, 0, 0, 0, 0, 0, 0, 1]),
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def main():
    rows = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
    keys = [(row["m"], row["t"]) for row in rows]
    require(keys == [(m, t) for m in range(1, 8)
                     for t in range(1, (1 << (m-1)) + 1)], "wrong scope")
    for row in rows:
        k = row["d_prime"].bit_length() - 1
        require(row["dual_anf_degree"] <= k-1, row)
        require(row["dual_dimension"] + row["primal_dimension"] == 1 << row["m"], row)
        cap = 43 if row["m"] < 7 or (row["m"], row["t"]) == (7, 7) else 36
        expected = [side for side in ("dual", "primal") if row[f"{side}_dimension"] <= cap]
        require(row.get("enumerated", []) == expected, row)
    for key, (step, known) in PUBLISHED.items():
        row = rows[keys.index(key)]
        expanded = [0] * ((1 << key[0]) + 1)
        expanded[::step] = known
        require(row["weights"] == expanded, key)
    print("m  inclusion  nontrivial  exact  exact dual  omitted")
    for m in range(1, 8):
        selected = [row for row in rows if row["m"] == m]
        exact = sum("weights" in row for row in selected)
        print(m, len(selected), sum(row["d_prime"] < 1 << m for row in selected),
              exact, sum("dual" in row.get("enumerated", []) for row in selected),
              len(selected)-exact, sep="\t")
    print("Published full coefficient vectors matched:", len(PUBLISHED))


if __name__ == "__main__":
    main()
