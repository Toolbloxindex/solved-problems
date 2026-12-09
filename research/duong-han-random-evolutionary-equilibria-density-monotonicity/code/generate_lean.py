"""Translate the integer coefficient table into three Lean positivity lemmas."""
import json
from pathlib import Path


def coefficient_term(i, value):
    if i == 0:
        return str(value)
    return f"{value} * k" + (f"^{i}" if i > 1 else "")


def expression(terms, shift):
    rows = {}
    for (i, j), value in terms:
        rows.setdefault(j-shift, []).append(coefficient_term(i, value))
    parts = []
    for j, coefficients in sorted(rows.items()):
        row = "(" + " + ".join(coefficients) + ")"
        if j:
            row += " * w" + (f"^{j}" if j > 1 else "")
        parts.append(row)
    return " +\n    ".join(parts)


def main():
    data = json.loads(Path("data/certificates.json").read_text())["certificates"]
    output = ["import Mathlib.Tactic", "import Mathlib.Analysis.Real.Sqrt", "", "namespace DuongHan", ""]
    for name in ("quartic", "first", "second"):
        shift = int(name == "quartic")
        output += [
            f"def cert_{name} (k w : ℝ) : ℝ :=",
            "    " + expression(data[name], shift),
            "",
            f"theorem cert_{name}_pos (k w : ℝ) (hk : 0 ≤ k) (hw : 0 ≤ w) :",
            f"    0 < cert_{name} k w := by",
            f"  unfold cert_{name}",
            "  positivity",
            "",
        ]
    output += ["end DuongHan", ""]
    Path("code/Certificates.lean").write_text("\n".join(output))


if __name__ == "__main__":
    main()
