#!/usr/bin/env bash
set -euo pipefail

sha256sum -c SHA256SUMS
export OPENBLAS_NUM_THREADS=1
nice -n 10 python3 -B - <<'PY'
import json
from pathlib import Path
import math
import subprocess
import sys


def run(args, reference):
    output = subprocess.check_output([sys.executable, "-B", *args], text=True)
    return json.loads(output), json.loads(Path("data", reference).read_text())


integer, expected = run(
    ["code/probe.py", "verify", "data/orthogonal-certificate.json"],
    "orthogonal-verification.json",
)
assert {
    name: value for name, value in integer.items() if not name.endswith("_decimal")
} == {
    name: value for name, value in expected.items() if not name.endswith("_decimal")
}
print(f"Integer certificate margin {integer['margin_lower']}")

ellipse, expected = run(["code/check_ellipses.py"], "ellipse-crosscheck.json")
for key in ("radial_angular_checks", "random_rotated_pairs"):
    assert ellipse[key] == expected[key], (key, ellipse[key])
assert ellipse["max_relative_energy_difference"] < 1e-10
assert math.isclose(ellipse["min_numeric_capacity_ratio"], expected["min_numeric_capacity_ratio"], abs_tol=1e-12)
assert ellipse["min_numeric_capacity_ratio"] > 1
print(f"Ellipse formula checks {ellipse['radial_angular_checks']}, rotated pairs {ellipse['random_rotated_pairs']}")

fft, expected = run(["code/check_fft.py"], "fft-crosscheck.json")
assert fft["matvec_checks"] == expected["matvec_checks"]
assert fft["max_matvec_disagreement"] < 2e-10
for key in ("dense_1024", "fft_1024", "fft_4096"):
    assert math.isclose(fft[key]["capacity"], expected[key]["capacity"], rel_tol=1e-9)
print(f"Dense and FFT matrix-vector checks {fft['matvec_checks']}")
PY
