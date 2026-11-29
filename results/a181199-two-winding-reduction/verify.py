"""Exact arithmetic controls for the three-row and two-index reductions."""

from pathlib import Path
from runpy import run_path

directory = Path(__file__).parent
for name in ("check_source_factorization.py", "check_mixed_height.py", "check_winding_formula.py"):
    run_path(str(directory / name), run_name="__main__")
print("PASS")
