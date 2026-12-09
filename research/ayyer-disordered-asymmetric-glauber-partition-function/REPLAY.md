# Verification replay

Use Python 3.14 and Lean 4.33.1. Set GLAUBER_LEAN to the Lean binary and GLAUBER_FC_ROOT to a checkout with the accompanying prebuilt Mathlib package and its dependencies under .lake/packages. The Lean log records the pinned Mathlib revision and axiom audit.

    sha256sum -c SHA256SUMS
    nice -n 10 python3 -I -B code/check.py
    nice -n 10 python3 -I -B code/check.py 1 --residues-at 1
    nice -n 10 python3 -I -B code/crosscheck.py
    nice -n 10 bash code/replay-lean.sh

The symbolic replay reports zero stationarity residuals and denominator list [1] after clearing each stationary weight. At length 5 all 15 factors have rank-two residues and no higher kernel pole. JSON Lines files give the tested lengths, pivot counts, fixture outcomes and run resources. CPU times and peak memory can vary. The rational solver compares all moments with the Pfaffian recurrence at three positive integer rate fixtures per size through length 5. The Lean log lists the seven lemmas and their axioms. The all-length theorem is proved in the paper.

Mathlib: [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4), Apache-2.0.
