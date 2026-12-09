# Verification replay

Run from the extracted archive with Lean 4.33.1, the [pinned Mathlib build](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), and Python 3.14. For a separate installation set LTS_LEAN_TOOLCHAIN to the Lean toolchain root and LTS_LEAN_PACKAGES to the directory containing the prebuilt Mathlib package and its dependencies. Use one Lean thread and run the commands sequentially.

    sha256sum -c SHA256SUMS
    bash code/check-lean.sh
    nice -n 10 python3 -I -B code/probe.py
    nice -n 10 python3 -I -B code/probe.py growth
    nice -n 10 python3 -I -B redteam-1/check.py

The Lean kernel checks FiniteStarShuffle.finite_star_three_partition and FiniteStarShuffle.emitted_size. The axiom audit prints propext, Classical.choice, and Quot.sound for each. The source hardness, malformed-input handling, polynomial-time encoding, NP upper bound and constant-scale refinement are given in the paper.

The JSON outputs identify exact bounded searches and include deterministic frontier digests and indexed traces. A capped search yields no decision. The independent checker verifies stored traces and compares with a packing oracle and explicit interleaving enumeration.
