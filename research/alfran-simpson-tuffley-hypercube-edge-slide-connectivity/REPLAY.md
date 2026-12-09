# Replay the hypercube connectivity checks

Extract the replay archive and run from its root.

    sha256sum -c SHA256SUMS
    sha256sum -c data/SHA256SUMS
    nice -n 10 bash code/replay.sh

Python 3.14.4 and GCC 15.2.0 with C++17 reproduce the finite checks. The dimension-five C++ output lists each canonical quota class and its exact state count. The independent graph traversals count 629,604 admissible states across 46 classes derived from 176 nondecreasing signatures. The expected per-class C++ output is in data/independent-q5.txt.

For the Lean component replay, set CUBE_LEAN_BIN to the Lean 4.33.1 executable and CUBE_LEAN_PACKAGES to a directory of built Lake dependencies matching the repository revision below. The checker prints the axioms of the twelve audited declarations. The global theorem uses the written proof and a separate finite computation in dimension five.

Lean dependency · [mathlib4](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), Apache-2.0.
