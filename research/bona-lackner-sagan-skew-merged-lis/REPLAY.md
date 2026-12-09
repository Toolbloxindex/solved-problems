# Replaying the verification

Extract the replay archive and run:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/reproduce.py --output replay.json
cmp replay.json data/reproduction.json
```

The Python 3.14.4 replay uses exact integers for the coefficient and inequality checks and rational arithmetic for the Sturm chains. It enumerates the avoiders through length 10, verifies the formula and the signed recurrence against Atkinson's totals through length 50, and tests 19,701 strict inequalities through length 200. It checks all real-root counts through length 29. The full campaign run took 3.31 seconds on an Intel Core i5-10400.

From the extracted archive, run `lake -d /path/to/lean-project env lean "$PWD/code/Bounds.lean"` with Lean 4.33.1 and the Mathlib revision below available in the project. The axiom audit prints the dependencies of `SkewMergedLIS.correction_bound` and `SkewMergedLIS.strict_of_bounds`. Lean verifies the auxiliary algebraic bounds. The written proof identifies the coefficients and proves the all-length result.

Mathlib repository and license: https://github.com/leanprover-community/mathlib4 (Apache-2.0), revision `0df444a360eaa60ab8c11dca51a86af692955474`.
