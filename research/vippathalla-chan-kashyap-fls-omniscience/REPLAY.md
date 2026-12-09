# Finite checks for the secure omniscience proofs

The companion archive contains standard-library Python code. The scripts use exact finite-field arithmetic on the supplied prime-field examples. The rank search enumerates reduced-row-echelon transcript spaces. The second program checks recoverability and the size of each conditional fiber by direct state enumeration and computes five deterministic one-sample decision-tree optima by memoized subset recursion. The ternary four-direction fixture preserves one secret bit on exactly two of nine states. These finite checks illustrate the written proofs.

With Python 3.14.4, unpack the replay archive and run from its root:

~~~sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/run_linear.py
nice -n 10 python3 -B code/verify.py
~~~

The first command verifies the supplied input and output files before replay. The scripts regenerate the two data logs. CPU timings in both logs vary. The archived results describe 19 checked linear witnesses and five nonlinear decision-tree optima. The data are JSON or newline-delimited JSON, with field order, local observations, transcript forms or decision trees, and verification outputs. The original binary and ternary two-copy triangle scans used approximately 0.9 and 14.8 CPU seconds on an Intel Core i5-10400.

The general theorems have written proofs. Independent AI review replayed the fixtures and separately generated tests over additional finite fields. Human specialist review and Lean verification are pending.
