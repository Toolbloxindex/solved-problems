# Standalone Zero-Float Verification Bundle

This directory reproduces every finite algebraic, combinatorial, and numerical certificate used in the companion manuscript *Woodall's Conjecture at Dicut Size Three: Binary Rigidity, All-Rank Paving Packing, and Finite-Field Prescriptions* (`paper.tex`).

## Requirements

* Bash, standard Python 3 (version 3.10+ with `int.bit_count()`), and a C++17 compiler (`g++`).
* Zero external Python packages, zero SAT or LP solvers, and zero floating-point arithmetic.

## Running the Full Verification

```bash
bash replay.sh
```

Typical runtime is approximately 100 seconds (30 seconds for all-rank paving certificates, 65 seconds for the six exhaustive finite-field projective censuses, and 5 seconds for small rank-3 systems, named diagnostics, realizations, sharpness, and phase-transition checks).

## File Manifest

* `replay.sh`: Master runner executing all five verification suites plus an AST check confirming zero floating-point constants, zero floating-point divisions, zero em dashes, and zero triple hyphens across the entire bundle.
* `verify_paving.py` and `paving_certs/`: Exact integer and rational verification of Theorem 2 (All-Rank Paving Woodall): rank-3 extremal line configurations, matching-cover prices `w_k(b)` for `k = 3..30`, 12 integer Farkas duals on `103,872` trace-center lists for `r = 4..14`, 48 joint integer Farkas duals for `r = 15..62` (including integer Delsarte polynomial certificates `code15.json` through `code23.json`), exact integer ball/shadow bounds for `r = 63..1999`, and exact integer power checks for the analytic entropy tail `r >= 2000`.
* `small.py`: Exact rank-3 line-system prescription check for `n = 5..9` (`1`, `30`, `696`, `17354`, `1262322` terminal lists).
* `diagnostics.py` and `named.json`: Exact GF(3) and GF(4) named matroid diagnostics (`W^4`, 9-point `extra line`, `P_8`, `T_8`, `J`, ternary Golay `M(G_{12})`, `J_{10}`, Reid lift, `M^*(K_{3,3})` extensions, spikes).
* `census.cpp`, `census.py`, and `run34.log` through `run54.log`: Exhaustive zero-float projective extension search with explicit `GL(r, q)` isomorphism checks verifying the prescription property (Theorem 3(vi)) for all 3-connected pieces over `GF(3)` (`r <= 6`), `GF(4)` (`r <= 5`), and `GF(5)` (`r <= 4`), covering `373,339` weight masks with `0` unresolved.
* `verify_realizations_and_sharpness.py`: Exact integer and rational verification of doubled-spoke wheels `W_3, W_4`, simple zero-inactive-source whirls `D(W^3..5)`, the infinite non-binary non-SBO non-paving ternary family `D(T_k)` (`lambda = 3` for `k = 4..8`, exact active matroid `M_1(D(T_4))` across all `2^{18}` source cuts, `U_{2,4}` minor, non-SBO witness, diagonal prescriptions for `k = 4..6`), the non-ternary quaternary realization `D_{34a}` (`U_{2,5}` minor, exact `2^{15}` source cuts), zero-float Gilbert-Varshamov sparse paving barriers (`r = 26, m = 78`; `r = 1024, delta = 40`; `r = 65536, delta = 54`), the exhaustive `K_8` sparse-paving covering lemma (`k_8 = 7`, `384` half-`AG(3, 2)` covers, `m_2 >= 20`) and exact `Fraction` thresholds for `delta = 3..10`, the repaired Weighted Parity Lemma (`1 - w_e / 3` star weights) on `W^3`, and the 2-connected graph `P` fact for `n = 4, 5, 6`.
