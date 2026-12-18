# Standalone Zero-Float Verification Replay (`woodall-tau3-binary-paving-dijoins` v1.0)

- **Zenodo Record:** `10.5281/zenodo.25398625` (Concept `10.5281/zenodo.25398624`)
- **PDF SHA-256:** `93b0cf930fbb6f60625731f210b10e1966cb51cf160c3925b8eff017790c6363`
- **TeX SHA-256:** `f52bc00bc66d2d12c1b87488918f7ec520bbb9cf91940dc13a54150168880949`
- **Replay Command:** `bash verify/replay.sh` (requires Bash, Python 3.10+, and `g++` with C++17; zero external Python packages, zero SAT/LP solvers, zero floating-point arithmetic)

## Verified Checks (Exit Code `0`, ~2m 09s)

1. `verify/verify_paving.py` + `verify/paving_certs/`: All-rank paving verification (rank 3, matching prices `3 <= k <= 30`, 12 integer Farkas duals on `103,872` lists for `4 <= r <= 14` with max `99,088,145,896,718 / 10^14`, 48 joint duals for `15 <= r <= 62` with max `998,563 / 10^6`, exact integer bounds for `63 <= r <= 1999`, and analytic entropy tail `r >= 2000`).
2. `verify/small.py`: Rank-3 terminal line-system prescriptions across `n = 5..9` (`1`, `30`, `696`, `17,354`, `1,262,322` terminal lists).
3. `verify/diagnostics.py` + `verify/named.json`: Named `GF(3)` and `GF(4)` bridge-enlargement and line-share diagnostics.
4. `verify/census.py` + `verify/census.cpp`: Exhaustive projective census over `GF(3)` (`r <= 6`: `56,646` masks), `GF(4)` (`r <= 5`: `253,514` masks), and `GF(5)` (`r <= 4`: `63,179` masks), total `373,339` weight masks, `0` unresolved, exact byte-for-byte match to `run34.log`..`run54.log`.
5. `verify/verify_realizations_and_sharpness.py`: Exact verification of doubled-spoke wheels `W_3, W_4`, simple zero-inactive-source whirls `D(W^3)..D(W^5)`, ternary non-SBO non-paving `D(T_k)` (`k = 4..8` 3-EC, `k = 4` exact 228 active bases, `U_{2,4}` minor, non-SBO, diagonal prescriptions `k = 4..6`), quaternary `D_{34a}` (247 active bases, `U_{2,5}` minor), zero-float Gilbert-Varshamov barriers at `(26, 78)`, `(1024, 2088)`, `(65536, 131126)`, `K_8` covering lemma (`k_8 = 7`, 384 half-`AG(3,2)`, `m_2 >= 20`) and exact rational thresholds for `3 <= delta <= 10`, repaired Weighted Parity Lemma on `W^3`, and 2-connected graph `P` fact for `n = 4, 5, 6`.
6. Hygiene & AST check: `25/25` bundle files confirmed `0` floats, `0` division operators, `0` em dashes, `0` three-hyphen sequences.
