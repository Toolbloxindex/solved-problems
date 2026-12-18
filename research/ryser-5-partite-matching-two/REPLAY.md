# Standalone Zero-Float Verification Replay (`ryser-5-partite-matching-two` v1.0)

- **Zenodo Record:** `10.5281/zenodo.25399625` (Concept `10.5281/zenodo.25399624`)
- **PDF SHA-256:** `af7eb7198c45715351b59b6a27383a47398eef6f82d64dd711ca87b267c79911`
- **TeX SHA-256:** `695c514538541664f74a0f3bf109744f91b776176b0155c02ec8e7fdf07e1a94`
- **Replay Command:** `bash verify/replay.sh` (requires Bash, `g++` with C++17, and Python 3.10+; zero external packages, zero SAT/LP solvers, zero floating-point arithmetic)

## Verified Four-Stage Replay (Exit Code `0`, ~2m 01s)

1. **Stage 1 (Zero-Float and Hygiene Audit):** Verifies all `29` source files (`*.py`, `*.cpp`, `*.hpp`, `*.sh`) contain `0` float literals, `0` `float`/`double` types, `0` `ast.Div` division operators, `0` em dashes, and `0` three-hyphen sequences.
2. **Stage 2 (Primary Full End-to-End Replay, `verify/codex_step3/replay.sh`):** Recompiles all C++17 checkers with `-UNDEBUG` and verifies from scratch:
   - Tuza's `(5, 1)` bound (`tuza.cert`: `64` seeds, `72` queries) and intersecting catalog (`five.cert`: `550` seeds, `584` queries; `probe4/5/6.txt`: `18 / 17 / 1` survivors).
   - Local six-row closure (`local6.cert`: `5,783` nodes / `4,096` leaves; `symmetry.py`: `512` representatives, `0` unmatched; `six.cert`: `1,000,854` queries, height `8`) and five-row extensions (`bad5.cert`: `3,947` excluded, `good5`: `3,856` retained).
   - Exhaustive nine-row census (`census.cpp` + `tally.sh`: `34,658,543` encodings -> `13,864,078` -> `1,104,726` -> `14,584` roots across `14,482` hash buckets).
   - Pre-ten-row rounds (`proof1..3.cert`: `14,584 -> 946 -> 636 -> 542`), ten-row closure (`a10.cert`: `54` extensions across `10` orbits, `5,077` queries, proving `p_I(H) = 9`), post-ten-row rounds (`proof5..11.cert`: `542 -> 311`), and exceptional triple projection (`bridge.cpp`: `11,748` candidates, `765` queries -> `310` bipartite patterns).
   - Final nine-round elimination (`round1.cert` through `round9.cert`): `310 -> 120 -> 84 -> 54 -> 38 -> 20 -> 5 -> 3 -> 1 -> 0` (`297,295` total queries: `277,436` single, `19,859` pair, `451` nonempty pair queries, `240,353` pair replies, max height `14`, `516` hash collisions conservatively retained, `3,189` local-row queries).
3. **Stage 3 (Independent Zero-Shared-Code Step 3 Re-Verifier, `verify/independent/indep_verify_step3.cpp`):** Replays all `310/310` trees from scratch across 6 shards without sharing a single header with `codex_step2/` or `codex_step3/`, using explicit `array<int, 5>` rows and explicit Kuhn maximum bipartite matching on every augmentation rejection (`4,345/4,345` confirmed matching size `>= 10`, `0` false rejections, peak fresh bit allocation `9/14`).
4. **Stage 4 (Sharpness Verification, `verify/verify_ag24_sharpness.py`):** Verifies directly over `GF(4)` that two vertex-disjoint copies of `AG(2, 4)` form a 5-partite, 5-uniform hypergraph with `32` edges, `40` vertices (`8` per part), `nu(H) = 2` (checked over all `4,960` edge triples), and `tau(H) = 8` (checked over all `1,140` vertex triples per copy).
