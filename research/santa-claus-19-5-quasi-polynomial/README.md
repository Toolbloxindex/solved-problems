# A Constructive `(19/5 + eps)`-Approximation for Restricted Santa Claus in Quasi-Polynomial Time and Exact Barriers

* **Author:** Tomás Correia (`research@tomdco.com`, ORCID `0009-0002-4052-4142`)
* **Edition:** v1.0 (19 December 2026, 12 pp., `amsart` house style matching Zenodo 25118710)
* **Verification:** Standalone zero-float, zero-solver Python 3.9+ suite (`bash verify/replay.sh`, `47.7s` wall clock, `268 MiB` peak RSS)

## Main Results

1. **Theorem 1 (Constructive `(19/5 + eps)`-approximation in quasi-polynomial time):** For every fixed rational `0 < gamma <= 1/10`, a deterministic sparse-stack decision search either produces an integral allocation of value at least `1` per player or certifies Configuration-LP infeasibility at `alpha = 19/5 + gamma` in `N^{O_gamma(log N)}` time without solving the CLP. Integer binary search after denominator clearing yields a deterministic `(19/5 + eps)`-approximation (`3.8 + eps`) in `N^{O_eps(log N)}` time, strictly beating both Polacek and Svensson's `4 + eps` quasi-polynomial barrier and Cheng and Mao's non-constructive `99/26` (`3.8077`) local-search bound.
2. **Theorem 2 (Exact sharpness of `19/5` for additive size pricing):** No additive item-size price `P : (0, 1) -> R` (even discontinuous) satisfies the two local inequalities at any `alpha < 19/5` and `g >= 1`, proved by an elementary finite `k`-round chain contradiction (`1/2 <= P(1/3 - d) <= 2/5`).
3. **Theorem 3 (Matching `N^{Omega(log N)}` lower bound under pivotal priority):** An explicit gated reset tower family of `O((m + 1) 8^{d+1})` players and items (`N = 2^{O(d)}` at `m = 3 * 2^d`) admits legal sequential sparse-stack executions taking `2^{d(d-1)} = N^{Omega(log N)}` transitions even when free moves have strict priority, pivotal singles are mandatory before any full branching build, and newly pivotal stored proposals convert immediately.
4. **Theorem 4 (Conditional polynomial `3.9`-approximation and structural barriers):**
   - **(a)** Inside Cheng and Mao disjoint-path batching, at least `1/10` good old blockers yields a polynomial-time `3.9`-approximation (unconditional when no thin item lies in `(7/10, 1)`).
   - **(b)** Explicit polynomial `< 4` obstructions: four-strand crossed-branch family (`S = 5 + D`, `3S - w_0(U) = 7`, `z_next = 4`, `2^t` reachable stable states, surviving contraction, pivotal priority, same-blocker preference, and own-component top-ups); non-submodularity `[1, 1, 1, 2]` of 1-occupied + 1-free selectable pairs plus lazy-subset infeasibility; and fixed disjoint triple compression rank collapse (`rank = 1` from `m` real sources on an all-good prefix).
   - **(c)** Exact all-phase `13/4` optimality for the multi-phase topological schedule LP (dual `(1/4, 3/8, 3/8, 1/2, 1/2, 1)`), optimal incidence price `h(x) = 2x/(1 + x)` (`kappa <= 1`, `5/36` separable obstruction), and weighted conjugate Laplacian bound `W / Lambda <= 9/5` on the 15-vertex triangle-pair graph (`b_1 = 12`, `eta = 2`, `478/512` subsets).

## Files

* `paper.tex`, `paper.pdf`: Complete 12-page `amsart` manuscript (`belousov_lint.py`: 0 errors, 0 warnings).
* `REPLAY.md`: Exact reproduction instructions and verification timings.
* `verify/replay.sh`: Zero-float, zero-solver Python 3.9+ verification suite (`13` modules across `verify/step2/`, `verify/step1/`, and independent clean-room verifier `verify/verify_blind.py`).
