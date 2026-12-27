# A 1.913-competitive randomized online algorithm for makespan minimization on identical machines

This formalization improves Susanne Albers's 24-year-old STOC 2002 randomized upper bound (`1.916`) for non-preemptive online makespan minimization on $m$ identical parallel machines against an oblivious adversary down to $1913/1000 = 1.913$ for every $m \ge 10{,}000$, and gives an explicit finite-rounding refinement of Jianan Lin's November 2026 lower bound valid from $m \ge 10{,}000$ onward.

The upper bound uses an $(11/20, 9/20)$ mixture of two coordinated deterministic schedules whose load caps are coupled through the top $(1 - k)m$ loads of the first schedule, analyzed via a variable-omitted-excess potential, synchronized critical-crossing charging, and a pure-kernel fixed-point ODE interval cover (`276` outer intervals and `5,417` certified inner boxes verified by kernel `rfl` with zero `native_decide`).

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper v2.0, DOI 10.5281/zenodo.25408312](https://doi.org/10.5281/zenodo.25408312) · [Source Lean 4.37.0-rc1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/randomized-online-makespan-1913/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of valid positive job sequences (`ValidJobs`), irrevocable prefix-dependent deterministic online algorithms (`DetAlg`, `loadsOf`, `makespan`), finite randomized mixtures (`RandAlg`, `expectedMakespan`), minimum offline makespan (`OPT`), competitiveness (`IsCompetitive`), and the optimal randomized competitive ratio (`R_m`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `randomized_makespan_upper_1913` | Theorem 1: for every integer $m \ge 10{,}000$, $R_m \le 1913/1000 = 1.913$, achieved by a $(11/20, 9/20)$ randomized mixture of two deterministic online schedules. |
| `randomized_makespan_lower_158337` | Theorem 2: for every integer $m \ge 10{,}000$, $R_m \ge 9896104151/6250000000 - 1/m = 1.58337666416 - 1/m$. |
| `randomized_makespan_asymptotic_bounds` | Asymptotic corollary: $9896104151/6250000000 \le \liminf_{m \to \infty} R_m \le \limsup_{m \to \infty} R_m \le 1913/1000$. |

The complete proof library lives in [RandomizedMakespan1913](RandomizedMakespan1913.lean): [Defs.lean](RandomizedMakespan1913/Defs.lean) and [Reduction.lean](RandomizedMakespan1913/Reduction.lean) define the online model, coordinated schedules, and prefix reduction; [ODEFlow.lean](RandomizedMakespan1913/ODEFlow.lean), [Potential.lean](RandomizedMakespan1913/Potential.lean), and [UpperBound.lean](RandomizedMakespan1913/UpperBound.lean) prove Theorem 1 using the pure-kernel cover in [Cert/Checker.lean](RandomizedMakespan1913/Cert/Checker.lean), [Cert/Soundness.lean](RandomizedMakespan1913/Cert/Soundness.lean), [Cert/Cover.lean](RandomizedMakespan1913/Cert/Cover.lean), and `Cert/Shard01.lean` through `Cert/Shard34.lean`; [LowerBoundPacking.lean](RandomizedMakespan1913/LowerBoundPacking.lean) and [LowerBound.lean](RandomizedMakespan1913/LowerBound.lean) prove Theorem 2.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=3 lake build Challenge Solution
lake comparator --config=comparator-randomized-makespan-1913.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the three theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [RandomizedMakespan1913](RandomizedMakespan1913.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-randomized-makespan-1913.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
