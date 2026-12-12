# Verification

The toolchain is pinned to Lean 4.33.1 (`leanprover/lean4:v4.33.1`) with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The library compiles with `-DwarningAsError=true`, `autoImplicit = false`, and `relaxedAutoImplicit = false`. The default target imports the full theorem library together with the dependency audit.

## Result

| Check | Result |
| --- | --- |
| Clean default build | Succeeded with 2,838 Lake jobs, zero warnings and zero errors |
| Project modules built | 99 of 99 (`module`-compliant Lean 4 files) |
| Lean source | 10,312 lines total, largest file `Tiles.lean` at 218 lines |
| Peak RSS during clean build | 1,449,292 KiB (about 1.38 GiB) |
| Dependency audit | 109 of 109 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]` |
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`) | Zero matches |

## Reproduction

From this directory (`verify/lean4/`):

```bash
lake exe cache get
lake build
```

## Dependency audit

[`AxiomsCheck.lean`](EvoMoranAsymptotics/AxiomsCheck.lean) imports the public theorem groups (`SharpSuppression`, `UniversalRigidity`, `AmplifierSpeed`) and runs `#print axioms` on all 78 public `theorem` declarations and 31 supporting results (109 total), covering existence and uniqueness of fixation and absorption times, both drift tests, the sharp lower and upper bounds, `sharp_min_fixation_asymptotics`, universal suppression, `two_fitness_separation`, `two_fitness_rigidity`, `optimal_forces_polynomial`, `strong_amplification_tradeoff`, and `vanishing_extinction`. Every audited declaration uses only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
