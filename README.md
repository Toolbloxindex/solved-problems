# Positive hyperbolic periodic orbits in fully open reaction paths with everywhere Hurwitz Jacobians

Murad Banaji (Appl. Math. Comput. 325, 2018, Conjecture 5.2) asked whether a fully open chemical reaction network whose Jacobian has no purely imaginary eigenvalues at any positive concentration for any rate vector in a scaling-invariant kinetic family can admit a positive periodic orbit. For every species count $n \ge 4$, this development disproves Conjecture 5.2 using the fully open path network on $n$ species with $2n + 2(n - 1)$ reactions ($0 \to X_i$, $X_i \to 0$, $X_{k+1} \to X_{k+1} + X_k$, and $X_k + X_{k+1} \to X_k$): every Jacobian under complete positive general kinetics (Banaji Definition 3.4) is Hurwitz throughout $\mathbb{R}_{>0}^n$, yet there exists a complete smooth general kinetics (Banaji Definition 3.5, globally $C^\infty$ on $\mathbb{R}^n$) generating a positive hyperbolic periodic orbit along which all $n$ species vary.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25071422](https://doi.org/10.5281/zenodo.25071422) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/banaji-fully-open-crn-no-imaginary-eigenvalues/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `banaji_path_jacobian_everywhere_hurwitz` | For every $n \in \mathbb{N}$, every complete positive general kinetics $v$ on `pathNetwork n`, and every $x \in \mathbb{R}_{>0}^n$, the Jacobian matrix $J_F(x)$ is Hurwitz (every complex eigenvalue has $\operatorname{Re}(\mu) < 0$). |
| `banaji_path_disproves_conjecture_5_2` | For every $n \ge 4$, `pathNetwork n` has everywhere-Hurwitz Jacobians for all positive general kinetics and admits a complete smooth general kinetics with a positive hyperbolic periodic orbit in which every species is nonconstant. |
| `banaji_smooth_orbit_everywhere_hurwitz` | For every $n \ge 4$, the realizing smooth general kinetics simultaneously satisfies positive general kinetics, has an everywhere-Hurwitz Jacobian on $\mathbb{R}_{>0}^n$, and generates the positive hyperbolic periodic orbit. |
| `banaji_one_species_path_impossible` | For $n = 1$, `pathNetwork 1` admits no positive hyperbolic periodic orbit under any complete positive general kinetics. |

The proof in [BanajiCRN](BanajiCRN.lean) establishes the tridiagonal diagonal-similarity Hurwitz property ([TridiagHurwitz.lean](BanajiCRN/TridiagHurwitz.lean)), Banach-space Volterra implicit function theorem ([VolterraIFT.lean](BanajiCRN/VolterraIFT.lean)), Floquet monodromy factorization ([PeriodicMonodromy.lean](BanajiCRN/PeriodicMonodromy.lean)), exact 4D resonant averaging and $n = 4$ orbit construction ([ResonantAveraging.lean](BanajiCRN/ResonantAveraging.lean), [FourSpeciesOrbit.lean](BanajiCRN/FourSpeciesOrbit.lean)), and inductive hyperbolic continuation $n \to n + 1$ ([HyperbolicContinuation.lean](BanajiCRN/HyperbolicContinuation.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-banaji-crn-hyperbolic-orbits.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and defines the path network, kinetic classes, ODE, Jacobian, Hurwitz condition, and positive hyperbolic periodic orbits. [Solution.lean](Solution.lean) proves all four theorems via `BanajiCRN` and prints their axiom dependencies, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
