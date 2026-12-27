# The first-row criterion for full support and Steinberg vanishing in unipotent tensor squares of finite general linear groups

For every positive integer $n$ and every finite field $\mathbb{F}_q$, the tensor square $U^\mu \otimes U^\mu$ of the unipotent character of $\mathrm{GL}_n(\mathbb{F}_q)$ indexed by a partition $\mu \vdash n$ contains every unipotent character $U^\tau$ if and only if the first row satisfies $\mu_1 \le \lceil n / 2 \rceil$. Whenever $\mu_1 > \lceil n / 2 \rceil$, the Steinberg multiplicity $\langle U^\mu \otimes U^\mu, \mathrm{St}_G \rangle_G$ vanishes. This resolves Conjectures 1.2 and 4.1 of Letellier and Nam (Algebraic Combinatorics 8(4), 2025).

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24988303](https://doi.org/10.5281/zenodo.24988303) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/letellier-nam-unipotent-tensor-square/verify/lean4) · [MIT license](LICENSE)

## Statements

The two classical published inputs (Green-Macdonald's Young rule relating parabolic permutation characters $\pi_\lambda$ to unipotent characters $U^\rho$ via Kostka numbers, and Letellier-Nam Theorem 2.10 specialized to the $(D_4)^r \times (A_1)^s$ root multiset) are packaged explicitly as the `UnipotentSystem F n` interface with zero global axioms. The core symmetric-group positivity criterion, parabolic Steinberg vanishing theorem, and $n = 2$ realization of `UnipotentSystem F 2` are proved unconditionally.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `letellier_nam_root_criterion` | Unconditionally, for all $\mu, \tau \vdash n$ with $\mu_1 \le \lceil n/2 \rceil$, choosing $r = \tau.\text{evenPairCount}$ and $s = \tau.\text{oddColCount}$ gives $2r + s = n$ and nontrivial $(M_\mu(r, s) \otimes M_\mu(r, s) \otimes M_\tau(r, s))^W$. |
| `letellier_nam_parabolic_steinberg_vanishing` | Unconditionally, for every finite field $F$ and partitions $\lambda, \nu \vdash n$ with $\lambda_1 + \nu_1 \ge n + 2$, $\langle \pi_\lambda \cdot \pi_\nu, \mathrm{St}_G \rangle_G = 0$. |
| `letellier_nam_steinberg_vanishing` | For any `UnipotentSystem F n` and $\mu \vdash n$ with $\mu_1 > \lceil n/2 \rceil$, $\langle U^\mu \otimes U^\mu, U^{(1^n)} \rangle_G = 0$. |
| `letellier_nam_conjectures_1_2_and_4_1` | For any `UnipotentSystem F n` and $\mu \vdash n$, $\mu_1 \le \lceil n/2 \rceil$ if and only if $\operatorname{Re} \langle U^\mu \otimes U^\mu, U^\tau \rangle_G > 0$ for every $\tau \vdash n$. |
| `letellier_nam_unipotent_system_nonempty_two` | Unconditionally, every finite field $F$ admits an explicit `UnipotentSystem F 2`. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-letellier-nam-unipotent-tensor.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and defines the partitions, Specht modules, flag characters, Steinberg character, and `UnipotentSystem` interface. [Solution.lean](Solution.lean) proves all five theorems via `LetellierNam` and prints their axiom dependencies, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
