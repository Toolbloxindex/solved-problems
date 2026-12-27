# Computer-verified continued fractions for $7^{c \cdot 2^j}$ ($c \in \{43, 45\}$, $j \ge 0$) with digits at most five and endpoints from two to four

For each $c \in \{43, 45\}$ and every integer $j \ge 0$, there exists a reduced fraction in $(0, 1)$ with denominator $7^{c \cdot 2^j}$ whose canonical simple continued fraction has at least two partial quotients, all in $\{1, 2, 3, 4, 5\}$, with first and last partial quotients in $\{2, 3, 4\}$ (shape S1). Two explicit finite seeds propagate along the doubling rays by classical unimodular folding, resolving Conjecture 5(1) and the bound-five exponent-45 item of Conjecture 5(2) in Tyler B. Hughes (Edition 3, 2026).

This Lean 4 formalization verifies both infinite doubling rays and both finite base seeds using only Lean's bundled core libraries, with zero `sorry` and no custom axioms. AI tools (OpenAI `gpt-6.2-sol` and Codex, plus AI packaging agents) assisted with search, Lean formalization, independent statement-fidelity review, and Comparator packaging; independent human peer review remains pending.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24867026](https://doi.org/10.5281/zenodo.24867026) · [Research page](https://www.tomdco.com/research/zaremba-seven-exponent-45) · [Original Lean 4.37.0-rc1 archive](https://github.com/Toolbloxindex/solved-problems/tree/4b94306b0b210dacac612d731d52b5fb6762a8e8/research/zaremba-seven-exponent-45/v2) · [MIT license](LICENSE)

## Statements

In [Challenge.lean](Challenge.lean), `euclid q a` computes the canonical simple continued-fraction digits of $a / q \in (0, 1)$, `Digits w` asserts all digits lie in $[1, 5]$, `S1 w` asserts $w = f :: (m ++ [x])$ with $f, x \in [2, 4]$ and `Digits m`, and `Witness q` asserts the existence of $0 < a < q$ with $\gcd(a, q) = 1$ and `S1 (euclid q a)`.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `zaremba_seven_ray43` | For every $j \in \mathbb{N}$, `Witness (7 ^ (43 * 2 ^ j))`. |
| `zaremba_seven_ray45` | For every $j \in \mathbb{N}$, `Witness (7 ^ (45 * 2 ^ j))`. |
| `zaremba_seven_s1_spec` | Any word satisfying `S1` has length at least $2$, all digits in $[1, 5]$, and head and last digits in $[2, 4]$. |
| `zaremba_seven_seed43_valid` | Explicit numerator $A_{43,0}$ satisfies $0 < A_{43,0} < 7^{43}$, $\gcd(A_{43,0}, 7^{43}) = 1$, and `S1 (euclid (7 ^ 43) A_{43,0})`. |
| `zaremba_seven_seed45_valid` | Explicit numerator $A_{45,0}$ satisfies $0 < A_{45,0} < 7^{45}$, $\gcd(A_{45,0}, 7^{45}) = 1$, and `S1 (euclid (7 ^ 45) A_{45,0})`. |
| `zaremba_seven_seed43_euclid` | `euclid (7 ^ 43) 686910449675497095171700293519969190 = seed43`. |
| `zaremba_seven_seed45_euclid` | `euclid (7 ^ 45) 22416077890849759739015837091772759830 = seed45`. |

The [SevenRays](SevenRays.lean) library consists of [SevenRays/Defs.lean](SevenRays/Defs.lean) (public definitions and seeds) and [SevenRays/Proofs.lean](SevenRays/Proofs.lean) (unimodular matrix folding, Euclidean inversion, kernel-checked seed denominators and numerators, and induction along both rays).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-zaremba-seven-exponent-45.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) leaves all seven proofs open for comparison. [Solution.lean](Solution.lean) imports [SevenRays](SevenRays.lean), proves all seven statements with zero `sorry`, and prints the axiom dependencies of every theorem. The [Comparator configuration](comparator-zaremba-seven-exponent-45.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
