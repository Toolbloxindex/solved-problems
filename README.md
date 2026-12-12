# Quantitative Sendov critical-gap bounds and a single-arc dual barrier

For every degree n ≥ 495926561231892393, Miller's Sendov gap constant is less than 231/1000. The proof gives a strict counterexample to the proposed constant 233/1000 in Miller's Conjecture 13. It also gives certified bounds in degrees 9 and 30, a bound for polynomials with at most three distinct critical points, and a two-sided estimate for the single-arc Rouché-balayage constant.

The five statements cover the four parts of Theorem 1. The lower bound applies only to the single-arc optimization problem. This development gives upper bounds for the unrestricted gap constant. It does not determine its optimal value or prove the general Sendov conjecture.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25094553](https://doi.org/10.5281/zenodo.25094553) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/315c64f46e844847ecb3a992ec7c24d125cc4108/research/sendov-critical-gap-world-record/verify/lean4) · [MIT license](LICENSE)

## Statements

For a monic polynomial $p$ of degree $n$ with all zeros in the closed unit disk and a real zero $0<a<1$, let $d(p,a)$ be the distance to the nearest zero of $p'$. Let $r_n(a)$ be the supremum of $d(p,a)$ over these polynomials. Miller's gap constant is

$$
c_n = \inf_{0<a<1} \frac{1-r_n(a)}{a(1-a)}.
$$

Write $c_n^{(3)}$ for the same infimum with the supremum restricted to polynomials having at most three distinct critical points. Write $c_{\rm bal}$ for the infimum of the single-arc functional over finite nonnegative measures, as defined in [Challenge.lean](Challenge.lean). Both limits superior below are taken as $n$ tends to infinity.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `sendov_asymptotic_miller_disproof` | For $n \ge 495926561231892393$, $c_n \le 29545/(127912(1-255824/(10000n))) < 231/1000 < 233/1000$. Also $\limsup c_n \le 29545/127912$. Some degree $n \ge 2$ admits a strict witness with $d(p,a)>1-(233/1000)a(1-a)$. |
| `sendov_c30_record` | $c_{30} \le 235458217/835523196 < 141/500$. A strict witness has $a=45399/50000$ and $d(p,a)^2=1191828453/1250000000$. |
| `sendov_c9_record` | $c_9 \le 739995707/2224539591 < 1/3$. A strict witness has $a=66597/100000$ and $d(p,a)^2=8574767951/10000000000$. |
| `sendov_three_crit_pts` | For $n \ge 2397560$, $c_n^{(3)} < 2667/10000$ and the sequence satisfies $\limsup c_n^{(3)} \le 31971/119878$. |
| `sendov_dual_barrier` | $23/100 < 5977559/25977559 \le c_{\rm bal} \le 29545/127912$. The two endpoints differ by less than $875/1000000$. |

A strict witness has every zero in the open unit disk. In degrees 9 and 30, the proof checks that the witness quotient $(1-d(p,a))/(a(1-a))$ satisfies the displayed upper bound. [SchurCohn.lean](SendovGap/SchurCohn.lean) certifies the roots using integer arithmetic. [RoucheBalayage.lean](SendovGap/RoucheBalayage.lean) supplies the large-degree families, and [DualBarrier.lean](SendovGap/DualBarrier.lean) proves the single-arc bounds.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [SendovGap](SendovGap.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-sendov-gap.json) permits only `propext`, `Classical.choice` and `Quot.sound`.
