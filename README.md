# Logarithmic bounds for bounded-torsion Freiman-Ruzsa, ternary covering and U³ inversion

A finite set with small sumset or difference set in an abelian group of bounded exponent admits a cover by cosets of a finite subgroup. The exponent in the covering bound grows logarithmically in the torsion bound and improves to 15.94 in characteristic three. A cyclic example gives the matching logarithmic order for the coset intersection estimate. Over odd prime fields, a positive Gowers U³ cube average implies explicit correlation with a quadratic phase.

The covering results allow infinite ambient groups. The coset intersection upper bound concerns finite groups, and the lower bound concerns cyclic groups. The inverse theorems use the eighth power of the U³ norm on finite vector spaces, with no restriction on the dimension. The comparison covers these six finite-set and Fourier statements. The library also proves the entropy and penalty bounds used in their derivation.

## Statements

Write $L(m)=\lceil\log_2 m\rceil$. For the two covering theorems, let $G$ be an abelian group with $mg=0$ for every $g$, and let $A$ be a nonempty finite subset. Assume $|A+A|\le K|A|$ or $|A-A|\le K|A|$. The conclusion gives a finite subgroup $H$ and a finite set $X$ such that $|H|\le |A|$ and $A\subseteq X+H$. In the coset estimates, write $I=|A\cap(t+H)|$.

| Lean theorem | Hypotheses and conclusion |
| --- | --- |
| `pfr_logm_covering` | For $m\ge 2$, the cover uses at most $m K^{188L(m)-72}$ translates. |
| `pfr_ternary_covering` | For $m=3$, the cover uses at most $3 K^{797/50}$ translates. On $\mathbb F_3^n$, the subgroup is a linear subspace. |
| `pfr_logm_coset` | For $m\ge 2$, finite $G$ and $K\ge 1$, there are $H,t$ with $\lvert A\rvert\lvert H\rvert\le K^{188L(m)-73} I^2$. |
| `universal_lower_bound` | Suppose every nonempty $A\subseteq\mathbb Z/m\mathbb Z$ with both sumset and difference set smaller than twice its size admits $H,t$ with $\lvert A\rvert\lvert H\rvert\le 2^b I^2$. Then $b\ge\log_2\lfloor\sqrt m\rfloor$ for $m\ge 2$. |
| `u3_inverse_logp` | For odd prime $p$, the quadratic correlation below is at least $\eta^{360965L(p)-138093}$. |
| `u3_inverse_three` | For $p=3$, the quadratic correlation is at least $\eta^{153809/5}$. |

The two coset statements give matching logarithmic order for the exponent in the intersection inequality. The lower bound uses the first $\lfloor\sqrt m\rfloor$ residues. It makes no claim of sharpness for the number of translates with prefactor $m$. The library also proves the lower bound for the universal entropy penalty constants and a cover with the largest prime divisor of $m$ as prefactor.

## Fourier normalization

Let $V=\mathbb F_p^n$, with $n\ge 0$, and let $f:V\to\mathbb C$ satisfy $|f(x)|\le 1$. All averages are uniform. Set $\Delta_h f(x)=f(x+h)\overline{f(x)}$. Both inverse theorems assume

$$
0<\eta\le \lVert f\rVert_{U^3}^8
=\mathbb E_{h,k}\left|\mathbb E_x\Delta_k\Delta_h f(x)\right|^2.
$$

They produce a polynomial $Q$ over $\mathbb F_p$ of total degree at most two. The correlation is

$$
\left|\mathbb E_x f(x)\exp\left(-2\pi i\,\frac{[Q(x)]}{p}\right)\right|,
$$

where the brackets denote the least nonnegative representative. The identity with the full cube average is proved in [Twist.lean](PFRLogM/Inverse/Twist.lean).

The [original inverse theorems](PFRLogM/Inverse/Polynomial.lean) take a norm threshold $0<\delta\le 1/2$ and assume $\delta^8\le\lVert f\rVert_{U^3}^8$. The port retains those bounds in terms of $\delta$. For the compared statements, [FullRange.lean](PFRLogM/Inverse/FullRange.lean) uses $2\eta^8\le 1$ when $\eta\le 11/12$ to absorb the constants in the graph and covering estimates. Above $11/12$, [Stability.lean](PFRLogM/Inverse/Stability.lean) uses Fourier self-duality to show that maximizing derivative frequencies form a linear map. The phase argument then gives the correlation, including at $\eta=1$.

## Verification

[Challenge.lean](Challenge.lean) gives the six Mathlib-only statements. Its proof placeholders are intentional. [Solution.lean](Solution.lean) proves them from [PFRLogM](PFRLogM.lean) and prints their axiom dependencies. The [Comparator configuration](comparator-pfr-logm.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

The project pins Lean 4.37.0-rc1 and [Mathlib at 31ce06e](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). Run the default targets from the project root with

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

## Source and authorship

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) is the author and maintainer. The mathematical source is [Optimal Logarithmic Exponents for Bounded-Torsion Polynomial Freiman-Ruzsa, a Sharper Ternary Covering Bound, and a Direct U^3 Inverse Theorem](https://doi.org/10.5281/zenodo.25110264). This repository adapts the [Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/315c64f46e844847ecb3a992ec7c24d125cc4108/research/pfr-optimal-log-torsion/verify/lean4).

AI tools assisted with development, mathematical auditing and the port. The project reports a cross-family AI mathematical audit. The [review and scope](formalization.yaml) are self-assessed. No independent human peer review or priority claim is asserted. The code is available under the [MIT license](LICENSE).
