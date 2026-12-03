# A counterexample to square-integrability of harmonic functions on the real line

## Source and exact scope

The MathOverflow problem listed under DLIN asks whether bounded geometry gives a solution of $\Delta u=f$ two additional orders of Sobolev regularity on a complete noncompact Riemannian manifold. The question is whether $u\in L^2_{k+2}(M)$ when $f\in L^2_k(M)$. For nonnegative integer $j$, the Sobolev space $L^2_j(M)$ requires the function and its weak derivatives through order $j$ to be square-integrable. [Source problem](https://mathoverflow.net/questions/334058)

The statement submitted by @Genbox comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. On the real line with Lebesgue measure, it exhibits the constant function one, which has zero second derivative at every point even though the integral of its square is infinite. Its zero right-hand side is square-integrable.

This supporting result refutes the regularity conclusion for an arbitrary solution. The Euclidean real line is complete, is noncompact because it is unbounded, and has bounded geometry because its injectivity radius is infinite and its curvature and all curvature derivatives vanish. For every nonnegative integer $k$, the zero right-hand side belongs to $L^2_k(\mathbb R)$, while membership in $L^2_{k+2}(\mathbb R)$ requires square-integrability. The same zero right-hand side also admits the zero solution, which belongs to every $L^2_{k+2}(\mathbb R)$. This leaves open the general question of choosing a solution with the requested regularity.

**Counterexample.** With Lebesgue measure on $\mathbb R$, let $u(x)=1$ and $f(x)=0$ for every $x\in\mathbb R$. Then $u''(x)=f(x)$ for every $x\in\mathbb R$, $f\in L^2(\mathbb R)$, and $u\notin L^2(\mathbb R)$.

## Proof

The derivative of the constant function $u$ is zero everywhere. Applying the constant derivative rule again to this zero function gives $u''(x)=0=f(x)$ for every real $x$. Lean uses `deriv_const` for both differentiations. The function $f$ is measurable and its squared absolute value has integral zero, so it belongs to $L^2$ by `MemLp.zero`.

Lean applies `memLp_const_iff` to the real constant $1$ and exponent $2$. At these values, the criterion reduces square-integrability to finiteness of the measure of the whole space. The scalar checks use $1\ne 0$ in $\mathbb R$ and $2\ne 0$, $2\ne\infty$ in the extended nonnegative reals. In integral terms, $u$ is measurable and $|u|^2$ is identically one, so its integral is the measure of the real line.

The lemma `Real.volume_univ` gives Lebesgue measure $\infty$ for the whole real line. Indeed, the intervals $[-R,R]$ have measures $2R$ for $R>0$, and these measures are unbounded. After substituting the infinite volume, Lean simplifies the negated membership condition to conclude that $u\notin L^2(\mathbb R)$.

## Lean statements

- `OMA.S_mo_334058.main` states the conjunction of the pointwise vanishing of the second derivative of the constant function one, the $L^2$ membership of the zero function, and the failure of $L^2$ membership for the constant function one. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction using the derivative of a constant, the integrability of the zero function, and the infinite Lebesgue measure of the real line. [Lean proof](proof.lean)
