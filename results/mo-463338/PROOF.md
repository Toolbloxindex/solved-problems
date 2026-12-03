# Empty ambient interior and zero ambient volume for a cone’s unit-cube slice with fewer generators than dimensions

## Source and exact scope

The MathOverflow problem asks for a way to sample uniformly from the part of a finitely generated cone inside the unit cube. The generators have infinity norm $1$, and the problem gives $n=100$ generators in $d=10000$ dimensions as an example. The catalogue credits mathhamcs for the problem. [Sampling uniformly from the convex cone](https://mathoverflow.net/questions/463338)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

This supporting result shows that whenever there are fewer generators than coordinates, the bounded part of the cone contains no open neighborhood in the surrounding space and has Lebesgue measure zero there. The conclusion holds for generators of any norm, including the unit-norm generators in the problem. In the $100$-generator example, the zero total mass rules out obtaining a uniform probability distribution by normalizing ambient Lebesgue measure on the slice.

**Theorem.** For every pair of natural numbers $n<d$ and every family $v_1,\ldots,v_n\in\mathbb R^d$, let

$$
S=\left\{x\in[-1,1]^d\ \middle|\ \exists (c_1,\ldots,c_n)\in[0,\infty)^n,\quad x=\sum_{i=1}^n c_i v_i\right\}.
$$

Here $[-1,1]^d$ is the closed unit ball for the infinity norm, and the empty sum is zero when $n=0$. Then $\operatorname{int}_{\mathbb R^d}(S)=\varnothing$ and $\operatorname{vol}_d(S)=0$, where $\operatorname{vol}_d$ denotes Lebesgue volume on $\mathbb R^d$.

## Proof

Let $f:\mathbb R^n\to\mathbb R^d$ send $c$ to $\sum_{i=1}^n c_i v_i$. This map is linear by distributivity and homogeneity of scalar multiplication. Its range $W$ is a linear subspace of $\mathbb R^d$. If $W=\mathbb R^d$, then $f$ is surjective, so the images of the $n$ coordinate basis vectors span $\mathbb R^d$. This would give $d\le n$, contrary to $n<d$. Thus $W$ is proper.

For each $x\in S$, the coefficient vector in the definition of $S$ gives a preimage of $x$ under $f$, so $S\subseteq W$. Lebesgue volume on $\mathbb R^d$ is an additive Haar measure. Mathlib’s additive Haar measure theorem for subspaces gives measure zero to a proper real linear subspace of a finite-dimensional real normed vector space. Applying it to $W$ and using monotonicity of measure gives $\operatorname{vol}_d(S)=0$.

If the interior of $S$ contained a point, it would be a nonempty open subset of $\mathbb R^d$ and would have positive Lebesgue volume. But the interior lies in $S$, so monotonicity gives it volume zero. This contradiction proves that the interior is empty.

## Lean statements

- `OMA.S_mo_463338.main` states the conjunction of empty interior and zero volume for the unit-cube slice, for every $n<d$ and every generator family. The finite coordinate space `Fin d → ℝ` carries the supremum norm. [Lean statement](statement.lean)
- `OMA.solution` proves that statement. It defines $f$ with `Fintype.linearCombination`, uses `LinearMap.finrank_le_finrank_of_surjective` and `Module.finrank_fin_fun` to show the range is proper, and applies `Measure.addHaar_submodule` to that range. It transfers nullity first to $S$ and then to its interior with `measure_mono_null`, using `IsOpen.measure_pos` to rule out a point in the interior. [Lean proof](proof.lean)
