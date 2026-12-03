# An infinite-dimensional simple Banach algebra with a norm-dense bimodule map into its dual

## Source and exact scope

The [2025 MathOverflow problem](https://mathoverflow.net/questions/485384) asks whether a simple unital Banach algebra with a continuous injective bimodule map into its Banach dual of norm-dense range must be finite-dimensional. In the checked statement the scalar field is real or complex in the sense of Mathlib's real-or-complex field structure. Simplicity is algebraic, meaning every nonzero two-sided ideal is the whole ring. The dual actions are $(a\varphi)(x)=\varphi(xa)$ and $(\varphi b)(x)=\varphi(bx)$.

**Counterexample.** There is an infinite-dimensional algebraically simple unital complex Banach algebra $A$ and a continuous injective complex-linear map $D:A\to A^*$ with norm-dense range and $aD(b)=D(ab)=D(a)b$ for all $a,b\in A$.

## Proof

Put $G=\mathbb Z^2$ and $\chi(m)=e^{2\pi i\sqrt2\,m}$. On finite coefficient families, use monomials $e_j$ with multiplication $e_i e_j=\chi(i_2j_1)e_{i+j}$. Additivity of the exponent in both arguments gives associativity, and the identity is $e_0$. Write $b_j=(1+|j_1|+|j_2|)^4$, $S=\sum_j b_j^{-1}$ and $K=32(1+S)$. The sum $S$ is finite because $1+|j_1|+|j_2|\ge\sqrt{(1+|j_1|)(1+|j_2|)}$, reducing it to a product of two convergent squared reciprocal series. The triangle inequality and $(u+v)^4\le16(u^4+v^4)$ yield $b_{i+j}\le16(b_i+b_j)$.

Give finite families the norm $\|x\|=K\sup_j b_j|x_j|$. For each $k$, the coefficient formula and the weight inequality give
$$
K b_k |(xy)_k|\le16K\sum_{i+j=k}(b_i+b_j)|x_i||y_j|
\le \frac{32S}{K}\|x\|\|y\|\le\|x\|\|y\|.
$$
For each of the two sums, bound one weighted factor by its supremum and sum the other against the reciprocal weights. Thus multiplication extends to the completion $A$, which is a unital Banach algebra. Under $x\mapsto(Kb_j x_j)_j$, finite families have the supremum norm, so $A$ identifies isometrically with $c_0(G)$ as a Banach space. Its monomials remain linearly independent.

For $v=(1,0)$ or $(0,1)$, conjugation by $e_v$ with inverse $e_{-v}$ multiplies coefficient $j$ by $\chi(v_2j_1-j_2v_1)$, by the multiplication formula and continuity. Let $T$ be the composition of the two averages of these conjugations with the identity. Its multiplier is $(1+\chi(-j_2))(1+\chi(j_1))/4$. This has modulus at most one, strictly below one when $j\ne0$, since $\sqrt2$ is irrational and the average of distinct unit numbers $1,z$ has modulus less than one. Thus $T$ and the constant-coordinate projection are contractions. On finite sums $T^n$ converges in norm to their constant component, and approximation by finite sums gives the same limit on $A$.

Given $x\ne0$ in a two-sided ideal, choose $j$ with $x_j\ne0$. Then $e_{-j}x$ belongs to the ideal and has nonzero constant coefficient, since its constant term is $x_j$ times a phase. Its iterates under $T$ stay in the ideal and converge to an invertible constant. Invertible elements are open by the geometric series for a perturbation of the identity, so some iterate is invertible. Therefore the ideal contains the identity, proving simplicity.

Let $\tau(x)=x_0$. On monomial products the constant term vanishes unless the indices are opposite, and the phase for opposite indices is the same in either order. Hence $\tau(xy)=\tau(yx)$ by bilinearity and continuity. Define $D(x)(y)=\tau(xy)$, bounded by $\|\tau\|\|x\|\|y\|$. The bimodule identities follow from $\tau(bya)=\tau(aby)$ and associativity. Testing $D(x)$ on $e_{-j}$ reads $x_j$ times a nonzero phase, so $D$ is injective. For the same reason $D(e_{-j})$ is a nonzero multiple of the $j$th coordinate functional. In the normalized $c_0(G)$ coordinates, any bounded functional's values on the unit vectors are absolutely summable: test on a finitely supported vector of supremum norm one whose coefficients cancel the phases of those values. The finite sums of absolute values are bounded by the functional norm. Density of the finite families then identifies the functional with its absolutely convergent coordinate sum, whose truncations converge in dual norm by the tail estimate. Hence the coordinate functionals in the range of $D$ span a norm-dense subspace of the dual.

## Lean statements

OMA.S_mo_485384.main states the proposed finite-dimensionality for simple unital Banach algebras with the specified dual map. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-485384/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-485384/proof.lean)
