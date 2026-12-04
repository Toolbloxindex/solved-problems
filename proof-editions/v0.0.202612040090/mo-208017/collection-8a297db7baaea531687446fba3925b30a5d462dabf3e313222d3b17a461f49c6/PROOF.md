# No complex polynomial of total degree exactly two in two weight-two forms gives the square of a nonzero weight-four form in the graded ring for $\Gamma_0(11)$

## Source and exact scope

David’s 2015 MathOverflow problem asks how to find the form $C$ and the polynomial $P$ in a proposed presentation of the graded ring of modular forms for $\Gamma_0(11)$. The proposed relation is $C^2=P(\phi_0,\phi_1)$ with $P$ of total degree two. The problem’s degrees $1,1,2$ for $\phi_0,\phi_1,C$ correspond to usual modular weights $2,2,4$. [MathOverflow problem](https://mathoverflow.net/questions/208017)

A 2015 comment suggested that the degree should be four. A 2016 answer described how to find generators with Sage and obtain a quartic relation by completing the square. [2015 comment](https://mathoverflow.net/questions/208017#comment515664_208017) · [2016 answer](https://mathoverflow.net/a/250384)

The Lean theorem uses the statement from LeftToSolve's open-math-agents repository (commit 3e76d417c9f939fd63e52ddfcbe03eb427fdcda4). Evaluating a complex polynomial of total degree exactly two at any pair of weight-two forms gives an element with zero weight-eight component. The square of a nonzero weight-four form has a nonzero weight-eight component, so the two expressions differ in the graded ring. This obstruction to the proposed degree is a supporting result for the problem.

**Theorem.** Let $M_k$ be the space of complex modular forms of usual weight $k$ for $\Gamma_0(11)$, let $R=\bigoplus_{k\in\mathbb Z}M_k$, and write $\iota_k\colon M_k\to R$ for inclusion into the weight-$k$ summand. For every $\phi_0,\phi_1\in M_2$, every $C\in M_4$ with $C\ne 0$, and every $P\in\mathbb C[T_0,T_1]$ with total degree exactly $2$,

$$
\iota_4(C)^2\ne P\bigl(\iota_2(\phi_0),\iota_2(\phi_1)\bigr)
\qquad\text{in } R.
$$

## Proof

Multiplication in $R$ adds weights. The unit lies in weight zero, so for a weight-two form $f$ its zeroth power in $R$ lies in weight zero. If its $n$th power lies in weight $2n$, multiplying once more by $\iota_2(f)$ puts the next power in weight $2n+2$. Thus $\iota_2(f)^n$ lies in the weight-$2n$ summand for every $n\ge 0$.

Write $P$ as a finite sum of monomials $a_{d_0,d_1}T_0^{d_0}T_1^{d_1}$ with nonzero coefficients. For every such monomial the total-degree hypothesis gives $d_0+d_1\le 2$. The coefficient maps to weight zero under the complex algebra structure of $R$. By the power calculation and the rule for multiplication, the evaluated monomial therefore lies in weight $2d_0+2d_1\le 4$. An element included from a summand of that weight has zero projection to weight eight. Projection is additive, so the entire polynomial evaluation has zero weight-eight component.

Suppose the two sides were equal. The square on the left lies in weight eight, where its component is the product form $C\cdot C$. Projecting the equality to that weight gives $C\cdot C=0$ in $M_8$. At every point $z$ of the upper half-plane, multiplication of modular forms is pointwise, so $C(z)^2=0$. Since $\mathbb C$ has no zero divisors, $C(z)=0$ for every $z$. Modular forms are determined by their values, so $C=0$, contrary to the hypothesis.

## Lean statements

- `OMA.S_mo_208017.Level11Form` is the family of spaces of modular forms for $\Gamma_0(11)$ indexed by usual integral weight.
- `OMA.S_mo_208017.main` states the inequality in the theorem, with the two weight-two forms indexed by a two-element set. [Lean statement](statement.lean)
- `of_pow_weight_two` and `eval_weight_eight` are private lemmas in `OMA.Mo208017`. The first places the $n$th power of a weight-two form in the weight-$2n$ summand. The second shows that the evaluated polynomial has zero weight-eight component.
- `OMA.solution` proves the type of `OMA.S_mo_208017.main` by projecting to weight eight and using pointwise multiplication and extensionality for modular forms. [Lean proof](proof.lean)
