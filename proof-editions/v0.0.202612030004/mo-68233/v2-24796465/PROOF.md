# A counterexample to injectivity of the coefficient endomorphism in a simple Ore extension

## Source and exact scope

The 2011 MathOverflow problem asks whether simplicity of an Ore extension $R[X;\sigma,\delta]$ forces its coefficient endomorphism $\sigma$ to be injective. The rings are associative and unital, the endomorphism preserves the unit, and the left-coefficient convention requires $Xr=\sigma(r)X+\delta(r)$. The additive map $\delta$ satisfies $\delta(rs)=\sigma(r)\delta(s)+\delta(r)s$. An Ore extension has unique finite expansions $\sum_{n\ge0}r_nX^n$. Simplicity refers to two-sided ideals. [MathOverflow 68233](https://mathoverflow.net/questions/68233)

**Counterexample.** There is such a simple Ore extension with the noninjective coefficient endomorphism defined below. In particular it annihilates the nonzero coefficient $T_{-1}$.

## Proof

### The algebra and the coefficient maps

Let $L=\bigoplus_{i\in\mathbb Z}\mathbb Z$ and write $S_g p$ for the shift given by $(S_gp)_i=p_{i-g}$. Take a rational vector space with basis $W(p,q,g)$ for $p,q\in L$ and $g\in\mathbb Z$, with multiplication
$$
W(p,q,g)W(p',q',g')
=2^{\langle q,S_gp'\rangle}
W(p+S_gp',q+S_gq',g+g'),
\qquad
\langle p,q\rangle=\sum_i p_i q_i.
$$
This is associative. The basis indices multiply associatively because the shifts form an action by additive maps. In a product of three words the two total scalar exponents agree by bilinearity and $\langle S_gp,S_gq\rangle=\langle p,q\rangle$. The identity is $W(0,0,0)$. Equivalently, each word acts by left multiplication on the vector space of finite coefficient families, and its coefficient expansion is recovered by applying the operator to the identity word. This is the operator realization used in Lean.

Call $g$ the grade of the word. Let $R$ be spanned by the words of grade $g\le0$ whose $p,q$ have support in indices at least $g$. A product of grades $g,g'\le0$ has grade $g+g'$. The first word is supported at indices at least $g\ge g+g'$, and the shifted second at indices at least $g+g'$, so $R$ is a unital subring.

Put $T_g=W(0,0,g)$, $U_i=W(e_i,0,0)$ and $V_i=W(0,e_i,0)$, with $e_i$ the unit exponent vector. Let $X=(U_0-1)T_1$. Define $\sigma(r)$ by retaining the grade-zero component of $r$ and conjugating it by $T_1$. Projection to grade zero is multiplicative on $R$ because its grades are nonpositive. Conjugation by $T_1$ shifts both vectors up by one and preserves grade, so the image is in $R$ and $\sigma$ is a unital endomorphism. It sends $T_{-1}$ to zero.

Define $\delta(r)=Xr-\sigma(r)X$. It lies in $R$. For a grade-zero word, its conjugate shifts the supports to indices at least one, so commutes with $U_0$ by the multiplication formula. Thus the difference is zero. For a word of negative grade $g$, the endomorphism gives zero and both terms of its product on the left by $X$ have grade $g+1\le0$ and support in indices at least $g+1$. The last assertion follows by shifting its exponents up by one and possibly adding $e_0$. By linearity this proves closure of $\delta$. Expanding $Xrs-\sigma(rs)X$ gives $\delta(rs)=\delta(r)s+\sigma(r)\delta(s)$. The finite sums $\sum_n r_nX^n$ form a unital subring $A$, since this relation moves coefficients across powers of $X$ and proves closure under multiplication by induction.

### Uniqueness of the Ore expansion

Right multiplication of a word in grade $g$ by $X$ gives
$$
W(p,q,g)X=2^{q_g}W(p+e_g,q,g+1)-W(p,q,g+1).
$$
In a nonzero homogeneous finite sum, choose a support index with maximal $p_g$ and one with minimal $p_g$. The added term of the maximum and the unshifted term of the minimum survive, since cancellation would require a source index above the maximum or below the minimum. The two resulting exponents at $g$ differ, so some surviving term has nonzero $p_g$. At each later multiplication by $X$, the shift is in a new exponent coordinate. Restrict to the terms with $p_g\ne0$ and apply the same extreme-value argument in the current coordinate. Thus for every $m\ge1$ a nonzero grade-$g$ sum times $X^m$ still has a nonzero term with a nonzero exponent at index $g$.

Suppose a nonzero coefficient list satisfies $\sum_n r_nX^n=0$, and let $m$ be its greatest nonzero index. If $m=0$ the sum is $r_0\ne0$. Otherwise choose a nonzero grade-$g$ component of $r_m$. In grade $g+m$ the preceding argument gives a term with $p_g\ne0$. Any contribution from $r_nX^n$ for $n<m$ to that grade starts at grade $g+m-n>g$. Its coefficient word is supported at indices at least $g+m-n$, and all the shifts introduced by $X^n$ are at indices at least that starting grade. Thus it cannot cancel the term with $p_g\ne0$. This proves uniqueness of normal forms and hence the Ore extension property.

### Simplicity

Let $I$ be a nonzero two-sided ideal of $A$ and choose $a\ne0$ in $I$ with as few grades as possible. If two grades $g_0,g_1$ occur, choose $i\ge0$ so far above the support of both exponent vectors of all words of $a$ that $i+g_0,i+g_1$ are nonnegative and outside the support. Consider $aU_i-U_{i+g_0}a\in I$. In grade $g_0$ the two terms agree since the exponent $q_{i+g_0}$ is zero. In grade $g_1$ the first term inserts a nonzero exponent at $i+g_1$ and the second inserts one at the distinct $i+g_0$. The first contribution cannot cancel with the second, and it is nonzero since multiplication of basis words there is an injective shift with nonzero scalars. No new grades appear. This contradicts minimality, so $a$ is homogeneous.

If $a$ has grade $g$, choose $n$ so large that $n+g\ge0$ and shifting its exponents by $n$ places all supports in nonnegative indices. Then $X^n aT_{-(n+g)}\in I$ is a sum in grade zero supported at nonnegative indices. It is nonzero: each $T_j$ is a unit in the ambient algebra, and left multiplication by $U_0-1$ on a nonzero finite sum preserves the term obtained by raising a maximal exponent at index zero. Thus left multiplication by $X$ and its powers cannot kill the sum. The grade and support assertions follow directly from the product formula. The factor $T_{-(n+g)}$ lies in $R$.

Choose an element of $I$ of this grade and support with as few terms as possible. In grade zero, conjugation by $V_i$ multiplies each basis word by $2^{p_i}$, and conjugation by $U_i^{-1}$ multiplies it by $2^{q_i}$, as direct multiplication shows. All these conjugating elements and their inverses lie in $R$ for $i\ge0$. If two distinct words occur, their exponents differ in some nonnegative index, so one of these conjugations has different rational multipliers on them. Subtract the original sum multiplied by the scalar on one of the words. The result remains in $I$, loses that word and retains the other, contradicting minimality. Thus $I$ contains a nonzero scalar times a single word $W(p,q,0)$ of nonnegative support. Multiplying by $W(-p,-q,0)\in R$ gives a nonzero rational multiple of one. Its inverse scalar is in $R$, so $1\in I$. This proves simplicity.

## Lean statements

`OMA.S_mo_68233.main` states the proposed implication. In `OMA.OreCounterexample`, `sigma_not_injective` gives the failed injectivity, `evalX_injective` gives unique expansions, `ore` verifies the Ore conditions, and `simple_A` proves simplicity. `OMA.disproof` refutes `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-68233/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-68233/proof.lean)
