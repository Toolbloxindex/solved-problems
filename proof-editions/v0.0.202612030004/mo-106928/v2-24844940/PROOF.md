# The completed integral closure of the p-adic integers is a filtered colimit of smooth algebras

## Source and exact scope

The source asks if the map from the integral closure of $\mathbb Z_p$ in a fixed algebraic closure of $\mathbb Q_p$ to its $p$-adic completion is an inductive limit of smooth maps. Completion here is the inverse limit of the quotients by the principal ideals $(p^n)$, and the forward colimit is taken in commutative algebras over the integral closure. [MathOverflow 106928 (2012)](https://mathoverflow.net/questions/106928).

**Theorem.** For every prime $p$, let $A$ be the integral closure of $\mathbb Z_p$ in $\overline{\mathbb Q_p}$ and let $B=\varprojlim_n A/(p^n)$. There is a small nonempty filtered diagram of smooth $A$-algebras, with compatible maps to $B$ making $B$ its colimit.

## Proof outline

The complete argument, including the completion and polynomial calculations, is in the checked Lean proof.

### Divisibility in the completion

The integral closure is the ring of elements of norm at most one for the norm extending the $p$-adic norm. The forward implication follows from a monic integral relation and the nonarchimedean norm. The reverse implication uses the coefficients of the minimal polynomial, whose conjugates have the same norm, so its coefficients lie in $\mathbb Z_p$. Thus divisibility of nonzero elements of $A$ is total and each divides a power of $p$. As $|p|<1$, the powers separate points and the completion map is injective.

Reduction modulo $p^n$ on the completion has kernel $p^n B$: on compatible representatives in the higher quotients, divide a representative of zero modulo $p^n$ by $p^n$ and use cancellation in $A$ to check compatibility. For nonzero $b\in B$, choose $n$ such that $b$ is nonzero modulo $p^n$ and approximate $b$ modulo $p^{n+1}$ by $a\in A$. Since $p^n$ does not divide $a$, total divisibility gives $p^n=ad$. Consequently $b=a(1+pdc)$ for some $c\in B$. The second factor is a unit, by the compatible finite geometric inverses in the quotients. Thus each nonzero $b$ is a unit times a nonzero element of $A$ and divides a power of $p$. This also proves $B$ is a domain by injectivity and the corresponding property in $A$. Divisibility of two elements of $A$ reflected from $B$ follows by reducing a proposed divisibility relation modulo a power of $p$ divisible by the proposed nonzero divisor. The case of zero divisor follows by injectivity.

### Covering a finite family by a smooth subalgebra

For a finite family $x_i\in B$, take a maximal algebraically independent subfamily $z$ over $\operatorname{Frac} A$. Use the polynomial ring $P=A[Z]$ on this finite family, with $Z$ evaluated at $z$. The remaining elements generate a finite extension of $\operatorname{Frac} P$ inside $\operatorname{Frac} B$. In characteristic zero it is separable, so use a primitive element, scaled into $B$ by a power of $p$ that is divisible by its denominator. Write it as $y$, and write each $x_i$ as a polynomial in $y$ with a common denominator for its coefficients in $P$. Clear denominators in the minimal polynomial of $y$ to obtain $f\in P[Y]$. The evaluated derivative of $f$ at $(z,y)$ is nonzero by separability.

Write that derivative as $d$ times a unit in $B$, and the evaluated denominators as $d_i$ times units, with $d,d_i\in A$. Choose $t=p^k$ divisible by their product. Approximate $y$ modulo $t$ and each $z_j$ modulo $t^2$ by constants in $A$, and use new variables for their rescaled differences. After substituting $Z_j=a_j+t^2Z'_j$, $Y=a_0+tY'$, the terms of $f$ beyond its constant and linear-in-$Y'$ terms are divisible by $t^2$. The linear coefficient is divisible by $dt$, by the evaluated derivative and reflection of divisibility for its constant approximation. Since the evaluated polynomial is zero, the constant term is divisible by $dt$ as well. The resulting divided polynomial $F$ has the rescaled point as a root, and its derivative there is a unit by the chain rule and cancellation of $dt$. The same constant-term argument divides each translated numerator and denominator by $d_i$, so each normalized denominator evaluates to a unit and their ratios still give $x_i$.

Adjoin a root of $F$ over the new polynomial ring and invert the product of its derivative and the normalized denominators. The resulting algebra is smooth: the derivative criterion gives an étale algebra over the polynomial ring, which is smooth over $A$. It maps into $B$ by evaluation. To see the map is injective, over the fraction field the rescaled minimal polynomial generates the relation ideal. Hence any polynomial relation is a multiple of $F$ after multiplication by a nonzero polynomial from the base. The localized algebra is flat over the polynomial ring by smoothness, so multiplication by that nonzero polynomial is injective. This removes the denominator and proves injectivity. Its image is therefore a finitely generated smooth $A$-subalgebra containing all the $x_i$.

### The colimit

Use as stages the finitely generated smooth $A$-subalgebras of $B$, ordered by inclusion. The finite-family construction applied to the union of two generating sets gives a common upper bound. The category is nonempty by applying the construction to the empty family, and parallel arrows in a poset are equal. The stages cover $B$. For any compatible family of maps from the stages to an $A$-algebra, evaluate each element of $B$ in a stage containing it. Any two choices agree in a common stage, and the same common-stage property verifies the ring laws and preservation of $A$. This gives the unique map from $B$ required by the colimit.

## Lean statements

`OMA.S_mo_106928.main` states the filtered-colimit theorem and `OMA.solution` proves it. `OMA.Mo106928.principalKernel` and `OMA.Mo106928.moCompletionAssociate` establish the completion properties, `OMA.Mo106928.moSmoothCover` constructs the smooth subalgebra containing a finite family, and `OMA.Mo106928.stageColimit` proves the universal property. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-106928/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-106928/proof.lean).
