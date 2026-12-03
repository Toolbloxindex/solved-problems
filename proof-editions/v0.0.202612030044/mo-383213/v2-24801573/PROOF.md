# Normalizers of finite subgroups of arithmetic groups are arithmetic

## Source and exact scope

In the 2021 MathOverflow problem *Normalizers in arithmetic groups*, skupers asks whether the normalizer of a finite subgroup of an arithmetic group is again arithmetic, using Serre's convention for arithmetic groups. [MathOverflow problem](https://mathoverflow.net/questions/383213)

Statement submitted by @FarzanAhmedHossain. The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

The Lean definition represents an algebraic subgroup over $\mathbb Q$ by its rational points $G\leq \mathrm{GL}_n(\mathbb Q)$, cut out among the invertible rational matrices by a set of rational polynomials in the entries. Equations involving the inverse determinant can be put in this form by clearing powers of the determinant. Conversely, if a subgroup is cut out on rational points by such equations, its Zariski closure in $\mathrm{GL}_n$ over $\overline{\mathbb Q}$ is defined over $\mathbb Q$. To see this, expand the coefficients of any vanishing polynomial in a $\mathbb Q$-basis of their span. Evaluating at a point of the subgroup gives a rational linear combination of these basis elements, so each rational polynomial in the expansion must also vanish there. The closure is a subgroup because inversion and multiplication are regular maps and the Cartesian square of the subgroup is dense in the square of its closure, by applying density in each variable in turn. The original rational equations vanish on the closure, so its rational points are exactly the original subgroup.

We regard $\mathrm{GL}_n(\mathbb Z)$ as a subgroup of $\mathrm{GL}_n(\mathbb Q)$ via the inclusion of the coefficient rings, and write $G_{\mathbb Z}=G\cap\mathrm{GL}_n(\mathbb Z)$. Two subgroups are commensurable if their intersection has finite index in both. A group is arithmetic if it admits an injective homomorphism into some such $G$ with image commensurable with $G_{\mathbb Z}$. The normalizer of a subgroup $H$ in $\Gamma$ is $N_\Gamma(H)=\{x\in\Gamma:xHx^{-1}=H\}$.

The declaration applies to groups in Lean's `Type`. In any such arithmetic group, the elements that preserve a given finite subgroup under conjugation form an arithmetic group in their own right. The argument applies whether or not that normalizer is normal in the ambient group, so it answers the problem in full under Serre's convention.

**Theorem.** Let $\Gamma$ be a group with underlying type in Lean's `Type` and assume $\Gamma$ is arithmetic. For every subgroup $H\leq\Gamma$ that is finite as a set, $N_\Gamma(H)$ is arithmetic.

## Proof

### Polynomial equations for the matrix normalizer

First, let $K$ be a finite subgroup of any group $M$. An element $g\in M$ belongs to $N_M(K)$ if and only if $ghg^{-1}\in K$ for every $h\in K$. The forward implication follows from the definition. For the reverse implication, the stated containment makes conjugation by $g$ a map $K\to K$. It is injective by cancellation, hence surjective because $K$ is finite. Thus $gKg^{-1}=K$.

Now suppose $M=\mathrm{GL}_n(\mathbb Q)$ and write $N=N_M(K)$. For $h,k\in K$ and an $n\times n$ matrix of variables $X$, define the polynomial
$$
E_{h,k,ij}(X)=\sum_{\ell=1}^{n}X_{i\ell}h_{\ell j}
             -\sum_{\ell=1}^{n}k_{i\ell}X_{\ell j}
$$
for $1\leq i,j\leq n$. All its coefficients are rational. At a rational invertible matrix $g$, its value is the $(i,j)$ entry of $gh-kg$ by matrix multiplication. For each $h\in K$, form the polynomial
$$
P_h(X)=\prod_{k\in K}\left(\sum_{1\leq i,j\leq n}E_{h,k,ij}(X)^2\right).
$$
A sum inside the product evaluates to zero exactly when every entry of $gh-kg$ is zero, since the squares are nonnegative rational numbers. The product evaluates to zero exactly when at least one factor does, since $\mathbb Q$ has no zero divisors. Thus $P_h(g)=0$ holds exactly when $gh=kg$ for some $k\in K$, or equivalently when $ghg^{-1}\in K$. By the finite subgroup criterion, the common zeros of the $P_h$, among the invertible rational matrices, are precisely $N$.

### Restricting the arithmetic embedding

Let $\Gamma$ be arithmetic and $H\leq\Gamma$ finite. Choose the dimension $n$, algebraic rational point subgroup $G\leq M=\mathrm{GL}_n(\mathbb Q)$, and injective homomorphism $\iota\colon\Gamma\to M$ supplied by arithmeticity. Write $A=\iota(\Gamma)$ and $B=G_{\mathbb Z}$. Then $A\leq G$ and $A$ and $B$ are commensurable. Set $K=\iota(H)$, which is finite as a surjective image of $H$, and set $N=N_M(K)$ and $L=N_\Gamma(H)$.

For $x\in L$ and $k\in K$, write $k=\iota(h)$ with $h\in H$. Then
$$
\iota(x)k\iota(x)^{-1}=\iota(xhx^{-1})\in K.
$$
This gives $\iota(x)\in N$ by the criterion for $K$. Conversely, if $\iota(x)\in N$, then for each $h\in H$ the same identity gives $\iota(xhx^{-1})\in K$. Injectivity of $\iota$ implies that $\iota(y)\in K$ exactly when $y\in H$, so $xhx^{-1}\in H$. The criterion for $H$ gives $x\in L$. Therefore $L=\iota^{-1}(N)$, and the restriction $j=\iota|_L$ is injective with image $A\cap N$. Indeed, an element of $A\cap N$ has a preimage under $\iota$ in $L$.

The image of $j$ lies in $G\cap N$. This subgroup is cut out by the union of the defining equations of $G$ and those of $N$, and its integral points are
$$
(G\cap N)\cap\mathrm{GL}_n(\mathbb Z)=B\cap N.
$$

### Finite index in the restricted groups

Put $C=A\cap B$. Since $A$ and $B$ are commensurable, the sets of left cosets of $C$ in $A$ and in $B$ are finite. The inclusion $A\cap N\leq A$ sends a left coset $a(C\cap N)$ to $aC$. For $a,a'\in A\cap N$, the equality $aC=a'C$ holds exactly when $(a')^{-1}a\in C$. This element already belongs to $N$, so the equality holds exactly when $a(C\cap N)=a'(C\cap N)$. The map is therefore well defined and injective, giving $[A\cap N:C\cap N]<\infty$. The same coset argument with $B$ gives $[B\cap N:C\cap N]<\infty$.

Since $(A\cap N)\cap(B\cap N)=C\cap N$, these two index bounds give the commensurability of $j(L)=A\cap N$ with the integral points $B\cap N$ of $G\cap N$. The subgroup $G\cap N$ and embedding $j$ therefore witness arithmeticity of $L$.

## Lean statements

- `OMA.S_mo_383213.IsAlgebraicOverQ` expresses that a subgroup of rational invertible matrices is the common zero set of rational entry polynomials within the general linear group.
- `OMA.S_mo_383213.intPoints` is the image of the integral general linear group under the inclusion into the rational general linear group.
- `OMA.S_mo_383213.IsArithmetic` asks for a dimension, an algebraic rational point subgroup, and an injective homomorphism whose image lies in that subgroup and is commensurable with its integral points.
- `OMA.S_mo_383213.main` states the arithmeticity of the normalizer of every finite subgroup of an arithmetic group. `OMA.solution` proves that exact statement.
- The private lemmas `finite_normalizer_iff`, `algebraic_finite_normalizer`, and `algebraic_inf` give the conjugation criterion for finite subgroups, the polynomial description of their rational matrix normalizers, and closure of the polynomial description under intersections, respectively. The proof of `OMA.solution` uses Mathlib's `Subgroup.relIndex_inter_ne_zero` for the two finite-index bounds after intersecting with $N$.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
