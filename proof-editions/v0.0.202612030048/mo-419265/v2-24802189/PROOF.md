# The two actions agree on every compatible module exactly when the subalgebra consists of scalars

## Source and exact scope

In March 2022, Vik S. asked for a condition on a Hopf algebra $H$ and an adjoint-stable left coideal subalgebra $A$ that forces the $A$-action on every $A\rtimes H$-module to be the restriction of the $H$-action. The source text is the problem as recorded by the LeftToSolve API. [MathOverflow problem](https://mathoverflow.net/questions/419265)

The Lean theorem uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). For an adjoint-stable left coideal subalgebra of a Hopf algebra over a field, restriction of the $H$-action is the only possible $A$-action on every smash-product module precisely when every element of $A$ is a scalar multiple of the unit. Lean quantifies over module spaces in the same universe as $H$. The proof gives a full answer to the problem over a field because the scalar case works on any module space and every larger subalgebra has a witness to disagreement on $H$ itself.

Write $\Delta$, $\varepsilon$, and $S$ for the coproduct, counit, and antipode of $H$, and let $\iota\colon A\hookrightarrow H$ be the inclusion. All tensor products are over the base field $k$. For each $h\in H$, use the finite tensor presentation $\Delta(h)=\sum_i x_i\otimes y_i$ chosen in the Lean statement. The adjoint action is $\operatorname{ad}_h(b)=\sum_i x_i b S(y_i)$. A left coideal here means that $\Delta(a)$ belongs to the image of $\operatorname{id}_H\otimes\iota$ for each $a\in A$. Write $k1_H$ for the image of the scalar map $k\to H$.

**Theorem.** Let $k$ be a field, $H$ a Hopf algebra over $k$, and $A$ a unital $k$-subalgebra of $H$. Assume that for every $a\in A$ there is $t\in H\otimes A$ with $(\operatorname{id}_H\otimes\iota)(t)=\Delta(a)$, and that $\operatorname{ad}_h(a)\in A$ for every $h\in H$ and $a\in A$. Then $A=k1_H$ if and only if the following property holds. For every $k$-vector space $V$ in the same Lean universe as $H$ and every pair of unital $k$-algebra homomorphisms $p\colon A\to\operatorname{End}_k(V)$ and $q\colon H\to\operatorname{End}_k(V)$ satisfying

$$
q(h)\bigl(p(a)(v)\bigr)=\sum_i p\bigl(\operatorname{ad}_{x_i}(a)\bigr)\bigl(q(y_i)(v)\bigr)
\qquad(h\in H,\ a\in A,\ v\in V),
$$

one has $p(a)=q(\iota(a))$ for every $a\in A$.

The compatibility above is the source identity. Expanding $\operatorname{ad}_{x_i}(a)$ gives the three tensor factors of $(\Delta\otimes\operatorname{id}_H)\Delta(h)$, which is the iterated coproduct by coassociativity. Adjoint stability puts each $\operatorname{ad}_{x_i}(a)$ in the domain of $p$.

## Proof

### Counit identities

For $h\in H$ with the chosen presentation $\Delta(h)=\sum_i x_i\otimes y_i$, the left counit axiom gives

$$
\sum_i\varepsilon(x_i)y_i=h.
$$

Indeed, apply $\varepsilon\otimes\operatorname{id}_H$ to the presentation and identify $k\otimes H$ with $H$ by $c\otimes b\mapsto cb$. Applying the $k$-linear map $\varepsilon$ to the resulting equality gives $\sum_i\varepsilon(x_i)\varepsilon(y_i)=\varepsilon(h)$.

The counit is a $k$-algebra homomorphism, and the Hopf algebra identity $\varepsilon\circ S=\varepsilon$ holds. Thus for every $b\in H$,

$$
\begin{aligned}
\varepsilon(\operatorname{ad}_h(b))
&=\sum_i \varepsilon(x_i)\varepsilon(b)\varepsilon(S(y_i))\\
&=\varepsilon(b)\sum_i \varepsilon(x_i)\varepsilon(y_i)\\
&=\varepsilon(h)\varepsilon(b).
\end{aligned}
$$

The second equality uses commutativity of $k$ to factor out $\varepsilon(b)$.

### Universal agreement forces the scalar subalgebra

Take $V=H$ with its underlying $k$-vector space structure. Let $p(a)$ act by the scalar $\varepsilon(a)$ and let $q(h)$ act by left multiplication by $h$. The first is a unital $k$-algebra representation because it is the restriction of the counit followed by the scalar map into $\operatorname{End}_k(H)$. The second is a unital $k$-algebra representation by associativity, the unit law, and $k$-bilinearity of multiplication in $H$.

For $h\in H$, $a\in A$, and $v\in H$, adjoint stability ensures that the following applications of $p$ are defined. The counit identities give

$$
\begin{aligned}
\sum_i p\bigl(\operatorname{ad}_{x_i}(a)\bigr)\bigl(q(y_i)(v)\bigr)
&=\sum_i \varepsilon(x_i)\varepsilon(a)(y_i v)\\
&=\varepsilon(a)\left(\sum_i \varepsilon(x_i)y_i\right)v\\
&=\varepsilon(a)(hv)\\
&=h\bigl(\varepsilon(a)v\bigr)
=q(h)\bigl(p(a)(v)\bigr).
\end{aligned}
$$

The rearrangements use commutativity of the scalars and $k$-bilinearity of multiplication. Thus these actions satisfy the compatibility identity. At $1_H$ they give $p(a)(1_H)=\varepsilon(a)1_H$ and $q(\iota(a))(1_H)=\iota(a)$. For any element of $A$ outside $k1_H$, these values differ. Universal agreement therefore implies that every element of $A$ lies in $k1_H$. Since $A$ is a unital $k$-subalgebra, it contains $k1_H$ and hence equals it.

### The scalar subalgebra forces agreement

Suppose $A=k1_H$. For any $a\in A$, choose $c\in k$ with $a=c1_H$ in $H$. The same $c$ maps to $a$ under the scalar map into $A$, since the scalar maps agree under the inclusion. For any pair $p,q$ as in the theorem, each homomorphism carries $c$ times the unit in its domain to $c$ times the identity on $V$. Thus $p(a)=c\,\operatorname{id}_V=q(\iota(a))$. This direction uses only that $p$ and $q$ are unital $k$-algebra homomorphisms. Both directions hold under adjoint stability alone. The Lean theorem retains the problem’s left-coideal hypothesis.

## Lean statements

- `OMA.S_mo_419265.adj` defines the adjoint action by a finite tensor presentation of the coproduct.
- `OMA.S_mo_419265.main` states the equivalence between universal agreement of compatible actions and $A$ being the scalar subalgebra, under the left-coideal and adjoint-stability hypotheses. [Lean statement](statement.lean)
- The private lemmas `mo419265_leftCounit` and `mo419265_counitAdj` give the left counit formula for any finite tensor presentation of the coproduct and compute the counit of an adjoint action, respectively.
- `OMA.solution` proves the type of `OMA.S_mo_419265.main` with the counit action and the left regular action on $H$ in the forward direction, and scalar preservation in the reverse direction. [Lean proof](proof.lean)
