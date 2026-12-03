# Finite local images rule out an infinite global Galois image at coefficient prime two

## Source and exact scope

[The MathOverflow problem (2020)](https://mathoverflow.net/questions/368474) fixes a coefficient prime $\ell$ and asks whether a semisimple continuous representation of the absolute Galois group of $\mathbb Q$ over $\mathbb Q_\ell$ can have infinite global image while having finite image at every finite local prime, including $\ell$. The audited proposition asserts existence at every coefficient prime. The checked disproof specializes to $\ell=2$ and proves finiteness of the global image there. For each finite prime $p$, the local map is the restriction along a chosen embedding $\overline{\mathbb Q}\hookrightarrow\overline{\mathbb Q_p}$, with other choices giving conjugate images. All Galois groups use their Krull topology.

**Counterexample.** At coefficient prime $\ell=2$, there is no dimension $n\ge0$ and continuous homomorphism
$$
\rho:\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\to\operatorname{GL}_n(\mathbb Q_\ell)
$$
whose action on $\mathbb Q_\ell^n$ is semisimple, whose restriction at each finite prime $p$ has finite image, and whose global image is infinite. Thus the universal existence assertion over all coefficient primes is false.

## Proof outline

The complete argument is in the checked Lean proof. The main steps are a torsion estimate for $2$-adic matrices, a relative splitting obstruction for number fields, and a reduction from the continuous representation to that obstruction.

### The matrix estimate

Use the maximum entry norm on matrices. The ultrametric inequality and submultiplicativity give
$$
\|(1+B)^k-1-kB\|\le\|B\|^2
$$
for each positive integer $k$ when $\|B\|\le1$, by the binomial expansion and because every integer has $2$-adic norm at most one. They also give $\|(1+B)^k-1\|\le\|B\|$. If $A=1+B$, $\|B\|<1/2$, $B\ne0$, and $A^k=1$, then $|k|_2\le\|B\|$ by the first inequality. This is impossible for odd $k$. If $k$ is a positive even exponent, the matrix $A^2$ is in the same neighborhood and satisfies $(A^2)^{k/2}=1$. Inducting on the exponent gives $A^2=1$, again impossible since $|2|_2=1/2$. Thus the open radius-$1/2$ neighborhood of the identity contains no nonidentity element of finite order.

### The relative splitting obstruction

Let $G=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$, and for a finite normal subfield $E$ write $G_E$ for its pointwise fixing subgroup. Let $\mathcal D$ be the union of the conjugates of the images of all the local absolute Galois groups in $G$. The key number-field assertion is that for finite normal $E\subseteq L\subseteq\overline{\mathbb Q}$, the inclusion $G_E\cap\mathcal D\subseteq G_L$ forces $L=E$.

To prove it, the checked argument links prime stabilizers to this local union. An automorphism of $L/\mathbb Q$ stabilizing a finite prime $w$ preserves the $w$-valuation, hence acts on the completion $L_w$. It fixes $\mathbb Q_p$ there by continuity, where $p$ is the prime below $w$. Extend it to an algebraic closure of $L_w$ and restrict to the algebraic closure of $\mathbb Q_p$ inside it. Comparing the embedding of $L$ into this closure with the chosen global embedding gives a conjugate local element of $G$ with the original action on $L$. If the automorphism also fixes $E$, that local element lies in $G_E\cap\mathcal D$ and therefore fixes $L$. All prime stabilizers for $L/E$ are consequently trivial.

If $[L:E]>1$, the ramification, residue-degree and prime-count identities in a Galois extension give at least two distinct primes above every prime of $E$, each with the same absolute norm as the prime below. Choose two such lifts for each prime. Unique ideal factorization gives an injection from pairs of nonzero ideals of $E$ into nonzero ideals of $L$, by sending their prime factorizations to the corresponding two lifts and multiplying. Norms multiply under this injection. Comparing the positive ideal sums of the Dedekind zeta functions yields $\zeta_E(s)^2\le\zeta_L(s)$ for real $s>1$ near one. Multiplying by $(s-1)^2$ gives a contradiction as $s$ decreases to one: the left side tends to the positive square of the residue at the simple pole of $\zeta_E$, while the right tends to zero. This proves the relative assertion.

### Applying the two estimates

Suppose $\rho$ is a continuous representation over $\mathbb Q_2$ with finite image at every local prime. Every element of $\mathcal D$ has finite-order image. By continuity and the Krull neighborhood basis there is a finite normal $E$ with $\rho(G_E)$ in the matrix neighborhood above. Then $\rho$ is trivial on $G_E\cap\mathcal D$.

If there were $x\in G_E$ with $\rho(x)\ne1$, the same neighborhood basis would give a finite normal $L$ with $G_L\subseteq G_E$ and $\rho(x)\notin\rho(G_L)$, by pulling back the open complement of $\{\rho(x)\}$. Put $M=G_E\cap(G_L\ker\rho)$. This is normal and open, contains $G_L$, and omits $x$. Its fixed field $L'$ is finite and normal, contains $E$, and satisfies $G_{L'}=M$. Since $G_E\cap\mathcal D$ is in the kernel of $\rho$, it lies in $M$. The relative assertion forces $L'=E$, impossible since $x\in G_E\setminus M$. Therefore $\ker\rho$ contains $G_E$, so the image is finite by the finite index of $G_E$. This contradicts the asserted infinite image at $\ell=2$. The reasoning uses continuity and local finiteness even without the asserted semisimplicity.

## Lean statements

`OMA.S_mo_368474.main` asserts existence for each coefficient prime. `mo368474_matrix_torsion_neighborhood` gives the torsion exclusion, `mo368474_no_trivial_relative_local_action` proves the relative assertion, and `mo368474_finite_relative_reduction` bounds the global image. `OMA.disproof` applies these at the prime two. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030010/results/mo-368474/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030010/results/mo-368474/proof.lean)
