# Integer-linear derivations vanish on $p$th powers in commutative rings of characteristic $p$

## Source and exact scope

Lewis Topley's problem starts with filtered algebras over an algebraically closed field of positive characteristic whose associated graded algebras are finitely generated polynomial rings with induced Poisson brackets. The supplied excerpt asks for references on Poisson algebras in positive characteristic. After noting that symplectic leaves can be nonalgebraic in characteristic zero, it asks for criteria for algebraicity and constructions of nonalgebraic leaves. It introduces symplectic cores as a possible substitute for leaves in positive characteristic. [Symplectic leaves in positive characteristic](https://mathoverflow.net/questions/239063)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

In a commutative ring of characteristic $p$, taking a $p$th power always gives an element that every derivation over the integers sends to zero. The parameter $p$ ranges over all natural numbers, including zero and composite numbers. At $p=0$, the element in question is the multiplicative identity.

This is a supporting result for the source problem. In a Poisson ring of positive characteristic $p$, the Hamiltonian map $b\mapsto\{a,b\}$ is a derivation over the integers for each $a$. The checked identity thus gives $\{a,b^p\}=0$ for every $a$ and $b$, placing the $p$th powers in the Poisson center.

Here characteristic $p$ means that the image of a natural number $n$ in the ring is zero exactly when $p$ divides $n$. An integer-linear derivation $D$ satisfies $D(uv)=uD(v)+vD(u)$, with the ring acting on itself by multiplication.

**Theorem.** Let $p\in\mathbb N$, let $A$ be a commutative ring of characteristic $p$, and let $D\colon A\to A$ be a $\mathbb Z$-linear derivation. Then $D(x^p)=0$ for every $x\in A$.

## Proof

Fix $p$, $A$, $D$, and $x$ as in the theorem. Mathlib's iterated Leibniz rule gives

$$
D(x^p)=p\mathbin{\bullet}\bigl(x^{p-1}D(x)\bigr),
$$

where $\bullet$ denotes repeated addition and $p-1$ is subtraction in the natural numbers. For $p\ge 1$, applying the product rule to the $p$ factors gives one term for each factor. In that term, the factor is replaced by $D(x)$ and the other $p-1$ factors are $x$. Commutativity makes all these terms equal to $x^{p-1}D(x)$. At $p=0$, the product rule gives $D(1)=D(1\cdot 1)=D(1)+D(1)$, so $D(1)=0$ by cancellation. The right side of the iterated rule is then the zero-fold sum.

Adding a ring element $p$ times equals multiplying it by $p\,1_A$, the image of $p$ in $A$. The characteristic hypothesis gives $p\,1_A=0$ because $p$ divides itself. Therefore

$$
D(x^p)=(p\,1_A)\bigl(x^{p-1}D(x)\bigr)=0.
$$

## Lean statements

- `OMA.S_mo_239063.main` states the theorem with ring carrier `A : Type` and derivations over $\mathbb Z$. [Lean statement](statement.lean)
- `OMA.solution` proves that statement. It applies `Derivation.leibniz_pow`, converts repeated addition to multiplication by the natural-number cast with `nsmul_eq_mul`, rewrites that cast to zero using `CharP.cast_eq_zero`, and simplifies the product with `zero_mul`. [Lean proof](proof.lean)
