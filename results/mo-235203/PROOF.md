# Strict inclusion of the relative Jacobson radicals for $\mathbb R\subseteq\mathbb C$

## Source and exact scope

The MathOverflow problem *Relative variants of the Jacobson radical*, credited to user68822, defines two subsets of a commutative ring $B$ for an extension $A\subseteq B$ of rings with identity. The set $\bar J_A(B)$ consists of the elements $b$ for which $1+ab$ is a unit in $B$ for every $a\in A$. The set $\hat J_A(B)$ consists of the elements $b$ for which $u+ab$ is a unit in $B$ for every $a\in A$ and every unit $u$ of $B$. Taking $u=1$ gives $\hat J_A(B)\subseteq\bar J_A(B)$. [Source problem](https://mathoverflow.net/questions/235203)

The statement submitted by @Genbox is from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. The Lean proof credits @Toolbloxindex.

This supporting result shows that the source problem's inclusion is strict for the usual real-to-complex field extension. Adding any real multiple of the imaginary unit to $1$ keeps the sum invertible. Zero is the only complex number whose every real multiple can be added to any complex unit while keeping the sum invertible.

**Theorem.** Use the usual embedding $\mathbb R\hookrightarrow\mathbb C$, let $i$ be the imaginary unit, and write $\mathbb C^\times$ for the group of complex units. Then $1+ai\in\mathbb C^\times$ for every $a\in\mathbb R$. For every $z\in\mathbb C$,

$$
\bigl(\forall a\in\mathbb R,\ \forall u\in\mathbb C^\times,\ u+az\in\mathbb C^\times\bigr)
\quad\Longleftrightarrow\quad z=0.
$$

Consequently, $\hat J_{\mathbb R}(\mathbb C)=\{0\}\subsetneq\bar J_{\mathbb R}(\mathbb C)$, with $i$ in the set difference.

## Proof

In the field $\mathbb C$, a complex number is a unit exactly when it is nonzero. Every nonzero number has a multiplicative inverse, and zero times any number is zero, which differs from $1$.

Fix $a\in\mathbb R$. Under the usual embedding, $a$ has imaginary part zero, and $i$ has real part zero and imaginary part one. The formula $\operatorname{Re}(xy)=\operatorname{Re}(x)\operatorname{Re}(y)-\operatorname{Im}(x)\operatorname{Im}(y)$ gives $\operatorname{Re}(ai)=0$. Thus $1+ai$ has real part one and is nonzero, so it is a unit. This proves $i\in\bar J_{\mathbb R}(\mathbb C)$.

Suppose $z\in\mathbb C$ satisfies the quantified unit condition for $\hat J_{\mathbb R}(\mathbb C)$. If $z\ne 0$, then $-z\ne 0$ because negating twice gives $z$. Thus $-z$ is a complex unit. Applying the condition with $a=1$ and $u=-z$ would make $-z+1\cdot z=0$ a unit, a contradiction. Hence $z=0$. Conversely, when $z=0$, the sum $u+az$ equals the unit $u$ for every real $a$ and every complex unit $u$. This proves $\hat J_{\mathbb R}(\mathbb C)=\{0\}$. Since $i$ has imaginary part one, it lies outside $\{0\}$ and witnesses strict inclusion.

## Lean statements

- `OMA.S_mo_235203.main` states the unit condition for $1+ai$ for every real $a$ and the equivalence between the second unit condition and $z=0$ for every complex $z$. [Lean statement](statement.lean)
- `OMA.solution` proves both claims using the real part of $1+ai$ and the choice of unit $-z$ when $z\ne0$. [Lean proof](proof.lean)
