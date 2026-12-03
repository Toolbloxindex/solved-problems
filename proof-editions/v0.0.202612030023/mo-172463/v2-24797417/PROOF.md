# The two-atom kernel has equal squared singular values that tend to zero

## Source and exact scope

The MathOverflow problem *Trace class norms of special integral operators* concerns a general classification. This theorem gives a supporting calculation for the single measure $\delta_0+\delta_1$, with unit mass at each of $0$ and $1$. The formalization was AI-generated with Codex and submitted by @Genbox. [MathOverflow problem](https://mathoverflow.net/questions/172463)

In the ordered basis given by the two atoms, the kernel is represented by a real $2\times 2$ matrix with row and column indices in $\{0,1\}$. Division uses Lean's convention that $x/0=0$ for every real $x$. This matters on the diagonal at $a=0$. The theorem specifies every entry of the Gram matrix $K^{\mathsf T}K$ and gives the limit of its common diagonal entry along the full real neighborhood filter at $0$. The eigenvalues of this Gram matrix are the squared singular values of $K$, counted with multiplicity.

**Theorem.** For every $a\in\mathbb R$, set $p_0=0$, $p_1=1$, and define

$$
K_{ij}=\frac{a(p_i-p_j)}{(p_i-p_j)^2+a^2}
\qquad (i,j\in\{0,1\}).
$$

Then for every $i,j\in\{0,1\}$,

$$
\sum_{k=0}^{1} K_{ki}K_{kj}=
\begin{cases}
\left(\dfrac{a}{1+a^2}\right)^2 & i=j,\\
0 & i\ne j.
\end{cases}
$$

In addition,

$$
\lim_{a\to0}\left(\frac{a}{1+a^2}\right)^2=0.
$$

## Proof

Fix $a\in\mathbb R$ and write $b=a/(1+a^2)$. On the diagonal, $p_i-p_i=0$, so $K_{ii}=0/a^2=0$, including at $a=0$ under the stated division convention. For the entry $(0,1)$ the difference is $-1$, giving $K_{01}=-b$. For the entry $(1,0)$ the difference is $1$, giving $K_{10}=b$.

The sum over $k$ has two terms. For $(i,j)=(0,0)$ it is $0^2+b^2=b^2$, and for $(i,j)=(1,1)$ it is $(-b)^2+0^2=b^2$. For $(i,j)=(0,1)$ it is $0\cdot(-b)+b\cdot0=0$, and for $(i,j)=(1,0)$ it is $(-b)\cdot0+0\cdot b=0$. Lean machine-checks the entry identity on exactly these four ordered index pairs with $a$ arbitrary. It expands the sum over the two indices, simplifies the numerical terms and index equalities, and checks the resulting algebra by ring normalization.

The identity function $a\mapsto a$ and the polynomial $a\mapsto 1+a^2$ are continuous on $\mathbb R$. Since $a^2\geq0$ for every real $a$, the denominator is at least $1$ everywhere. The quotient of these continuous functions is therefore continuous everywhere, and squaring preserves continuity. At $a=0$ the squared quotient equals $(0/1)^2=0$. Continuity at $0$ gives the asserted limit.

## Lean statements

- `OMA.S_mo_172463.main` states the Gram matrix entry identity for every real parameter and both indices in `Fin 2`, together with convergence of the common diagonal entry to zero. [Lean statement](statement.lean)
- `OMA.solution` proves that same conjunction by the four index cases and continuity at zero. [Lean proof](proof.lean)
