# The scalar flux maps for exponents $3$ and $3/2$ are mutual inverses

## Source and exact scope

The MathOverflow problem *Connection between the p and q Laplacians*, by funda, asks how Hodge duality relates the $p$- and $q$-Laplacians for conjugate exponents and whether the spectrum of one gives information about the spectrum of the other. [MathOverflow problem](https://mathoverflow.net/questions/217990)

The statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6) gives a supporting result about scalar flux on $\mathbb R$ for $p=3$ and $q=3/2$, which satisfy $1/p+1/q=1$.

For a real scalar $t$ and exponent $r>1$, the scalar flux is $|t|^{r-2}t$ for $t\ne 0$, with value $0$ at $t=0$. In the two cases at hand, write

$$
F(x)=x|x|,\qquad
G(y)=
\begin{cases}
\sqrt{y} & \text{if } y\ge 0,\\
-\sqrt{-y} & \text{if } y<0.
\end{cases}
$$

Here $\sqrt{a}$ is the nonnegative square root for $a\ge 0$. The first branch includes zero.

Either scalar flux undoes the other. Starting with any real number, including zero, applying the two maps in either order returns the starting number.

**Theorem.** For the maps $F,G:\mathbb R\to\mathbb R$ defined above, $G(F(x))=x$ for every $x\in\mathbb R$, and $F(G(y))=y$ for every $y\in\mathbb R$.

## Proof

We use two square-root identities. If $a\ge 0$, then $(\sqrt a)^2=a$ by the defining property of the square root, and $\sqrt{a^2}=a$ because $a$ is the nonnegative number whose square is $a^2$. These are the imported results `Real.sq_sqrt` and `Real.sqrt_sq`, respectively. We also use that the real square root is nonnegative, as expressed by `Real.sqrt_nonneg`.

Fix $x\in\mathbb R$. If $x\ge 0$, then $|x|=x$ and $F(x)=x^2\ge 0$. Thus $G$ takes its nonnegative branch, and $G(F(x))=\sqrt{x^2}=x$.

If $x<0$, then $x\ne 0$, so $|x|>0$ and $F(x)=x|x|<0$. The negative branch of $G$ applies. Since $|x|=-x$, we have $-F(x)=-x(-x)=(-x)^2$. As $-x>0$, the square-root identity gives

$$
G(F(x))=-\sqrt{-F(x)}=-\sqrt{(-x)^2}=-(-x)=x.
$$

Now fix $y\in\mathbb R$. If $y\ge 0$, put $s=\sqrt y$. Then $G(y)=s$ and $s\ge 0$, so $|s|=s$. Consequently $F(G(y))=s^2=y$, using $y\ge 0$ in the identity for the square of a square root.

If $y<0$, put $s=\sqrt{-y}$. Here $-y\ge 0$ and $s\ge 0$. The negative branch gives $G(y)=-s$, and $|-s|=-(-s)=s$ since $-s\le 0$. Therefore

$$
F(G(y))=(-s)s=-s^2=-(-y)=y.
$$

This proves both identities for all real inputs.

## Lean statements

- `OMA.S_mo_217990.flux3` and `OMA.S_mo_217990.fluxThreeHalves` define $F$ and $G$, respectively.
- `OMA.S_mo_217990.main` states the conjunction of the two universally quantified inverse identities. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction by splitting each identity into cases according to the sign of its input. [Lean proof](proof.lean)
