# The sublevel sets of $z^2-1$ are empty below $-1$ and closed intervals otherwise

## Source and exact scope

Aleksandr Samarin’s MathOverflow problem starts from the Gaussian law of a single Itô integral with deterministic integrand and asks for the distribution of the multiple Wiener–Itô integral $I_n(f)$ over $[0,T]^n$. [MathOverflow problem](https://mathoverflow.net/questions/309177)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with credit “statement submitted by @Genbox”. The Lean proof credits @Toolbloxindex.

For any real cutoff $x$, the theorem tells which real numbers have a square minus one at most $x$. Below $-1$ no number qualifies. From $-1$ onward, the qualifying numbers are those within distance $\sqrt{x+1}$ of zero. The checked claim covers this set identity alone. It is a supporting result for the constant-kernel example in the second Wiener chaos, where the identity gives the sets used to calculate the cumulative distribution of the centered-square expression $Z^2-1$.

**Theorem.** For every $x\in\mathbb R$,

$$
\{z\in\mathbb R:z^2-1\le x\}
=
\begin{cases}
\varnothing & \text{if } x<-1,\\
[-\sqrt{x+1},\sqrt{x+1}] & \text{if } x\ge -1.
\end{cases}
$$

## Proof

Fix $x\in\mathbb R$. To prove the set equality, consider membership on both sides for an arbitrary real number $z$.

If $x<-1$, membership on the left would give $z^2-1\le x<-1$. Adding $1$ gives $z^2<0$, contradicting the nonnegativity of a real square. Thus the left-hand set is empty.

If $x\ge -1$, put $y=x+1$, so $y\ge 0$. The nonnegative square root $r=\sqrt y$ satisfies $r^2=y$. Adding $1$ to both sides shows that membership on the left is equivalent to $z^2\le y$. Since $|z|^2=z^2$, this is equivalent to $|z|^2\le r^2$.

Squaring preserves and reflects order on nonnegative real numbers. Indeed, if $0\le a<b$, then $b^2-a^2=(b-a)(b+a)>0$, so squaring is strictly increasing there. Both $|z|$ and $r$ are nonnegative, so $|z|^2\le r^2$ is equivalent to $|z|\le r$. Since $|z|=\max(z,-z)$, the inequality $|z|\le r$ holds exactly when $-r\le z\le r$. This is membership in the stated closed interval. At $x=-1$ its endpoints both equal zero, so the interval is the singleton $\{0\}$.

## Lean statements

- `OMA.S_mo_309177.main` states the sublevel-set identity for every real threshold. [Lean statement](statement.lean)
- `mo309177_sq_le_iff_between_sqrt` is the private lemma that, for real $z$ and $y$ with $y\ge 0$, equates $z^2\le y$ with membership in $[-\sqrt y,\sqrt y]$.
- `OMA.solution` proves the exact statement of `OMA.S_mo_309177.main` by splitting at $x=-1$ and applying the private lemma in the interval branch. [Lean proof](proof.lean)
