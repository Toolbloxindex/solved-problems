# For $p>1$, the least positive representative of zero modulo $p$ is $p$

## Source and exact scope

Lior Bary-Soroker’s MathOverflow problem asks how small a bound $1\le B(p)\le p$ can be while ensuring that an absolutely irreducible projective variety over $\mathbb{F}_p$ of bounded degree and dimension has a rational point with coordinates between $1$ and $B(p)$. The setup takes $p$ to be a large prime. The question writes $V(\mathbb{F}_q)$ without specifying $q$. [MathOverflow problem](https://mathoverflow.net/questions/234100)

The Lean statement is from the `formal-conjectures` repository at upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with the credit “statement submitted by @Genbox”.

The Lean theorem is a supporting result. For any natural modulus greater than one, the first positive integer that reduces to zero is the modulus itself. The integer one reduces to a nonzero residue. The theorem concerns residue arithmetic and applies to composite moduli as well.

For prime $p$, this arithmetic gives a lower bound for positive integer lifts of the homogeneous coordinates of $[0:1]$. Every pair representing this point over $\mathbb{F}_p$ has first coordinate zero, so every positive integer lift of that coordinate is at least $p$. The pair of lifts $(p,1)$ attains the bound $B=p$ because it reduces to $(0,1)$, a nonzero pair representing the point. This illustrates the role of zero coordinates in the source problem’s general question about rational points on varieties.

**Theorem.** For every $p\in\mathbb{N}$ with $p>1$, write $\bar a$ for the image of $a\in\mathbb{N}$ in $\mathbb{Z}/p\mathbb{Z}$. The following hold.

1. For every $B\in\mathbb{N}$ with $B<p$, there is no $a\in\mathbb{N}$ satisfying $1\le a\le B$ and $\bar a=0$.
2. $\bar p=0$.
3. $\bar 1\ne 0$.

## Proof

Fix a natural number $p>1$. Mathlib equips the residue ring $\mathbb{Z}/p\mathbb{Z}$ with characteristic $p$. In this ring the natural-number cast is reduction modulo $p$. The characteristic lemma `CharP.cast_eq_zero_iff` says that a natural number $a$ casts to zero exactly when $p$ divides $a$.

Let $B\in\mathbb{N}$ satisfy $B<p$. If $1\le a\le B$ and $\bar a=0$, the characteristic lemma gives $a=pk$ for a natural number $k$. Because $a$ is positive, $k\ne 0$, so $k\ge 1$ and $p\le a$. This is the divisibility bound used in Lean as `Nat.le_of_dvd`. It gives $p\le a\le B$, contradicting $B<p$.

The characteristic identity `CharP.cast_eq_zero` gives $\bar p=0$. Finally, if $\bar 1=0$, the natural number $a=1$ would satisfy the excluded conditions with $B=1$. This bound is below $p$ by hypothesis, so $\bar 1\ne 0$.

## Lean statements

- `OMA.S_mo_234100.main` states all three assertions for every natural modulus greater than one. [Lean statement](statement.lean)
- `OMA.solution` proves that proposition using the characteristic of the residue ring and the lower bound on a positive multiple of the modulus. [Lean proof](proof.lean)
