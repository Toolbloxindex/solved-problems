# For odd $p$, free cyclotomic specializations force the Iwasawa $\mu$-invariant to vanish

## Source and exact scope

The source asks whether freeness of all the indicated cyclotomic quotients forces the Iwasawa $\mu$-invariant to vanish. The checked statement uses odd primes and the coordinates where the group generator corresponds to $1+T$ and has cyclotomic character value $1+p$. [MathOverflow 315736 (2018)](https://mathoverflow.net/questions/315736).

**Theorem.** Let $p$ be an odd prime, $\Lambda=\mathbb Z_p[[T]]$, and $M$ a finitely generated torsion $\Lambda$-module. Suppose $M/(T+1-(1+p)^k)M$ is free over $\mathbb Z_p$ for every integer $k\equiv1\pmod{p-1}$. Then $\mu(M)=0$, where $\mu(M)$ is the length of $M$ localized at the kernel of coefficientwise reduction $\Lambda\to\mathbb F_p[[T]]$. Negative powers of $1+p$ are taken in the unit group.

## Proof

Choose a finite generating set of $M$. For each generator, torsion gives a nonzero annihilating series. Their product is a nonzero series $a$ because $\Lambda$ is a domain, and it kills every generator. Let $d$ be the first index at which $a$ has a nonzero coefficient. Then $a=T^d g$ with $g(0)\ne0$.

For $n\ge0$, let $k=p^n$ and $c_n=(1+p)^{p^n}-1$. The congruence $p\equiv1\pmod{p-1}$ gives the required congruence for $k$. We have $p^{n+1}\mid c_n$ by induction. At $n=0$, $c_0=p$. For the induction step put $x=1+c_n$. Then $c_{n+1}=x^p-1=(x-1)\sum_{j=0}^{p-1}x^j$. The second factor is zero modulo $p$ since each term is one modulo $p$. Also, $c_n\ne0$, since $(1+p)^{p^n}>1$ as an integer and the integers embed in $\mathbb Z_p$. Thus we can choose $n$ such that
$$
0<|c_n|_p\le p^{-n-1}<|g(0)|_p.
$$
Write $c=c_n$. In particular $c$ cannot divide $g(0)$ in $\mathbb Z_p$ since every $p$-adic integer has norm at most one.

Put $Q=M/(T-c)M$, which is free over $\mathbb Z_p$ by the hypothesis at $k=p^n$. Multiplication by $T$ on $Q$ is multiplication by $c$, so $a$ acts as $c^d g$. Since multiplication by $c^d$ is injective on the free module, $g$ kills $Q$. Write $g=g(0)+Th$, using divisibility by $T$ of the series with zero constant term. If a basis of $Q$ had an element $e$, then
$$
g(0)e=-c\,he.
$$
The $e$-coordinate of this identity makes $g(0)$ a multiple of $c$, a contradiction. Hence the basis is empty and $Q=0$.

The inequality $|c|_p<|g(0)|_p\le1$ places $-c$ in the maximal ideal of $\mathbb Z_p$. Thus $T-c$ is a nonunit of the local ring $\Lambda$, since a series is a unit exactly when its constant term is a unit. The equality $Q=0$ is $M=(T-c)M$. Nakayama’s lemma for the finitely generated module gives $M=0$. Its localization therefore has length zero.

## Lean statements

`OMA.S_mo_315736.main` states the implication and `OMA.solution` proves it. The supporting lemmas `OMA.Mo315736.small_twist`, `OMA.Mo315736.series_factor`, and `OMA.Mo315736.common_annihilator` give the $p$-adic divisibility, the initial-power factorization, and the common annihilator, respectively. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-315736/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-315736/proof.lean).
