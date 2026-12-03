# A quartic potential with a nonzero class annihilated by every generator

## Source and exact scope

Yuri Volkov asked whether a homogeneous potential of degree at least four, possibly twisted, can define a Jacobian algebra with a nonzero element killed on the left by every generator. The formal existence statement allows the field and the number of generators to vary. The witness uses a single generator over $\mathbb Q$. The two-generator case, which the author singled out, remains outside the scope of this argument. [MathOverflow 312627 (2018)](https://mathoverflow.net/questions/312627).

In the free associative algebra $F=k\langle x_1,\ldots,x_n\rangle$, an element of exact homogeneous degree $d$ is a nonzero linear combination of words of length $d$. For relations $f_1,\ldots,f_n$ let $(f_1,\ldots,f_n)$ denote their two-sided ideal.

**Theorem.** There exist a field $k$, natural numbers $n,s$ with $s+1\ge4$, an element $w\in F$ of exact homogeneous degree $s+1$, and elements $f_i\in F$ of exact homogeneous degree $s$ such that
$$
w=\sum_{i=1}^{n} x_i f_i
$$
and either $w=\sum_{i=1}^{n} f_i x_i$ or $w=\sum_{i=1}^{n} f_i\nu(x_i)$ for some $k$-algebra automorphism $\nu$ of $F$. The quotient $F/(f_1,\ldots,f_n)$ contains an element $g\ne0$ with $[x_i]g=0$ for every $i$.

## Proof

Take $k=\mathbb Q$, $n=1$, $s=3$, and write $x$ for the only generator. Set $w=x^4$ and $f_1=x^3$. For each $d$, the product of the word consisting of $d$ copies of $x$ is $x^d$. The algebra map $F\to\mathbb Q[T]$ sending $x$ to $T$ sends this product to the nonzero polynomial $T^d$. In particular $w$ and $f_1$ have the required exact homogeneous degrees. The equalities $x\,x^3=x^4=x^3x$ give the untwisted potential. Lean checked the numerical bound $4\le 3+1$ directly.

Set $I=(x^3)$ and $g=[x^2]\in F/I$. The composite map $F\to\mathbb Q[T]\to\mathbb Q[T]/(T^3)$ kills $x^3$, so its kernel contains $I$. If $x^2$ belonged to $I$, then $T^2$ would be divisible by $T^3$. Every multiple of $T^3$ has coefficient zero in degree two, whereas that coefficient of $T^2$ is one. Lean checked $2<3$ and the coefficient calculation. Thus $g\ne0$. Finally $[x]g=[x^3]=0$, which verifies the condition for the only generator.

## Lean statements

`OMA.S_mo_312627.main` states the existence theorem and `OMA.solution` constructs the witnesses. The supporting lemmas `OMA.S_mo_312627.singleGenerator_hasDegree` and `OMA.S_mo_312627.singleGenerator_cube_span` verify the homogeneous degree and the nonzero class, respectively. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-312627/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-312627/proof.lean).
