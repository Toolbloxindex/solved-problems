# A projective line gives a counterexample to the proposed general-type property

## Source and exact scope

[Sajad Salami's MathOverflow problem (2018)](https://mathoverflow.net/questions/291956) asks whether every subvariety of a specified projective determinant locus is of general type after a distinct specialization of the parameters. The formal statement takes a characteristic-zero field $k$, integers $2\le s\le r<n$ satisfying $sr+1+n<ns$, and distinct $b_0,\ldots,b_n\in k$. For each $i>r$, the defining determinant uses columns $0,\ldots,r,i$. Its first $r+1$ rows have entries $b_j^a$ for $0\le a\le r$, with the row for $a=0$ all ones. The last row has entries $x_j^s$. After base change to $K=\overline k$, an integral subvariety in an affine coordinate chart is represented by a prime ideal containing the chart equations. Its function field is the fraction field of the quotient. The audited proposition asks for general type of all such function fields, using regular pluricanonical forms on smooth affine models.

**Counterexample.** Take $k=\mathbb Q$, $s=r=2$, $n=6$ and $b_j=j$ for $0\le j\le6$. In the chart $x_0=1$, there is a prime ideal containing the defining equations whose quotient fraction field is not of general type over $K=\overline{\mathbb Q}$. Thus the universal assertion over the parameters, specializations, charts and prime ideals is false.

## Proof

Lean checked the parameter inequalities $2\le2\le2<6$ and $2\cdot2+1+6=11<12=6\cdot2$. Distinct integers give distinct rational $b_j$. In the chart $x_0=1$, map the polynomial coordinate ring in the other six coordinates onto $K[t]$ by $x_j\mapsto 1+jt$ for $j=1,\ldots,6$. This map is surjective because $x_1-1$ maps to $t$, and its kernel is prime because $K[t]$ is a domain.

For every defining determinant, its last row after substitution is a linear combination of the other three rows, by $(1+jt)^2=1+2tj+t^2j^2$. Therefore every chart equation belongs to the kernel. Geometrically the parametrization comes from the line $[u:v]\mapsto[u+b_0v:\cdots:u+b_6v]$, since the two coefficient vectors are independent. The quotient field is $F=K(t)$.

To verify the failure of general type in the formal definition, any $K$-derivation of $F$ is determined by its value on $t$ by the polynomial and quotient rules, and ordinary differentiation gives a derivation taking $t$ to one. Hence the space of derivations over $F$ has dimension one. For any basis derivation $D$, $D(t)\ne0$. If there were a nonzero regular pluricanonical form in tensor power $m>0$, write its scalar coordinate in that basis as $c$. On the smooth affine model $K[t]$, regularity forces $c=p(t)D(t)^m$ with $p\in K[t]$: every derivative of a polynomial is a polynomial multiple of $D(t)$, and $t$ itself yields that generator. On the smooth affine model $K[t^{-1}]$, the same argument gives $c=q(t^{-1})D(t^{-1})^m$. Both models have fraction field $F$. The identity $D(t^{-1})=-t^{-2}D(t)$ gives, after cancelling $D(t)^m$,
$$
p(t)=(-1)^m q(t^{-1})t^{-2m}.
$$
The left side has degree at least zero if nonzero. The right side as a nonzero rational function has degree at most $-2m$, since $q(t^{-1})$ has degree at most zero. Thus both must be zero, contradicting $c\ne0$. General type in the stated sense requires a nonzero regular form in a positive tensor power to form the ratios, so $F$ fails it.

## Lean statements

`OMA.S_mo_291956.main` asserts general type for every chart prime under the specified hypotheses. `mo291956_equations` verifies containment of the equations in the line's kernel, and `mo291956_not_general_type` proves that a rational function field in one variable fails the stated condition. `OMA.disproof` combines them for the rational specialization above. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-291956/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-291956/proof.lean)
