# Integer matrices preserving the coordinate product are diagonal or antidiagonal

## Source and exact scope

Anubhav Mukherjee’s problem asks whether every self-diffeomorphism of $S^2\times S^2$ is isotopic to one that preserves the fibers or exchanges the two sphere factors. It proposes using the two factor classes in homology. [MathOverflow problem](https://mathoverflow.net/questions/350703)

The Künneth formula gives the classes of $S^2\times\{p\}$ and $\{p\}\times S^2$ as a basis of $H_2(S^2\times S^2;\mathbb Z)$. Each has self-intersection zero, as one can move the point in the other factor to obtain a disjoint representative. With the product orientation the two classes intersect transversely at one point with positive sign. Thus a class with coordinates $(x,y)$ has self-intersection $2xy$. The classes of square zero lie on the two coordinate axes, and the primitive ones are precisely the two factor classes and their negatives. Here primitive means nonzero and indivisible by any integer of absolute value greater than one.

The statement submitted by @Genbox is recorded in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. It gives a supporting result at the level of homology for the problem’s isotopy question. An integer linear map that preserves the coordinate product on every integer pair either sends each axis onto itself or exchanges the two axes. Its two nonzero matrix entries are both $1$ or both $-1$.

The theorem applies to the homology action of an orientation-preserving self-diffeomorphism because that action preserves self-intersection. An orientation-reversing self-diffeomorphism negates self-intersection. Its action still permutes the primitive square-zero classes because it is an integral automorphism and preserves the square-zero condition.

**Theorem.** For all integers $a,b,c,d$, suppose that

$$
(ax+by)(cx+dy)=xy \qquad\text{for all }x,y\in\mathbb Z.
$$

Then either $b=c=0$ and $ad=1$, or $a=d=0$ and $bc=1$.

## Proof

Let $H$ be the hypothesis that $(ax+by)(cx+dy)=xy$ for every integer pair $(x,y)$. Evaluating $H$ at $(1,0)$ and simplifying gives $ac=0$. Evaluating it at $(0,1)$ gives $bd=0$. Because the integers have no zero divisors, $a=0$ or $c=0$, and $b=0$ or $d=0$.

At $(1,1)$ the same hypothesis gives $(a+b)(c+d)=1$. This resolves all four combinations of the two zero-product alternatives.

- If $a=b=0$, the first factor is zero, contradicting the equality to $1$.
- If $a=d=0$, the equality becomes $bc=1$, giving the antidiagonal alternative.
- If $c=b=0$, the equality becomes $ad=1$, giving the diagonal alternative.
- If $c=d=0$, the second factor is zero, again contradicting the equality to $1$.

## Lean statements

- `OMA.S_mo_350703.main` states the dichotomy for the four integer matrix entries under the coordinate-product identity. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition. It uses Mathlib’s `mul_eq_zero` to obtain the two zero-product alternatives over the integers, then simplifies the identity at $(1,1)$ in each of the four branches. [Lean proof](proof.lean)
