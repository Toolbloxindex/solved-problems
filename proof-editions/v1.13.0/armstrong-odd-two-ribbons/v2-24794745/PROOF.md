# Ribbons in Armstrong's sum-two slice for every odd parameter

## Source and exact scope

Armstrong’s 2026 conjecture asks for partitions into ribbons of length $a$ for slices between consecutive cuts coprime to $a$. The order compares all suffix sums coordinatewise. The height is the sum of those suffix sums. [Definition 10.1 and Conjecture 10.2](https://link.springer.com/article/10.1007/s00026-026-00819-9)

**Theorem.** For every odd integer $a\ge3$, the set of points $x\in\{0,\ldots,a-1\}^{a-1}$ with $\sum_j x_j=2$ admits a partition into saturated chains of $a$ points with consecutive heights. This is the case $(c',c)=(1,2)$. The reflected slice at sum $(a-1)^2-2$ has the same partition property by the written argument below.

## Proof

### Uniform construction

Write $a=2n+1$ with $n>0$, and put $m=2n$. Use zero-based indices $0,\ldots,m-1$. Encode a point by the ordered pair $0\le i\le j<m$ of its occupied indices counted with multiplicity. For example, $i=j$ means a two at that coordinate. Its tilted row vector has entries $\mathbf 1_{h\le i}+\mathbf 1_{h\le j}$. These are precisely the weakly decreasing nonnegative row vectors beginning with 2. The original box's restrictions on row differences are automatic because $m\ge2$. The tilted height is $i+j+2$. Increasing either index by one inside the triangle increases just one tilted coordinate by one.

For each $t=0,\ldots,n-1$, make a ribbon from ranks $r=2t,\ldots,2t+m$ of the column-index sum. At rank $r$ take the pair

$$
i=t+d(r),\qquad j=r-i,\qquad
d(r)=\max\left(0,\left\lfloor\frac{r+2-m}{2}\right\rfloor\right).
$$

The rank interval has $m+1=a$ points. The shift changes by zero or one at a step, so exactly one column index increases by one.

At each rank the admissible first indices of the triangle are the integers from $\max(0,r-m+1)$ through $\lfloor r/2\rfloor$. If $r<m$, the active chains have $t=0,\ldots,\lfloor r/2\rfloor$, with $d(r)=0$. If $r=m+2s+\epsilon$ with $\epsilon\in\{0,1\}$, the active chains have $t=s+\epsilon,\ldots,n-1$. They give first indices $2s+\epsilon+1,\ldots,n+s$, exactly the required interval. Each pair therefore appears once, and each adjacent step is saturated in the source's tilted order.

At $a=7$ the first ribbon runs through $(0,0),(0,1),\ldots,(0,5),(1,5)$. [Independent finite checks](https://github.com/Toolbloxindex/solved-problems/blob/v1.13.0/results/armstrong-odd-two-ribbons/review_controls.py)

The coordinate complement $x_j\mapsto m-x_j$ reverses the tilted order and sends sum 2 to $m^2-2$. Since $m^2\equiv1\pmod a$, this is also a single slice between consecutive coprime cuts $m^2-3$ and $m^2-2$. Reversing the complemented ribbons proves this matching reflected case in the written argument.

## Lean statements

- `ArmstrongOddTwo.c2_ribbon_partition` checks the partition and its one-coordinate steps for the sum-two slice. [Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.13.0/results/armstrong-odd-two-ribbons/OddTwo.lean).
