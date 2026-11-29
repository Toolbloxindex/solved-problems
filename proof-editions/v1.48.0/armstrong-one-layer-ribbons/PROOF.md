# A one-layer extension for Armstrong’s sum-three ribbons

## Source statement

Let $`a\ge5`$ be coprime to $`6`$. In Armstrong’s Conjecture 10.2 the adjacent coprime cuts $`2`$ and $`3`$ give the weight vectors of sum three in the $`(a-1)`$-coordinate box. Encoding the three occupied positions with multiplicity gives the poset

```math
0\le x\le y\le z\le a-2
```

ordered coordinatewise. A saturated step increases one entry by one, and a ribbon has $`a`$ vertices. Reflection of the original weight box gives the corresponding slice at cut $`(a-1)^2-3`$. [Armstrong, §10](https://link.springer.com/article/10.1007/s00026-026-00819-9)

## Consequence and exact hypothesis

Call an inner-box partition prescribed at the faces if its starts at every rank $`s`$ are exactly the points on $`x=0`$ with the largest $`y`$ at that rank, in the number required by the rank polynomial, and its ends are exactly their images under $`(x,y,z)\mapsto(a-3-z,a-3-y,a-3-x)`$. This condition concerns the two sets of endpoints. The path starting at a particular vertex can end at any eligible endpoint.

For every $`a=6t+5`$, a prescribed inner-box partition at $`a`$ extends to a prescribed inner-box partition at $`a+2`$. Each old ribbon survives as the middle $`a`$ vertices of an enlarged ribbon. The complementary ribbons have explicit formulas. This treats only the transition $`6t+5\longrightarrow6t+7`$. The transition $`6t+7\longrightarrow6t+11`$ and unconditional existence of prescribed partitions remain open. A direct check at $`a=5`$ shows why the hypothesis matters. Its prescribed starts would be $`(0,0,0),(0,1,1)`$, and the rank-four end would be $`(1,1,2)`$. The first chain must use $`(0,0,2),(0,1,2)`$ before that end, leaving $`(1,1,1)`$ for the second chain at rank three, with its only successor already used. Prescribed partitions exist in the finite controls at $`a=11,17,23`$.

## Attack and proof

Write $`N=a-1=6t+4`$ and $`A=a+2=N+3`$. Translate the old inner box by $`(1,1,1)`$ to the part with $`x\ge1`$ and $`z\le N-1`$. For each translated ribbon prepend the point obtained by decreasing its first $`x`$ from 1 to 0. Append the point obtained by increasing its last $`z`$ from $`N-1`$ to $`N`$. These points are all distinct because different old starts and ends are distinct and the two sets of added points lie on disjoint parts of the boundary. The shift of a start rank is $`+2`$, and each enlarged path has $`A`$ points.

Put $`[m]=1+q+\cdots+q^{m-1}`$ and $`S_a=[a-1][a-2]/([2][3])`$. The inner-box rank polynomial is $`\genfrac{[}{]}{0pt}{}{a}{3}_q=[a]S_a`$, so $`S_a`$ gives the forced start counts. After stretching, the remaining rank polynomial is

```math
[A](S_{a+2}-q^2 S_a)=[A]\frac{[2a-1]}{[3]}.
```

Indeed the numerator difference is $`[2][a]+q^a[2][a-1]=[2][2a-1]`$. Thus the remaining chains start at $`3j`$ for $`0\le j<Q=(2N+1)/3=4t+3`$.

Flatten the two exterior faces using coordinates $`(y,w)`$ with $`w=x+z`$. The inverse is $`\bigl(\max(0,w-N),y,\min(w,N)\bigr)`$, and the rank is $`r=y+w`$. At fixed rank the full shell has the interval

```math
\max(0,\lceil (r-N)/2\rceil)\le y\le\min(N,\lfloor r/2\rfloor).
```

The prepended old points remove the highest $`B(r)=[q^{r-2}]S_a`$ values of $`y`$. The appended points remove the lowest $`B(3N-r)`$ values by reflection. The remaining interval has upper endpoint $`U_r=\min(N,\lfloor r/2\rfloor)-B(r)`$.

Use ascending labels $`j`$ in that interval, with $`j`$ active for $`3j\le r\le3j+N+2`$. The rank polynomial shows that the active labels and the interval have equal size. The corresponding value of $`y`$ is $`j+D(r)`$, where

```math
D(r)=U_r-\min(Q-1,\lfloor r/3\rfloor)=
\begin{cases}
\max(0,\lfloor(r+2-N)/3\rfloor), & r\le 2N-2,\\
\min(N,\lfloor r/2\rfloor)-(Q-1), & r\ge 2N-2.
\end{cases}
```

For the first formula let $`T(s)`$ count $`2i+3j=s`$ with $`i\ge1,j\ge0`$, taking $`T(s)=0`$ for $`s<0`$. By the six residues, $`T(s)=\lfloor s/2\rfloor-\lfloor s/3\rfloor`$ for $`s\ge0`$. In $`B(r)`$ the ranges are $`1\le i\le N/2`$ and $`0\le j<(N-1)/3`$. The two exceeded bounds subtract respectively $`T(r-N)`$ and $`T(r-N+1)`$. They cannot both be exceeded before rank $`2N+1`$. Therefore $`D(r)=T(r-N)+T(r-N+1)`$ up to $`2N-2`$, which simplifies to the first formula. In the second range $`B(r)=0`$ and the largest label is $`Q-1`$. The two formulas agree at $`2N-2`$.

The offset increases by 0 or 1 at each step. Hence exactly one of $`y,w`$ increases by one, which gives a legal unit step in the original triple under the inverse. At a birth rank $`r=3j`$ the new point has $`y=U_r`$. For $`r\le N`$ it lies on $`x=0`$. For $`r>N`$ the inequality $`U_r\ge r-N`$ follows from $`j\le Q-1`$ and $`D(3j)=j-\lfloor N/3\rfloor`$. This is the highest remaining point of the start face, so the enlarged starts are again prescribed. Reflection maps rank $`r`$ to $`3N-r`$ and reverses both the $`y`$ interval and the active-label order, with $`j\mapsto Q-1-j`$. Hence the ends are prescribed as well. This proves the one-layer extension.
