# Extending Armstrong’s sum-three ribbons from $6t+5$ to $6t+7$ with prescribed endpoints

## Source and exact scope

In Armstrong’s 2026 conjecture, the consecutive coprime cuts $2$ and $3$ give the weight vectors of sum three for $a\ge5$ coprime to $6$. Listing the three occupied positions with multiplicity gives the poset $0\le x\le y\le z\le a-2$ with coordinatewise order. A saturated step increases one coordinate by one, and a ribbon has $a$ points. The rank is $x+y+z$. [Armstrong, Definition 10.1 and Conjecture 10.2](https://link.springer.com/article/10.1007/s00026-026-00819-9)

The inner box has $z\le a-3$. A partition into ribbons has prescribed endpoints if its starts at each rank are the points on $x=0$ with the largest middle coordinates, taking the number required by the rank counts, and its ends are their images under $(x,y,z)\mapsto(a-3-z,a-3-y,a-3-x)$. This prescribes the two sets of endpoints and allows arbitrary pairings between them.

**Theorem.** For every integer $t\ge0$, let $a=6t+5$. Any inner-box partition into $a$-point ribbons with prescribed endpoints extends to a partition of the inner box at parameter $a+2$ into $(a+2)$-point ribbons with prescribed endpoints. Each old ribbon remains the middle $a$ points of an enlarged ribbon after translation. Under the same hypothesis, the full sum-three slice and its reflected slice at parameter $a+2$ admit ribbon partitions.

## Proof

### Why the endpoint hypothesis matters

A direct check at $a=5$ shows why the hypothesis matters. Its prescribed starts would be $(0,0,0),(0,1,1)$, and the rank-four end would be $(1,1,2)$. The first chain must use $(0,0,2),(0,1,2)$ before that end, leaving $(1,1,1)$ for the second chain at rank three, with its only successor already used. Prescribed partitions exist in the finite controls at $a=11,17,23$.

### Constructing the larger inner partition

Write $N=a-1=6t+4$ and $A=a+2=N+3$. Translate the old inner box by $(1,1,1)$ to the part with $x\ge1$ and $z\le N-1$. For each translated ribbon prepend the point obtained by decreasing its first $x$ from 1 to 0. Append the point obtained by increasing its last $z$ from $N-1$ to $N$. These points are all distinct because different old starts and ends are distinct and the two sets of added points lie on disjoint parts of the boundary. The shift of a start rank is $+2$, and each enlarged path has $A$ points.

Put $[m]=1+q+\cdots+q^{m-1}$ and $S_a=[a-1][a-2]/([2][3])$. The inner-box rank polynomial is $\genfrac{[}{]}{0pt}{}{a}{3}_q=[a]S_a$, so $S_a$ gives the forced start counts. After stretching, the remaining rank polynomial is

$$
[A](S_{a+2}-q^2 S_a)=[A]\frac{[2a-1]}{[3]}.
$$

Indeed the numerator difference is $[2][a]+q^a[2][a-1]=[2][2a-1]$. Thus the remaining chains start at $3j$ for $0\le j<Q=(2N+1)/3=4t+3$.

Flatten the two exterior faces using coordinates $(y,w)$ with $w=x+z$. The inverse is $\bigl(\max(0,w-N),y,\min(w,N)\bigr)$, and the rank is $r=y+w$. At fixed rank the full shell has the interval

$$
\max(0,\lceil (r-N)/2\rceil)\le y\le\min(N,\lfloor r/2\rfloor).
$$

Whenever $B(r)=[q^{r-2}]S_a$ is positive, the old start face occupies its $B(r)$ highest middle coordinates at rank $r-2$. Translation and prepending increase each of them by one. The highest becomes $1+\lfloor(r-2)/2\rfloor=\lfloor r/2\rfloor$, which is the highest shell value because $r\le2N-4$. Thus the prepended points remove the highest $B(r)$ shell values. The appended points remove the lowest $B(3N-r)$ values by reflection. The remaining interval has upper endpoint $U_r=\min(N,\lfloor r/2\rfloor)-B(r)$.

Use ascending labels $j$ in that interval, with $j$ active for $3j\le r\le3j+N+2$. The rank polynomial shows that the active labels and the interval have equal size. The corresponding value of $y$ is $j+D(r)$, where

$$
D(r)=U_r-\min(Q-1,\lfloor r/3\rfloor)=
\begin{cases}
\max(0,\lfloor(r+2-N)/3\rfloor), & r\le 2N-2,\\
\min(N,\lfloor r/2\rfloor)-(Q-1), & r\ge 2N-2.
\end{cases}
$$

For the first formula let $T(s)$ count $2i+3j=s$ with $i\ge1,j\ge0$, taking $T(s)=0$ for $s<0$. By the six residues, $T(s)=\lfloor s/2\rfloor-\lfloor s/3\rfloor$ for $s\ge0$. In $B(r)$ the ranges are $1\le i\le N/2$ and $0\le j<(N-1)/3$. The two exceeded bounds subtract respectively $T(r-N)$ and $T(r-N+1)$. They cannot both be exceeded before rank $2N+1$. Therefore $D(r)=T(r-N)+T(r-N+1)$ up to $2N-2$, which simplifies to the first formula. In the second range $B(r)=0$ and the largest label is $Q-1$. The two formulas agree at $2N-2$.

The offset increases by 0 or 1 at each step. Hence exactly one of $y,w$ increases by one, which gives a legal unit step in the original triple under the inverse. At a birth rank $r=3j$ the new point has $y=U_r$. For $r\le N$ it lies on $x=0$. For $r>N$ the inequality $U_r\ge r-N$ follows from $j\le Q-1$ and $D(3j)=j-\lfloor N/3\rfloor$. This is the highest remaining point of the start face, so the enlarged starts are again prescribed. Reflection maps rank $r$ to $3N-r$ and reverses both the $y$ interval and the active-label order, with $j\mapsto Q-1-j$. Hence the ends are prescribed as well.

### Completing and reflecting the sum-three slice

At parameter $A=a+2$, the inner partition covers $z\le A-3$. The remaining face has $z=A-2$ and $0\le x\le y\le A-2$. Its pair order is the sum-two slice at the same parameter, and $A$ is odd. The sum-two construction partitions this face into $A$-point ribbons whose steps are also saturated in the full triple poset. Adding these ribbons completes the sum-three partition. [Sum-two construction](https://github.com/Toolbloxindex/solved-problems/tree/v1.13.0/results/armstrong-odd-two-ribbons)

With $m=A-1$, complementing each weight coordinate by $w\mapsto m-w$ reverses the order and sends sum three to $m^2-3$. The cuts $m^2-4$ and $m^2-3$ are both coprime to $A$ because their residues are $-3$ and $-2$ and $A$ is coprime to six. Reverse each complemented ribbon to obtain the partition of that slice.

## Verification

[Verification record](https://github.com/Toolbloxindex/solved-problems/blob/v1.48.0/results/armstrong-one-layer-ribbons/WrittenVerification.json) · [Independently reviewed written proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.48.0/results/armstrong-one-layer-ribbons/PROOF.md)
