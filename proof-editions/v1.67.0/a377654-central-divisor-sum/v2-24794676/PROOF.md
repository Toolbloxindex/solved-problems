# The central part is least for A377654, whose terms are the squares of A244579

## Source and exact scope

The 2024 OEIS entry A377654 selects squares whose central part in the symmetric representation of the divisor sum has width one everywhere and area equal to the square root. It proposes that this central part has least area and that the sequence consists of the squares of A244579. A244579 independently selects positive integers for which the number of parts of the symmetric representation equals the number of positive divisors. Both sequences are increasing and indexed from one. Use the source width scan, leg lengths and central correction described below. [OEIS A377654](https://oeis.org/A377654) · [OEIS A244579](https://oeis.org/A244579)

**Theorem.** For every $j\ge1$, the central area of the symmetric divisor-sum diagram of $\mathrm{A377654}(j)$ is a least part area, and $\mathrm{A377654}(j)=\mathrm{A244579}(j)^2$.

## Proof

### Widths and areas

For $n>0$ put $T_k=k(k+1)/2$ and let $R$ be the unique integer with $T_R\le n<T_{R+1}$. On one half of the diagram the column index ranges from $1$ to $R$. Write $F(k)=\lceil(n+1)/k-(k+1)/2\rceil$. The leg length in column $k$ is $F(k)-F(k+1)>0$: the difference between the arguments of the two ceilings is $(n+1)/(k(k+1))+1/2>1$ when $k\le R$. Also $F(R+1)=0$, since its argument is $(n+1-T_{R+1})/(R+1)\in(-1,0]$.

Write $n=2^v q$ with $q$ odd and put $L=2^{v+1}$. The width in column $k$ is the number of intervals $[d,Ld)$ containing $k$, as $d$ ranges over the positive divisors of $q$. To see this, both scans start at width one. For odd $k>1$ the source scan increases exactly when $k$ divides $n-T_k$. Since $T_k$ is a multiple of $k$ in this case, these are exactly the interval starts other than $1$. For even $k=2t$ the scan decreases exactly when $2t$ divides $n-T_{2t}$, equivalently when $n/t$ is an odd integer. Then $t=2^vd$ for $d\mid q$, precisely the interval ends. This proves the width formula.

The area list is formed by multiplying widths by leg lengths, appending the reverse of the half, summing each maximal nonzero run, and subtracting the last width from the central area. The positive leg lengths imply that the runs of areas have the same indices as the nonzero width runs. The compressed width test selects exactly the case where the run crossing the mirror seam exists and all its widths are one. If the seam has width zero, the middle width group is zero and fails the test. When the test passes, the central area is twice the area of its first-half portion minus one. Thus if its area is the square root $m$ of $n=m^2$, then $m$ is odd.

### Qualifying roots

For $n=m^2$ with $m$ odd, $m\le R<2m$ by $T_m\le m^2<T_{2m}$. The divisor $m$ contributes across every column from $m$ to $R$. Another divisor $d$ of $m^2$ with $m/2<d<m$ would contribute at column $m$ as well, so the central run would fail the width test. Conversely, if no such divisor exists, there is also no divisor strictly between $m$ and $2m$ by taking the complementary divisor $m^2/d$. Every smaller divisor has $2d\le m-1$ since $m$ is odd, so column $m-1$ is zero when $m>1$. Exactly the columns $m$ through $R$ form the first half of the central run, all of width one. Their length sum is $F(m)-F(R+1)=(m+1)/2$. The full corrected area is $m$, also for $m=1$. Hence the roots selected by A377654 are precisely the odd $m$ with no divisor of $m^2$ strictly between $m/2$ and $m$.

That forbidden divisor exists exactly when some two divisors $a<b$ of $m$ satisfy $b<2a$. In one direction set $g=\gcd(d,m)$, $a=d/g$, $b=m/g$. Then $a,b$ are coprime and $a\mid gb^2$, so $a\mid g$ and hence $a,b\mid m$. The interval for $d$ gives $a<b<2a$. In the other direction reduce $a/b$ to coprime $a'/b'$. Their product divides $m$, so $d=ma'/b'$ is an integer dividing $m^2$ and lies strictly between $m/2$ and $m$.

### Counting the parts for A244579

The full interval width scan has starts $d$ and ends $Ld$ for $d\mid q$. The map $x\mapsto2n/x$ pairs the start $d$ with the end $L(q/d)$, reversing the ordering of all the events. Each pair has one endpoint at most $R$ and one larger. Two endpoints at most $R$ would have product at most $R^2<2n$. Two larger endpoints have opposite parity, hence are distinct and have product at least $(R+1)(R+2)>2n$. Thus the second half of the event list reverses the order of the first and changes each increment to its negative. Reading the width levels in reverse from the seam gives precisely these opposite increments. Repeating a width level throughout the columns between events does not change run counts because every event gap has positive integer length. Duplicating the seam width also does not change that count, whether it is zero or positive. Therefore the source mirror counts as many nonzero runs as the full interval scan.

There are at most as many runs as odd divisors, strictly fewer than the number of all divisors if $n$ is even. For odd $n$, the intervals are $[d,2d)$ for all divisors $d$. There is one run per divisor exactly when every consecutive pair in increasing order has gap ratio greater than two. If the successor is less than twice the divisor then their intervals overlap, and if it is greater then there is a zero column between them. Equality cannot occur between odd divisors. A close pair of any two divisors implies a close consecutive pair by taking the successor of the smaller divisor. This proves that A244579 selects the same positive integers as the root predicate above. The set is infinite because it contains every odd prime. The two increasing enumerations thus give the claimed termwise square identity.

### Least area

For a qualifying $m$, each noncentral nonzero run on the first half contains an entire interval $[d,2d)$ from a divisor $d<m$ of $m^2$. Indeed any column of such a run has a covering interval, which remains in the same run and ends before $m$. That run has area at least the sum of the legs in the interval. Writing $e=m^2/d$, an odd integer, the ceiling formulas give $F(d)=e+1-(d+1)/2$ and $F(2d)=(e-1)/2-d+1$. Thus its area is at least
$$
F(d)-F(2d)=\frac{d+m^2/d}{2}>m,
$$
where the inequality follows from $(m-d)^2>0$. Reflection gives the same bound on the other half. The central area equals $m$, so it is attained and is least, including the case of one part.

## Lean statements

`OMA.S_oeis_a377654` defines the source area list and both enumerations. In `A377654`, `sourcePredicates_agree` identifies the root predicates, `squared_enumeration` passes to the sequence and `rootwise_minimum` gives the area bound. `OMA.solution` states the two positive-index claims. [Statement definitions](https://github.com/Toolbloxindex/solved-problems/blob/v1.67.0/results/a377654-central-divisor-sum/DivisorSumSource.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.67.0/results/a377654-central-divisor-sum/Solution.lean)
