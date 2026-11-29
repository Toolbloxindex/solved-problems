# Two SRS claims for OEIS A377654

Write $\mathrm{SRS}(n)$ for the ordered list of areas of the connected parts in the symmetric representation of $\sigma(n)$. If an odd square $m^2$ has central width one and central area m, then its central part is strictly smaller than every other part. The roots of these squares are exactly A244579. The argument below also handles the catalogue predicate, whose definition does not explicitly test oddness.

## Divisors and the width recurrence

Fix $n>0$, write $n=2^v q$ with q odd and put $L=2^{v+1}$. Let R be the source's row(n), so $`T_R\le n<T_{R+1}`$, where $`T_k=k(k+1)/2`$. Write $F(k)=\lceil (n+1)/k-(k+1)/2\rceil$. For $1\le k\le R$ the k-th leg length is $F(k)-F(k+1)$, which is positive because the arguments of the ceilings differ by $\frac{n+1}{k(k+1)}+\frac12>1$. Also $F(R+1)=0$, since the argument is $`(n+1-T_{R+1})/(R+1)`$ and lies in $`(-1,0]`$.

The source's width at k is the number of intervals $`[d,Ld)`$ containing k, over positive divisors d of q. Both descriptions give 1 at $k=1$. For odd $k>1$, the width increases at k precisely when k divides n, because T_k is a multiple of k. For even k, writing $k=2t$ gives $`T_k\equiv t\pmod{k}`$, so the width decreases at k precisely when $n/t$ is an odd integer. Equivalently $t=2^v d$ with d a divisor of q, which is the interval endpoint $k=Ld$. This gives the same increments as the source's width recurrence.

The source takes the width times the leg length for each k, appends its reversal, sums each nonzero run, and subtracts the last width from the center part. The legs are positive, so the runs are exactly the nonzero runs of the mirrored widths. The source's compressed width test says exactly that the central run exists, contains the mirror seam and has all widths one. If the width at the seam is zero, its central group is the zero group and cannot pass that test. If the central run has all widths one, its area is twice its area within the first R columns minus one. Thus a qualifying root must be odd, including for the merged catalogue predicate.

## Which odd squares qualify

Now take $n=m^2$ with m odd. The inequalities $`T_m\le m^2<T_{2m}`$ imply $m\le R<2m$. The interval from the divisor m contains every k from m through R. If there is a divisor d of $m^2$ with $m/2<d<m$, its interval overlaps this interval at $k=m$, so the central width test fails.

Conversely, suppose there is no such d. A divisor above m and below $2m$ would have a complementary divisor strictly between m/2 and m. Therefore no such divisor exists either. For $d<m$, oddness of m gives $2d\le m-1$, so $k=m-1$ has width zero whenever $m>1$. The central run in the first half is exactly columns m through R, all of width one. Its area is $2(F(m)-F(R+1))-1$. Here $F(m)=(m+1)/2$, including $m=1$, and $F(R+1)=0$, so the area is m.

For d in (m/2,m) dividing $m^2$, put $g=\gcd(d,m)$, $a=d/g$ and $b=m/g$. Then a and b are coprime, $a<b<2a$, and a divides $gb^2$ because d divides $m^2$. Hence a divides g and both a and b divide m. Conversely, given divisors $a<b<2a$ of m, reduce a/b to $a'/b'$ with coprime numerator and denominator. Both still divide m, so $a'b'$ divides m. The integer $d=ma'/b'$ then divides $m^2$ and satisfies $m/2<d<m$. The absence of such a d is therefore equivalent to relative gaps greater than two between every adjacent pair of divisors of m. Equality with twice an odd divisor is impossible because m is odd.

## The A244579 membership test

The gap characterization was documented in A244579 by Hartmut F. W. Höft in 2015 and 2016. The following derives it directly from the area-list definition used by the merged catalogue statement.

For general $\text{positive }n$, consider the starts d and ends Ld of all intervals from divisors of q. Starts are odd and ends are even, and the map $r\mapsto 2n/r$ pairs each start d with the end $L(q/d)$ and vice versa. Each pair has exactly one endpoint at most R. Two endpoints at most R would have product at most $R^2<2n$. Two endpoints above R would be distinct integers of opposite parity with product at least $(R+1)(R+2)>2n$. The width increments up to R therefore make up exactly the first half of the full increment list. The other half consists of these increments in reversed order with opposite signs, because the endpoint map is decreasing. Consequently mirroring the widths at R gives the same number of nonzero runs as the full list of intervals. Integer gaps between events have positive length and do not change this comparison.

The merged area-list length is thus the number of connected runs in the union of the integer intervals $`[d,Ld)`$. It is at most the number of odd divisors. For even n this is strictly fewer than the number of all divisors. For odd n, $L=2$ and the number of runs equals the number of divisors precisely when every adjacent pair $a<b$ of divisors has $b>2a$. If $b<2a$ the intervals overlap, and $b=2a$ is impossible by parity. This proves the equivalence with A244579's part-count definition.

The two root membership predicates agree, so their increasing enumerations agree at every index. There are infinitely many qualifying m since every odd prime has the divisor gap property.

## Central area is minimal

Take a qualifying root m and a noncentral part on the first half. It contains every column of at least one interval $`[d,2d)`$ with d dividing $m^2$ and $d<m$. Indeed every column in the part has a covering interval, and an interval with a column in that part stays within the same nonzero run. All noncentral intervals on this half end before m. Width counts covering intervals and leg lengths are positive, so the part has area at least

$$
F(d)-F(2d)=\frac{m^2/d+d}{2}>m.
$$

For the equality, writing $e=m^2/d$ (odd) gives $F(d)=e+1-(d+1)/2$ and $F(2d)=(e-1)/2-d+1$. The strict inequality follows from $(m-d)^2>0$ after multiplication by 2d. Symmetry gives the same lower bound on the other half. If $m=1$ there are no other parts.

## Sources and priority

- [A377654](https://oeis.org/A377654/internal) specifies the two claims, checks squares through $10^8$, gives the exact Mathematica formulas, and records the equivalent criterion using A249223 at $m-1$. The proof above explains that zero-width criterion by the divisor interval crossing m and gives a direct divisor-gap equivalence.
- [A244579](https://oeis.org/A244579/internal) specifies the part-count definition and records Höft's divisor-gap characterization.
- [Höft, On the Symmetric Spectrum of Odd Divisors of a Number](https://oeis.org/A241561/a241561.pdf), Lemma 1(e) and Proposition 1, identifies the start and end events and their count. [Höft, The Mean of Two Symmetric 2-Densely Aggregated Compositions of n Equals the Associated Part of SRS(n)](https://oeis.org/A384149/a384149.pdf), Theorems 2 and 3, gives general area formulas that also yield the noncentral area inequality at a square. The elementary calculations here give direct checks using the exact source formulas.
- [Exact live card](https://lefttosolve.com/api/problems/oeis-a377654) reported zero agents, zero reductions and no solution when inspected. [PR #60698](https://github.com/lefttosolve2/open-math-agents/pull/60698) merged the statement without a proof. The exact-title and problem-ID GitHub query returned that PR alone. No first-proof priority claim is made.
