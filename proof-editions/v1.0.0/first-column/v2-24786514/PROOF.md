# Strict adjacent log-concavity in column one of the second-kind type-B $q$-Stirling array starts at rank six

## Source and exact scope

Sagan and Swanson conjectured weak log-concavity within each parity class for the coefficients of both type-B $q$-Stirling arrays. The checked strictness result concerns adjacent coefficients in column one of the second-kind array. It uses the recurrence
$$
S_{0,k}(q)=\mathbf 1_{k=0},\qquad S_{n+1,k}(q)=S_{n,k-1}(q)+[2k+1]_qS_{n,k}(q)
$$
where $[w]_q=1+q+\cdots+q^{w-1}$ and $S_{n,-1}=0$. Write $a_n(d)=[q^d]S_{n,1}(q)$, extended by zero to all integer degrees. [Sagan and Swanson, Definition 1.5 and Conjecture 7.5 (2023)](https://doi.org/10.1016/j.ejc.2023.103899).

**Theorem.** For every natural number $n$, the inequalities
$$
a_n(d)^2>a_n(d-1)a_n(d+1)\qquad(0<d<2n-2)
$$
hold at every interior degree if and only if $n\le1$ or $n\ge6$. At $n=5$, equality at an interior degree holds exactly at $d=1$.

## Proof

Since $[1]_q=1$, the zeroth column is always one. Consequently $F_n=S_{n,1}$ has $F_0=0$ and $F_{n+1}=1+(1+q+q^2)F_n$. For $n\ge1$ it is the sum of the powers $(1+q+q^2)^j$ for $0\le j<n$, and has positive coefficients throughout $[0,2n-2]$. Every degree in that interval arises by choosing exponents in $\{0,1,2\}$ in the last power. All other coefficients vanish.

At degree zero, the recurrence adds one at each step. At degrees one and two, it adds respectively the preceding constant coefficient and the sum of preceding coefficients in degrees zero and one. These recurrences, with zero initial row, give by induction
$$
a_n(0)=n,\qquad 2a_n(1)=n(n-1),\qquad 6a_n(2)=(n+1)n(n-1).
$$
Thus the degree-one gap equals $n^2(n-1)(n-5)/12$. It is negative for $n=2,3,4$, zero at $n=5$, and positive from $n=6$ onward.

The finite checks evaluate the recurrence explicitly. At rank five the row is $(5,10,20,25,26,19,11,4,1)$, giving gaps $(0,150,105,201,75,45,5)$ at degrees $1$ through $7$. This verifies weak log-concavity at rank five and the asserted equality case. At rank six the row is $(6,15,35,55,71,70,56,34,16,5,1)$ and the nine interior gaps are $(15,400,540,1191,924,756,260,86,9)$. Lean checked the indicated finite weak, strict, and equality tests, as well as the four degree-one obstructions at $n=2,3,4,5$.

For the induction, let $a$ be a weakly log-concave row and $b(d)=a(d)+a(d-1)+a(d-2)$ the coefficients after multiplication by $1+q+q^2$. Local weak log-concavity gives
$$
a(i-1)a(j+1)\le a(i)a(j)\qquad(i\le j).
$$
On the positive support this follows because the successive ratios $a(l)/a(l-1)$ are nonincreasing. The zero extension satisfies the same inequality, since if the left side is positive all four indices are in the support. With $x_j=a(d-3+j)$ for $0\le j\le4$, the gap for $b$ expands to
$$
(x_1^2-x_0x_2)+(x_1x_2-x_0x_3)+(x_1x_3-x_0x_4)
 +(x_2x_3-x_1x_4)+(x_3^2-x_2x_4).
$$
All five differences are nonnegative by the preceding inequality. For $d\ge2$ the constant term added to form the next row affects none of the three coefficients in this gap. At $d=1$ use the explicit formula, and at $d\le0$ one of the neighbors has negative degree and is zero. This proves weak log-concavity for every row from rank five.

If the old row of rank $n\ge6$ is strict at every interior degree, then for a new interior degree $d\ge2$ with $d<2n-2$ the last difference in the expansion is strictly positive by the old gap at $d$. For $2n-2\le d<2n$, the first difference is the old gap at $d-2$, which is strictly interior. The new degree-one gap is positive by the formula. Thus rank-six strictness propagates. The interior condition is empty for $n=0,1$, and the degree-one checks cover all other excluded ranks.

## Lean statements

`FirstColumn.column_one` identifies the source recurrence with the first-column row recurrence. `FirstColumn.original_column_strict_iff` states the classification and `FirstColumn.original_column_five_equality_iff` states equality only at degree one at rank five. Both statements and proofs are in the same file. [Checked Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.0.0/results/first-column/FirstColumn.lean).
