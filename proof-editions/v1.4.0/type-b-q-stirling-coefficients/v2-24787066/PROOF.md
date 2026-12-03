# A rank-six threshold and parity inequalities for type B $q$-Stirling coefficients

## Source and exact scope

[Sagan and Swanson, Conjecture 7.5 (2024)](https://doi.org/10.1016/j.ejc.2023.103899) asks for positivity throughout the coefficient support and log-concavity along each parity in both type B $q$-Stirling arrays. The checked results give positivity on every support, parity inequalities in part of first-kind column one, and parity inequalities along the whole second diagonal in both arrays. They also classify strict adjacent log-concavity in second-kind column one.

Write $W_j=1+q+\cdots+q^{2j}$. Let $c_{n,k}$ and $S_{n,k}$ be the unsigned first-kind and second-kind polynomials, with initial row $c_{0,0}=S_{0,0}=1$ and zero otherwise. Extend by zero to negative column indices. To form column $k$ of row $n+1$, add the polynomial in column $k-1$ of row $n$ to the one in column $k$ multiplied by $W_n$ for $c$, or by $W_k$ for $S$. Coefficients at integer degrees outside the support are zero.

**Theorem.** The following hold.

1. For the coefficients $b_d=[q^d]S_{n,1}$, the inequalities $b_d^2>b_{d-1}b_{d+1}$ at every $0<d<2n-2$ hold exactly for $n\le1$ or $n\ge6$. For $n=5$, among $0<d<8$ equality holds exactly at $d=1$.
2. Let $a_d=[q^d]c_{r+1,1}$ for $r\ge0$. For every integer $d$ and nonnegative integer $s$, if $a_{d-s}\le a_{d+s}$, then $a_{d-s}a_{d+s}\le a_d^2$. At stride $s=2$ the same conclusion holds whenever $d\le T_r$ or $d+1<T_{r+1}$, where $T_r=r(r-1)/2$. There is an integer $p\in[T_r,T_{r+1}]$ such that $a_x\le a_{x+1}$ for $x<p$ and $a_{x+1}\le a_x$ for $x\ge p$.
3. For $0\le k\le n$, the coefficient at integer degree $d$ is positive exactly for $0\le d\le D$ and zero exactly for $d<0$ or $d>D$. Here $D=n(n-1)-k(k-1)$ for $c_{n,k}$ and $D=2k(n-k)$ for $S_{n,k}$.
4. For either polynomial in column $n-2$ of row $n\ge2$, its coefficients $u_d$ satisfy $u_du_{d+4}\le u_{d+2}^2$ for all integer $d$.

## Proof outline

The complete arguments are in the checked Lean modules linked below.

### Second-kind column one

The recurrence gives $S_{n,1}=\sum_{j=0}^{n-1}(1+q+q^2)^j$. Choosing one degree-one term, one degree-two term, or two degree-one terms gives the coefficients at degrees $0,1,2$ as $n$, $n(n-1)/2$ and $(n+1)n(n-1)/6$. Thus the gap at degree $1$ is $n^2(n-1)(n-5)/12$. Lean checks the seven gaps at rank five by evaluating the coefficient recurrence. Their values, from degree one onward, are $0,150,105,201,75,45,5$.

For the induction, take the rank-$n$ sequence $b$ with $n\ge5$. Its positive entries form an interval, so weak log-concavity gives nonincreasing quotients of successive positive entries and hence $b_ib_j\ge b_{i-1}b_{j+1}$ for $i\le j$. The inequality also holds with the zero extension. At a new degree $d\ge2$, set $x_j=b_{d-3+j}$ for $0\le j\le4$. Under multiplication by $1+q+q^2$, the new gap expands to

$$
(x_1^2-x_0x_2)+(x_1x_2-x_0x_3)+(x_1x_3-x_0x_4)
+(x_2x_3-x_1x_4)+(x_3^2-x_2x_4).
$$

All five terms are nonnegative. For $2\le d<2n-2$ the last term is a strictly positive old gap. At $d=2n-2$ it is the leading coefficient squared. At $d=2n-1$ the first term is a strictly positive old gap. Adding the constant $1$ leaves these gaps intact. The degree-one formula handles the new degree-one gap and the failures at ranks two, three and four. At ranks zero and one there are no interior degrees.

### First-kind column one

The recurrence writes $c_{r+1,1}$ as a sum of products obtained by omitting one member of $W_0,\ldots,W_r$. Those products are symmetric about centers between $T_r$ and $T_{r+1}$. Expressing a successive difference after multiplication by $W_j$ as an entering term minus a leaving term gives increasing coefficients to the left of the central interval, decreasing coefficients to its right, and arithmetic concavity through the interval. This gives the peak bound and the stride-two inequality in the interior of the central interval.

For the general stride, use $A=a_{d-s}+a_d$ and $B=a_d+a_{d+s}$, so $0\le A\le B$. From a pair of omitted products, factor out their common windows. For a nonnegative weighted sum $f$ of the two remaining windows, the difference $Af(x+s)-Bf(x)$ cannot go from negative to positive as $x$ increases. Lean proves this by comparing the starts and ends of the windows, and proves that summing over any consecutive window preserves the property.

For each omitted product, write $L_i$ and $R_i$ for the differences at $x=d-s$ and $x=d$. The definitions of $A$ and $B$ give $\sum_i(L_i+R_i)=0$. Balance positive and negative values of $L_i+R_i$ in pairs with nonnegative weights. In each balanced pair a positive weighted sum of the $R_i$ would force a negative weighted sum of the $L_i$, contrary to the sign property. The same holds for any single index with $L_i+R_i=0$. Thus $\sum_iR_i\le0$, which expands to $a_{d-s}a_{d+s}\le a_d^2$. Reflection about the centers gives $a_{d-2}\le a_{d+2}$ for $d\le T_r$.

### Coefficient support and the second diagonal

A product of a polynomial supported positively on $[0,D]$ by $W_j$ has positive support $[0,D+2j]$. Applying this to the two recurrences and their initial rows gives the support formulas.

Induction identifies the second diagonal with the sum of $W_iW_j$ over $0\le i<j<n$ for the first kind, and over $0\le i\le j<n-1$ for the second. The proof counts the contributions to $[q^{2t+\epsilon}]W_iW_j$ as pairs of integers with prescribed sum and with the coordinate bounds from the windows. Summing over the indicated pairs gives piecewise polynomial expressions for $24u_{2t+\epsilon}$. For each family and each $\epsilon\in\{0,1\}$, the proof compares those expressions at $t,t+1,t+2$, splitting according to the parity of $t$ and which of the three indices reach the window count. In each range it writes the scaled gap $24^2(u_{2t+2+\epsilon}^2-u_{2t+\epsilon}u_{2t+4+\epsilon})$ as a polynomial with nonnegative coefficients and positive constant in nonnegative integer parameters. Lean checks the polynomial identities and their sign. When an outer coefficient is outside the support, the product is zero.

## Lean statements

- `FirstColumn.original_column_strict_iff` and `FirstColumn.original_column_five_equality_iff` give the threshold and equality classification. [Second-kind column one](https://github.com/Toolbloxindex/solved-problems/blob/v1.4.0/results/type-b-q-stirling-coefficients/FirstColumn.lean)
- In namespace `StirlingBoxes.OmissionCenter`, declarations `column_one_rising_gap` and `column_one_lower_parity` give the first-kind inequalities, and `column_one_unimodal` bounds the peak. [Inequalities](https://github.com/Toolbloxindex/solved-problems/blob/v1.4.0/results/type-b-q-stirling-coefficients/OmissionRising.lean) · [Unimodality](https://github.com/Toolbloxindex/solved-problems/blob/v1.4.0/results/type-b-q-stirling-coefficients/OmissionCenter.lean)
- `StirlingRecurrence.recurrence_support` and `recurrence_second_parity` give the support and second-diagonal results. [Recurrence bridge](https://github.com/Toolbloxindex/solved-problems/blob/v1.4.0/results/type-b-q-stirling-coefficients/RecurrenceBridge.lean)

[Verification manifest](https://github.com/Toolbloxindex/solved-problems/blob/v1.4.0/results/type-b-q-stirling-coefficients/LeanVerification.json)
