# Parity log-concavity on the rising side of first-kind type-B $q$-Stirling column one and on both second diagonals

## Source and exact scope

Conjecture 7.5 in the 2024 paper of Sagan and Swanson asks for positivity and log-concavity of the even and odd coefficient subsequences of the unsigned type-B $q$-Stirling polynomials. Let $C_{n,k}$ and $S_{n,k}$ denote the first and second kinds. They both have value $1$ at $(n,k)=(0,0)$ and vanish outside $0\le k\le n$. With $W_i=1+q+\cdots+q^{2i}$, their recurrences are $C_{n+1,k}=C_{n,k-1}+W_n C_{n,k}$ and $S_{n+1,k}=S_{n,k-1}+W_k S_{n,k}$. Extend the coefficient lists by zero to all integer degrees. [Sagan and Swanson, Definition 1.5 and Conjecture 7.5](https://users.math.msu.edu/users/bsagan/Papers/Old/qStB-pub.pdf)

**Theorem.** For $r\ge0$ write $f_d=[q^d]C_{r+1,1}$ and $T_r=r(r-1)/2$.

- For every integer $d$ and integer $s\ge0$, $f_{d-s}\le f_{d+s}$ implies $f_{d-s}f_{d+s}\le f_d^2$.
- There is an integer peak $p\in[T_r,T_{r+1}]$ with $f_x\le f_{x+1}$ for $x<p$ and $f_{x+1}\le f_x$ for $p\le x$. The stride-two inequality holds whenever $d\le T_r$ or $d+1<T_{r+1}$.
- For $0\le k\le n$, the degrees with positive coefficients are exactly $0\le d\le D$, with $D=n(n-1)-k(k-1)$ for $C_{n,k}$ and $D=2k(n-k)$ for $S_{n,k}$. The coefficients vanish on both sides of these intervals.
- For $n\ge2$ and either $P=C_{n,n-2}$ or $P=S_{n,n-2}$, all integer $d$ satisfy $[q^d]P\,[q^{d+4}]P\le([q^{d+2}]P)^2$.

## Proof outline

The complete argument, including the coefficient formulas and polynomial identities in the second-diagonal calculation, is in the checked Lean modules.

### Window sums and the first-kind column

Multiplying by $W_i$ takes a coefficient sequence $u$ to the window sum $B_i u(x)=\sum_{j=0}^{2i}u(x-j)$. Its successive difference is $u(x+1)-u(x-2i)$. A sequence symmetric about an integer $c$ and weakly increasing to that center remains symmetric and increasing to the new center $c+i$ after applying $B_i$. Symmetry follows by reversing the index in the sum. The successive-difference sign follows by reflecting the entering value when necessary: for $x<c+i$ the two comparison positions $x-2i$ and $x+1$ have midpoint at most $c$.

The recurrence gives $f=\sum_{i=0}^r f^{(i)}$, with $f^{(i)}$ the coefficient sequence of the product of $W_0,\ldots,W_r$ with $W_i$ omitted. These products have centers between $T_r$ and $T_{r+1}$, so their sum increases to the band and decreases after it. In the band the checked proof applies the window-difference identity to the decomposition $C_{r+1,1}=C_{r,0}+W_r C_{r,1}$. On consecutive differences the entering value is on the decreasing side of its sequence and the leaving value is on the increasing side, yielding $f_{d-1}+f_{d+1}\le2f_d$ at $T_r\le d<T_{r+1}$. Thus the first nonincreasing step in the band, or the end of the band if there is none, gives a peak. At $T_r<d$ and $d+1<T_{r+1}$ the three adjacent concavity inequalities give $f_{d-2}+f_{d+2}\le2f_d$. Nonnegativity gives the stride-two product bound there.

For the conditional inequality fix $s\ge0$ and let $A=f_{d-s}+f_d$, $B=f_d+f_{d+s}$, so $0\le A\le B$. For any two omitted products and nonnegative weights on them, write $u$ for the weighted sum of their coefficient sequences. The sequence $A u(x+s)-B u(x)$ cannot be negative at an index and positive at a later index. To prove this, remove the common window factors. The two remaining sequences are single windows, with an omitted unit factor interpreted as the window $W_0=1$ when needed. For a nonnegative mixture of their interval indicators, the assertion holds because it vanishes at negative degrees and is nonincreasing at nonnegative degrees. Reapplying common window sums preserves the assertion. If a window sum were negative at $x$ and positive at $y\ge x$, a negative entry in the first window forces every entering entry from $x$ to $y$ to be nonpositive, and a positive entry in the last window forces every leaving entry to be nonnegative. The window sums could then only decrease, a contradiction.

For each omission let $L_i=A f^{(i)}_d-B f^{(i)}_{d-s}$ and $R_i=A f^{(i)}_{d+s}-B f^{(i)}_d$. The sum of $L_i+R_i$ is zero by the definitions of $A,B$. In a nonnegative combination of two omissions for which the combination of $L_i+R_i$ is zero, the combination of $R_i$ must be nonpositive. Otherwise the earlier combination of $L_i$ would be negative and the later one positive. The balancing lemma then gives $\sum_i R_i\le0$. In that lemma, among the terms with $L_i+R_i>0$ choose one with maximum ratio $R_i/(L_i+R_i)$. A two-term balance bounds every negative term by the same ratio times its first coordinate, and the zero-coordinate terms have $R_i\le0$. Summing these bounds proves the lemma; if there is no positive first coordinate all are zero. Substituting for $\sum_iR_i$ gives $f_{d-s}f_{d+s}-f_d^2\le0$. If $d\le T_r$, symmetry and monotonicity of each omitted product give $f_{d-2}\le f_{d+2}$ because their midpoint is $d$ at or below every center. This gives the remaining stride-two case.

### Support and the second diagonals

A window sum of a sequence positive throughout $[0,D]$ has positive support $[0,D+2i]$: for every degree in the new interval one can choose an exponent of $W_i$ leaving a degree in the old interval. Inducting on the two recurrences proves the stated degree formulas. In each off-diagonal recurrence the product term has the whole stated interval and the other term has support inside it, by the degree formulas. The diagonal is $1$ in both arrays.

For the second diagonals the recurrences identify $C_{n,n-2}$ with the sum of $W_iW_j$ for $0\le i<j<n$, and $S_{n,n-2}$ with the sum for $0\le i\le j<n-1$. The coefficient of $q^d$ in one pair is
$$
\max\{0,\min(2i,d)-\max(0,d-2j)+1\},
$$
by counting integer exponent splits. The checked calculation sums these counts by introducing $F(x)=\max(x+1,0)$ and expanding each count as the alternating sum of four shifted values of $F$. The sums with stride two telescope using the function $L(x)=0$ for $x<0$ and $L(x)=(\lfloor x/2\rfloor+1)(x+1-\lfloor x/2\rfloor)$ otherwise, with $L(x)-L(x-2)=F(x)$. Induction in the number of windows gives the closed piecewise formula for 24 times each coefficient in its support.

For degree $2t+p$ with $p\in\{0,1\}$, the determinant of three successive scaled coefficients is the square at $t+1$ minus the product at $t$ and $t+2$. Lean checked the polynomial identities used to show this determinant positive. The cases distinguish the two kinds, the parity $p$, the interval of $t$ relative to the branch change at the number $m$ of windows ($t\le m-3$, $t=m-2$, $t=m-1$ or $m\le t$), and the remaining parity in the substitution into each interval. In each of the 32 cases the substitution expresses the determinant as a polynomial with nonnegative terms and a positive constant on two nonnegative integer variables. Thus the product inequality holds strictly when both outside coefficients are in the support. If an outside coefficient is off the support, the product is zero and the claimed weak inequality follows.

## Lean statements

`StirlingBoxes.OmissionCenter.column_one_rising_gap`, `column_one_lower_parity` and `column_one_unimodal` state the column-one results. `StirlingRecurrence.recurrence_support` and `recurrence_second_parity` give exact support and both second diagonals. [Column inequalities](https://github.com/Toolbloxindex/solved-problems/blob/v1.3.0/results/sagan-swanson-column-one/OmissionRising.lean) · [Unimodality](https://github.com/Toolbloxindex/solved-problems/blob/v1.3.0/results/sagan-swanson-column-one/OmissionCenter.lean) · [Source recurrences and support](https://github.com/Toolbloxindex/solved-problems/blob/v1.3.0/results/sagan-swanson-column-one/RecurrenceBridge.lean) · [Coefficient formula](https://github.com/Toolbloxindex/solved-problems/blob/v1.3.0/results/sagan-swanson-column-one/PairBridge.lean) · [Polynomial checks](https://github.com/Toolbloxindex/solved-problems/blob/v1.3.0/results/sagan-swanson-column-one/SecondDiagonal.lean)
