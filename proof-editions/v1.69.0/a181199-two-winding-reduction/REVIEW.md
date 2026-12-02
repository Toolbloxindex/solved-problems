# Independent review of the five-row reduction

## Exact claim

For each positive integer $n$, let $`a_{k,n}`$ count bijective fillings of a $`k`$-by-$`n`$ rectangle by $1,\ldots,kn$, strictly increasing to the right, down, down-right and down-left at adjacent cells. For the actual five-row counts, the conjectured order-three recurrence at every $n\ge1$ is equivalent to the mixed first-order relation in PROOF.md at every $n\ge1$. The three-row term in that relation is the actual count $`a_{3,n}`$. For every $n\ge2$ the three factorial determinants with at most two row shifts give $`a_{5,n}`$ unconditionally. Equality of those counts with the proposed solution of the recurrence at every width remains open. An AI mathematical reviewer working in a separate research session checked the frozen proof and its arithmetic verifier. [OEIS operator](https://oeis.org/A181199/internal) · [Kauers and Koutschan, Conjecture 19](https://arxiv.org/html/2303.02793#S6.SS4)

## Closest prior work

Ping Sun proved the three-row recurrence in 2015. Cancelling factorials in Theorem 1 gives exactly the stated $J(n)$, including $`J(1)M_3(1)=2`$. Vera López and coauthors gave counting formulas for parallelogramic diagrams in 2017. Kauers and Koutschan supplied the five-row candidate and described how they obtained it from the guessed recurrence. Their rising factorials give $u(2)=152/315$. The new mixed relation eliminates the inner sum of that candidate. [Sun, Theorem 1](https://arxiv.org/pdf/1506.07256) · [Parallelogramic diagrams](https://doi.org/10.1016/j.laa.2017.05.027) · [Original five-row candidate](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf)

Nakerst, Prosen and Haque gave the additional fermion site and the cycle spectrum in 2024. Dal Zovo related the open exclusion process to tableaux in May 2026. The proof here uses the even and odd vacuum amplitudes to extract the three explicit minors for the five-row count. A separate 2026 enumeration removes the inner cells of the strip, changing the poset. I found no earlier statement of the mixed reduction or these three winding coefficients for the full five-row strip in the papers and catalogue records examined. [Quadratic exclusion operator](https://arxiv.org/html/2402.00662v1) · [Tableau correspondence](https://arxiv.org/html/2605.29520v1) · [Hollow strips, Theorem 2](https://www.mdpi.com/2227-7390/14/20/3773)

## Weakest step

The sign of the final exit changes between the two parity spaces. On an exterior basis vector the last occupied mode has annihilation sign $(-1)^{d-1}$ when $d$ modes are occupied. The explicit minus sign on the exit reverses this sign. Exactly $k$ exits occur in a closed walk of $kn$ steps. This gives the two amplitudes $F(u)$ and $F(-u)$, including the single physical site at $n=2$.

I checked the determinant identities over formal power series. $P(0)=I$ permits inversion, and $R=-P^{-1}Q$ is skew by the annihilator anticommutators. The vacuum equation gives twice the logarithmic derivative of the vacuum amplitude as $`\mathop{\mathrm{tr}}\nolimits(CR)`$. The commutator equation for $P$ gives the same derivative for its determinant because the number-preserving matrix has trace zero. The constant coefficients fix the square. The mixed anticommutator then identifies the one-particle diagonal with the principal cofactor divided by the vacuum amplitude. In extracting odd powers the simultaneous row and column substitutions leave a half-unit deficit at the corner. Its cofactor contains only even powers. Reordering row $n$ makes $n-1$ transpositions, cancelling its parity prefactor. All row differences in the two-winding interaction have absolute value below $2n$, including the exceptional row $2n-1$.

## Independent check

I constructed the full creation and annihilation matrices on exterior basis states for widths 2 through 5. Expanding the iterated commutators directly as $`\sum_t(-1)^t\binom ht H^{h-t}c_jH^t`$ gave all 1,398 predicted annihilator-block entries through $h=6n$. An alternating permutation expansion of the factorial minors also recovered the even and odd vacuum products through winding order three, one order beyond the five-row formula. The five-row counts were 1, 16, 985 and 141,696. Negating the order-two winding contribution caused the frozen verifier to fail.

For the mixed reduction I multiplied by 54 times the stated common denominator and compared integer polynomial coefficients. The four summands had degrees 14, 20, 20 and 20, and every coefficient of their sum vanished. The initial correction cancels exactly since $R(1)=-1/81$. The four degree-24 operator rows are byte-identical to the independently source-checked table. The frozen verifier also reproduced both finite ranges against the counts and the explicit normalized difference. These checks accompany the all-width operator and determinant arguments.

## Verdict

Pass for the mixed first-order reduction on all positive widths and the unconditional two-index counting formula on widths at least two. This is a substantive partial result on A181199. A proof of the mixed relation for the actual counts would finish the original recurrence. The verification here is a computer-assisted written proof.
