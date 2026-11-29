# Independent review of the wider exterior guard

A separate Codex research session reviewed the immutable short-lane request at 24f7cba534e1eabab2a0bf4399f439f00036f54b. The request SHA-256 is 147967a0eedb0cbf672284435aefa5d9d815e0734a6c3bbd3ff45ffd2378069a. The proof SHA-256 is e3cfda461725c544345947e8ae17ff062467b2ae13b8274d3e76853d30097c1e.

## Exact claim

Let $`A_{r,i}`$ be the internal-descent polynomial of Ma–Wang for Jacobi–Stirling words after deleting exactly $`i`$ barred labels, with equal weight over all deletion sets. Every letter between the two copies of $`h`$ is greater than $`h`$ in the order $`\bar1<1<\bar2<2<\cdots`$. Put $`D_L f=(1+Lx)f+x(1-x)f'`$, $`P_n=A_{n,0}`$, and $`B_n=D_{3n-1}A_{n+1,4}`$. For each integer $`n\ge2^{1{,}300{,}000}`$, if $`B_{n-1}`$ strictly interlaces $`P_{n-1}`$, then $`B_n`$ strictly interlaces $`P_n`$. Strict interlacing here has degree difference one and places a single zero in each gap of the simple negative pivot zeros. Ma–Wang Remark 1 has $`n=k-2\ge3`$. The Gessel–Lin–Zeng polynomial has the additional terminal-descent factor $`x`$. The proof uses the actual preceding equal-weight comparison. The predecessor of this threshold is still open. [Ma–Wang](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng](https://arxiv.org/html/1201.0622v2#S5)

## Closest prior work

Ma–Wang Corollary 2 gives simple negative roots for three deletions with arbitrary nonzero nonnegative weights. The previous equal-weight result covers growing endpoint gaps or gives conditional propagation at $`n\ge2^{2^{23}}`$. This proof uses the latter result's positive residue reduction, signed limiting law and explicit moment estimate. The 28 November search compared Davis's nondefault research head e5462115c8aa86a79ece3f604ac6b26db1fa5383, which adds one unrelated changed path to the earlier check, and Jadav main 7d853af2fb4e7baca967092ac19322805e051d64. The independent empirical zero-law preprints of Melotti and Jalowy–Kabluchko–Marynych have different families and conclusions. The published weighted obstruction also has different hypotheses. [Endpoint proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints) · [Earlier conditional proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation) · [Davis](https://github.com/1337isnot1337/solved-conjectures/tree/e5462115c8aa86a79ece3f604ac6b26db1fa5383/research/gessel-lin-zeng-descent-roots) · [Jadav](https://github.com/Atharvsinh-codez/conjectures/blob/7d853af2fb4e7baca967092ac19322805e051d64/gessel-lin-zeng/SOURCES_AND_STATE.md) · [Melotti](https://arxiv.org/abs/2507.15908) · [Jalowy–Kabluchko–Marynych](https://arxiv.org/abs/2509.11248)

## Weakest step

The direct quadratic Chebyshev tail has its tightest scale at $`u=2^{-26}`$. Bounding the limiting integral by $`u/50`$ there would lose the available margin. The manuscript uses the larger $`3500u`$ bound at that scale and matches it to a degree-61440 truncation. The innermost guard has a separate small-rank check because the discarded reflected terms, logarithmic harmonic loss and normalized secant all depend on the rank.

## Independent check

I matched the residue identity to the exact recurrence in Remark 1 by setting $`q=D_{3n-3}P_{n-1}`$ and $`p=D_{3n-3}(A_{n,3}+B_{n-1})`$. The preceding interlacing and the three-deletion comparison give positivity of the finite measure. The limiting variation bound suffices for transfer. Subtracting the quartic from the score gives a nonnegative remainder on the finite support. I rederived the normalized limiting jet using the angle expansion at $`u(1+x)`$, independently of the manuscript's differential recursion for $`D`$. A separate interval subdivision reproduces the $`2/25`$ quartic floor and the expanded complex numerator reproduces the weighted density floor $`7/10000`$.

For the direct quadratic tail I summed the geometric and first-moment tails starting at $`m+1`$. At a rational specialization, subtraction of the signed prefix from the exact value at $`s=1`$ gives precisely the same tail. Since all omitted coefficients have the same sign, $`s=1`$ also attains the uniform norm. The transfer has coefficient-norm exponent $`14+21m=1{,}290{,}254`$. An independent rational calculation with finite exponential sums keeps strict error budgets at all three left endpoints, including $`2^{-26}`$ against $`3500u`$. The compact score after leakage and transfer remains above $`1.07`$.

At $`\log n\ge890000`$, the ratio $`(b+7)/(a-b)`$ for $`b=\log(17{,}000{,}000a)+2`$ is below $`0.001`$ at the endpoint and decreases, since its derivative has the sign of $`(a+7)/a-b-7`$. The discarded-tail comparisons in the source use $`v/n\le2^{-13}`$ as before, and in the large-$`v`$ regime $`v>2^{21}a`$ still makes every inverse-index error smaller than the retained tolerances. The expectation and secant bounds therefore keep their strict signs. The four joins cover the whole pivot interval under the exact preceding-rank hypothesis.

The extracted, immutable standard-library checker passed in isolated mode. The independent certificate checks are computation supporting the written argument. The scalar quartic inequality has a separate Lean formalization, and the full threshold is established here by the reviewed written proof and exact arithmetic.

## Verdict

Passed for the requested immutable conditional theorem at $`n\ge2^{1{,}300{,}000}`$. The proof covers every pivot at each such rank under the stipulated previous comparison. The finite bridge and the unconditional all-rank comparison remain open.
