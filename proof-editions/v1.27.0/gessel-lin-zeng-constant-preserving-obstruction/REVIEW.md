# Independent review of the standalone obstruction proof

Reviewed by the independent short-lane AI mathematical reviewer on 28 November 2026. Both files match the recorded SHA-256 values for the reviewed snapshot.

| Reviewed file | SHA-256 |
| --- | --- |
| PROOF.md | 201077c608b63176cdc618d47aba512826f5c94fede831c21bc8f37b173d7073 |
| README.md | ce66632aaed0c35f6213b85b3481748c2df8634f9b2820ffccb9155c0a185c48 |

## Exact claim

Ma–Wang's Remark 1 asks whether the literal reduced equal-weight polynomial $`D_{3k-7}A_{k-1,4}`$ strictly interlaces $`A_{k-2,0}`$ for every $k\ge5$. With $n=k-2$ and $M=3n-3$, splitting the insertion by deletion of the top barred letter gives the literal successor $`D_{M+2}(D_M A_{n,3}+D_M D_{M-1}A_{n,4})`$. The reviewed theorem holds for all sufficiently large integers $n$. It permits a rational substitute of exact degree $2n-5$, strictly positive coefficients, the literal constant and value at one, and strict preceding interlacing after $`D_{M-1}`$. Its successor fails at the second most negative literal pivot and the sequence can have score limit superior at most $23/27$. The literal equal-weight comparison and the requirement of a real-rooted substitute both remain open. The reviewed README describes this scope and carries all three editorial sections. [Ma–Wang Remark 1](https://arxiv.org/html/2610.03111v1#S4) · [GLZ Conjecture 15](https://arxiv.org/html/1201.0622v2#S5)

## Closest prior work

Ma–Wang's Corollary 2 covers nonzero nonnegative mixtures for three deletions. The earlier written obstruction preserved preceding interlacing and mass. The new proof keeps the exact insertion image, positive preimage coefficients and literal constant. The dated November 28 search checked Davis's nondefault research branch and Jadav's archive. Davis's common-interlacing barrier and Jadav's bivariate stability obstruction concern different relaxations. The earlier empirical zero-law preprints by Melotti and Jalowy–Kabluchko–Marynych, and the November 13 Cheng–Xin weighted Euler-transform preprint, address different statements. This was a bounded priority search. [Davis research pin](https://github.com/1337isnot1337/solved-conjectures/tree/bdb78623caec87b50b0fc1a53461cbb7093adc9f) · [Jadav archive pin](https://github.com/Atharvsinh-codez/conjectures/tree/7d853af2fb4e7baca967092ac19322805e051d64) · [Melotti](https://arxiv.org/abs/2507.15908) · [Jalowy–Kabluchko–Marynych](https://arxiv.org/abs/2509.11248) · [Cheng–Xin](https://arxiv.org/abs/2611.17839)

## Weakest step

The fixed cutoffs survive consolidation. For the far cutoff the root factor removes the apparent integration pole. The remainder divided by $`|I_0|a^{-2}`$ is at most $4r128^r a^{-(\lfloor r/2\rfloor-2)}$. For example, at $a\ge2^{20}$ and $r\ge20$ this is at most $`4r2^{50-3r}<1`$. The first two moments and the remaining geometric sum then give an error smaller than $1938/a^2$. At the small cutoff $2^{-1024}$, the finite-part subtraction has the $(-1)^h f'(h)$ sign before multiplying by $(-1)^h$. The beta and non-Bernoulli corrections vanish uniformly for $h\le r/128$ since $`32(9/128)^2<1`$. The split Bernoulli series supplies the summable coefficient majorant, and the omitted tail is bounded by a constant times $r2^{-r}$, including the cost of the floor. Hence both the nearest and farthest normalized traces tend to one while the trace average tends to $-1/2$. The interior atom stays in a fixed compact interval of positive magnitudes.

## Independent check

The trace average follows directly by applying the adjacent beta row identity to $(1-x)P'+dP$. The resulting row value is $`1-(M-d)I_0`$. The far and interior atoms alone have bounded inverse-magnitude moment. Adding nearest mass $\epsilon$ changes the interior mass by $\epsilon(V-R)/(R-S)$ and increases the moment with slope $`1/a_*+o(1)`$. The target $(16n-27)/27$ is attained at positive $`\epsilon=O(na_*)=o(1)`$, preserving positivity even if the interior trace is unbounded below. The far mass has limit inferior at least $1/3$. The same slope proves invertibility for the rank-dependent positive perturbation. The beta prefix signs establish strictly positive coefficients for the resulting inverse. Rational approximation keeps the exact rational value constraints and the strict signs.

For the reciprocal formulas, reflection is obtained by writing a numerator coefficient $`W_j`$ in the diagonal polynomial as $`W_j\binom{l-1-j+E}{E}`$ for denominator exponent $E+1$. At $l=-b$ its binomial becomes $(-1)^E\binom{b+j}{E}$. Thus the reflected sequence starts at $b=E-\deg W$. The backward square product uses labels $1,\ldots,b-1$. For the third family, the odd marker sign from negating the labels cancels the sign of the extra diagonal index $-b$. I also regenerated the literal numerators by positive-label diagonal convolution and checked the first two reflected coefficients of all three polynomials at ranks 4 and 6. The masses were $27/64$ and $135/32$ and both constant equations matched exactly. The factorial majorant for the rescaled coefficients gives the claimed local uniform convergence up to the polynomial degree, and the truncation tail vanishes on fixed disks.

The exact reciprocal insertion equation at the second pivot yields $`nQ_n(z_n)\to4\Phi'(-4)\ne0`$. Since $`\mathop{\mathrm{lc}}\nolimits(q)/\mathop{\mathrm{lc}}\nolimits(P)=n`$ and the old normalized reciprocal tends to zero there, $P/q=o(n^{-2})$. The fresh third score tends to zero by the bounded third reciprocal and the $`O(n^3H_n^3)`$ leading-coefficient ratio after its last insertion. The original-variable product rule and independent compact score give the same far-atom excess $-4/9$ and bounded-pole excess tending to zero. The score bound $23/27$ follows. Since $`q/P_n'>0`$ at the selected pivot, negative excess reverses the required sign.

## Verdict

Passed for the two exact hashes above. This is a written proof of the alternate-input obstruction. The finite replays check normalization and transfer and carry no large-rank sign claim. The scope and mathematical consequence support Focused contribution. The finite identities are reasonable Lean targets. A complete formal proof also requires analytic moments, uniform convergence and root tracking. No Lean replay or Palomar milestone is claimed.
