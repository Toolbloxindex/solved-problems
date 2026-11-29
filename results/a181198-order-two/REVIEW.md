# Independent review of the four-row recurrence

## Exact claim

For the number of bijections from the cells of a four-by-n rectangle to 1 through 4n increasing to the right, down, down-right and down-left, the displayed order-two recurrence holds for every n≥1. Kauers and Koutschan’s Conjecture 18 holds for every n≥2 with its stated rising factorials and its empty sum at width two. A separate AI research session reviewed the frozen argument and ran the exact certificate. [OEIS A181198](https://oeis.org/A181198) · [Conjecture 18 and the recurrence](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf)

## Closest prior work

Hardin recorded the sequence in 2010. Vera López and coauthors proved the four-row counting sum in 2017. Their constant-coefficient theorem holds the width fixed and varies the height. Koutschan posted the specific recurrence and sum to OEIS in February 2023. The lab’s earlier result established existence of a recurrence in the width. The new step is proving the stated recurrence and its particular solution from the earlier count. The 2026 open-exclusion-process correspondence supplies another way to count small examples. [2017 counting formulas](https://doi.org/10.1016/j.laa.2017.05.027) · [2023 preprint history](https://arxiv.org/abs/2303.02793) · [Earlier existence theorem](https://www.tomdco.com/proofs/v1.65.0/a181198-d-finite) · [Exclusion-process correspondence](https://arxiv.org/abs/2605.29520)

## Weakest step

The width shifts extend the upper binomial support. Replacing those upper coefficients by their ratios to the original binomial there would divide by zero. I reconstructed the cut before the second row's last cell. A prefix with both lower lengths zero contributes the Catalan square. For the other prefixes the strictly decreasing positive lengths give the two shifted hook products. I then expanded the two coefficient integrals as finite convolutions and followed their indices through the two differences. After reindexing, the ordinary coefficient has final index k+t or k+t+1, where k is the original positive index and 0≤t≤j≤2. This puts every lower exception at indices 1, 2 or 3. The first interior index is 4. At m=2 the interior contains exactly this one index.

For k>2m all base coefficients vanish, but the shifted binomial part may survive. Complementing the lower entry of each binomial makes the zero convention explicit. At k=2(m+j) the independent top-coefficient expression gives zero. Inside the interval, the factorial ratio for a negative shift in the binomial complement is a falling product and may equal zero. It is well-defined even at the top of the interval. The certificate denominators have positive constant term and nonnegative coefficients after translating to m−2 and s−4 as nonnegative variables. This covers both evaluations of the primitives, including s=2m+1.

The combined width recurrence is monic for m≥2. Subtracting the solution to the first-order equation leaves a homogeneous recurrence with zero initial discrepancy at widths four and five. Widths one through three and the exceptional n=1 source recurrence were checked separately. Thus no division by the singular first-order coefficient at width one enters the proof.

## Independent check

I compared the two differences with the unsimplified coefficient convolutions at all 484 interior sites for 2≤m≤23, checking the two endpoint sums separately. As a second model, I counted paths of four ordered particles through an open chain of n−1 sites. Entry, an unblocked move to the right and exit each advance one particle by one step. A particle requires n steps to cross, and strict positive intermediate positions enforce exclusion. Completed and unentered particles account for ties at n and 0. Counting from empty to empty with four completed particles reproduces the literal Pochhammer expression for every width 2 through 22, including 169 at width four.

For the universal identities, I ran the frozen standard-library verifier in isolation. It compared exact polynomial coefficients in both variables and checked both boundaries. Changing one numerator coefficient caused the binomial-difference check to fail. Multiplying a numerator and its denominator by s−4 preserved the rational function away from 4 but caused the domain check to fail. Separately, Lean checked that for any rational sequence with first two positive-index values equal to one, the literal Pochhammer formula from width two is equivalent to the stated recurrence from width one. The source enumeration and telescoping are verified by the written argument and exact certificate.

## Verdict

Pass for both conjectures on OEIS A181198, over their full stated widths. The five-row recurrence is a separate problem. [Four-row source](https://oeis.org/A181198) · [Five-row source](https://oeis.org/A181199)
