# Review of D-finiteness at four rows

## Exact claim

For every positive width n, let a(n) count four-row arrays containing 1 through 4n once each and increasing along rows, columns and both downward diagonals. The sequence satisfies a nonzero linear recurrence with polynomial coefficients, equivalently its ordinary generating function is D-finite. Neither the coefficients and order of the proposed recurrence nor the Pochhammer evaluation follow from the existence claim alone. A separate AI research session reviewed the frozen proof at commit 515a88cf3576807b74b0903f6d0534f8c7976d32. [OEIS A181198](https://oeis.org/A181198) · [Kauers and Koutschan, §6.4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf)

## Closest prior work

Vera López, Martínez, Vera Pérez, Vera Pérez and Basova obtained the count by cutting the four-row shape in 2017. Their recurrence theorem for a fixed row length varies the number of rows. In 2023 Kauers and Koutschan listed the varying-width four-row case as open and proposed an order-two recurrence. The present argument deduces recurrence existence in the width by applying the Wilf–Zeilberger finite summation theorem to the older count. The finite counting formula itself has mathematical priority in the 2017 paper. [2017 counting formula and fixed-length theorem](https://doi.org/10.1016/j.laa.2017.05.027) · [2023 paper](https://arxiv.org/abs/2303.02793) · [Wilf and Zeilberger](https://doi.org/10.1090/S0273-0979-1992-00297-5)

## Weakest step

Symmetrizing the triangular sum requires care at c=d=0. For s=c+d positive, splitting (c−d)²/s into s−4cd/s gives rectangular sums with factors one half and minus two respectively. The first contribution at the origin is zero and the second uses only c,d≥1. At positive diagonal points the two summands cancel. With N=n−2, the least possible value of 2n−1−s on either support is 3. The shifted factorials in the hook denominators are legal even at n=2. Reciprocal factorials impose the two finite rectangular bounds, and each summand can be extended by zero off its rectangle. Equivalently, shift c,d down by one in the second sum and use finite proper-hypergeometric summation over its affine bounds. This gives homogeneous P-recursiveness; the finitely many initial terms are harmless. [Wilf–Zeilberger theorem](https://doi.org/10.1090/S0273-0979-1992-00297-5)

## Independent check

I evaluated the triangular and both rectangular expressions over exact rationals at widths 2 through 15, and independently counted linear extensions using the four literal predecessor masks for each cell. The empty triangle at width two gives one; at widths three and four the source counts are 8 and 169. I also recovered recurrence existence without the shifted hook formula. Split a filling at each row’s first and last cell. Between successive events the active row lengths are strictly ordered. The reflection principle counts a gap by a finite alternating sum of multinomial coefficients. For four rows there are eight boundary events, so summing over the bounded intermediate coordinates produces a multiple binomial sum. Binomial-sum closure then yields the same D-finiteness conclusion. [Reflection principle](https://sites.math.rutgers.edu/~zeilberg/mamarimPDF/weyl.pdf) · [Binomial-sum closure, Theorem 3.5 and Corollary 3.6](https://mathexp.eu/bostan/publications/BoLaSa17.pdf)

## Verdict

Pass for D-finiteness of the four-row sequence. The proof credits the earlier count and states the remaining gap in both conjectured formulas. The wider reflection argument supplied a separate check. Its generalization has its own review and priority requirements.
