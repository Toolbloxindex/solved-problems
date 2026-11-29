# Review of the one-layer extension

A separate AI research session reviewed the mathematical proof. The portfolio coordinator then checked that the immutable draft reproduces the reviewed argument, and checked its source and release scope.

## Exact claim

For every $t\ge0$, suppose the inner box $0\le x\le y\le z\le6t+2$ has a partition into saturated chains of $6t+5$ points. At every rank its starts must be the required number of highest middle coordinates on $x=0$, and the end set must be the reflection of its start set. The extension gives a $6t+7$-point partition of the larger inner box with both endpoint rules preserved. Adjoining the largest-column face gives the sum-three cut of Armstrong’s Conjecture 10.2 at parameter $6t+7$, and complementing the weight coordinates gives the reflected cut. The hypotheses constrain endpoint sets and allow arbitrary pairings. [Armstrong, Definition 10.1 and Conjecture 10.2](https://link.springer.com/article/10.1007/s00026-026-00819-9)

## Closest prior work

Armstrong treats all cuts for parameters 3 and 4 by proof and reports computations for parameter 5. Lindström and the later geometric and restriction-compatible constructions decompose three-column boxes into symmetric chains, with a common center and variable lengths. The earlier odd sum-two result supplies the largest-column face. The dated comparison with Yonezu’s finite germ computations, Prellberg’s orbit-polynomial preprint and Davis’s nondefault Johnson-statistic note found no earlier result giving this fixed-length endpoint-preserving extension. [Lindström](https://doi.org/10.1016/S0195-6698(80)80022-9) · [Geometric symmetric chains](https://arxiv.org/abs/1703.10954) · [Restriction-compatible chains](https://doi.org/10.37236/12950) · [Odd sum-two proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.13.0/results/armstrong-odd-two-ribbons) · [Yonezu](https://doi.org/10.5281/zenodo.24223951) · [Prellberg](https://arxiv.org/abs/2610.26878) · [Davis](https://github.com/1337isnot1337/solved-conjectures/blob/059fe3730de716198ae6d0b298c8c53ebf1556b8/research/armstrong-johnson/NECESSITY.md)

## Weakest step

With $N=6t+4$, a stretched start of rank $r$ inherits one of the highest middle coordinates of the full shell. A positive old start coefficient implies $r\le2N-4$, so the translated start face contains all those highest positions strictly below the upper face. The surviving highest middle coordinate at each new birth $r=3j>N$ exceeds $r-N$ by $Q-j$, where $Q=(2N+1)/3$ and $j<Q$. It is therefore an eligible new start. Reflection reverses both the rank intervals and the order of active labels, so the mirrored endpoints follow the prescribed rule.

## Independent check

The independent reviewer multiplied the residual start identity by $(1-q^2)(1-q^3)$. The middle terms cancel and the numerator factors as $(1-q^2)(1-q^{2N+1})$. The reviewer also counted the excluded upper bounds in the two old rank progressions and verified the offset at the seam. Literal enumeration reconstructs the rank and endpoint counts for thirteen sizes and directly checks reflection and unit suffix moves. The coordinator matched the approved proof excerpt to the frozen source and used a different finite enumeration of the two rank progressions to check the floor formula.

## Verdict

Passed for the written conditional theorem, including preservation of both sets and its application to the target slice and its reflection. Unconditional existence and a compatible two-layer extension remain open. The finite pattern repairs and the later standalone formalization have separate review paths.
