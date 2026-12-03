# Six-point ribbon partitions in all nine Armstrong slices at $a=6$

## Source and exact scope

Armstrong’s Conjecture 10.2 asks for ribbon partitions of the slices of the fundamental box at coprime cuts. This is the $a=6$ case of the problem in the 2024 preprint, published in 2026. A ribbon here has six points. The weight coordinates are integers, and the tilted order compares every suffix sum. [Armstrong, Conjecture 10.2](https://arxiv.org/html/2403.06318v4#S10) · [Published paper](https://doi.org/10.1007/s00026-026-00819-9)

**Theorem.** For every integer $1\le c\le25$ with $\gcd(6,c)=1$, let $p$ be the greatest integer less than $c$ with $\gcd(6,p)=1$. The slice
$$
S_{p,c}=\{x\in\mathbb Z^5:0\le x_i\le5\text{ for all }i,\ p<\textstyle\sum_i x_i\le c\}
$$
partitions into six-point chains whose consecutive points are covers in the tilted order on $\mathbb Z^5$. In other words, the two endpoints of a step are the only integer points lying between them.

## Proof

Write $s_j(x)=\sum_{i=j}^5 x_i$, and let $h(x)=\sum_{j=1}^5 s_j(x)$. If $x\le y$ in the tilted order and $h(y)=h(x)+1$, then exactly one suffix sum increases by one and the other four stay unchanged. For $x\le z\le y$, the integer $h(z)$ must equal one of the two endpoint heights. Comparable points at equal height have identical suffix sums, and subtracting adjacent suffix sums recovers their coordinates. Thus $z$ equals one of the endpoints, even if $z$ is considered in the whole integer lattice.

The coprime residues modulo six are $1$ and $5$. For a cutoff of residue $1$, the predecessor is $c-2$, and for residue $5$ it is $c-4$. In particular, the first predecessor is $-1$. Lean checked the residues and the enumeration of cutoffs in the range from $1$ to $25$. The possible inclusive ranges for the coordinate sum are
$$
[0,1],\ [2,5],\ [6,7],\ [8,11],\ [12,13],\
[14,17],\ [18,19],\ [20,23],\ [24,25].
$$

For the first five ranges, the proof uses the explicit lists of ribbons in the checked certificate. Each code in a list represents the five base-six digits of a point in the box, with the first coordinate as the highest digit. This is a bijection between the box and the integers from $0$ to $7775$. For each of the five ranges Lean checked the following two computations against the fixed certificate.

- Each row has six codes, and each consecutive decoded pair has all five suffix sums weakly increasing and height increasing by exactly one.
- Starting with a zero bit mask, the verifier goes through the flattened rows, rejects a repeated code, and otherwise sets the bit at that code. Independently it runs through all codes from $0$ to $7775$, sets exactly the bits for the points whose coordinate sums lie in the range, and obtains the same final mask. The computation is checked in successive chunks, with consecutive masks matched and the two final masks equal.

A successful mask records exactly the codes entered into it, by induction over the input list. The mask equality and the absence of repeated codes therefore give a partition of the slice. The adjacent-pair checks and the height argument make each row a saturated chain.

For the other four ranges use the involution $x_i\mapsto5-x_i$. It takes the sum to $25-\sum_i x_i$ and each suffix sum to a constant minus the original suffix sum. It reverses the order and negates height differences. Reverse each reflected row to obtain increasing steps of height one again. The reflection is bijective, so these rows partition the reflected slice and all nine ranges are covered.

## Lean statements

`ArmstrongRibbons.partitionOfCertificate` proves that the row and mask checks give a partition. `ArmstrongRibbons.conjecture_10_2_a6` combines the five checked slices and four reflections. `ArmstrongRibbons.SourceAudit.conjecture_10_2_integer_coordinates` states the result for signed integer coordinates and verifies the covers against all integer points. [Checked statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.8.0/results/armstrong-six-ribbons/Replay.lean) · [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.8.0/results/armstrong-six-ribbons/Ribbons.lean) · [Certificate data](https://github.com/Toolbloxindex/solved-problems/blob/v1.8.0/results/armstrong-six-ribbons/RibbonsData.lean) · [Checks](https://github.com/Toolbloxindex/solved-problems/blob/v1.8.0/results/armstrong-six-ribbons/RibbonsChecks.lean) · [Verifier](https://github.com/Toolbloxindex/solved-problems/blob/v1.8.0/results/armstrong-six-ribbons/RibbonsVerifier.lean)
