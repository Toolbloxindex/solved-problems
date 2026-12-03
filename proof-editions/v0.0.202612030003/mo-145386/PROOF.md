# Independent supercritical Erdős–Rényi giant components need not be quasi-isometric with high probability with constants independent of graph size

The giant components of two independent supercritical Erdős–Rényi graphs need not be quasi-isometric with high probability with constants fixed independently of graph size.

## Proof

Fix the supercritical parameter chosen in the proof. For any proposed constants $C,L$, choose two graph-distance radii larger than the errors allowed by the inequalities for a quasi-isometry. Take a sequence of sizes on which the sparse random graph estimates supply a large giant component and a controlled degree cutoff with positive probability. The two-sided distance inequalities would force the image of a test neighborhood to lie in the bounded-radius neighborhood of its image point. The proof counts the edge choices that could realize such a comparison and uses the independent forward and backward edge choices to bound the probability below one along that sequence. Thus the comparison probability cannot tend to one for any fixed constants.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030003/results/mo-145386) at revision `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/145386).
