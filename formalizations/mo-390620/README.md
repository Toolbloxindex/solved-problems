# Convexity of integral trajectories of rational vector field: formal statement

[Source problem](https://mathoverflow.net/questions/390620) (2021)

Is it possible that we go from non-convex back to convex again?” For a complex vector field of the form $R(z) = \alpha i z + \sum_{j=1}^k c_j/(z-r_j)$ with all parameters real, the problem asks whether a non-convex closed integral curve can strictly enclose a convex closed integral curve, with both enclosing every zero and pole in the complex plane in their interiors.

## What the formal statement says

For some finite $k$ and real parameters $\alpha,c_j,r_j$, the complex vector field $R(z)=\alpha iz+\sum_{j=1}^k c_j/(z-r_j)$ has two simple periodic solutions of $\gamma'=R(\gamma)$ after combining residues at coincident locations and filling removable singularities. The bounded region enclosed by the outer solution is nonconvex and contains the entire trace of the inner solution, whose bounded enclosed region is convex. Every pole and every zero of $R$ in the complex plane lies in both enclosed regions.

## Scope notes

The number of summands is a natural number, and the k indices starting at zero indexes the terms of the sum. All parameters and the time variable are real. Equal real locations are grouped by summing their residues, and a location with nonzero total residue is a pole. The field is evaluated only away from these poles, with removable singularities filled in. Zeros are zeros of this field on its domain. A closed trajectory has a positive period, is injective on the half-open period interval, and satisfies the ODE via has deriv at. The interior of its image is the bounded component of the complement, expressed using connected component in and boundedness. Convexity means Convex ℝ of that interior. Strict enclosure means the entire inner trace is in the outer interior.

The following material from the source is outside the formal statement. The description of near-circular large trajectories, the first loss of convexity, the illustration, or the existence of a smallest or limiting trajectory.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-390620) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174914)

## Verification

Accepted by the official LeftToSolve checker at pin `36a041b3e7f468d3f31bfc715db6fed494db4ae2`. The [Lean statement](statement.lean) has SHA-256 `e7e160ab27bde18feb633f92ac566f127ddb3061762064afd1a19cca18b585c0`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-390620)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
