# A compact metric absolute neighborhood retract need not admit a local equiconnection with injective paths between distinct endpoints

A compact metric absolute neighborhood retract can fail to have a local equiconnection whose paths between distinct endpoints are injective.

## Proof

The checked example is the realization of a finite folded simplicial complex. Its explicit contraction and the polyhedron neighborhood retraction give an ambient retraction and hence the required metric retract property. Composing straight-line interpolation in the ambient coordinates with this retraction gives a contraction fixing the distinguished point. The folded band also supplies a loop with a local obstruction to contraction by simple paths near that point. A local equiconnection fixing the diagonal would keep sufficiently close pairs and all intermediate path points inside the obstructing neighborhood. Combining the simple paths with the contraction gives the forbidden local configuration proved in the folded-band obstruction.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030004/results/mo-364554) at revision `654a16d9110616385e0e4ec0e312570b91ddf96b`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/364554).
