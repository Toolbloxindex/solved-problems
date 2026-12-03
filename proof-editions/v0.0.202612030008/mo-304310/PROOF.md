# Transmission of finite projections

In a Baer star ring, the left support projection of $xp$ is finite whenever $p$ is a finite projection.

## Proof

Let $y=xp$ and let $q$ be its left support projection. If $q$ were infinite, there would be witness projections in its corner for equivalence to a proper subprojection. Because $yp=y$, one can transport the witness data through the part of the graph of multiplication by $y$ supported by $p$. The proof constructs orthogonal frames for these graph coordinates, extracts the projection data in the corner of $p$ and normalizes it by the Baer star projection identities. The transported frame gives an equivalence of a projection in that finite corner with a proper subprojection, the forbidden infiniteness witness. Thus the left support $q$ is finite.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030008/results/mo-304310) at revision `fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/304310).
