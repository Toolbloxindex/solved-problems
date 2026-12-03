# A compact complex submanifold need not have a holomorphic tangent-bundle extension

A compact complex submanifold can have a tangent bundle that fails to extend holomorphically to any open neighborhood in its ambient complex manifold.

## Proof

Embed the compact Segre surface into the complex manifold obtained from the two-chart quadric construction in the proof. If its tangent bundle extended holomorphically, its determinant would extend. Restrict transition functions for the determinant to the selected coordinate patches and normalize them by holomorphic changes of frame. On the central surface the tangent determinant gives fixed row and column transition functions. Holomorphic extension forces their normalized jets to satisfy the four overlap identities for a square of charts. The coefficients in those identities are incompatible, by the explicit Cauchy–Green calculation for the chart transitions. Thus the holomorphic extension cannot exist.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030006/results/mo-249050) at revision `430e492d1fe388c2d9d4b291786bfd428e786a35`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/249050).
