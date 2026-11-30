# A primary Jacobian ideal whose truncated gradient has a larger zero set

## In brief

A homogeneous polynomial can have a primary Jacobian ideal even when omitting the last partial derivative enlarges the zero set. For the polynomial $f=12x^5+20x^2y^3+15y^4t$, the full ideal has radical $(x,y)$, but the first two partial derivatives vanish along the $y$-axis.

## What this settles

The polynomial $f=12x^5+20x^2y^3+15y^4t$ disproves the claim that dropping the last derivative preserves the radical of a primary Jacobian ideal in the complex analytic germ ring.

## Why it matters

Substantial advance

The counterexample shows that primaryness and homogeneity together still allow the last derivative to be essential for the radical.

## Prior work and attribution

Serge the Toaster posed the question on [MathOverflow](https://mathoverflow.net/questions/422730/jacobian-ideal-as-primary-idea) and clarified in the comments that the Jacobian ideal includes the polynomial and its first partials. The proof below treats that definition in the analytic germ ring. The public edition makes no priority claim.

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.disproof`.
