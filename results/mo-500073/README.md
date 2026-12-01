# A Monge–Ampère comparison counterexample with infinite boundary limits

## In brief

On the open interval $(-1,1)$, set $v(x)=1/(1-|x|)$ and $u(x)=v(x)+1$. They have equal subgradient measures and both boundary lower limits are infinite, yet $u>v$ throughout the interval.

## What this settles

The proposed Monge–Ampère comparison inequality fails when infinite boundary lower limits are allowed, already on an open bounded interval.

## Why it matters

Focused contribution

The counterexample identifies an infinite-boundary configuration that the comparison hypotheses admit.

## Prior work and attribution

Annemarie Kästner posed the question on [MathOverflow](https://mathoverflow.net/questions/500073) and discussed a finite-total-mass condition in a comment.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.disproof`.
