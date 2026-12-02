# Small roots modulo prime powers

## In brief

In 2015, joro asked how small a root of an integer polynomial can be modulo a large prime power. The polynomial stays fixed and has no rational roots. The proposed upper bound of 2 concerns the ratio of the logarithm of the modulus to the logarithm of the smallest absolute root. Take $f(X)=(X^2+1)^3$. Modulo $125$, its smallest absolute root is $2$, since $2^2+1=5$ and $5^3=125$. The same mechanism gives infinitely many prime cubes where the ratio exceeds or equals 3. Increasing the multiplicity of the quadratic factor gives arbitrarily large exponents across the allowed polynomials. [Original MathOverflow question](https://mathoverflow.net/questions/202423/small-polynomial-roots-modulo-prime-powers)

## What this settles

For every integer $k\ge 2$, the fixed polynomial $(X^2+1)^k$ has infinitely many prime-power moduli for which the logarithmic ratio at its smallest absolute root is at least $k$, ruling out every finite upper bound uniform over all rational-root-free integer polynomials while leaving the sharp exponent for each individual polynomial undetermined.

## Why it matters

Focused contribution

The distinction between a polynomial with no rational root and a polynomial with no repeated factor changes the answer. A root modulo a prime automatically gives a root modulo its $`k`$th power after the defining polynomial is raised to the $`k`$th power. The sharp exponent for an individual fixed polynomial and the analogous upper-bound question for squarefree polynomials remain open here.

## Verification

The Lean release formalizes the least absolute value over all integral lifts, proves the infinitude of the moduli for each fixed multiplicity and derives the failure of every finite uniform bound. The independent review also checks the original question and constructs the least roots directly by integer arithmetic. [Proof](PROOF.md) · [Independent review](REVIEW.md) · [Lean source](SmallPrimePowerRoots.lean)
