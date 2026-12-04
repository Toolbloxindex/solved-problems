# Approximate identities: a converse problem: formal statement

[Source problem](https://mathoverflow.net/questions/359854) (2020)

Let a positive kernel of integral one generate an approximate identity by dilation. Suppose the convolution of each dilated kernel with a measurable function $f$ is finite at every point and the integrated squared difference between these convolutions and an $L^2$ function $g$ tends to zero.

## What the formal statement says

For every strictly positive, integrable kernel on the real line with integral one, take any Lebesgue-measurable real-valued function whose convolution with each positive dilation of the kernel exists at every real point. Every square-integrable real-valued function approached by those convolutions in integrated squared error as the scale tends to positive infinity agrees with the original function Lebesgue-almost everywhere.

## Scope notes

The domain and function values are real, and the measure is Lebesgue measure throughout. Scale is a positive real number with its inherited order, and dilation sends the kernel $K$ to $x \mapsto s K(sx)$ at scale $s$. Measurability uses an almost-everywhere Borel representative, as appropriate for Lebesgue measurability. Convolution uses real multiplication and pointwise integrability condition for the convolution integrand. Square integrability uses $L^2$ membership predicate for functions. The nonnegative squared error is integrated in the extended nonnegative reals, allowing infinite error at some scales and requiring finite error eventually through convergence to zero.

The following material from the source is outside the formal statement. The optional locally integrable special case as a separate assertion, and the comments on defining convolution for measurable functions and on convergence for bounded distributions.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `0e55f2141513434f30f4b9a21d571dd90a1c0ef0`. The [Lean statement](statement.lean) has SHA-256 `1a58668fd26a979c6841549d1f7adf17bd7052e371c3c90245b70aae2c07a394`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-359854)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
