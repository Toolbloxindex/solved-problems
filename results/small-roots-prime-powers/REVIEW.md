# Independent review of the prime-power root bound

Passed independent mathematical and Lean review on 29 November 2026 UTC. The family disproves the proposed uniform upper bound of 2 on the exponent for rational-root-free integer polynomials. Determining the sharp exponent separately for each fixed polynomial remains open in this work.

## Source and mathematical scope

The original author fixes an integer polynomial with no rational roots and uses prime powers with exponent greater than one. The size of a root is the smallest absolute value of any integer representative. The author explicitly proposes 2 as an upper bound. Neither the problem nor its four comments impose squarefreeness. The comments confirm that only moduli admitting a root count and that primes themselves are excluded. The MathOverflow problem had no posted answer for 11 years, 7 months and 20 days by the audit. This check does not establish priority in the wider literature. [Original problem and comments](https://mathoverflow.net/questions/202423) · [LeftToSolve catalogue transcription](https://lefttosolve.com/p/mo-202423)

For each integer k at least 2, fix the single polynomial (X² + 1)ᵏ for the entire infinite family of moduli. It has no rational root. Arbitrarily large primes divide values of X² + 1. Indeed, every prime divisor of (B!)² + 1 exceeds B. Pick a representative s below such a prime p of a root of X² + 1 modulo p. Then pᵏ divides (s² + 1)ᵏ. The least absolute root r is at most s and hence below p. For p greater than 2 it exceeds 1, since the evaluations at 0 and at ±1 are respectively 1 and 2ᵏ. Consequently log(pᵏ)/log(r) exceeds k. The formal theorem states the sufficient weak inequality. These moduli are distinct and unbounded. Taking k equal to 3 refutes the proposed bound. Allowing k to vary also rules out any finite bound uniform in the polynomial.

As a separate finite check I tested all possible smaller absolute representatives for each of the 14 primes up to 131 congruent to 1 modulo 4 and all seven exponents from 2 to 8. All 98 tests passed. For q = 125 and k = 3 the least absolute root is 2, since the evaluation there is 125 and the evaluations at 0 and ±1 are smaller positive integers.

## Independent compiler replay

In a fresh writable directory I compiled the submitted statement, compiled the exact submitted proof with three appended axiom queries, and checked each output. Lean 4.33.1 and formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 were used. The statement template has the expected upstream problem placeholder. The axiom audit for each of the following three proved declarations reports only propext, Classical.choice and Quot.sound.

- SmallRoots.powerPolynomial_no_rational_root
- SmallRoots.infinitely_many_large_ratios
- OMA.disproof

The SHA-256 digest of LeftToSolveStatement.lean is 119f94ae971c4805feb32de76e9cdb5684fbef5bbc89bfeeba515c3beeb8d27b. The digest of LeftToSolveProof.lean is 668e88ab5ab06d8427a37bb8e4d41a3e0477ca1145f904fa6837e519f6537e6b.

The public result should identify the conjectural uniform bound in its title and preserve the open fixed-polynomial problem in its explainer. A registry submission should disclose this scope to its reviewers.
