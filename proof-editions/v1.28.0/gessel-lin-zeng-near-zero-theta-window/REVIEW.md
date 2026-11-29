# Exact-byte review of the near-zero theta window

28 November 2026. Independent AI review by the second research lane. The working files, corrected checkpoint `db2899b95546aa16e3241f44a1931bab2cfc4d8e`, and corrected snapshot manifest agree on the proof and README digests. The proof also matches the originally reviewed checkpoint `0f4b1742d4d4018a27fd842bdb003c25ff21b889`.

| Reviewed file | SHA-256 |
| --- | --- |
| `theta-window/PROOF.md` | `0a76a2903ad6693a8102b5053b94891f7c3df62976113fc0697e4949ca9dd226` |
| `theta-window/README.md` | `be1109ebabb09028a6452c323fdefa472aa70c4faa21698bba087eb1fb86605a` |
| `finite-replay.txt` | `66101d6e3d932f37ed3be693f5aea324470eb58beb27d2a5b6aa846dd73d9ee1` |

## Exact claim

Ma–Wang Remark 1 uses the reduced polynomials and the equal-weight sum over sets of four deleted barred letters. At $`n=k-2`$, its comparison is between $`P_n=A_{n,0}`$ and $`B_n=D_{3n-1}A_{n+1,4}`$. For every fixed $`b>0`$, the normalized value $`B_n(\alpha)/[(-\alpha)P_n'(\alpha)\binom{n+1}4]`$ is uniformly $`(1+o(1))/(j(j+1))`$ at the $`j`$-th negative pivot from zero, for $`1\le j\le b\sqrt{n\log n}`$ as $`n\to\infty`$. This gives a zero in each gap with both endpoints covered. The middle comparison remains open. The README's scope sentence, website explainer, and significance statement agree with the proof. The new `## References` heading separates the references from the significance sentence. [Primary source](https://arxiv.org/html/2610.03111v1#S4)

## Closest prior work

The reviewed endpoint result at v1.20.0 establishes a near-zero range of order $`\sqrt{n/\log n}`$ and a separate far range. The new near-zero guarantee improves the order by a logarithmic factor. Durán–Pérez–Varona's 2 July 2026 preprint concerns exterior zeros and neighboring members of one GKP recurrence. Davis reports the insertion recurrence and stability obstructions. The 28 November nondefault Davis branch and Jadav archive inspection records different barriers. The renewed title and formula search found no matched earlier marked-pair comparison. [Endpoint proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints) · [Independent preprint](https://arxiv.org/abs/2607.06578) · [Davis issue](https://github.com/1337isnot1337/solved-conjectures/issues/84)

## Weakest step

For $`j\gg\sqrt n`$ the theta derivative is exponentially small in $`1/\lambda`$, where $`\lambda=2n/j^2`$. Keeping just the first absolute error of order $`n^{-1/2}`$ times logarithms loses relative control when $`\pi^2b^2/4\ge1/2`$. The pinned proof retains all four excess orders. For order $`\ell`$, Euler–Maclaurin precision $`O(m^{-2M-10})`$ in a single power sum degrades by at most $`m^3`$ in the product, while centering and multiplying by $`j^2`$ costs at most another $`O(m^2)`$ in the local range. Its nonconstant coefficient of $`k^a`$ is $`O(n^{-\ell}j^{\ell+1-a})`$ for $`a\ge1`$. The degree-zero leading part at $`\ell=1`$ cancels at the center. The pivot secant subtraction and exponential Taylor remainder have smaller error than $`n^{-M}`$ times a fixed logarithmic factor. The Gaussian tails beginning at $`\log^2 n`$ and literal tails beyond $`[j/2,2j]`$ remain negligible under the centered marker and derivative multipliers.

## Independent check

Termwise logarithmic differentiation of the theta product gives a second derivative-estimate route. For each fixed order $`d`$, the absolute sum is bounded by a constant times $`\sum_{\ell\ge1}e^{-\lambda(\ell-3/4)}(1-e^{-\lambda(\ell-3/4)})^{-d}`$. Summation before and after $`1/\lambda`$ gives $`O(\lambda^{-1}(1+|\log\lambda|))`$ at $`d=1`$ and $`O_d(\lambda^{-d})`$ for higher orders as $`\lambda\to0`$. Repeated product differentiation bounds every fixed derivative by $`L_\lambda`$ times a fixed inverse power of $`\lambda`$. On the circles, converting this to a bound relative to $`\Theta`$ costs one further inverse power of $`\lambda`$. Since $`\lambda^{-1}=O_b(\log n)`$, the polynomial corrections vanish relatively. The product lower bound and $`M>\pi^2b^2/4+1`$ suffice for the absolute errors. The relative comparison gives winding numbers zero and one, and multiplication by the removed monomial gives the literal counts $`j-1`$ and $`j`$. The small disk contains that ordinal, and dividing the pivot equation there by $`L_\lambda`$ makes the root displacement smaller than every fixed power of $`\lambda`$. The centered derivative and marker have the same nonzero leading term.

For the source normalization, the rank-three specialization uses source insertions on the first two literal coefficients and gives $`(1,75)`$ and $`(1,52)`$ for $`P_3`$ and $`B_3`$. The two transformed coefficients at $`m=2`$ are 85 and 62, independently matched by the occupancy sums. The exact finite control was rerun and matched its saved 30 lines byte for byte. It checks the literal final partner, finite ratio boxes through rank 64 and three theta specializations. The finite replay supports the normalization. The uniform conclusion follows analytically. [Saved replay](https://github.com/Toolbloxindex/solved-problems/blob/v1.28.0/results/gessel-lin-zeng-near-zero-theta-window/finite-replay.txt)

## Verdict

Mathematical verdict **passed** for `PROOF.md`. The fixed-order remainder and literal ordinal count hold for every fixed $`b>0`$. The smaller-ordinal two-term proof and subsequence argument supply the full uniform range. The immutable proof supports the stated written partial result. Full Lean formalization remains open.

Corrected snapshot verdict **passed** for the listed hashes. The only README change inserts `## References` and a blank line before the existing links. The website explainer, outcome sentence, and significance passed the publisher parsers. The explained scope and the proof bytes match the first review. The draft proceeds to the controller for an independent immutable verdict.
