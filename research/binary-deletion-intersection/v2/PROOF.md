# Computer-assisted exact maxima for five deletions from length 30,022 and counterexamples at every radius of at least five for binary two-deletion-correcting codes

For binary two-deletion-correcting codes of length n ≥ 30,022, the maximum number of distinct common reads after five deletions is 10n² − 196n + 1014. We also determine the maximum among pairs that simultaneously attain the radius-three and radius-four maxima for all n ≥ 13, and the unrestricted values at n = 13 through 18. An alternating-interval transfer and finite loss calculation yield the upper bounds, and an explicit pair attains them. The same pair gives counterexamples to Wang, Fang, Li and Fu’s Conjecture 1 at every radius t ≥ 5, with a binomial formula for its excess. The written proofs and exact computations have independent AI review.

## Result

$W(n)=10n^2-196n+1014$. For every $n\ge30{,}022$, $N(n,3,5)=W(n)$. For every $n\ge13$, the maximum over admissible pairs satisfying $I_3=20$ and $I_4=20n-166$ is $W(n)-\mathbf 1_{n=13}$.

At lengths 13 through 18 the unrestricted maxima are 155, 230, 324, 438, 572 and 726.

Let $A_j$ be the length-$j$ alternating word starting with 0. For every $n\ge13$, take
$$
x_n=A_{n-4}\begin{cases}0110& n\text{ odd},\\1001& n\text{ even},\end{cases}
\qquad y_n=10011\,A_{n-5}.
$$
The longest common subsequence of $x_n,y_n$ has length $n-3$. For $t\ge5$, $k=n-t\ge9$, these same centers satisfy
$$
|D_t(x_n)\cap D_t(y_n)|-M(n,t)
=2\binom{k-9}{t-5}+3\binom{k-9}{t-6}+2\binom{k-9}{t-7}.
$$
The right side is positive exactly when $n\ge2t+2$ in this domain. At $(n,t)=(13,5)$ the centers have 155 common reads versus $M(13,5)=154$. At $(n,t)=(14,6)$ they have 221 versus $M(14,6)=219$.

Thus Conjecture 1 fails throughout $t\ge5$, $n-t\ge9$, $n\ge2t+2$, and at the two listed cutoff points. In particular it fails for every $n\ge13$ at $t=5$. For each fixed $t\ge5$, the displayed construction gives an excess with leading term $2n^{t-5}/(t-5)!$, with excess exactly 2 for $t=5, n\ge14$.

## Source and scope

Xiang Wang, Weijun Fang, Han Li and Fang-Wei Fu posed Conjecture 1 in §V of arXiv:2601.06503v2. The unrestricted radius-five maximum remains unresolved here for lengths 19 through 30,021. At radii above five, the counterexample theorem gives an exact count for the displayed family.

## Proof

The finite boundary table and Vandermonde's identity prove the exact excess. For the radius-five maximum, Fang's alternating-interval transfer reduces the loss-106 class to ordered pairs with no jointly alternating interval longer than 32. The shortest-path enumeration and fixed-budget decision search agree on all 896 representatives. Separate bounds handle pairs below the radius-three maximum and pairs with a strict radius-four deficit. The PDF gives the full proof, finite inputs and output.

## Verification

Machine-reviewed only. Human expert and Lean verification are pending. The graph and decision-search programs run in about 1.16 and 6.14 seconds, respectively, in the recorded Python 3.14.4 runs on an Intel Core i5-10400. The separate review recounts each of the 896 accepted pairs using its rightmost embeddings in both centers. It tests 32 extensions of accepted pairs, 576 generated transfers, and 1,443 saturated suffix pairs with lengths at most five. It also checks the witness profiles at 30,021 and 30,022.

The certificate consists of the programs, the exact output logs and the sorted records x y I5, one ASCII newline-terminated record per ordered pair. All three radius-five counts give the following SHA-256 digest for those records.

## Credits and license

OpenAI Codex (GPT-6) developed the mathematical reductions, implemented the exact computations and prepared the exposition. Separate OpenAI Codex sessions reviewed the arguments and independently cross-checked the finite counts.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
