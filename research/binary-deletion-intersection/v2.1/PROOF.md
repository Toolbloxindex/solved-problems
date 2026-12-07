# Computer-assisted exact maxima for five deletions from length 30,022 and counterexamples at every radius of at least five for binary two-deletion-correcting codes

For binary two-deletion-correcting codes, we prove the exact radius-five maximum $N(n,3,5)=10n^2-196n+1014$ for $n\ge30{,}022$, determine the unrestricted values at lengths 13 through 18, and maximize within the class attaining both lower-radius maxima for $n\ge13$. The unrestricted $N(n,3,5)$ remains open for $19\le n\le30{,}021$. A self-contained alternating-interval transfer and a finite loss enumeration give the radius-five upper bounds. An independent AI re-implementation from a different model family reproduced 12,064 reachable vertices, 338 viable vertices, 438 viable arcs, 896 ordered pairs, and the exhaustive census values 155, 230 and 324 at lengths 13 through 15. Our explicit pair refutes Wang, Fang, Li and Fu’s Conjecture 1 for $t\ge5$ and $n\ge\max\{t+8,2t+2\}$, with direct counts at the cutoff cases $(13,5)$ and $(14,6)$. The pair ties $M(n,t)$ for $t\ge7$ on $t+8\le n\le2t+1$. We also give sharp maxima and all maximizing pairs at offsets one, two and three and for each fixed greater offset beyond an explicit sufficient cutoff. Human expert and Lean verification are pending.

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

The consolidated edition also establishes the unrestricted maximum and classifies every attaining pair on $n=2t+1$ for $t\ge7$, on $n=2t+2$ for $t\ge6$, on $n=2t+3$ for $t\ge5$, and for each fixed $\delta=n-2t\ge3$ once $k=n-t\ge2^{\delta+24}\delta^2$. The full statements appear as Theorems 4–7 in the article. The census gives $N(14,3,6)=221$.

## Source and scope

Xiang Wang, Weijun Fang, Han Li and Fang-Wei Fu posed Conjecture 1 in §V of arXiv:2601.06503v2. The unrestricted radius-five maximum remains open for lengths 19 through 30,021. [Wang–Fang–Li–Fu, §V, Conjecture 1](https://arxiv.org/html/2601.06503v2#S5)

## Proof

The finite boundary table and Vandermonde's identity give the exact excess of the explicit pair. At radius five, a self-contained alternating-interval transfer reduces the loss-106 class to ordered pairs with no jointly alternating interval longer than 32. The shortest-path enumeration and fixed-budget decision search agree on all 896 representatives. Separate bounds handle pairs below the radius-three maximum and pairs with a strict radius-four deficit. Fang introduced the alternating-interval method. The article proves the needed transfer and loss calculation directly. Its appendices give the full fixed-offset proofs and verification inputs.

## Verification

Machine-reviewed only. Human expert and Lean verification are pending. A separate AI review using a different model family re-implemented the loss-106 graph from the written specification and reproduced 12,064 reachable vertices, 338 viable vertices, 438 viable arcs, 896 ordered pairs, the five-bin histogram and the sorted-record digest. Its exhaustive C++ census reproduced $N(13,3,5)=155$, $N(14,3,5)=230$ and $N(15,3,5)=324$. [Replay instructions](REPLAY.md)

## References

- Xiang Wang, Weijun Fang, Han Li and Fang-Wei Fu. *Some New Results on Sequence Reconstruction Problem for Deletion Channels*. ISIT 2026, pp. 1–6. The theorem and conjecture locators refer to the extended preprint. [Proceedings](https://doi.org/10.1109/ISIT62367.2026.11653635) · [arXiv v2](https://arxiv.org/abs/2601.06503v2)
- Van Long Phuoc Pham, Keshav Goyal and Han Mao Kiah. *Sequence Reconstruction Problem for Deletion Channels: A Complete Asymptotic Solution*. JCTA 211 (2025), 105980. [Journal article](https://doi.org/10.1016/j.jcta.2024.105980)
- Yubo Sun and Gennian Ge. *Extremal Deletion-Ball Intersections under Run-Count and Lower-Order Deletion-Ball Intersection Constraints*. [arXiv v1](https://arxiv.org/abs/2606.25822v1)
- Yiheng Fang. *An exact recurrence for extremal binary deletion-ball intersections*. Unrefereed AI-assisted preprint. [Zenodo](https://doi.org/10.5281/zenodo.24591331)

## Credits and license

OpenAI Codex (GPT-6) developed and revised the mathematical arguments, implemented the exact computations and prepared the exposition. Separate AI sessions reviewed the written proofs. A different model family independently re-implemented the loss-106 graph and checked the three smallest radius-five census values by exhaustive C++ computation.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
