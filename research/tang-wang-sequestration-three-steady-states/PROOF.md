# The sharp maximum of three positive steady states in fully open five-species sequestration networks

Fully open five-species sequestration networks have a maximum of three positive steady states for every integer production factor of at least two.

## Result

Fix an integer production factor of at least two. The fully open
five-species sequestration network has at most three distinct positive
steady states for all positive mass-action rates. When three occur,
all three are nondegenerate. Each production factor has positive rates
attaining three.

## Source and scope

Tang and Wang posed the count for every odd order and proved
attainment. This paper proves the sharp upper bound at order five.
The paper settles the steady-state count at five species. The corresponding sharp upper bound for odd orders of at least seven remains open in the literature searched. [Conjecture 1](https://wangjie212.github.io/jiewang/research/seqnetworks.pdf#page=9)

## Proof

Write $t$ for the first concentration and $y_i=a_i x_i x_{i+1}$ for
the loss from the adjacent removal at position $i$. The first four
equations give $y_i=b_i-d_i x_i-y_{i-1}$, starting from $y_0=0$,
and $x_{i+1}=y_i/(a_i x_i)$. At each step the derivative of $y_i$
has sign $(-1)^i$, opposite to the derivative of $x_i$. The positive
prefix is therefore restricted by one monotone inequality at a time,
leaving an interval.

On that interval the last equation is $G(t)=b_5+ct$, where $G(t)$
is the terminal pair loss plus the fifth species' outflow, and $c$
is the conversion gain. The paper expands the first four equations
to third order about an arbitrary positive chain point and proves
$(t^3G''(t))'>0$. Thus $G''$ has at most one zero. Four intersections
would force two zeros of $G''$ by Rolle's theorem. With three
intersections, a stationary one would also force two zeros of $G''$.
The first four Jacobian rows have an invertible block on columns two
through five, so transversality is equivalent to a nonsingular full
Jacobian. Tang and Wang's Theorem 4.4 supplies rates with three states.

The derivative inequality also implies that every anchored secant
slope of $G$ has connected strict lower sublevel sets. The paper gives
the coefficient calculation and the proof of this corollary.

## Verification

Written proof with independent AI mathematical review and an exact symbolic cross-check. Human specialist review and Lean formalization are pending. The exact replay produces 669 positive terms in the
quadratic-plus-cubic Taylor coefficient. See [the replay instructions](REPLAY.md).

## References

- [Badal Joshi and Anne Shiu (2015), Theorem 6.4](https://arxiv.org/abs/1412.5257v3)
- [Bryan Félix, Anne Shiu and Zev Woodstock (2016), Theorems 4.5 and 5.1](https://doi.org/10.1016/j.amc.2016.04.030)
- [Xiaoxian Tang and Jie Wang (2021), Theorem 4.4](https://wangjie212.github.io/jiewang/research/seqnetworks.pdf#page=6)
- [Xiaoxian Tang and Jie Wang (2021), Conjecture 1](https://wangjie212.github.io/jiewang/research/seqnetworks.pdf#page=9)
- [Gheorghe Craciun, Badal Joshi, Casian Pantea and Ike Tan (2022), Eq. (5) and Theorems 4.5 and 5.1](https://doi.org/10.1007/s11538-022-01021-7)

## Credits and license

OpenAI Codex (GPT-6, 9 December 2026) derived the proof, wrote and ran the symbolic check, searched the literature and drafted the exposition. Gemini 4 Neon independently reviewed the proof and recomputed the derivative by exact implicit differentiation. OpenAI Codex prepared the paper and website edition. The author takes responsibility for the content as published.

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Code [Apache-2.0](LICENSE-APACHE-2.0.txt).
