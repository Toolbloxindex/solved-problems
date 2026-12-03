# Enlarging a compact set in order to improve its shape: formal statement

[Source problem](https://mathoverflow.net/questions/362194) (2020)

The problem asks whether every Peano continuum in a metrizable, connected, locally path connected space with trivial homotopy in degrees $0$ through $n$ lies in a compact subset with the same vanishing, and whether every Peano continuum in a contractible such space lies in a compact contractible subset. “If $K\subset X$ is a Peano continuum, can we find a compact $L\subset X$ such that $K\subset L$ and $\pi_k(L)$ is trivial, for $k=0,...,n$ (resp $L$ is contractible)?

## What the formal statement says

The statement formalizes the following problem. The statement asserts that every Peano continuum in a metrizable, connected, locally path connected space with trivial homotopy in degrees $0$ through $n$ lies in a compact subset with the same vanishing, and whether every Peano continuum in a contractible such space lies in a compact contractible subset. “If $K\subset X$ is a Peano continuum, can we find a compact $L\subset X$ such that $K\subset L$ and $\pi_k(L)$ is trivial, for $k=0,...,n$ (resp $L$ is contractible)?

## Scope notes

The ambient space has an arbitrary Lean universe and carries its given topology. Metrizability is metrizable space. Connectedness and local path connectedness are connected space and locally path connected space. Subsets have their subtype topologies and inclusions allow equality. In a metrizable space a Peano continuum is a nonempty compact connected locally connected subset, using compact, connected and locally connected space. The bound and degrees are natural numbers. Trivial degree zero means path connected space, and each positive degree through the bound uses Subsingleton on pi at every basepoint. Contractibility is contractible space. The two variants are conjoined, with a separate compact witness in each variant.

The following material from the source is outside the formal statement. The prior Peano-continuum enlargement result, the proposed contraction-image construction, the Whitehead manifold and QSF discussion, and the finite-subcomplex problem.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030004/mo-362194) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174808)

## Verification

Accepted by the official LeftToSolve checker at pin `535cbe66ba9f6093e0c67ef325ca2156805bc7a7`. The [Lean statement](statement.lean) has SHA-256 `6533600c2253bf0834a1f6fb176edeb64c4e43f80d3c99649c87413e04dcdf7c`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-362194)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
