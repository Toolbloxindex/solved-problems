# Lean proof of binary universal partial cycles at every power-of-two order

For every integer $k\ge 2$, a binary cyclic word has exactly one wildcard in every window of length $n=2^k$, and every binary word of length $n$ matches exactly one window start. The Lean file proves existence and the precise cycle length $2^{n-1}$. [Fillmore, Goeckner, Kirsch, Martin and McGinnis, §2 and Conjecture 9.1](https://link.springer.com/article/10.1007/s10623-026-01841-x) · [Correia, Theorem 1](https://doi.org/10.5281/zenodo.24954677)

The main theorem is `BinaryUpcycle.fillmore_conjecture_9_1` in [BinaryUpcycles.lean](BinaryUpcycles.lean). The companion theorem `BinaryUpcycle.fillmore_conjecture_9_1_length` specifies the length. In [UpcycleBasic.lean](UpcycleBasic.lean), a symbol is `Option Bool` and `none` is the wildcard. The modulus in `window` is the length of the cycle.

## Verification

The code follows the complemented-register, XOR and leaf-flip construction in the written proof. The overlap tour uses finite permutation cycle joining. Lean checks the order-4 word and the eight order-8 matching contexts by kernel reduction. The order-8 tree is also checked in Lean. All higher orders use symbolic induction.

Run `bash lean/replay.sh /path/to/.lake/packages` from the campaign directory with Lean 4.33.1 on `PATH` or set `UPCYCLE_LEAN` to the Lean binary. Use an existing built package cache containing the pinned Mathlib checkout and its dependencies. The optional cache argument defaults to the research host's cache. The script compiles each campaign module once in a fresh directory with one Lean thread and reports the theorem's axioms. The standard dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

Mathlib 4 at commit `0df444a360eaa60ab8c11dca51a86af692955474`, Apache-2.0. [Repository and license](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE)

OpenAI Codex (GPT-6) wrote the Lean formalization with AI assistance on 7 December 2026. Lean kernel verification and source-statement fidelity were checked in the authoring session. Independent human fidelity review remains pending. Lean source is Apache-2.0.
