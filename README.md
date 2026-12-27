# Binary universal partial cycles of diamondicity one at every power-of-two order from four

A binary universal partial cycle of order $n$ and diamondicity one is a cyclic word over $\{0, 1, *\}$ in which every cyclic window of length $n$ contains exactly one wildcard $*$ and every binary word of length $n$ is matched by a unique window. Such cycles can exist only when $n$ is a power of two. This Lean 4 formalization proves that they exist for every order $2^k$ with $k \ge 2$, with exact cycle length $2^{2^k - 1}$, settling Conjecture 9.1 of Fillmore, Goeckner, Kirsch, Martin, and McGinnis (DCC 2026) and the existence question in Sawada's Problem 17.

The proof pulls back complemented-cycling-register matchings along the XOR of the two halves of a word, doubling the order from an explicit kernel-checked order-8 seed and linking the resulting register cycles into a single overlap tour via finite permutation cycle joining. AI tools (OpenAI Codex GPT-6 for the original Lean 4.33.1 formalization, Gemini 4 Neon for independent mathematical and formalization review, and AI agents for the Lean 4.37.0-rc1 port and Comparator packaging) assisted this development; independent human peer review remains pending.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24963594](https://doi.org/10.5281/zenodo.24963594) · [Research page](https://www.tomdco.com/research/binary-upcycle-powers-two) · [Original Lean 4.33.1 archive](https://github.com/Toolbloxindex/solved-problems/tree/a2df0573fcbec1de4568eeaf11ed9e5caa06f324/research/binary-upcycle-powers-two/v2) · [MIT license](LICENSE)

## Statements

In [Challenge.lean](Challenge.lean), a symbol is `Option Bool` with `none` representing the wildcard $*$, `window u s` extracts the cyclic length-$n$ window starting at position `s`, `Covers p w` asserts that every coordinate of `p` is either `none` or agrees with `w`, `IsUpcycle n u` asserts unique wildcard per window and unique covering window per binary word, and `ExistsUpcycle n` asserts existence of a positive-length cyclic witness.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `binary_upcycle_fillmore_conjecture_9_1` | For every $k \ge 2$, `ExistsUpcycle (2 ^ k)` (Theorem 1 / Conjecture 9.1). |
| `binary_upcycle_length` | Every binary universal partial cycle of positive order $n$ and diamondicity one has exact length $L = 2^{n-1}$. |
| `binary_upcycle_fillmore_conjecture_9_1_length` | For every $k \ge 2$, there exists `u : Fin (2 ^ (2 ^ k - 1)) -> Option Bool` satisfying `IsUpcycle (2 ^ k) u`. |
| `binary_upcycle_order4` | The explicit length-8 cycle `base4` satisfies `IsUpcycle 4 base4`. |

The [BinaryUpcycle](BinaryUpcycle.lean) library organizes the proof across eight modules: [Defs.lean](BinaryUpcycle/Defs.lean), [Basic.lean](BinaryUpcycle/Basic.lean), [OverlapTour.lean](BinaryUpcycle/OverlapTour.lean), [Matching.lean](BinaryUpcycle/Matching.lean), [Connected.lean](BinaryUpcycle/Connected.lean), [Base.lean](BinaryUpcycle/Base.lean), [Euler.lean](BinaryUpcycle/Euler.lean), and [Main.lean](BinaryUpcycle/Main.lean).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-binary-upcycle-powers-two.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves all four proofs open for comparison. [Solution.lean](Solution.lean) imports [BinaryUpcycle](BinaryUpcycle.lean), proves all four statements with zero `sorry`, and prints the axiom dependencies of every theorem. The [Comparator configuration](comparator-binary-upcycle-powers-two.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
