# NP-completeness of constrained shuffle for finite stars with an occurring letter and no positive pure power of that letter

For every fixed finite set of words $F$ in which some letter $a$ occurs in a word of $F$ while no positive pure power $a^k$ ($k \ge 1$) belongs to $F$, there is a maximal-ratio generator $u \in F$ supporting an exact reduction from unary 3-PARTITION to the constrained shuffle problem $\mathrm{CSh}[F^*]$, together with an explicit unary total emitted word length formula. This establishes the reduction core of Conjecture 3.10 of Amarilli and Paperman (ICALP 2018).

The two exported statements cover the full soundness-and-completeness equivalence between valid unary 3-PARTITION instances and $\mathrm{CSh}[F^*]$, and the exact total emitted word length identity. Strong NP-hardness of unary 3-PARTITION, polynomial-time constructibility of the emitted word tuple, and the constant-scale refinement are established in prose in the accompanying manuscript and remain outside Lean.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25021105](https://doi.org/10.5281/zenodo.25021105) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/amarilli-paperman-constrained-shuffle-finite-star/verify/lean4) · [MIT license](LICENSE)

## Statements

Given a finite set of words $F$ over an alphabet $\alpha$ with decidable equality and a letter $a \in \alpha$, `Admissible F a` asserts that $a$ occurs in some word of $F$ and no positive pure power `List.replicate n a` ($n > 0$) belongs to $F$. For a generator $u \in F$, `aPart a u` and `other a u` split $u$ into its $a$-letters and non-$a$-letters, and `instanceWords a u S m T x` constructs the constrained-shuffle gadget indexed by `Option (Fin n)` from a unary 3-PARTITION instance $(n, m, T, x)$, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `amarilli_paperman_finite_star_three_partition` | For every admissible $(F, a)$, there exists $u \in F$ with positive $a$-count and non-$a$-count and nonpositive generator scores on $F$ such that for every valid unary 3-PARTITION instance $(n, m, T, x)$ with scale $S = \mathrm{scaleFor}(n, M, d)$, `ThreePartition x m T <-> CSh F (instanceWords a u S m T x)`. |
| `amarilli_paperman_emitted_size` | Whenever $\sum_j x_j = m T$, the total emitted length of all words in `instanceWords a u S m T x` equals $2(|a\text{-part}(u)| + |\text{other}(u)|) S m T$. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the two proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [FiniteStarShuffle](FiniteStarShuffle.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-amarilli-paperman-constrained-shuffle.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
