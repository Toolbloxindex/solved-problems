# Infinite reflection subgroups of affine Coxeter groups: formal statement

[Source problem](https://mathoverflow.net/questions/405738) (2021)

The problem assumes an irreducible affine Coxeter system of rank $n \geq 3$ and a set of $n$ reflections $t_1,\ldots,t_n$ generating $W$ with $\langle t_1,\ldots,t_{n-2}\rangle$ finite. Does there exist a reflection $r \in \langle t_{n-1}, t_n \rangle $ such that $\langle t_1, \ldots, t_{n-2},r \rangle$ is finite as well?

## What the formal statement says

The problem assumes an irreducible affine Coxeter system of rank $n \geq 3$ and a set of $n$ reflections $t_1,\ldots,t_n$ generating $W$ with $\langle t_1,\ldots,t_{n-2}\rangle$ finite. There exists a reflection $r \in \langle t_{n-1}, t_n \rangle $ such that $\langle t_1, \ldots, t_{n-2},r \rangle$ is finite as well.

## Scope notes

The rank $n$ is a natural number. coxeter system for a coxeter matrix on the n indices starting at zero gives the simple generators, and reflection means conjugate to a simple generator in $W$. Irreducibility is connectedness of the simple graph of Coxeter labels other than $2$ between distinct vertices. For a connected Coxeter graph, affine type is the positive semidefinite and singular condition on the real Coxeter Gram matrix with entries $-\cos(\pi/m_{ij})$, using $-1$ for an infinite label, encoded as $0$ in . The generating set is indexed by an embedding from the n indices starting at zero into $W$, with index $i$ representing $t_{i+1}$. The first $n-2$ indices satisfy $i+2<n$, and the last two satisfy $n\le i+2$. Generated subgroups are given by closure, and finiteness is Finite of the subgroup's carrier type.

The following material from the source is outside the formal statement. The type $\widetilde{A}_2$ example, the infinite-dihedral criterion, and the reformulation in terms of excluding infinite dihedral subgroups.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030003/mo-405738) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175019)

## Verification

Accepted by the official LeftToSolve checker at pin `626694c9938f27c244754d8781bde856508feeb4`. The [Lean statement](statement.lean) has SHA-256 `d6ccc536a96a4f3ecf2cf87b2712ebc9294b0a52a0930d37d24c458cf5e75d90`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-405738)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
