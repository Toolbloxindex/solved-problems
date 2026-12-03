# Two-coloring hypergraphs whose edges are consecutive triples

## Source and exact scope

The MathOverflow problem “Algorithm for 2-coloring classes of 3-uniform hypergraphs” asks about algorithms for two-coloring classes of hypergraphs whose edges each have three vertices. The Lean statement was generated with Codex and submitted by @Genbox. The result covers the special case where the given natural-number labels place the three vertices of every edge consecutively. [MathOverflow problem](https://mathoverflow.net/questions/215895)

In this case, any finite family of edges admits a coloring of all natural-number labels with $0$ and $1$ so that every edge contains both colors. The proof gives the color of each label by its parity. The Lean conclusion is limited to existence with the labeling supplied in the hypothesis.

**Theorem.** For every finite set $E$ of finite subsets of $\mathbb{N}$, suppose that for each $e\in E$ there is some $i\in\mathbb{N}$ with $e=\{i,i+1,i+2\}$. Then there exists a function $c\colon\mathbb{N}\to\mathbb{N}$ such that $c(j)\in\{0,1\}$ for every $j\in\mathbb{N}$ and, for every $e\in E$, there exist $a,b\in e$ with $c(a)\ne c(b)$.

## Proof

Define $c(j)$ to be the remainder when $j$ is divided by $2$. By Euclidean division, each $j\in\mathbb{N}$ has a unique expression $j=2q+r$ with $q\in\mathbb{N}$ and $0\le r<2$. Thus $c(j)=r$ is either $0$ or $1$.

Let $e\in E$. By hypothesis choose $i\in\mathbb{N}$ with $e=\{i,i+1,i+2\}$. Both $i$ and $i+1$ belong to $e$. If $i=2q$, then $i+1=2q+1$, so their colors are $0$ and $1$. If $i=2q+1$, then $i+1=2(q+1)$, so their colors are $1$ and $0$. In either case these two vertices witness the required color difference. Since $e$ was arbitrary, the same function works for the entire family.

The proof uses Lean's simplifier to check membership of $i$ and $i+1$ in the displayed triple. The arithmetic tactic `omega` proves that the remainder modulo $2$ lies in $\{0,1\}$ and that consecutive natural numbers have unequal remainders modulo $2$.

## Lean statements

- `OMA.S_mo_215895.main` states the existence of the two-coloring for every finite edge family satisfying the consecutive-triple hypothesis. [Lean statement](statement.lean)
- `OMA.solution` proves that same statement using the remainder modulo $2$ as the coloring and the first two vertices of each triple as witnesses. [Lean proof](proof.lean)
