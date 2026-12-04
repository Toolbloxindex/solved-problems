# The order-two de Bruijn graph has exactly one two-step walk between each ordered pair of vertices

## Source and exact scope

In the MathOverflow problem *Generalised de Bruijn Graph*, user22882 considers a finite set $S$ of words over a finite alphabet $A$. No word in $S$ occurs as a contiguous subword of another, and every position of every bi-infinite sequence over $A$ lies in an occurrence of a word in $S$. The problem asks what is known about the directed graphs obtained by using these words as vertices and allowing an edge when one word can be followed directly by another. It identifies $S=A^n$ as the de Bruijn graph case for words of length $n$. [MathOverflow problem](https://mathoverflow.net/questions/97949)

For finite $A$, the family $S=A^2$ satisfies the word-set conditions of the problem. It is finite, distinct words of length two cannot contain each other, and the block at positions $k,k+1$ covers position $k$ in any bi-infinite sequence.

The statement submitted by @Genbox at upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` gives a supporting result about walks in the order-two de Bruijn graph. The Lean graph uses one-letter overlap as its adjacency rule. Given two words of length two as endpoints, exactly one directed walk of two edges joins the first to the second, even if the endpoints coincide. The alphabet can be finite or infinite.

**Theorem.** For every alphabet type $A$ in Lean’s `Type` and every $u,v\in A^2$, there exists exactly one $w\in A^2$ such that $u\to w$ and $w\to v$, where $x\to y$ means there exists $t=(t_0,t_1,t_2)\in A^3$ with $(t_0,t_1)=x$ and $(t_1,t_2)=y$.

## Proof

Write $x=(x_0,x_1)$ and $y=(y_0,y_1)$. If $x\to y$, a witnessing triple $t$ has $t_1=x_1$ and $t_1=y_0$, so $x_1=y_0$. Conversely, if $x_1=y_0$, the triple $(x_0,x_1,y_1)$ has first pair $x$ and last pair $y$. Thus $x\to y$ holds exactly when $x_1=y_0$.

Now fix $A$ and vertices $u=(u_0,u_1)$ and $v=(v_0,v_1)$. Set $w=(u_1,v_0)$. Its first coordinate equals the second coordinate of $u$, and its second coordinate equals the first coordinate of $v$. The overlap criterion therefore gives both $u\to w$ and $w\to v$.

If $z=(z_0,z_1)$ is any intermediate vertex with $u\to z$ and $z\to v$, the first edge forces $z_0=u_1$, and the second edge forces $z_1=v_0$. The coordinate index set is $\{0,1\}$, so these two equalities give $z=w$ by coordinatewise equality. Lean checks the two coordinate cases separately.

## Lean statements

- `OMA.S_mo_97949.adj` defines adjacency by a three-letter witness with the two specified overlapping pairs.
- `OMA.S_mo_97949.main` states existence and uniqueness of the intermediate vertex for every alphabet type and every ordered pair of vertices. [Lean statement](statement.lean)
- `mo97949_adj_iff` proves that adjacency is equivalent to equality of the two overlapping coordinates.
- `OMA.solution` has the same statement as `OMA.S_mo_97949.main` and proves it using the overlap criterion. [Lean proof](proof.lean)
