# An outgoing boundary bound for finite balanced strongly connected directed multigraphs on the vertices of finite connected simple graphs with decidable vertex equality and adjacency, with arrows along simple edges

## Source and exact scope

H A Helfgott’s problem starts with the outside vertex boundary of a connected set in an undirected graph. It then places a strongly connected directed multigraph on the same vertices, with each arrow following an edge of the undirected graph, and considers the boundary of arrows leaving a set. The problem offers equality of in-degree and out-degree as an optional assumption. The supplied excerpt ends partway through the directed question. [MathOverflow problem](https://mathoverflow.net/questions/408944)

The Lean statement comes from upstream repository commit `e4e9863cb11c7d92bd5dc51db23b154376b5e5a8` (statement credited to @marcusbuffett).

This supporting result assumes balance at every vertex. When the underlying simple graph has vertices with at least three neighbors, some set inducing a connected subgraph sends out at least as many arrows as the mean out-degree of those vertices. If there are no such vertices, a connected singleton satisfies the product inequality, which reduces to $0\le 0$. The conclusion requires connectedness in the underlying simple graph. Parallel arrows count separately.

**Theorem.** Let $V$ and $E$ be finite types, with decidable equality on $V$. Let $G$ be a connected simple graph on $V$ with decidable adjacency. Let $\operatorname{src},\operatorname{dst}\colon E\to V$ be maps such that for every $e\in E$, its source and destination are adjacent in $G$. Assume that for every ordered pair $v,w\in V$ there is a directed walk of arrows from $v$ to $w$, allowing walks of length zero. Assume also that for every $v\in V$ the number $d^+(v)$ of arrows with source $v$ equals the number $d^-(v)$ of arrows with destination $v$.

Let $H=\{v\in V\mid \deg_G(v)\ge 3\}$ and let $N=\sum_{v\in H}(d^+(v)+d^-(v))$. Thus each arrow contributes to $N$ once for each endpoint in $H$. There is a set $S\subseteq V$ that induces a connected graph $G[S]$ and satisfies

$$
N\le 2|H|\,|\{e\in E\mid \operatorname{src}(e)\in S,\ \operatorname{dst}(e)\notin S\}|.
$$

## Proof

For any vertex $v$, the graph induced on $\{v\}$ is connected because its only vertex reaches itself by a walk of length zero. Write $b(S)$ for the number of arrows leaving $S$. An arrow with source $v$ has destination different from $v$, since the arrow follows an edge of the loopless graph $G$. Sending each arrow with source $v$ to the same arrow in the outgoing boundary of $\{v\}$ gives an injection and proves $d^+(v)\le b(\{v\})$.

Suppose first that $H$ is nonempty. Choose $v\in H$ maximizing $d^+$ on the finite set $H$. For every $w\in H$, balance and maximality give

$$
d^+(w)+d^-(w)=2d^+(w)\le 2d^+(v).
$$

Summing over $H$ gives

$$
N\le 2|H|d^+(v)\le 2|H|b(\{v\}).
$$

Thus $S=\{v\}$ has the required properties. Balance gives $N=2\sum_{w\in H}d^+(w)$, so dividing the bound by $2|H|$ gives the mean out-degree interpretation.

If $H$ is empty, the connectedness of $G$ supplies a vertex $v$, because the connectedness convention includes nonemptiness. Take $S=\{v\}$ again. The incidence sum and the factor $|H|$ are both zero, so the inequality holds.

## Lean statements

- `OMA.S_mo_408944.main` states the existence of an induced connected set with the incidence sum bounded by twice the size of $H$ times the outgoing boundary size. [Lean statement](statement.lean)
- `mo408944_connected_singleton` proves that every singleton induces a connected simple graph.
- `mo408944_out_degree_le_boundary` proves the outgoing boundary bound for a singleton by injecting the arrows with the given source into that boundary.
- `OMA.solution` proves the type of `OMA.S_mo_408944.main` using these two lemmas and the two cases for $H$. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/408944>) — H A Helfgott  
Formal statement — credited to @marcusbuffett
