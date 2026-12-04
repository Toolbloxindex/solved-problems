# A fixed host and repeated five-vertex branches refute period two in Node-Kayles

## Source and exact scope

Songsuwan’s Conjecture 2 predicts eventual period two when the same level-regular rooted branch is attached repeatedly at one vertex of a fixed host graph. A Node-Kayles move deletes a vertex and all its neighbors. The value of a position is the least nonnegative integer absent from its option values. The checked disproof uses a single host and one endpoint-rooted path of five vertices as the branch, with a new edge from its root to the host. [Songsuwan, Conjecture 2 (2025)](https://arxiv.org/html/2512.24221v2#S4).

**Counterexample.** For the host $G$ and vertex $u$ defined below, let $G_k$ be obtained by attaching $k$ disjoint copies of a five-vertex path at $u$ by one edge to an endpoint of each. Then for every integer $j\ge0$,
$$
g(G_{4j+5})=8,\qquad g(G_{4j+7})=9.
$$
In particular there is no onset $N$ after which $g(G_{k+2})=g(G_k)$ for every $k\ge N$.

## Proof outline

The complete argument and the literal move checks are in the checked Lean proof.

### The host

Write $P_r,C_r$ for the path and cycle on $r$ vertices, $\sqcup$ for disjoint union, and $\vee$ for complete join, meaning that all cross edges are added. Write $D_{r,m}$ for the graph on $0,\ldots,r-1$ with an edge between $i>j$ exactly when bit $i(i-1)/2+j$ of $m$ is set. Define $U=D_{6,2353}\vee P_1$ and $E=D_{6,1110}\vee P_1$. Use the following seven modules, marking vertex zero in the leftmost factor of each.

| Module | Graph | Option mask after its marked move and hub erasure |
|---|---|---:|
| 1 | $D_{5,20}$ | 7 |
| 2 | $((P_1\sqcup(D_{4,3}\sqcup P_3))\vee P_1)\sqcup C_{16}$ | 45 |
| 3 | $U\sqcup C_{18}$ | 71 |
| 4 | $((P_1\sqcup C_6)\vee D_{4,3})\sqcup C_{35}$ | 132 |
| 5 | $(D_{6,1174}\vee P_1)\sqcup(C_{35}\vee(C_{18}\vee C_{16}))$ | 227 |
| 6 | $U\sqcup(E\sqcup E)$ | 247 |
| 7 | $C_{78}\sqcup P_3$ | 1271 |

Join the seven modules completely to one another and add the hub $u$ adjacent to each unmarked vertex. Attach two leaves and three three-vertex paths to the hub. This is the $291$-vertex host, and it is connected since the modules are joined, the hub has a neighbor, and the extra paths and leaves attach to it. The repeated branch has one vertex at each level, hence is level-regular.

### The checked move equations

There are eight core states: the original core with its hub, and one successor for playing each marked vertex, a move that leaves the hub. Let $F_h(x,c,z)$ be the value in state $h$ with $x$ five-vertex paths, $c$ three-vertex paths and a positive number of leaves of parity $z$. The proof establishes that positive leaf counts of the same parity can be interchanged and that with a positive leaf a two-vertex attached path toggles the value by bitwise exclusive-or with one.

Use $\oplus$ for bitwise exclusive-or and put $d=3(x\bmod2)\oplus2(c\bmod2)\oplus z$. Let $Q_h$ be the set encoded by the mask in the table for each successor, with bit $j$ indicating membership of value $j$, and let $Q_0=\{0,1,2,3\}$. The latter gives the residual core values from moving at a hub neighbor in the original core. When the hub is erased before any other core move, the core values $e_h$, in order $h=0,\ldots,7$, are $(4,3,1,3,0,2,3,3)$. Lean checks these menus by closed-neighborhood deletion, decomposition of disjoint unions by exclusive-or, and the recursions for paths and cycles. Moving at the hub leaves a complete graph on the seven marks in the original core and leaves empty core in each successor.

The option values include $Q_h\oplus d$, $(c\bmod2)\oplus\mathbf 1_{h=0}$, $e_h\oplus d\oplus 1$, and, when $c>0$, $e_h\oplus d\oplus3$. In the original core the options also include each $F_i(x,c,z)$ for $1\le i\le7$. Number positions within an attached path outward from the hub. Its first position deletes the hub. For a five-vertex path it replaces $P_5$ by $P_3$, changing $d$ by $3\oplus2=1$ and repeating the leaf option. For a three-vertex path it replaces $P_3$ by $P_1$, changing $d$ by $2\oplus1=3$. With $x>0$, positions two and three on a five-vertex path give $F_h(x-1,c,t)\oplus1$ for $t=0,1$. Position four repeats one of these values, and position five gives $F_h(x-1,c+1,z)$. With $c>0$, positions two and three on a three-vertex path give $F_h(x,c-1,t)$ for $t=0,1$. The literal move proof checks these lists by tracking the remaining attached pieces and detached paths. Taking the least missing value determines the solution: the path moves decrease $2x+c$, and the only moves within the same counts go from the original core to a successor.

### The finite check and its extension

For a nonnegative $v$ and cutoff $b$, leave $v$ unchanged below $b$ and otherwise send it to $b+((v-b)\bmod4)$. The table profile uses cutoff three on $\min(x,c)$ and on the absolute difference $|x-c|$, retaining the sign of the latter. To check the move equations on every input, the proof first transports each equation to a window using cutoff four on the minimum and five on the absolute difference. In this more detailed window all zero tests and parities agree, and the moves' changes of at most one in each count, followed by the table reduction, give the same reduced children. Large gaps stay above the table cutoff after these moves. The window has minimum $0,\ldots,7$ and signed gap $-8,\ldots,8$. Lean checked all $8\cdot8\cdot17\cdot2=2176$ equations by computing the option list, checking that the proposed value is absent, and checking that every smaller number is present. The uniqueness argument then identifies the table profile with the literal graph values.

For $c=3$ and even positive leaf count, Lean checks the entries at $(x,c)=(5,3),(9,3),(7,3)$ as $8,8,9$. These are the representatives for $x=5$, for $x=4j+5$ with $j\ge1$, and for $x=4j+7$ respectively. For any proposed onset $N$ take $j=N$. The counts $4j+5$ and $4j+7$ are two apart and both past that onset, yet their values differ.

## Lean statements

`KaylesRays.PeriodFourGraph.CounterexampleValues` states the two infinite value families for the graph defined with `hostEdge` and `board`. `KaylesRays.PeriodFourGraph.counterexample_values` proves the families and `KaylesRays.PeriodFourGraph.songsuwan_conjecture_2_false` excludes eventual period two. [Literal graph and statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.6.0/results/songsuwan-node-kayles-counterexample/PeriodFourTarget.lean) · [Final proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.6.0/results/songsuwan-node-kayles-counterexample/PeriodFourProof.lean) · [Supporting checked modules](https://github.com/Toolbloxindex/solved-problems/tree/v1.6.0/results/songsuwan-node-kayles-counterexample/).
