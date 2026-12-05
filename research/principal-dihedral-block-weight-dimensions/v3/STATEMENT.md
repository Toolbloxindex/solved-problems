Let $k=\overline{\mathbb F}_2$, let $G$ be finite, and let $b_0$ be the principal block idempotent of $kG$. For a 2-subgroup $P$, write $\bar b_{0,P}$ for the image of $\operatorname{Br}_P(b_0)$ in $k[N_G(P)/P]$. Following Xin Huang and Hanxiao Li [Huang and Li, Conjecture 1.2](https://arxiv.org/abs/2611.05271v2), let $W(b_0)$ be the disjoint union, over $G$-conjugacy classes of $P$, of the isomorphism classes of projective simple modules of $k[N_G(P)/P]\bar b_{0,P}$.

**Theorem 1 (metacyclic Sylow).** Suppose a Sylow 2-subgroup $S$ has a cyclic normal subgroup with cyclic quotient. Then there is a bijection $f:\operatorname{IBr}(G,b_0)\to W(b_0)$ with $\dim_k f([V])\leq\dim_k V$ for every $[V]$. The sorted local dimensions are given by the following table; $2^m$ in the list column means **$m$ entries equal to 2**, not a degree $2^m$.

| Sylow type | Sorted local dimensions | Parameter |
|---|---|---|
| Nonabelian dihedral | $1,2^{3-c}$ | $c$ is the number of $G$-classes of involutions |
| Semidihedral of order at least 16 | $1,2^{4-c_2-c_4}$ | $c_i$ is the number of $G$-classes of elements of order exactly $i$ |
| Generalized quaternion of order at least 16 | $1,2^{3-d}$ | $d$ is the number of classes of involutions in $(G/O_{2'}(G))/Z(G/O_{2'}(G))$ |
| $Q_8$ or $C_{2^a}\times C_{2^a}$, $a\ge 1$ | $e$ entries equal to $1$ | $e=|N_G(S):S C_G(S)|\in\{1,3\}$ |
| Other metacyclic $S$ (including cyclic) | $1$ | — |

In the semidihedral row, $c_2,c_4\in\{1,2\}$. All the 2's come from the respective unique classes of Klein fours ($c_2=1$) and quaternion-eights ($c_4=1$). The Sylow class is the source of the 1.

**Corollary 2 (dihedral PSL₂; carried forward).** For every odd prime power $q\equiv\pm1\pmod8$, the principal block of $\operatorname{PSL}_2(q)$ has sorted global degrees $(1,(q-1)/2,(q-1)/2)$ and local dimensions $(1,2,2)$. The trivial module matches the Sylow weight; either assignment of the two nontrivial global modules to the two Klein-four weights works.

**Theorem 3 (wreathed Sylow).** Suppose $S\cong C_{2^n}\wr C_2$ with $n\ge2$, where the last factor swaps the two cyclic base factors. With $r=\dim_{\mathbb F_2}\operatorname{Hom}(G,C_2)$, the sorted local dimensions in $W(b_0)$ are **one 1 and $2-r$ copies of 2**. The Sylow class contributes the 1. The only possible additional classes are the base $A\cong C_{2^n}\times C_{2^n}$ and the central product $R\cong C_{2^n}*Q_8$ of the Sylow center with an embedded quaternion eight, identifying their central involutions. Each is a single Sylow-conjugacy type, and each contributes exactly one dimension 2 if $N_G(P)/(P C_G(P))\cong S_3$, and nothing otherwise. In particular $r\in\{0,1,2\}$ and there is a bijection $f:\operatorname{IBr}(G,b_0)\to W(b_0)$ with $\dim_k f([V])\le\dim_k V$ for every $[V]$. The $n=1$ case is the dihedral order-eight row of Theorem 1, not a part of the wreathed formula.
