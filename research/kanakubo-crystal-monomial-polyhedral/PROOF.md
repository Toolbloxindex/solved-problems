# A computer-assisted proof of Kanakubo’s crystal cone equality for all adapted sequences in finite simple type

## Introduction

The Kashiwara embedding gives integral coordinates for the crystal $B(\infty)$. Nakashima and Zelevinsky describe its image by linear inequalities obtained from piecewise-linear operators. Kanakubo's Conjecture 4.1 asks whether tropicalizing fundamental monomial crystals of the Langlands dual gives the same inequalities in the sense of defining the same lattice points. Kanakubo proved the equality in classical finite type, rank two and nonexceptional affine type. Hoshino previously gave exceptional finite polyhedral realizations for selected words. The result below compares the two realizations for every adapted sequence in each exceptional finite type. [Nakashima–Zelevinsky, Theorem 3.1](https://arxiv.org/abs/q-alg/9703045) · [Kanakubo, Conjecture 4.1 and Theorem 4.3](https://alco.centre-mersenne.org/item/10.5802/alco.518.pdf) · [Hoshino, §§3.4–3.7](https://arxiv.org/abs/math/0507056)

**Theorem 1.** Let $\mathfrak g$ be finite-dimensional simple of type $F_4,E_6,E_7$ or $E_8$, and let $\iota$ be any adapted sequence in the sense of Kanakubo's Definition 2.6. For the crystal embedding of his Theorem 2.3 and the fundamental monomial components of $\mathfrak g^L$ from Theorem 3.1(ii),
$$
\operatorname{Im}\Psi_\iota
=\Big\{ a\in\mathbb Z^\infty:\quad
      \varphi(a)\ge 0
      \text{ for every }\varphi\in
      \bigcup_{s\ge 1,\ k\in I}\operatorname{Trop}(\mathcal M_{s,k,\iota})
  \Big\}.
$$
Together with Kanakubo's Theorem 4.3, this gives the equality for every finite-dimensional simple $\mathfrak g$.

For $F_4,E_6,E_7$ we verify that the positive-action orbits are closed under the negative actions. In $E_8$ a reflection interchanges positive and negative actions, which lets the search certify the largest orbit from its lower half. Both arguments use coordinate translations along the Dynkin tree to cover arbitrary adapted sequences.

## 1. Operators and coordinate translations

Write $A=(a_{ij})$ for the Cartan matrix of $\mathfrak g$, with $a_{ij}=\langle h_i,\alpha_j\rangle$. Index the coordinates by the occurrence number $s\ge1$ and the color $i\in I$. When adjacent colors $i,j$ are read starting at $i_1$, write $p_{j,i}=0$ if $i$ occurs first and $p_{j,i}=1$ if $j$ occurs first. By adaptedness these two colors alternate in their subword, and $p_{j,i}+p_{i,j}=1$. Set
$$
\beta_{s,i}=x_{s,i}+x_{s+1,i}
            +\sum_{j:a_{ij}<0}a_{ij}x_{s+p_{j,i},j},
\qquad \beta_{0,i}=0.
$$
This is Kanakubo's (7) and (17). Its scaling and unit actions at $(s,i)$ are
$$
S_{s,i}\varphi=\begin{cases}
\varphi-c\beta_{s,i}&c>0,\\
\varphi-c\beta_{s-1,i}&c<0,\\
\varphi&c=0,
\end{cases}
\qquad
S'_{s,i}\varphi=\begin{cases}
\varphi-\beta_{s,i}&c>0,\\
\varphi+\beta_{s-1,i}&c<0,\\
\varphi&c=0,
\end{cases}
$$
where $c$ is the coefficient of $x_{s,i}$. All forms used here have finite support. Adjacent-pair orders are sufficient to specify both operators in these coordinates.

The transpose Cartan datum of $\mathfrak g^L$ makes the monomial root factor in (19) tropicalize to $\beta_{s,i}$ for $\mathfrak g$. The crystal lowering operator of color $i$ takes the first occurrence number where the prefix sum of exponents of that color reaches its positive maximum and subtracts the corresponding $\beta$. A strictly positive maximum is first reached by a positive coefficient, so each monomial form lies in the positive-action orbit of its seed. A positive unit action starting from $x_{u,k}$ preserves support in layers at least $u$ and nonnegativity in layer $u$. Its only subtraction in its own layer is at the chosen positive coefficient, and contributions to other colors there are nonnegative. It follows that every monomial form also has these two properties. [Kanakubo, §§2.4–2.7, Theorem 3.1 and Lemma 3.2(1)](https://alco.centre-mersenne.org/item/10.5802/alco.518.pdf)

Given two edge orders $p$ and $q$ of a tree, consider temporarily the double indices on all layers in $\mathbb Z$ and use the same formula for $\beta$ at every layer. For adjacent $i,j$ solve
$$
d_j-d_i=q_{j,i}-p_{j,i}.
\tag{1}
$$
The antisymmetric differences determine the $d_i$ on the tree once one value is fixed. The substitution $x_{t,i}\mapsto x_{t+d_i,i}$ carries $\beta^p_{t,i}$ to $\beta^q_{t+d_i,i}$ and preserves coefficients at corresponding coordinates. In particular it conjugates both types of unit action on the two-sided index sets. Positive reachability starting at a valid seed of occurrence number $u$ stays in layers at least $u$, even in the two-sided version. Any negative move from a form in this positive orbit has index strictly above layer $u$, by nonnegativity in layer $u$. It therefore uses a genuine predecessor on the one-sided index set.

## 2. Finite orbits in $F_4,E_6,E_7$

For each of these matrices take the periodic sequence whose occurrences in a period are $1,2,\ldots,n$ in the order starting from $i_1$. Generate the positive unit orbit of each $x_{1,k}$ by repeatedly adding every child $\varphi-\beta_{s,i}$ with strictly positive coefficient at $(s,i)$. The complete integer searches below check that every action at a negative coefficient stays in the corresponding positive orbit.

| Type | Sizes in node order | Negative actions checked |
| --- | --- | ---: |
| $F_4$ | $26,273,1274,52$ | 3,915 |
| $E_6$ | $27,78,351,2925,351,27$ | 10,550 |
| $E_7$ | $133,912,8645,365750,27664,1539,56$ | 1,748,314 |

To transfer a certificate to an arbitrary adapted sequence and seed $x_{s,k}$, set $d_k=s-1$ in (1). On two-sided indices the positive orbits correspond, and each consists entirely of forms supported on its own one-sided indices by positive reachability. Their relevant negative actions agree with the two-sided actions as well. Hence every negative action stays in the positive orbit in the target sequence. Zero coefficients cause identity actions. This proves (21) for all $s,k,\iota$ in each of the three types. Kanakubo's Theorem 4.2 gives Theorem 1 in these types. [Kanakubo, (21) and Theorem 4.2](https://alco.centre-mersenne.org/item/10.5802/alco.518.pdf)

## 3. A reflection for rooted orders in $E_8$

For each seed color $k$, orient the $E_8$ tree away from $k$ and read each period in a parent-before-child order. Denote the tree distance from $k$ to $i$ by $d_i$ and put $N_i=17-d_i$. On the two-sided index set define the linear involution
$$
R x_{s,i}=-x_{N_i-s,i}.
$$
For an edge from parent $i$ to child $j$ the rooted order has $p_{j,i}=0$ and $N_j=N_i-1$. The reverse ordered pair has $p_{i,j}=1$. Thus for either order of adjacent $i,j$,
$$
N_j-N_i=2p_{j,i}-1,\qquad
R\beta_{s,i}=-\beta_{N_i-s-1,i}.
\tag{2}
$$
In the second equation we temporarily use the two-sided version of $\beta$ from §1. Therefore reflection interchanges positive and negative unit actions at the reflected coefficient.

**Lemma 2.** Fix the rooted order at $k$. Let $P_h$ be the set generated from $x_{1,k}$ by exactly $h$ positive unit actions. Suppose a nonnegative integer $H$ satisfies the following computational checks.

1. For $1\le h\le H$, every negative action on a form in $P_h$ lands in $P_{h-1}$. There are no negative coefficients at a first occurrence in the checked layers.
2. Every form in $P_0\cup\cdots\cup P_H$ reflects to a form in the one-sided index set, with no negative coefficient at a first occurrence in the reflected form.
3. $R(P_H)=P_H$.
4. The monomial $\operatorname{DeTrop}(-x_{16,k})$ belongs to $\mathcal M_{1,k,\iota}$.

Then condition (21) holds for the seed $x_{1,k}$.

**Proof.** In the single-index order each $\beta_r$ has largest index $r(+)$ and coefficient 1 there. These largest indices are distinct. Hence the $\beta_r$ are linearly independent. In a positive action history,
$$
\varphi=x_{1,k}-\sum_r n_r\beta_r,\qquad n_r\ge0,
$$
and $h=\sum_r n_r$ is determined by $\varphi$. Subtracting a $\beta_r$ increases $h$ by one. Adding a $\beta_r$ decreases $h$ by one whenever the target is another positive descendant. This justifies generation and negative-action checking by adjacent height layers without a global visited set.

Every form in the checked layers is a tropicalized fundamental monomial. To see this, take a form of positive height and choose the largest $r(+)$ among the terms with $n_r>0$. This index is strictly later than the seed, since all positive moves and their affected coordinates are at or after the seed in the single-index order. The coefficient there is negative and all later coefficients are zero. The canonical monomial raising operator for that color is therefore defined by Lemma 3.2(3). By Lemma 3.2(2), its tropicalization is a negative unit action. Check 1 puts the result in $P_{h-1}$. Induction from the highest monomial now gives membership in $\mathcal M_{1,k,\iota}$ by reversing that raising step. [Kanakubo, Lemma 3.2 and proof of Theorem 4.2](https://alco.centre-mersenne.org/item/10.5802/alco.518.pdf)

Reflection interchanges the canonical monomial lowering and raising operators as well. If the exponent sequence in color $i$ is $u_a$ with sum $U$, the reflected prefix sum through $s$ is
$$
-\sum_{a\ge N_i-s}u_a=\sum_{a\le N_i-s-1}u_a-U.
$$
This takes the first maximum to the last and exchanges the positivity conditions for lowering and raising. Equation (2) transports the monomial root factors. Since $Rx_{1,k}=-x_{16,k}$ and check 4 holds, reflection of any monomial path from the seed is a path in that same component with raising and lowering exchanged. Thus all reflected checked forms belong to $\operatorname{Trop}(\mathcal M_{1,k,\iota})$ and hence to the positive orbit.

Let $U=P_{\le H}\cup R(P_{\le H})$, with $P_{\le H}=\bigcup_{h=0}^H P_h$. On the unreflected layers negative actions stay in $P_{\le H}$ by check 1. Positive actions stay there below height $H$. A positive action on $P_H$ is the reflection of a negative action on its reflected form in $P_H$, by check 3, so its result is in $R(P_{H-1})$. At the reflected positions where a genuine predecessor is needed, checks 1 and 2 exclude a negative coefficient at the first occurrence. Thus (2) applies to every nonidentity action in these arguments. Reflecting gives closure on the remaining forms of $U$. The set $U$ is contained in the positive orbit, includes the seed, and is closed under every $S'_{s,i}$. This proves (21) for that seed. $\square$

## 4. Complete finite-type deduction

For each $E_8$ color $k$, it suffices to check (21) at $x_{1,k}$ in the order rooted at $k$. The direct frontier search generates every layer through termination and checks membership of each negative image in the preceding layer. A reflected replay needs just the lower half. The central-node replay generates the canonical monomial component and checks the signed moves using commuting colors, as detailed in the appendix. A separate single-index monomial replay verifies the lowest monomial for reflection.

| Node $k$ | Size of reference orbit | Verification |
| ---: | ---: | --- |
| 1 | 3,875 | Direct |
| 2 | 147,250 | Direct |
| 3 | 6,696,000 | Direct |
| 4 | 6,899,079,264 | Reflection and commuting colors |
| 5 | 146,325,270 | Direct |
| 6 | 2,450,240 | Direct |
| 7 | 30,380 | Direct |
| 8 | 248 | Direct |

For an arbitrary adapted sequence of $E_8$ and any seed $x_{s,k}$, translate from that seed color's rooted order using (1) with $d_k=s-1$. The positive-orbit and negative-action transport in §2 applies with that reference order. Thus the verified reference assertions establish (21) everywhere in $E_8$. Kanakubo's Theorem 4.2 then gives Theorem 1, just as in the other exceptional types. [Kanakubo, (21) and Theorem 4.2](https://alco.centre-mersenne.org/item/10.5802/alco.518.pdf)


## Verification

The full reference orbits were verified by exact computation and rerun in an independent AI review. A separate implementation checked all eight E₈ height distributions, the translation and reflection identities, small orbits and bounded samples of the large closures. Human specialist review and Lean kernel verification remain outstanding. The paper’s appendix gives commands and exact coverage. [Replay instructions](REPLAY.md)

## Credits and license

Yuki Kanakubo posed Conjecture 4.1 and gave the closure criterion. Kashiwara’s monomial shifts and reversal and Nakajima’s exceptional data supply prior work used in the verification. OpenAI Codex assisted with the proof, code, prose and independent review. The author takes responsibility for the content as published. Text and PDF are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code is [Apache-2.0](LICENSE-APACHE-2.0.txt).
