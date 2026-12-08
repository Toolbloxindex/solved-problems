# Monomial inequalities for Kashiwara embeddings in symmetrizable type

Langlands-dual fundamental monomial inequalities describe the Kashiwara embedding image for every symmetrizable type and adapted sequence.

## Result

For each symmetrizable Kac–Moody algebra $\mathfrak g$ and each adapted sequence $\iota$, the Kashiwara embedding image $\Psi_\iota(B(\infty))$ consists exactly of the finitely supported integer sequences that satisfy every inequality obtained by tropicalizing the fundamental monomial components $\mathcal M_{s,k,\iota}$ of $\mathfrak g^L$, for all $s\ge1$ and simple colors $k$. Tropicalization sends each monomial variable to its coordinate form and products to sums.

## Source and scope

This gives the full equality in Yuki Kanakubo’s Conjecture 4.1. Kanakubo established classical finite type, rank two and the listed nonexceptional affine types. The first version of this work completed finite simple type. The current proof also covers exceptional affine and indefinite type, with the original adaptedness condition. [Kanakubo, Conjecture 4.1 and Theorem 4.3](https://doi.org/10.5802/alco.518) · [First version, Theorem 1 and Corollary 2](https://doi.org/10.5281/zenodo.24981059)

## Proof

Kanakubo reduces the conjecture to closure of each fundamental monomial component under signed unit actions. For symmetric Cartan matrices, occurrences of the simple roots form a directed quiver. The sum of the paired two-arrow paths from one occurrence of a color to the next is set to zero. A quotient of the resulting path representation determines a form through its dimension vector. A positive coefficient guarantees room to increase one quotient dimension. A negative coefficient guarantees a line killed by all arrows out of the preceding occurrence, so that one dimension can be removed. Every signed action therefore stays among forms from quotients. Canonical raising reduces the total dimension until it reaches the seed.

For a symmetrizable Cartan matrix, replace each color by a block indexed by its symmetrizer entry. Match the edges between blocks to make a symmetric matrix, then sum coefficients in each block. A nonzero sum always has a summand of the same sign. The corresponding unit action in the symmetric system projects to the required action in the original system.

## Verification

Exact Python checks compare finite mesh quotients with the two lowering orbits and test the coefficient-sum map. The written proof applies at every height. The written proof has independent AI review. Human specialist review and Lean kernel verification remain outstanding.

## References

- Yuki Kanakubo, *A conjecture on monomial realizations and polyhedral realizations for crystal bases*, Conjecture 4.1 and Theorems 4.2–4.3. [Algebraic Combinatorics](https://doi.org/10.5802/alco.518)
- Bernhard Keller and Sarah Scherotzke, *Graded quiver varieties and derived categories*, §2. [Journal für die reine und angewandte Mathematik](https://doi.org/10.1515/crelle-2013-0124)
- Joel Kamnitzer, Peter Tingley, Ben Webster, Alex Weekes and Oded Yacobi, *Highest weights for truncated shifted Yangians and product monomial crystals*, Lemma 7.9. [Journal of Combinatorial Algebra](https://doi.org/10.4171/JCA/32)

## Credits and license

Yuki Kanakubo posed the conjecture. OpenAI Codex developed the proof, searched the literature and implemented the bounded checks. [Text CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Replay code Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0)

### Unit actions and a criterion for the orbit

Write $A=(a_{ij})$ with $a_{ij}=\langle h_i,\alpha_j\rangle$. Read $\iota=(\ldots,i_2,i_1)$ from $i_1$. Each color recurs infinitely often, consecutive colors differ, and the subword on each pair of adjacent colors alternates. A position $r$ corresponds to an occurrence $u=(t,i)$ of color $i$. Use $u^+$ and $u^-$ for the next and previous occurrences of the same color. There is no $u^-$ at the first occurrence. For $a_{ij}<0$, put $p_{j,i}=0$ if $i$ occurs first in the two-color subword, and $p_{j,i}=1$ otherwise. Then
\[
 \beta_u^A=x_{t,i}+x_{t+1,i}+\sum_{j\, :\, a_{ij}<0}a_{ij}x_{t+p_{j,i},j}.
 \tag{1}
\]
At $u$ a positive unit action subtracts $\beta_u^A$ if the coefficient of $x_u$ is positive. A negative unit action adds $\beta_{u^-}^A$ if the coefficient of $x_u$ is negative and $u^-$ exists. In the remaining cases the action is the identity. The column of $A^{\mathsf T}$ in the monomial root factor is the row of $A$ in (1). Thus the root factor in the dual monomial model tropicalizes to $\beta_u^A$. Write $U^+(b)$ and $U(b)$ for the positive and signed unit-action orbits of a seed $x_b=x_{s,k}$. Equation (21) is $U^+(b)=U(b)$ for every seed. [Kanakubo, (7), (12), (17), (19) and (21)](https://doi.org/10.5802/alco.518)

**Lemma 3.** Suppose a set $W$ of forms contains $x_b$, is closed under the signed actions, and every element has nonnegative coefficients at layer $s$ and an expression
\[
 f=x_b-\sum_{u=(t,i),\ t\ge s}n_u\beta_u^A,
 \qquad n_u\in\mathbb Z_{\ge0},\qquad \sum_u n_u<\infty.
 \tag{2}
\]
Then $W=U(b)=U^+(b)=\operatorname{Trop}(\mathcal M_{s,k,\iota})$.

**Proof.** Each term of $\beta_u^A$ other than $x_{u^+}$ has smaller single index than $u^+$. The indices $u^+$ are distinct, so the root factors are linearly independent. If the count sum in (2) is positive, take the largest single index $u^+$ among endpoints of factors with $n_u>0$. In its color $j$, the coefficient at $u^+$ is $-n_u$ and all later coefficients are zero. The seed has no effect on this assertion because any seed in color $j$ has occurrence number $s$, whereas $u^+$ has occurrence number at least $s+1$.

By Kanakubo’s Lemma 3.2(3), the canonical raising operation $\widetilde e_j$ exists. By Lemma 3.2(2), it acts as the negative unit action at an occurrence with negative coefficient. That occurrence is above layer $s$, since (2) gives zero below $s$ and $W$ has nonnegative coefficients at $s$. Thus the raised form belongs to $W$, and by independence its count sum is one smaller. Induction puts the raised form in $\operatorname{Trop}(\mathcal M_{s,k,\iota})$. The inverse canonical lowering operation recovers $f$. Every canonical lowering step is a positive unit action by Lemma 3.2(1), so $W\subseteq\operatorname{Trop}(\mathcal M_{s,k,\iota})\subseteq U^+(b)$. Signed closure gives $U(b)\subseteq W$. This is the induction of Kanakubo’s §5 with (2) in place of positive reachability. [Kanakubo, Lemma 3.2 and §5](https://doi.org/10.5802/alco.518) $\square$

### Quotients of a path representation in symmetric type

Assume $A$ is symmetric. The quiver has the occurrences as vertices. For each adjacent pair of colors $i,j$, draw $-a_{ij}$ parallel arrows between every consecutive pair in their alternating subword, directed towards the larger single index. Label the parallel arrows consistently along that subword. Every arrow into $v$ pairs with the arrow of the same label from $v^-$ into its source if $v^-$ exists. This pairing also lists all arrows out of $v^-$. This is the one-sided repetition quiver determined by the orders of the adjacent pairs. For each $v$ with previous occurrence $p=v^-$, impose the relation
\[
  \sum_{\gamma:z\to v}\gamma\gamma^*=0,
  \qquad \gamma^*:p\to z\text{ paired with }\gamma.
  \tag{3}
\]
There is no relation ending at a first occurrence. The arrows go forward in the given word, and their occurrence numbers are nondecreasing. These statements use alternation on each adjacent pair and hold for nonperiodic words as well. The mesh relations are standard in repetition quivers. We give the needed path-space calculation explicitly. [Keller and Scherotzke, §2](https://arxiv.org/abs/1303.2318)

Fix the seed occurrence $b=(s,k)$. Over a field, let $P_v$ be the span of paths from $b$ to $v$ modulo the subspace generated by (3) with paths concatenated on either side. Appending arrows gives the maps of a representation $P$. Each $P_v$ is finite-dimensional, because paths to $v$ use only finitely many indices and arrows. Let $w_v=1$ for $v=b$ and $0$ otherwise. For any representation $D$ satisfying (3), write
\[
 M_D(v)=\bigoplus_{\gamma:z\to v}D_z,\qquad
 D_{p}\xrightarrow{L_D}M_D(v)\xrightarrow{R_D}D_v,
 \tag{4}
\]
where $L_D$ collects the maps for $\gamma^*$ and $R_D$ sums the maps for $\gamma$. At a first occurrence set $D_p=0$. Equation (3) gives $R_DL_D=0$.

For $P$ this complex is exact at $M_P(v)$, and $\dim\operatorname{coker}R_P=w_v$. To see this, before imposing relations every nontrivial path into $v$ has a unique last arrow. Relations with a nonempty path following a mesh relation vanish already in a summand of $M_P(v)$, after removing that last arrow. The remaining relations are the mesh ending at $v$ preceded by paths from $b$ to $p$, and these are exactly $\operatorname{im}L_P$ in the last-arrow decomposition. None of the relations changes the length-zero path. It follows also that, for every quotient $V$ of $P$, $\dim\operatorname{coker}R_V\le w_v$.

**Proposition 4.** For symmetric $A$, $\operatorname{Trop}(\mathcal M_{s,k,\iota})$ is the set of forms $f_V=x_b-\sum_u (\dim V_u)\beta_u^A$ as $V$ ranges over the quotients of $P$ of finite total dimension. This set is closed under the signed unit actions.

**Proof.** Write $V=P/K$ and $n_v=\dim V_v$. The coefficient $c_v$ of $x_v$ in $f_V$ is
\[
 c_v=w_v+\dim M_V(v)-n_p-n_v,
 \tag{5}
\]
where $n_p=0$ if $p$ does not exist. Indeed the outgoing arrows from an occurrence account for its negative neighbor terms in (1). Thus arrows into $v$ account for the contributions of all neighbors in (5).

For a positive action, exactness for $P$ gives
\[
 w_v+\dim M_P(v)-\dim P_p-\dim P_v=-\dim\ker L_P.
\]
Subtract the dimensions of $K$ using $V=P/K$. Since $L_K$ is the restriction of $L_P$, $\dim\ker L_K\le\dim\ker L_P$. We obtain
\[
 \begin{aligned}
 c_v&=\dim K_v-\dim M_K(v)+\dim K_p-\dim\ker L_P\\
    &\le \dim K_v-\dim M_K(v)+\operatorname{rank}L_K\\
    &\le \dim(K_v/\operatorname{im}R_K).
 \end{aligned}
 \tag{6}
\]
The last inequality uses $R_KL_K=0$. If $c_v>0$, replace $K_v$ by a hyperplane containing the images of all incoming arrows of $K$, leaving all other spaces of $K$ unchanged. The result is a subrepresentation of $P$. Its quotient has dimension $n_v+1$ at $v$ and the same dimensions elsewhere. This realizes $f_V-\beta_v^A$.

For a negative action, $\dim\operatorname{coker}R_V\le w_v$ and $R_VL_V=0$ give
\[
 \dim\ker L_V
 \ge n_p-\dim M_V(v)+\operatorname{rank}R_V
 \ge n_p-\dim M_V(v)+n_v-w_v=-c_v.
 \tag{7}
\]
If $c_v<0$, choose a line in $\ker L_V$ at $p$. Every outgoing arrow from $p$ kills that line, so the line supported only at $p$ is a subrepresentation of $V$. Quotienting by it realizes $f_V+\beta_p^A$. Equation (7) also gives $c_v\ge0$ when $p$ is absent or $n_p=0$.

The zero quotient gives the seed. Paths starting in layer $s$ stay in layers at least $s$, so $n_p=0$ for every $v$ in layer $s$. Equations (5)–(7) show the boundary condition of Lemma 3, and finite total dimension gives (2). The lemma proves the assertion. $\square$

### Passage to a symmetrizable matrix

Let $A$ have a positive integral symmetrizer $(d_i)_{i\in I}$, so $d_i a_{ij}=d_j a_{ji}$. Replace color $i$ by a block $C_i$ of $d_i$ colors. For distinct $i,j$, attach $-a_{ij}$ stubs to each color of $C_i$ and $-a_{ji}$ to each color of $C_j$. The two stub sets have equal cardinality. Match them arbitrarily, allowing parallel edges. Use no edges within a block. This gives a symmetric generalized Cartan matrix $\widehat A$ with diagonal $2$ and off-diagonal entries minus the edge multiplicities. This construction needs only constant row sums across blocks. A folding construction in terms of diagram automorphisms appears in Chapter 5, Exercise 5 of the lectures of Borcherds, Haiman, Reshetikhin, Serganova and Johnson-Freyd. [Lectures in Lie Groups and Quantum Groups, p. 92](https://math.berkeley.edu/~serganov/261/part1.pdf#page=102)

Replace each occurrence in $\iota$ by its block in a fixed order. The new sequence is adapted for $\widehat A$. All adjacent colors lie in different blocks, and their two-color subword has the alternating order of the original blocks. Consecutive colors are distinct both within a block and across an original consecutive pair. Let $F$ send $\widehat x_{t,h}$ to $x_{t,i}$ for $h\in C_i$. For every $t,h$ with $h\in C_i$,
\[
 F(\widehat\beta_{t,h})=\beta^A_{t,i}.
 \tag{8}
\]
The offsets agree across a pair of blocks, and the multiplicities of the edges from $h$ to the colors in $C_j$ sum to $-a_{ij}$.

For a seed $x_{s,k}$ choose any $h\in C_k$. Let $W$ be the image under $F$ of the symmetric positive orbit of $\widehat x_{s,h}$. Proposition 4 and (8) give (2) and the layer-$s$ boundary condition for its image. For a nonzero acting coefficient of a projected form, one of the coefficients above it has the same sign, since they sum to it. Apply the corresponding signed action at that occurrence upstairs. It stays in the symmetric orbit, and (8) shows that its image is the desired form. At a first occurrence the negative action is the identity. Thus $W$ is signed-closed and contains the seed. Lemma 3 gives $U(b)=U^+(b)$ for $A$. This coefficient-sum argument also shows that the projected symmetric fundamental monomial component is exactly the folded fundamental monomial component, as a set of forms.

This proves (21) for every seed. Kanakubo’s Theorem 4.2 gives Theorem 1. Corollary 2 follows by restriction. The rank-one case has no adapted sequence under (5). [Kanakubo, (5), (21) and Theorem 4.2](https://doi.org/10.5802/alco.518)
