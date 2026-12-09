# The exact two-body Pauli sector-length region of three-qubit states

## IntroductionThe two-body Pauli correlation matrices summarize what can be learned about a three-qubit state by measuring pairs of qubits. Their Frobenius norms are invariant under independent changes of basis on the three qubits. Wyderka and Gühne proved that the sum of the squares of the three norms is at most three. Shravan, Morelli, Gühne and Imai determined the region for pure states and asked whether its three signed norm bounds persist for arbitrary mixed states. The journal article numbers the question Conjecture 1. [Wyderka and Gühne, Proposition 2](https://arxiv.org/abs/1905.06928v3), [Shravan et al., Observation 1 and Conjecture 3](https://arxiv.org/abs/2309.09549v1).

**Theorem 1.** Let $X,Y,Z$ be the three standard Pauli matrices. For a positive semidefinite trace-one matrix $\rho$ on $(\mathbb C^2)^{\otimes 3}$, let $T_{AB},T_{BC},T_{CA}$ be its real $3\times3$ matrices of pair correlations. Thus the $ij$ entry of $T_{AB}$ is $\operatorname{Tr}(\rho(\sigma_i\otimes \sigma_j\otimes I))$ for $\sigma_i,\sigma_j\in\{X,Y,Z\}$, and the other matrices use the corresponding pairs. Set $a=\|T_{AB}\|_F,\ b=\|T_{BC}\|_F,\ c=\|T_{CA}\|_F$. Then
$$
 a+b-c\le\sqrt3,\qquad a+c-b\le\sqrt3,\qquad b+c-a\le\sqrt3 .
$$
Together with $a,b,c\ge0$ and $a^2+b^2+c^2\le3$, these conditions are necessary and sufficient for $(a,b,c)$ to be the triple of norms of a three-qubit density matrix.

We first derive the pure-state inequalities from the spectra of the one-qubit marginals. We then average a state with its spin reversal, which preserves all pair correlations and pairs the eigenvectors. Taking equal-weight averages of the leading pairs gives the mixed-state bound. Finally, pure states realize the spherical boundary, mixtures of two one-excitation states realize the planar facets, and mixing with the maximally mixed state fills the interior.

## Pure states

Write $r_A,r_B,r_C$ for the lengths of the three one-qubit Bloch vectors of a pure state and $s_A,s_B,s_C$ for the squared norms of the complementary pair correlations, so $s_A=\|T_{BC}\|_F^2$. The purity of the one-qubit marginal at $A$ is $(1+r_A^2)/2$. The purity of the complementary marginal is $(1+r_B^2+r_C^2+s_A)/4$, by orthogonality of Pauli strings. The two purities agree by Schmidt decomposition. Consequently
$$
 s_A=1+2r_A^2-r_B^2-r_C^2,\qquad s_A+s_B+s_C=3,
$$
with the first identity also holding cyclically.

The smaller eigenvalue of the marginal at $A$ is $\ell_A=(1-r_A)/2$. Choose local eigenbases with $|0\rangle$ corresponding to the larger eigenvalue at each site. The component of the pure state with $A=B=0$ is a vector on $C$ of squared norm at least $1-\ell_A-\ell_B$. Its outer product is a positive semidefinite summand of the marginal at $C$. Hence $1-\ell_C\ge1-\ell_A-\ell_B$, or
$$
 r_A+r_B-r_C\le1 .
$$
Permuting the sites gives the other two inequalities. These are the three-qubit marginal polygon inequalities. [Higuchi, Sudbery and Szulc, Eq. (3)](https://arxiv.org/abs/quant-ph/0209085v2).

We use the following elementary implication. Suppose $x,y,z\ge0$, $x^2+y^2+z^2=1$, and nonnegative $r_1,r_2,r_3$ satisfy
$$
 r_1^2-r_3^2=x^2-z^2,\qquad r_2^2-r_3^2=y^2-z^2,\qquad
 r_1+r_2-r_3\le1.
$$
Then $x+y-z\le1$. Otherwise $z<\min(x,y)$ since $x,y\le1$, and squaring $x+y-z>1$ yields $xy>z(x+y)$. Consider
$$
 g(u)=\sqrt{u^2+x^2-z^2}+\sqrt{u^2+y^2-z^2}-u,\qquad u\ge0 .
$$
Both radicands have positive constant terms. Thus $g'$ is strictly increasing, $g'(z)=z/x+z/y-1<0$, and $g'(u)$ tends to 1 as $u$ tends to infinity. The minimum occurs at $u_0>z$. Put $p=\sqrt{u_0^2+x^2-z^2}$ and $q=\sqrt{u_0^2+y^2-z^2}$. The equation $g'(u_0)=0$ gives $pq=u_0(p+q)$. Consequently $g(u_0)>0$ and
$$
 g(u_0)^2=p^2+q^2+u_0^2=1+3(u_0^2-z^2)>1.
$$
This contradicts $g(r_3)=r_1+r_2-r_3\le1$. Apply the implication with the square roots of $s_A/3,s_B/3,s_C/3$, using $(s_A-s_C)/3=r_A^2-r_C^2$ and its counterpart for $B$. Permuting the roles proves the three pure-state inequalities.

## Mixed states

Let $K$ be conjugation in the computational basis and $J=(iY)^{\otimes3}K$. For each Pauli string $P$ of weight $w$, where weight counts its nonidentity factors, $JPJ^{-1}=(-1)^w P$. This follows from the one-qubit identity $(iY)\overline{\sigma}(iY)^{-1}=-\sigma$ for $\sigma\in\{X,Y,Z\}$. Also $J^2=-I$. Replacing $\rho$ by $\tau=(\rho+J\rho J^{-1})/2$ preserves the two-body coordinates, since the expectation of a Hermitian observable is real. The state $\tau$ commutes with $J$. Each eigenspace therefore has an orthonormal basis of pairs $u,Ju$. Indeed $\langle u,Ju\rangle=0$ follows from antiunitarity and $J^2=-I$, and the orthogonal complement of such a pair in the eigenspace is $J$-invariant. Butterley, Sudbery and Szulc used this average to prove a compatibility inequality for two-qubit marginals. [Theorem 3.2 and Eqs. (3.4)–(3.8)](https://arxiv.org/pdf/quant-ph/0407227v3#page=14). This is the same spin reversal that preserves even-body correlations in the construction of states with vanishing odd-body correlations. [Schwemmer et al., “Constructing no-correlation states”](https://doi.org/10.1103/PhysRevLett.114.180501).

Define $Q_j=(|u_j\rangle\langle u_j|+|Ju_j\rangle\langle Ju_j|)/2$. Write $\tau=\sum_{j=1}^4 w_j Q_j$ with $w_1\ge w_2\ge w_3\ge w_4\ge0$ and $\sum_j w_j=1$, retaining zero eigenvalues when needed. Let $v_j\in\mathbb R^{27}$ list the two-body Pauli coordinates of $Q_j$, which equal those of the pure state $u_j$. As the odd Pauli coordinates of $Q_j$ vanish, its entire Pauli expansion is
$$
 Q_j=\frac18\left(I+\sum_{P:\,\operatorname{wt}(P)=2}(v_j)_P P\right).
$$
Pauli orthogonality and $\operatorname{Tr}(Q_iQ_j)=\delta_{ij}/2$ yield $v_i\cdot v_j=4\delta_{ij}-1$. Thus the vectors $m_k=(v_1+\cdots+v_k)/k$ satisfy $\|m_k\|^2=(4-k)/k$. The correlation vector $t$ of $\rho$ is a convex combination of these means, since
$$
 t=\sum_{k=1}^4 k(w_k-w_{k+1})m_k,\qquad w_5=0.
$$
In particular $\|t\|\le\sqrt3$.

For the bound that subtracts the $BC$ norm, choose a vector $d$ with three unit blocks. The $AB$ and $CA$ blocks point along the corresponding blocks of $t$ and the $BC$ block points opposite the $BC$ block of $v_1$. Choose an arbitrary unit direction whenever the block used to specify it is zero. Then $\|d\|=\sqrt3$ and
$$
 \|t_{AB}\|+\|t_{CA}\|-\|t_{BC}\|\le d\cdot t,\qquad
 d\cdot v_1\le\|(v_1)_{AB}\|+\|(v_1)_{CA}\|-\|(v_1)_{BC}\|\le\sqrt3.
$$
For $k\ge2$, the estimate $\|m_k\|\le1$ gives $d\cdot m_k\le\sqrt3$. Taking the convex combination proves the bound for $t$. Relabeling the parties proves the other two.

## Attaining the region

Suppose first that $(a,b,c)$ obeys all the conditions in Theorem 1 and $a^2+b^2+c^2=3$. Set $(r_A,r_B,r_C)=(b,c,a)/\sqrt3$ and $\ell_X=(1-r_X)/2$. The signed bounds ensure $\ell_X\le\ell_Y+\ell_Z$ for each permutation. Assign probabilities
$$
 p_{110}=(\ell_A+\ell_B-\ell_C)/2,\quad
 p_{101}=(\ell_A+\ell_C-\ell_B)/2,\quad
 p_{011}=(\ell_B+\ell_C-\ell_A)/2,\quad
 p_{000}=1-(\ell_A+\ell_B+\ell_C)/2 .
$$
They are nonnegative and total one. The pure state with their square roots as amplitudes on the four indicated basis vectors has diagonal one-qubit marginals and smaller eigenvalues $\ell_A,\ell_B,\ell_C$. The pure-state identities yield $s_X=3r_X^2$, as desired. [Higuchi, Sudbery and Szulc, three-qubit construction](https://arxiv.org/pdf/quant-ph/0209085v2#page=2).

For a planar facet label the two positive terms $x=a,\ y=b$ and the subtracted term $z=c$. Put $h=\sqrt3$, so $x+y=h+z$. At fixed $z\ge0$, the ball cuts this line in a closed interval with both endpoints on the sphere. Every point on the interval satisfies $x,y\ge z$: for example $x=h+z-y\ge z$ since $y\le h$. Since $x,y\le h$, the two other signed inequalities also hold. At a spherical endpoint, squaring $x+y-z=h$ gives $z=xy/(x+y)$, hence $x^2+xy+y^2=h(x+y)$. Use the normalized vector proportional to
$$
 x|100\rangle+(x+y)|010\rangle+y|001\rangle .
$$
The three Pauli correlation matrices in the order $AB,BC,CA$ are
$$
 \frac{2x(x+y)}{N}\operatorname{diag}(1,1,-1),\qquad
 \frac{2y(x+y)}{N}\operatorname{diag}(1,1,-1),\qquad
 \frac{2xy}{N}\operatorname{diag}(1,1,1),
 \quad N=2(x^2+xy+y^2).
$$
Their norms are $x,y,z$. The tensor directions are fixed across the two endpoints, so a mixture of the endpoint states has the norms of the corresponding convex combination. This implements the one-excitation construction used by Shravan et al. on the boundary. [Shravan et al., Eqs. (3a) and (10a)](https://arxiv.org/abs/2309.09549v1).

A nonzero point in the region lies on a ray from the origin whose last point in the region meets the sphere or a planar facet, since the coordinate signs are unchanged under positive scaling. Mixing a state for that last point with $I/8$ scales every pair correlation by the same factor. The origin is obtained from $I/8$ itself. This finishes the proof.

## Verification

Complete analytic proof with exact Pauli replays and separate numerical checks. An independent AI review rederived the proof and checked edge cases. Human expert and Lean kernel verification are pending.

Conjecture and boundary constructions due to Shravan Shravan, Simon Morelli, Otfried Gühne and Satoya Imai. OpenAI Codex derived the proof, wrote the replays and drafted the exposition. Gemini provided independent mathematical review. License terms are [CC BY 4.0 for text and PDF](https://creativecommons.org/licenses/by/4.0/) and [Apache-2.0 for replay code](https://www.apache.org/licenses/LICENSE-2.0).
