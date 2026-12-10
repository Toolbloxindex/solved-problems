# Commutativity classification and irrational eigenvalues for families of symmetrized shuffling operators

Tomás Correia · Independent researcher · Version 2.0

**Abstract.** A symmetrized shuffling operator is indexed by a partition of the deck size. Its coefficient at a permutation counts set partitions of that type on whose blocks the permutation is increasing. Two operators of distinct types, excluding the one-block and all-singleton types, commute exactly when both types have at most one nonsingleton block or both have parts at most two. We prove that an irrational eigenvalue occurs for one triple, at least one double and any number of singletons. For one block of size four with only doubles and singletons remaining and at least one double, we prove irrationality with zero or one singleton, with sufficiently many doubles per fixed singleton count, and with counts that are three and eight times the same positive integer, respectively. Among these size-four types up to a deck-size bound, the number with integral spectrum is at most a constant times the bound times the fifteenth power of one plus its logarithm. The proofs use pair representations, exterior powers and exact arithmetic certificates.

## 1. Introduction

Victor Reiner, Franco Saliola and Volkmar Welker associated a group-algebra element to each integer partition using an arrangement of reflecting hyperplanes. On the symmetric group, their construction has the following form. For a partition $\lambda$ of $n$, put $\nu_\lambda=\sum_{w\in S_n}\operatorname{noninv}_\lambda(w)w$, where $\operatorname{noninv}_\lambda(w)$ counts set partitions of $\{1,\ldots,n\}$ with block sizes $\lambda$ on whose blocks $w$ is increasing. We use this integer normalization and call the spectrum of left multiplication on $\mathbb C[S_n]$ the spectrum of $\nu_\lambda$. A hook is a partition with at most one part greater than one. A mixed partition has largest part at least three and second-largest part at least two. [Reiner, Saliola and Welker, Examples 2.3 and 2.7](https://arxiv.org/pdf/1102.2460v2#page=9)

Reiner, Saliola and Welker proved pairwise commutativity within the hooks and within the types with parts at most two. They asked whether these families give all the commutativities for distinct nontrivial types and all the operators with integral spectrum. They verified both assertions through degree six. Lafrenière proved hook integrality and restated the commutativity assertion as Conjecture 140 of her thesis. Brauner, Commins, Grinberg and Saliola give a simultaneous hook eigenbasis and describe the commutativity converse as open in their October 2026 preprint. The first edition of 9 December 2026 proved the converse for pairs with a hook operand. [Reiner, Saliola and Welker, Theorems 1.1 and 1.6 and Conjecture 1.7](https://arxiv.org/pdf/1102.2460v2#page=5) · [Lafrenière, Theorem 16 and Corollary 18](https://arxiv.org/html/1811.07196v3#S3.SS5) · [Lafrenière, Conjecture 140](https://arxiv.org/pdf/1912.07718v1#page=154) · [Brauner, Commins, Grinberg and Saliola, §2.1](https://arxiv.org/html/2503.17580v4#S2.SS1) · [Correia, first edition](https://doi.org/10.5281/zenodo.25021058)

**Theorem 1 (commutativity).** For every $n$ and every two distinct partitions $\lambda,\gamma$ of $n$ other than $(n)$ and $(1^n)$, the operators $\nu_\lambda$ and $\nu_\gamma$ commute if and only if both types are hooks or both have parts at most two. In every noncommuting case the commutator is already nonzero on the permutation representation on ordered pairs of distinct positions.

**Theorem 2 (one triple).** For every pair of integers $k\ge1$ and $m\ge0$, the shuffle $\nu_{(3,2^k,1^m)}$ has an irrational eigenvalue. For the subfamily $k=1$ and deck size $n=5+m$, two irrational eigenvalues occur on the third exterior power of the zero-sum permutation representation whenever $n\ge6$ and $n\notin\{6,13\}$. At $n\in\{5,6,13\}$ two irrational eigenvalues occur on its second exterior power.

**Theorem 3 (one block of size four).** Let $n=4+2k+m$ with $k\ge1$ and $m\ge0$. The shuffle $\nu_{(4,2^k,1^m)}$ has an irrational eigenvalue for every $k$ when $m$ is zero or one, and for all sufficiently large $k$ at each fixed $m$, with an effective threshold. It also has an irrational eigenvalue for $k=3t$, $m=8t$ and every integer $t\ge1$.

**Theorem 4 (count and divisor criterion).** In the domain of Theorem 3, integral spectrum requires that
$$
 [15(n-4)+10k(n-3)]^2+96k^2(n+3)(n-2)
$$
be an integer square. For fixed $n$, the $k$ passing this test are determined by divisor pairs of $5400(n-4)^2(n+3)(n-2)$ with the integrality conditions in §6. The number of pairs $(k,m)$ with $4+2k+m\le N$ and integral spectrum is $O(N(1+\log N)^{15})$. In particular the types with irrational spectrum have density one in this family.

Theorem 1 proves the whole commutativity assertion of Reiner, Saliola and Welker and the equivalent statement in Lafrenière's thesis. The spectral theorems establish parts of the integrality converse. The converse remains open for general mixed partitions and for the size-four types outside the proven cases for which both discriminants are squares.

For Theorem 1, pair-space Gram matrices turn noncommutativity into failure to preserve an image or an eigenline. Four-position contrasts treat hook operands and compare the two largest parts of mixed types. When the two largest parts agree, inner products of folded Bernstein coefficients of Legendre polynomials force equality of block-size moments and recover the partition. For Theorem 2, signed placements in an exterior power reduce the calculation to two nonzero eigenvalues. Theorems 3 and 4 use rank-two restrictions on alternating and symmetric pairs. Their discriminants lead to polynomial square estimates, divisor pairs and finite exact tests. The within-family commutativities and the Gram factorization are due to Reiner, Saliola and Welker. The arguments below establish the converse and the stated irrationality results.

## 2. Hook operands

### 2.1. Placement matrices and pair representations

Use positions \(0,\ldots,n-1\). On the symmetric pair space take the orthonormal basis \(e_{ij}=e_{ji}\) for \(i<j\). On the alternating pair space take the orthonormal basis \(e_{ij}\) for \(i<j\) and extend by \(e_{ji}=-e_{ij}\). Write \(\rho\) for the corresponding orthogonal action by permutation of positions.

Give the blocks of shape \(\lambda\) distinct labels and place their ordered tokens in fixed reference positions. A word \(u\) of content \(\lambda\) assigns the positions of those tokens, in each block's order. Write \(s_u\) for the permutation sending each token to its assigned position. Set
\[
D_\lambda=\prod_{j\ge 1} m_j(\lambda)!,\qquad K_\lambda=\sum_u\rho(s_u).
\]
Here \(m_j(\lambda)\) counts the blocks of size \(j\). Then
\[
A_\lambda:=\rho(\nu_\lambda)=K_\lambda K_\lambda^{\mathsf T}/D_\lambda. \tag{H1}
\]
Indeed \(s_v s_u^{-1}\) carries each block of \(u\) increasingly to the corresponding block of \(v\). Given \(w\) and a set partition counted by its coefficient, block labelings give exactly \(D_\lambda\) pairs \((u,v)\) with \(s_v s_u^{-1}=w\).

This identity is the labeled-placement form of Reiner, Saliola and Welker, Proposition 2.15. [Source](https://arxiv.org/pdf/1102.2460v2#page=15)

In the symmetric space, let \(U\) be the subspace with vertex sums zero, and let \(P\) be its orthogonal projector. The orthogonal complement consists of additive functions \(f_{ij}=b_i+b_j\). As the permutation module is the Young tabloid module of shape \((n-2,2)\), \(U\) is its Specht submodule. To see the equality directly, the polytabloids are the four-edge differences obtained by swapping entries in the first two columns of tabloids, and lie in \(U\). A vector perpendicular to them satisfies \(f_{ij}+f_{kl}=f_{ik}+f_{jl}=f_{il}+f_{jk}\) for four distinct positions. Fix positions 0 and 1. Then \(f_{0i}-f_{1i}\) is constant for \(i\ge 2\). Choose \(b_0,b_1\) with this difference and sum \(f_{01}\), and set \(b_i=f_{0i}-b_0\). The four-position equalities give \(f_{ij}=b_i+b_j\) on every edge. Thus the polytabloids span \(U\).

In the alternating space, let \(W\) be the orthogonal complement of the gradients \(f_{ij}=b_j-b_i\), and let \(P_-\) project onto \(W\). Both projectors commute with all permutations and every \(A_\lambda\).

For a symmetric pair of distinct tokens \(r,s\), call its column of \(K_\lambda\) its placement vector. Summing these vectors over \(s\) with \(r\) fixed gives an additive function, since the sum counts words in which either endpoint is occupied by \(r\). In the alternating case use the columns for the oriented pairs \((r,s)\). The corresponding sum is a gradient, since the two endpoint occupancies occur with opposite signs.

### 2.2. Hooks with a block of size at least three

Put \(d_{ij}=j-i\) for \(i<j\) and \(w=Pd\). For the shape \((3,1^{n-3})\), the three placement vectors for pairs inside its triple have coordinates proportional to \(n-1-j,\, j-i-1,\,i\), respectively. The common multiplier is \((n-3)!\). Their projections are multiples of \(w\), and the middle one projects to \((n-3)!w\). All columns for two singleton tokens are constant. For a fixed token of the triple, its columns with a singleton token coincide as the singleton varies. Their sum, after projection, is the negative of the sum of its two projected within-triple columns by the placement-vector observation. Hence \(P K_{(3,1^{n-3})}\) has image \(\mathbb R w\). The vector \(w\) is nonzero, since pairing \(d\) with \(e_{01}+e_{23}-e_{02}-e_{13}\) gives \(-2\). By (H1) the action of \(\nu_{(3,1^{n-3})}\) on \(U\) has rank one with nonzero eigenline \(\mathbb R w\).

We next show that \(w\) spans the simple largest eigenspace of every hook operator \(A_{(a,1^{n-a})}\) on \(U\) for \(3\le a<n\). Apply the \(q=1\) eigenbasis and recurrence of Brauner, Commins, Grinberg and Saliola. In their notation \(R_{n,k}(1)=\nu_{(n-k,1^k)}\). On \(S^\eta\), the basis is indexed by \(\mu\subseteq\eta\) such that \(\eta/\mu\) is a horizontal strip (at most one box per column), with \(d^\mu\) basis vectors for each \(\mu\). Here \(d^\mu\) counts the standard tableaux of shape \(\mu\) in which the first index that is a non-descent is even, counting the last index as a non-descent. In a chain adding boxes of this strip, an addition of a box \(b\) to reach size \(N\) sends the eigenvalue list to
\[
E_j^{\rm new}=E_j^{\rm old}+(N+1-j+c(b))E_{j-1}^{\rm old}\qquad(j\ge 1).
\]
The content \(c(b)\) is its column minus its row. The initial list at \(\mu\) has \(E_0=1\), \(E_j=0\) for \(j>0\). [Brauner, Commins, Grinberg and Saliola, §2.1, Theorems 5.7 and 5.10, Corollaries 5.13 and 6.7](https://arxiv.org/html/2503.17580v4)

For \(\eta=(n-2,2)\), every indexing \(\mu\) contains \(\mu_0=(2,1)\). A missing second column of \(\mu\) would leave both boxes of the second column of \(\eta\) in the strip. An index with positive tableau multiplicity has at least two rows. A one-row \(\mu\) of positive size has \(d^\mu=0\). The empty \(\mu\) fails the horizontal-strip condition. The strip \(\eta/\mu_0\) is horizontal and \(d^{\mu_0}=1\), as is seen from the two standard tableaux of shape \((2,1)\).

For any allowable \(\mu\supsetneq\mu_0\), use a chain from \(\mu_0\) to \(\eta\) through \(\mu\). Each choice of \(k=n-a\) additions along the chain contributes the product of factors \(N+1-j+c(b)\), where \(j\) is the order of the chosen addition within those \(k\) additions. All factors are positive: \(c(b)\ge -1\) and \(N-j\ge 3\). The choices entirely after \(\mu\) give exactly the eigenvalue indexed by \(\mu\), since their factors use the same sizes and the same choice indices. Because \(1\le k\le n-3\), there is also a choice containing an addition before reaching \(\mu\). This proves strict maximality for \(\mu_0\). When \(k=n-3\), \(\mu_0\) is the only index with enough additions to have a nonzero eigenvalue, so the common eigenline at \(\mu_0\) is \(\mathbb Rw\).

Consider any \(\lambda\) with at least two nonsingleton blocks and
\[
h=e_{03}+e_{12}-e_{02}-e_{13}.
\]
It lies in \(U\) and \(\langle h,w\rangle=\langle h,d\rangle=0\). In \(K_\lambda^{\mathsf T}h=\sum_u\rho(s_u^{-1})h\), a word with different labels in positions \(0,1\) cancels with the word swapping those two labels: their stable token permutations differ by this adjacent transposition acting on output positions, and \(h\) changes sign. In the remaining words apply the same cancellation in positions \(2,3\). For a surviving word, let the two token pairs pulled back from positions \(0,1\) and \(2,3\) be \((p,q)\) and \((r,s)\), in within-block order. Pair this contribution with \(K_\lambda^{\mathsf T}d\) by summing over every second word. In that word use \(p',q',r',s'\) for their assigned positions. Its contribution is
\[
|s'-p'|+|r'-q'|-|r'-p'|-|s'-q'|
=2\,\operatorname{length}([p',q']\cap[r',s']).
\]
The equality follows by expressing \(|b-a|\) as the integral of the indicator that \(a,b\) lie on opposite sides of a variable cut. There is a surviving word starting with two labels from one nonsingleton block followed by two from a different one. In a second word interleave those first two tokens of the two blocks, giving positive overlap. By (H1) this proves \(\langle h,A_\lambda d\rangle>0\) and hence \(\langle h,A_\lambda w\rangle>0\), since \(A_\lambda\) preserves the additive functions and \(h\in U\).

If \(A_\lambda\) commuted with \(A_{(a,1^{n-a})}\), it would preserve the latter's simple largest eigenline on \(U\). The inequality shows that \(A_\lambda w\) has a nonzero component perpendicular to \(w\). This proves the noncommutativity assertion for \(3\le a<n\).

### 2.3. The size-two hook

On alternating pairs let \(f_{ij}=1\) for \(i<j\) and extend by antisymmetry. Put \(g=P_- f\). The two tokens of the sole double block of \((2,1^{n-2})\) give a column of \(K_{(2,1^{n-2})}\) equal to \((n-2)! f\). A column for two singleton tokens is zero by exchanging their labels in every word. For each token of the double block its oriented columns with singleton tokens all coincide. The sum after projection is the negative of the oriented within-double-block column, by the gradient observation. Thus (H1) gives a rank-one action on \(W\) with image \(\mathbb Rg\). In coordinates \(g_{ij}=1-2(j-i)/n\) for \(i<j\). Indeed the sum of the signed entries incident to vertex \(i\) is \(n-1-2i\), and subtracting the gradient with differences \(2(j-i)/n\) makes that sum zero. In particular \(g\ne 0\).

Now assume \(\lambda_1\ge 3\) and \(\lambda_2\ge 2\), so \(n\ge 5\). Use
\[
h_-=e_{04}+e_{13}-e_{03}-e_{14}.
\]
It annihilates gradients and \(\langle h_-,g\rangle=0\). Apply the adjacent-swap cancellations as before, now in positions \(0,1\) and \(3,4\). Surviving words begin with a pair of the same block label, one gap position, and another pair of the same block label. When the two pairs are from a single block, each position from the first pair precedes each position from the second in every second word. The four signed entries then sum to zero. It remains to evaluate the case with two distinct labels \(A,B\), of sizes \(b_A,b_B\).

Write \(a=b_A\), \(b=b_B\), \(s=a+b\) and \((m)_k=m(m-1)\cdots(m-k+1)\). For a uniformly random second word, let \(A_p,B_q\) denote positions of ranks indexed from zero. The order of these tokens is determined by the uniform shuffle of the \(a\) tokens of \(A\) and the \(b\) tokens of \(B\). Put \(S(p,q)=\mathbb E[\operatorname{sgn}(B_q-A_p)]\). The expected signed four-entry contrast for the adjacent rank intervals starting at \(p,q\) is
\[
E_{a,b}(p,q)=S(p,q+1)+S(p+1,q)-S(p,q)-S(p+1,q+1).
\]
A prefix ending with \(B_q\) and having exactly \(i\) earlier \(A\)-tokens has probability
\[
\binom{q+i}{i}\frac{(a)_i(b)_{q+1}}{(s)_{i+q+1}}.
\]
Thus \(\Pr(B_q<A_p)\) is the sum for \(0\le i\le p\), and \(S(p,q)=1-2\Pr(B_q<A_p)\). Taking the indicated differences leaves the summand with \(i=p+1\) at \(q+1\) minus that at \(q\), multiplied by \(2\). In particular
\[
E_{a,b}(0,0)=\frac{2ab(b-a)}{(s)_3},\quad
E_{a,b}(0,1)=\frac{2ab(b-1)(b-2a)}{(s)_4},\quad
E_{a,b}(1,0)=\frac{2ab(a-1)(2b-a)}{(s)_4}.
\]
A term requiring a third token is used only when its block has one.

In the surviving first words with pair labels \(A,B\), a gap label other than \(A,B\) cancels with exchanging the two pair labels. Their multiplicities agree and the wedge contrast changes sign. With gap label \(A\) the rank intervals are \((0,0)\), and with gap label \(B\) they are \((0,1)\). For the swapped pair labels \(B,A\) use \(E_{b,a}(p,q)=-E_{a,b}(q,p)\). Up to the positive common factor \((n-5)!(a)_2(b)_2/\prod_i\lambda_i!\) in the first-word counts, the contribution of the unordered pair of blocks is therefore
\[
(a-b)E_{a,b}(0,0)+(b-2)E_{a,b}(0,1)-(a-2)E_{a,b}(1,0).
\]
Substitute the three formulas and put \(x=a-2\), \(y=b-2\). The expression is
\[
-\frac{2ab}{(s)_4}\left(xy(x+y)+2(x^2+y^2+xy+x+y)\right).
\]
It is nonpositive for every pair of blocks of size at least two, and strictly negative when at least one of the two blocks has size at least three. Under the hypothesis on \(\lambda\) there is such an unordered pair. This proves \(\langle h_-,A_\lambda f\rangle<0\) after summing and multiplying by the positive factors \(1/D_\lambda\) and the number of second words. The same holds for \(g\), since \(A_\lambda\) preserves gradients and \(h_-\) annihilates them. Thus \(A_\lambda g\) leaves the rank-one eigenspace of the size-two hook, proving noncommutativity.

This finishes Theorem 1 for pairs with a hook operand. Noncommutativity in either pair representation implies noncommutativity in the group algebra.

## 3. Pair contrasts for mixed types

**Proposition 5.** Let $\lambda,\gamma$ be distinct partitions of $n$ other than $(n)$ and $(1^n)$. Their shuffles have a nonzero commutator on ordered pairs in each of the following cases.

1. One type is mixed and the other has parts at most two.
2. Both types are mixed and their largest two parts differ as ordered pairs.
3. Both types are mixed and both second parts are two.

### 3.1. Contrast degrees

Use positions $0,\ldots,n-1$. Write $V^+$ and $V^-$ for the symmetric and alternating pair spaces, with orthonormal basis $e_{ij}$ for $i<j$. We extend the notation by $e_{ji}=e_{ij}$ in $V^+$ and $e_{ji}=-e_{ij}$ in $V^-$. In either space $A_\eta$ denotes the action of $\nu_\eta$. Give the blocks of $\eta$ distinct labels and fixed reference tokens in within-block order. Each word $u$ of content $\eta$ places the tokens, preserving that order in each block. Let $s_u$ be its placement permutation, $K_\eta=\sum_u\rho(s_u)$, and $d_\eta=\prod_b m_b(\eta)!$ where $m_b(\eta)$ counts parts equal to $b$. Then

$$
A_\eta=K_\eta K_\eta^{\mathsf T}/d_\eta,\qquad \operatorname{im}A_\eta=\operatorname{im}K_\eta.
$$

Indeed, for each set partition counted by the coefficient at $w$, a labeling gives exactly one pair of words with $s_v s_u^{-1}=w$. There are $d_\eta$ such labelings. The image identity follows from $\ker(KK^{\mathsf T})=\ker(K^{\mathsf T})$. We use the rescaled operator $T_\eta=A_\eta/c_\eta$, where $c_\eta$ is the positive number of ordered pairs of labeled words divided by $d_\eta$. Matrix entries of $T_\eta$ are expectations over independent uniform words $u,v$.

For $i+1<j$ and $j+1<n$, use the vector

$$
h_{ij}=e_{i,j+1}+e_{i+1,j}-e_{i,j}-e_{i+1,j+1}.
$$

Write $H_z(i,j)=\langle h_{ij},z\rangle$. In $K_\eta^{\mathsf T}h_{ij}$, a word with different labels at $i,i+1$ cancels with the word exchanging those positions. Their placement permutations differ by this adjacent transposition on output positions, and it negates $h_{ij}$. The same cancellation applies at $j,j+1$. Thus, to obtain $H_{T_\eta z}(i,j)$, one averages over the first words for which both marked pairs have constant labels, and over all second words. The contrast is evaluated at the second-word positions of the four pulled-back tokens, with their orientations carried along.

Put $x=i$ and $y=j-2$, so $0\le x\le y\le n-4$. Suppose the marked pairs in a surviving first word have distinct labels of sizes $a,b\ge 2$. The probability of these labels at the four positions is $(a)_2(b)_2/(n)_4$, with $(s)_u=s(s-1)\cdots(s-u+1)$. Conditional on this event, let $P$ and $Q$ be the counts of remaining tokens of the first label before $i$, and of the second label before $j$. Their joint binomial moments are

$$
\mathbb E\!\left[\binom Pp\binom Qq\right]
=\frac{(a-2)_p(b-2)_q}{(n-4)_{p+q}}
  \binom xp\binom{y-p}{q},\qquad 0\le p\le a-2,\quad 0\le q\le b-2. \tag{D1}
$$

The first prefix is contained in the second. After choosing $p$ distinct first-label positions among $x$, there are $y-p$ positions for the $q$ selected second-label tokens. Sampling those labels without replacement gives the coefficient. If $x<p$ the product is zero, using the polynomial interpretation of the binomials. Consequently, if $F(p,q)$ is the expected second-word contrast for adjacent rank intervals starting at $p,q$, the conditional contribution is its Newton expansion

$$
\mathbb E F(P,Q)=\sum_{p=0}^{a-2}\sum_{q=0}^{b-2}
 (\Delta_1^p\Delta_2^q F)(0,0)
 \frac{(a-2)_p(b-2)_q}{(n-4)_{p+q}}\binom xp\binom{y-p}{q}. \tag{D2}
$$

Here $\Delta_1$ and $\Delta_2$ denote forward differences in the two rank variables. The total degree is at most $a+b-4$. The only possible term of degree $a+b-4$ has monomial $x^{a-2}y^{b-2}$ and coefficient $(\Delta_1^{a-2}\Delta_2^{b-2}F)(0,0)/(n-4)_{a+b-4}$.

If the two labels agree, the block has size $a\ge4$. For the two rank intervals the relevant counts are the numbers of remaining tokens of that block before $i$ and between $i+1$ and $j$. These count disjoint sets of sizes $x$ and $y-x$. The same sampling argument gives a binomial moment of order $p,q$ proportional to $\binom xp\binom{y-x}{q}$, with zero moment for $p+q>a-4$. Newton expansion on the triangle of possible counts therefore gives total degree at most $a-4$. At $x=0$ it also gives degree at most $a-4$ in $y$. For distinct labels at $x=0$, (D2) gives degree at most $b-2$ in $y$.

In particular, for any $z$ in the image of $A_\eta$, the function $H_z(i,j)$ is the evaluation of a polynomial in $x,y$ of total degree at most $\eta_1+\eta_2-4$, and of degree at most $\eta_1-2$ on $x=0$, whenever $\eta$ has two nonsingleton parts. These assertions also hold for a size-two hook, for which the contrast on its image is zero by cancellation. The degree bounds are intrinsic to the values on the grid. A polynomial of total degree at most $n-4$ on the grid is unique, as follows by changing variables to $x,y-x$ and using the product of the binomial polynomial bases indexed by pairs of total degree at most $n-4$. On the line $x=0$, the $n-3$ values likewise determine the polynomial of degree at most $n-4$.

If two operators commute, each preserves the other's image. To show noncommutativity it suffices to find a vector in one image that the other moves outside it, using these degree bounds.

### 3.2. The largest parts

Let $f\in V^-$ have $f_{ij}=1$ for $i<j$. It belongs to the image of any $A_\eta$ with a nonsingleton block. For a fixed such block, sum the placement columns over all pairs of its tokens in their within-block orientation. At $i<j$ the result counts the words whose positions $i,j$ have this label, independently of $i,j$.

Let $\gamma$ be mixed and consider $H_{T_\gamma f}(0,j)$. Two marked pairs in the same block give zero, since their ranks are disjoint and ordered. For distinct labels of sizes $a,b$, let $S_{a,b}(p,q)$ be the expected sign of the position of the second label's token of rank $q$ minus that of the first label's token of rank $p$, with ranks starting at zero. The contrast is $F(p,q)=-\Delta_1\Delta_2 S_{a,b}(p,q)$. For $p=0$, it is

$$
F(0,q)=2a\Delta_q\left[(q+1)\frac{(b)_{q+1}}{(a+b)_{q+2}}\right]. \tag{D3}
$$

To see this, write $S_{a,b}(p,q)=1-2\Pr(B_q<A_p)$. The difference of the two probabilities for $p=1$ and $p=0$ is the probability that the prefix ending in $B_q$ contains exactly one token of the first label. That probability is $a(q+1)(b)_{q+1}/(a+b)_{q+2}$, by counting the position of the single first-label token in that prefix of the two-label shuffle.

Set $s=a+b$ and $G(q)=(b-1)_q/(s-2)_q$. For $d+u\le b-1$,

$$
\Delta^u G(d)=\frac{(b-1)_d(-1)^u(a-1)_u}{(s-2)_{d+u}}. \tag{D4}
$$

This follows by inclusion-exclusion in a sample without replacement, requiring $d$ chosen locations to have one label and the next $u$ to have the other label. Apply (D4) and the difference rule for a product to (D3). For $0\le k\le b-2$ the result is

$$
\Delta^k F(0,0)=\frac{2ab}{s(s-1)}
 \frac{(-1)^{k+1}(a-1)_k\bigl(a-(k+1)b\bigr)}{(s-2)_{k+1}}. \tag{D5}
$$

For instance, to get (D5) take $k+1$ differences of $(q+1)G(q)$. The two terms use the differences of $G$ at $0$ and at $1$, with the latter multiplied by $k+1$.

By (D2) with $x=0$, a term of degree $k$ can occur only if $a\ge k+1$ and $b\ge k+2$. The maximum such $k$ over distinct blocks is

$$
D=\min(\gamma_1-2,\gamma_2-1).
$$

When $\gamma_1>\gamma_2$, a term at this degree has $b=\gamma_1$ and $a=\gamma_2=D+1$. When $\gamma_1=\gamma_2=t$, it has $b=t$, $a\in\{t-1,t\}$ and $D=t-2$. In both cases $a-(D+1)b<0$, using $t\ge3$ in the second case. The leading contributions have the same strict sign, and at least one pair of blocks contributes. Thus the degree is exactly $D$. This proves Proposition 5(1), since $D\ge1$ and every matching image has constant contrast on $x=0$, including the size-two hook.

Now suppose $\lambda,\gamma$ are mixed with $L=\lambda_1<\gamma_1$. If $\gamma_2\ge L$, then $D\ge L-1>L-2$. The same input $f$ proves noncommutativity. It remains to handle $2\le t=\gamma_2<L$.

Put $\ell=L-t$, so $1\le\ell\le L-2$. Use $z\in V^+$ with $z_{ij}=\mathbb E[U_{(i+1)}^\ell]$ for $i<j$, where $U_{(1)},\ldots,U_{(n)}$ are the order statistics of $n$ independent uniform points of $[0,1]$. This is a polynomial of degree $\ell$ in $i$, by the beta integral, which gives $(i+1)^{\overline\ell}/(n+1)^{\overline\ell}$ with rising factorials. It belongs to the image of $A_\lambda$. For any block of size $L$, its placement column for ranks $p<q$ is a common positive constant times

$$
\binom ip\binom{j-i-1}{q-p-1}\binom{n-j-1}{L-q-1}.
$$

Weighting these columns by $\binom pu$ and summing gives a positive constant times $\binom iu$ for every $u\le L-2$. This counts the other $L-2$ block positions given the two marked positions, and chooses $u$ of them before $i$. These binomial polynomials span all polynomials in $i$ of degree at most $L-2$. The same construction will also place the corresponding $z$ in the image of any shape with a block of size at least $\ell+2$.

For the second word, generate an independent uniform point for each token, sort the points within each label, and merge the label lists. The ordered $n$ points are independent of the resulting word. Thus a min-position entry of $z$ can be computed by the same moment of the smaller of the two token points. A marked pair from the same block as the other marked pair gives zero, since their order intervals are disjoint. For different blocks of sizes $a,b$, the contrast has conditional expectation

$$
F(p,q)=-\ell\int_0^1 u^{\ell-1} B_{a,p}(u) B_{b,q}(u)\,du,
\qquad B_{a,p}(u)=\binom a{p+1}u^{p+1}(1-u)^{a-p-1}. \tag{D6}
$$

Indeed $\min(v,w)^\ell=\ell\int_0^1 u^{\ell-1}1_{v>u}1_{w>u}\,du$. The contrast in the integrand is minus the indicator of the intersection of the two adjacent-rank intervals. Each interval contains $u$ precisely when it has $p+1$ or $q+1$ points below $u$, respectively. Independence of the two blocks yields (D6).

For $p=0$ the beta integral in (D6) gives $F(0,q)$ equal to a negative constant independent of $q$ times $(q+2)^{\overline\ell}G(q)$. For example, the constant in absolute value is $\ell ab(s-2)!/(s+\ell)!$. By the discrete product rule, its $k$-th difference at zero vanishes for $k>a-1+\ell$. At $k=a-1+\ell\le b-2$ only the term in which $\ell$ differences hit the rising factorial can survive, and it is nonzero by (D4). In (D2) along $x=0$, a contribution of degree $k=L-1$ therefore requires $b\ge L+1$ and $a\ge L-\ell=t$. Only the largest block can play the role of $b$, and each possible $a$ is equal to $t$. All such terms have the same nonzero coefficient up to positive factors. Orders greater than $L-1$ vanish, since a block large enough to meet the requirement on $b$ is still unique and the other has size at most $t$. This gives degree $L-1$ in the image of $A_\gamma$ applied to $z$, above the bound $L-2$ on the image of $A_\lambda$. This finishes the case of different largest parts.

### 3.3. The second parts

Suppose both largest parts are $L$, and let $\lambda_2<t=\gamma_2$. We exhibit a vector in the image of $A_\lambda$ whose contrast after applying $A_\gamma$ has total degree $L+t-4$. The image of $A_\lambda$ has total degree at most $L+\lambda_2-4$. In (D2), only distinct blocks of sizes $L,t$ in some order can contribute at degree $L+t-4$. When $L>t$, their two orders contribute to distinct monomials. When $L=t$, all the contributions are identical up to positive factors. It suffices to show that the highest difference of the expected second-word contrast is nonzero for the ordered sizes $a=L,b=t$.

First take $L=t$ or $L\ge t+2$. Use (D6) with $\ell=1$ when $L=t$, and with $\ell=L-t-1$ otherwise. Both choices lie in $[1,L-2]$. As shown above, $z$ is in the image of $A_\lambda$. For $m=a-2$, write

$$
(\Delta_p^m B_{a,p})(u)\big|_{p=0}=u(1-u)Q_m(u).
$$

The polynomial $Q_m$ has degree $m$ and is orthogonal to lower-degree polynomials with respect to the weight $u(1-u)$ on $[0,1]$. In fact the left side is a nonzero constant times the $m$-th derivative of $u^{m+1}(1-u)^{m+1}$. The product rule for derivatives gives exactly the coefficients $(-1)^{m-p}\binom mp\binom{m+2}{p+1}$ of $u^{p+1}(1-u)^{m+1-p}$ up to a common factor. Integration by parts $m$ times gives orthogonality, since derivatives of order below $m$ vanish at both endpoints. The degree assertion follows directly from the highest term of the derivative.

In (D6) the relevant highest difference is

$$
-\ell\int_0^1 u(1-u) Q_{L-2}(u)
           \bigl[u^\ell(1-u)Q_{t-2}(u)\bigr] \,du.
$$

For $L=t$ the integrand before the negative factor is nonnegative and positive off a finite set in $(0,1)$. For $L\ge t+2$ the polynomial in brackets has degree $t-2+\ell+1=L-2$ with nonzero leading coefficient. Its expansion in $Q_{L-2}$ and a lower-degree polynomial gives a nonzero integral by orthogonality.

For $L=t+1$, use the alternating input $f$. As above $F=-\Delta_1\Delta_2S_{a,b}$. With the independent uniform points construction the sign in $S_{a,b}(p,q)$ is $\operatorname{sgn}(v-u)$ for the two order-statistic values $u,v$. The density for rank $p$ in a block of size $a$ is $a\binom{a-1}p u^p(1-u)^{a-1-p}$. Its forward difference of order $a-1$ at $p=0$ is a polynomial $R_{a-1}$ of degree $a-1$, orthogonal to lower degrees for the constant weight on $[0,1]$. As before the derivative product rule identifies it with a nonzero constant times the derivative of order $a-1$ of $u^{a-1}(1-u)^{a-1}$, and integration by parts proves the assertion. The highest difference of $F$ is then

$$
-\int_0^1 R_{a-1}(u)\left(\int_0^1 \operatorname{sgn}(v-u)R_{b-1}(v)\,dv\right) du.
$$

Since $b\ge2$, the inner integral equals $-2\int_0^u R_{b-1}(v)\,dv$, of degree $b=a-1$ with nonzero leading coefficient. The outer integral is nonzero by orthogonality. This completes the proof of Proposition 5(2).

### 3.4. The alternating-pair spectrum for parts at most two

**Proposition 6.** Let $n\ge3$, $1\le k\le\lfloor n/2\rfloor$, and $m=n-2k$. On the orthogonal complement of gradients in $V^-$, the operator $\nu_{(2^k,1^m)}$ has rank one. Its image is spanned by $g_{ij}=1-2(j-i)/n$ for $i<j$. Its nonzero eigenvalue is

$$
\frac{n!(n-2)!}{6\,4^{k-1}(k-1)!\,m!}. \tag{D7}
$$

Reiner, Saliola and Welker give a general character-sum formula and the rank bound on each irreducible. The scalar in (D7) is the leg-length-two case of the hook-spectrum theorem of Brauner, Commins, Grinberg and Saliola, announced in Grinberg’s MIT handout. Their draft identifies the dyadic shuffle with the operator used here in the same normalization. The placement calculation below gives the common image in pair coordinates and an independent derivation of the scalar. [Grinberg, §3.6, p. 21](https://darijgrinberg.gitlab.io/algebra/da2026.pdf#page=21) · [Brauner et al., Definition 4.1.1 and the identification on p. 55](https://darijgrinberg.gitlab.io/algebra/dyadic.pdf#page=54) [Reiner, Saliola and Welker, Theorem 5.2](https://arxiv.org/pdf/1102.2460v2#page=57) · [Problem 5.5](https://arxiv.org/pdf/1102.2460v2#page=59), [Lafrenière, Table 5.3](https://arxiv.org/pdf/1912.07718v1#page=158)

For $i<j$, the gradient with entry $2(j-i)/n$ removes the divergence $n-1-2i$ of $f$. Thus the projection of $f$ is $g$. Its squared norm is $(n-1)(n-2)/6$, obtained by summing $(n-d)(1-2d/n)^2$ over $1\le d<n$. Write $C=(n-2)!/2^{k-1}$ and $D=(n-3)!/2^{k-1}$.

- The two tokens of the same double block give the column $C f$.
- Two singleton tokens, or the same ranks in two different double blocks, give zero by exchanging the two labels.
- For a first token of a double block oriented toward a singleton, the entry is $D(j-i-1)$. The signed difference in placement counts for the remaining double token is $(n-2-i)-(n-1-j)$. Orienting a second token toward a singleton instead gives the negative, by counting positions for the first token. After projection both columns have magnitude $D$ times $g$, since $j-i$ is a gradient.
- For a first token oriented toward a second token in a different double block, set $x=i$, $y=j-i-1$, $z=n-1-j$. The remaining two tokens have $(y+z)(x+y)-y$ forward placements and $xz$ backward placements. The difference is $(n-3)y$. Each placement has $(n-4)!/2^{k-2}$ completions, so this column projects to $-2Dg$, up to orientation.

The projection commutes with the action on pairs. In the Gram identity the projected columns therefore give a sum of rank-one operators on this line. The scalar is $\|g\|^2[kC^2+2kmD^2+8\binom k2 D^2]/(k!m!)$. Substituting $C=(n-2)D$ gives (D7). When $k=1$ the different-double case is absent and the same expression applies.

### 3.5. A large block and double blocks

Fix $L\ge3$ and $n\ge L+2$. Write $T_k$ for the word-normalized operator $T_{(L,2^k,1^{n-L-2k})}$ on the alternating-pair space, with $k$ from zero to $\lfloor (n-L)/2\rfloor$. Restrict to the orthogonal complement $W$ of gradients. We show that $T_k|_W=T_0|_W+kB$ for a fixed operator $B$.

The word-normalized Gram columns are vectors of placement probabilities. Each column involving one or two blocks depends only on the sizes of those blocks and the chosen ranks, since the positions of specified labels in a uniform word are uniform among possible placements. Thus the contributions involving the block of size $L$ are affine in $k$: its internal columns occur once, its columns with a double block occur for $k$ blocks, and its columns with singletons occur for $m=n-L-2k$ labels. By the column counts in Proposition 6, the projected terms involving only doubles and singletons all lie on $g$. Their total contribution is the outer product $gg^{\mathsf T}$ times

$$
k C'^2+8\binom k2 D'^2+2km D'^2 = k[C'^2+2(n-L-2)D'^2],
$$

with $C'=2/(n(n-1))$ and $D'=C'/(n-2)$. This proves the claimed affine dependence, including when one of the block types is absent. Consequently $[T_k|_W,T_l|_W]=(l-k)[T_0|_W,T_1|_W]$.

It remains to show that $[T_0|_W,T_1|_W]\ne0$. The space $W$ is $\bigwedge^2 V$, with $V$ the standard representation, so is the Specht module of shape $(n-2,1,1)$. The simple largest eigenspace on $W$ of the hook operator $T_0$ is the line $\mathbb Rg$. To see this, specialize the simultaneous hook eigenbasis of Brauner, Commins, Grinberg and Saliola to $q=1$. For the hook with a block of size $a$, use the eigenvalue indexed by $j=n-a$. The tableau indices for a fixed final shape $\eta=(n-2,1,1)$ start at shapes $\mu$ for which $\eta/\mu$ is a horizontal strip, with multiplicity the number of desarrangement tableaux of shape $\mu$. All such $\mu$ contain $\mu_0=(1,1)$, since the first column of $\eta$ has three boxes and at most one can be in the strip. The only tableau of $\mu_0$ is a desarrangement, and $\eta/\mu_0$ is a horizontal strip. [Brauner, Commins, Grinberg and Saliola, Theorems 5.7 and 5.10 and Corollaries 5.13 and 6.7](https://arxiv.org/html/2503.17580v4)

Along a saturated chain of the strip, adding a box $b$ to reach size $N$ changes the eigenvalue list by $E_j\mapsto E_j+(N+1-j+c(b))E_{j-1}$, with initial list $(1,0,\ldots)$ and content $c(b)$ equal to column minus row. The value for index $j$ is a sum over $j$ additions, with the factor for each selected addition using its index in the selection. Every factor is positive, since $c(b)\ge-2$ and $N-j\ge2$ when the selection has reached its $j$-th addition. For a larger start $\mu$ with nonzero multiplicity, choose a chain from $\mu_0$ through $\mu$. The selections wholly after $\mu$ give its eigenvalue, and for $1\le n-a\le n-2$ at least one other selection uses an addition before reaching $\mu$. This proves that the eigenline indexed by $\mu_0$ is simple and strictly largest. For $a=2$ only $\mu_0$ can have a nonzero eigenvalue, since $n-2$ strip boxes are required. Proposition 6 at $k=1$ identifies its eigenline with $\mathbb Rg$. The eigenbasis is simultaneous on $W$, so the line is also the largest line for $a=L$. Multiplying by the positive word normalization does not change it.

The mixed shape $(L,2,1^{n-L-2})$ moves $g$ outside that line. Indeed, the alternating contrast for its image of $f$ has degree at least one on $x=0$, by (D5). The contrast of the gradient $f-g$ vanishes and remains zero after applying $T_1$, which preserves gradients. Also $H_g$ is identically zero, as one sees from its entries. Thus $H_{T_1g}$ is nonzero and $T_1g$ is not a multiple of $g$. If $T_0$ commuted with $T_1$ on $W$, the latter would preserve the largest eigenline of the former. This proves the nonzero commutator for every $k\ne l$, completing Proposition 5(3).

## 4. Types with the same two largest parts

**Proposition 7.** Two distinct partitions whose largest two parts agree and are both at least three have noncommuting shuffles on ordered pairs.

### 4.1. Commutation in Bernstein coefficients

Write $V^+$ and $V^-$ for the symmetric and alternating pair spaces, respectively, and write $\epsilon=+1$ and $-1$ for their signs. These are the two summands of the ordered-pair representation under exchange of positions. On either space use an orthonormal basis $e_{ij}$ for $0\le i<j<n$ and the extension $e_{ji}=\epsilon e_{ij}$. Let $N=n-2$. For a polynomial on $0\le u\le v\le1$, write $\beta_N$ for its degree-$N$ Bernstein coefficient vector in barycentric coordinates $(u,v-u,1-v)$. Its coefficient indexed by $(i,j-i-1,n-1-j)$ corresponds to $e_{ij}$. Let $L_r(u)=P_r(2u-1)$ denote the shifted Legendre polynomial with $L_r(1)=1$.

Give every block a label and give its tokens an internal order. A word with this content places the tokens, maintaining order in each block. Let $C$ be the average of the placement matrices. For each permutation increasing on the blocks of a set partition of the specified shape, each labeling gives one pair of placement words whose second placement composed with the inverse first placement is that permutation. The number of labelings of each set partition is constant. Thus $CC^{\mathsf T}$ on either pair space is a positive multiple of the corresponding shuffle matrix. This is the labeled-word form of the original Gram identity. [Reiner, Saliola and Welker, Proposition 2.15](https://arxiv.org/pdf/1102.2460v2#page=15)

Generate a placement word by ranking independent uniform samples after sorting them within each block. The placement is independent of the global order statistics. The joint density of order statistics at the pair $i,j$ is $n(n-1)$ times the matching Bernstein polynomial. Hence the column of $n(n-1)C$ for two tokens is the Bernstein coefficient vector of their joint density at $u<v$, with exchange sign $\epsilon$. For two ranks in the same block of size $c$ the density has total degree $c-2$. For ranks $h,k$ in distinct blocks of sizes $c,d$, the density on this triangle is

$$
f_{c,h}(u)f_{d,k}(v)+\epsilon f_{c,h}(v)f_{d,k}(u),\qquad
f_{c,h}(u)=c\binom{c-1}{h}u^h(1-u)^{c-1-h}.
$$

Put $F_r(c)=c\prod_{i=1}^{r}(c-i)/(c+i)$ for $0\le r<c$ and $F_r(c)=0$ for $r\ge c$. The integral operator with kernel $\sum_h f_{c,h}(u)f_{c,h}(v)$ is diagonal on the $L_r$, with eigenvalues $F_r(c)$. In fact, the integral of $v^r$ against $f_{c,h}(v)$ is $(h+1)^{\overline r}/(c+1)^{\overline r}$, with the overline denoting the rising factorial. The binomial distribution of $h$ for fixed $u$ then gives preservation of degree at most $r$ and the leading multiplier $F_r(c)$ for $r<c$. Self-adjointness gives the assertion on $L_r$. For $r\ge c$ the kernel is orthogonal to $L_r$ in its second variable.

Use the basis of folded coefficients

$$
B^\epsilon_{r,s}=\beta_N\bigl(L_r(u)L_s(v)+\epsilon L_s(u)L_r(v)\bigr),\qquad r\ge s,\quad r+s\le N,
$$

omitting the identically zero alternating vectors with $r=s$. Each of the two signs is used as a coordinate index in each pair-space factorization. The underlying polynomials together are a basis since their two-term changes from the products of Legendre polynomials are invertible. Let $B$ be the matrix of this basis and factor the scaled shuffle matrix as $B M_\eta B^{\mathsf T}$ for a shape $\eta$. The distinct-block column squares give a diagonal matrix $M_\eta$ in these coordinates, with each entry a positive shape-independent multiple of

$$
W_{r,s}(\eta)=\sum_{A\ne D}F_r(|A|)F_s(|D|),                   \tag{L1}
$$

summing over ordered distinct blocks. Indeed, the separate rank sums on $A,D$ have the diagonal kernel expansions just proved. Folding each product of the two densities assigns it only to its own two indices with the chosen sign. For each unordered pair of blocks, the two ordered assignments of distinct indices $r,s$ add their contributions to the same folded square. For $r=s$ there is one assignment and only the positive sign, giving half the ordered sum in (L1). The within-block columns are supported on basis polynomials of degree at most $a-2$, where $a$ is the largest part. Therefore every row and column of $M_\eta$ of degree at least $a-1$ is diagonal. This holds for both pair spaces.

If the two represented shuffles commute, $M_\lambda (B^{\mathsf T}B)M_\gamma=M_\gamma (B^{\mathsf T}B)M_\lambda$. For any two of the diagonal coordinates with weights positive for both shapes we obtain

$$
\langle B_i^\epsilon,B_j^\epsilon\rangle\ne0
\quad\Longrightarrow\quad
\frac{W_i(\lambda)}{W_i(\gamma)}=\frac{W_j(\lambda)}{W_j(\gamma)}.     \tag{L2}
$$

The ratio is independent of the choice of sign. The index pair $(r,s)$ in (L1) can be exchanged freely.

### 4.2. A Legendre overlap formula

Let $U,V,X_1,\ldots,X_N$ be independent uniform points of $[0,1]$. For a monomial $u^h v^l$, form an estimator by averaging the indicator that the first $h$ points in an ordered list of $h+l$ distinct $X$ indices are below $U$ and the other $l$ points are below $V$. Extend linearly to a polynomial $P$ of degree at most $N$, and denote its estimator by $\widehat P$. Put $J_N(P,Q)=\mathbb E[\widehat P\widehat Q]$. If $U<V$ with $i$ points below $U$ and $k$ points below $V$, the monomial's estimate is $(i)_h(k-h)_l/(N)_{h+l}$, with $(m)_j$ the falling factorial. These are the degree-$N$ Bernstein coefficients on the triangle, since the ratio counts placements of the $h+l$ selected points within the three intervals. The pair $(i,k)$ is uniform on the triangular grid conditional on $U<V$. Conditional on $V<U$ the variables of the polynomial are exchanged. For $P=L_r(u)L_s(v)$ and $Q=L_{r'}(u)L_{s'}(v)$, expanding the folds now gives

$$
4\binom{N+2}{2}J_N(P,Q)=\langle B^+_{r,s},B^+_{r',s'}\rangle
                             +\langle B^-_{r,s},B^-_{r',s'}\rangle.     \tag{L3}
$$

An exchange of the indices changes the alternating vector's sign as indicated by its defining formula. An identically zero alternating vector gives a zero term.

Write $A(u)=u(1-u)$ and $K(u,v)=\min(u,v)-uv$. Let $P_{h,l}$ denote the derivative $\partial_1^h\partial_2^l P$, and set $m=\min(\deg P,\deg Q)$. The centered indicators for a single point have covariances $A(u),A(v),K(u,v)$. Expanding both estimators into their means and centered indicators gives

$$
J_N(P,Q)=\int_{[0,1]^2}P Q + \sum_{j=1}^m \frac{c_j(P,Q)}{(N)_j},
$$

$$
c_j(P,Q)=\sum_{x+y+z+w=j}\frac{1}{x!y!z!w!}
 \int_{[0,1]^2} A(u)^x A(v)^y K(u,v)^{z+w}
                      P_{x+z,y+w} Q_{x+w,y+z}.                         \tag{L4}
$$

For this expansion, first condition on $U=u,V=v$. The $h,l$ term of the expansion for $P$ is its derivative $P_{h,l}/(h!l!)$ times the average of a product of $h$ centered $u$ indicators and $l$ centered $v$ indicators all using distinct indices. The derivative coefficient follows by expanding a monomial and choosing the centered factors. When the terms from the two estimators are multiplied, a point appearing on only one side gives expectation zero. For $j$ shared indices, the two ordered lists must use the same set. The four counts $x,y,z,w$ specify a covariance of type $(u,u),(v,v),(u,v),(v,u)$, respectively. If the derivative orders on the two sides are $(h,l)$ and $(h',l')$, the number of compatible permutations of the $j$ indices with these four counts is $h!l!h'!l'!/(x!y!z!w!)$. This cancels the factorials from the two derivatives and leaves $1/(N)_j$ for the probability of each such matching. This proves (L4).

For $s\ge \ell\ge1$, the integral identity we need is

$$
\int_0^1 K(u,v)^\ell L_s^{(\ell)}(v)\,dv
=\frac{\ell}{s(s+1)} A(u)^\ell L_s^{(\ell)}(u).                  \tag{L5}
$$

To prove it, let $\xi(u)=\log(u/(1-u))$ and $H(u)=A(u)^{\ell/2} L_s^{(\ell)}(u)$. The shifted Legendre equation is $(A L_s')'=-s(s+1)L_s$. Differentiating $\ell$ times and substituting $H$ gives

$$
-(A H')'+\frac{\ell^2}{4A}H=s(s+1)H.
$$

In the variable $\xi$, we have $A\partial_u=\partial_\xi$. Thus $(-\partial_\xi^2+\ell^2/4)H=s(s+1)A H$. The fundamental solution of $-\partial_\xi^2+\ell^2/4$ on the line is $\exp(-\ell|\xi|/2)/\ell$, as is seen from its derivative jump at zero. The convolution formula holds because $H$ decays at both ends and the difference of two decaying solutions of the homogeneous equation is zero. Finally $K(u,v)/\sqrt{A(u)A(v)}=\exp(-|\xi(u)-\xi(v)|/2)$ and $dv=A(v)\,d\xi(v)$. The convolution identity gives (L5) after multiplication by $A(u)^{\ell/2}$. The Legendre derivatives are zero for $s<\ell$.

**Lemma 8.** Suppose $p\ge2$ and $1\le s\le p$. Set $r=p$ if $s$ is even and $r=p-1$ if $s$ is odd. Then $J_N(L_p(u),L_r(u)L_s(v))>0$ for every $N\ge \max(p,r+s)$.

*Proof.* The term $\int P Q$ vanishes by $\int L_s=0$. In (L4) only $y=w=0$ contribute. The case $z=0$ integrates to zero. Apply (L5) to the $v$ integral in the other terms and use the product rule to obtain

$$
c_j=\frac{1}{(j-1)!s(s+1)}\int_0^1 A^j L_p^{(j)} (L_r L_s')^{(j-1)}.
$$

The differentiated Legendre equation gives $(A^i L_p^{(i)})'=-[p(p+1)-i(i-1)]A^{i-1} L_p^{(i-1)}$. Integrating by parts $j-1$ times yields

$$
c_j=\frac{c_1}{(j-1)!}\prod_{i=1}^{j-1}\bigl[p(p+1)-i(i+1)\bigr],\qquad
c_1=\frac{\int_0^1 A L_p' L_r L_s'}{s(s+1)}.                     \tag{L6}
$$

There are no boundary terms because of the powers of $A$. By applying the Legendre equation to each of the three polynomials and integrating by parts, the numerator for $c_1$ equals

$$
\tfrac12\bigl[p(p+1)+s(s+1)-r(r+1)\bigr]\int_0^1 L_p L_r L_s.
$$

Indeed, the three identities give the three pairwise derivative integrals with a plus sign from the $p$ and $s$ identities and a minus sign from the $r$ identity. The triple integral equals the square of the Wigner $3j$ symbol with top row $(p,r,s)$ and bottom row zero. The factorial formula makes it positive for the triangle inequalities and even sum, both of which hold. Every factor in (L6) is positive for $1\le j\le p$. [NIST DLMF, equations 34.3.5 and 34.3.19](https://dlmf.nist.gov/34.3) $\square$

### 4.3. The overlap between $(p,1)$ and $(p-1,2)$

**Lemma 9.** For $p\ge3$ and $N\ge p+1$, one has $J_N(L_p(u)L_1(v),L_{p-1}(u)L_2(v))>0$.

*Proof.* Write $f=L_p$, $g=L_{p-1}$, and $t=2u-1$. The zeroth coefficient is zero by orthogonality. In (L4) let $\alpha,\omega$ stand for the two cross-covariance counts $z,w$. Since the two polynomials have respective degrees one and two in $v$, the only possible $v$ derivative orders are $y+\omega\le1$ and $y+\alpha\le2$. The terms with $\alpha=\omega=0$ integrate to zero by the orthogonality of $L_1,L_2$ or of their first derivatives with weight $A$. For the remaining terms, the following are the $v$ integrals in (L4). The factor $A(u)^x$ is outside these integrals.

| $(y,\alpha,\omega)$ | $\displaystyle \int_0^1 A(v)^y K(u,v)^{\alpha+\omega} L_1^{(y+\omega)}(v)L_2^{(y+\alpha)}(v)\,dv$ |
| --- | --- |
| $(0,1,0)$ | $A(1+t^2)/2$ |
| $(0,2,0)$ | $2A^2 t$ |
| $(1,1,0)$ | $A(5-t^2)/2$ |
| $(0,0,1)$ | $-A^2$ |
| $(0,1,1)$ | $2A^2 t$ |
| $(0,2,1)$ | $6A^3$ |

For example, the polynomial in $v$ in the first integral is $L_1 L_2'=\tfrac35 L_1'+\tfrac25 L_3'$. Applying (L5) with $\ell=1$ gives the entry in the first row. The next five integrands, with the factor $K^{\alpha+\omega}$ removed, are respectively $L_3''/5$, $12L_1'/5-2L_3'/5$, $(L_3'-L_1')/5$, $L_3''/5$ and $L_3'''/5$. Formula (L5) gives the displayed values for all five.

For $j\ge1$ put $z=j-1$. Group the rows according to whether the $u$ derivative of $f$ has order $j$ or $z$. Including the factorials of (L4) gives

$$
z!\,c_j=\int_0^1 A^j f^{(j)} R+\int_0^1 A^z f^{(z)} S,                \tag{L7}
$$

$$
\begin{aligned}
R&=\tfrac12(1+t^2)g^{(z)}+zt\,g^{(z-1)},\\
S&=-A^2g^{(j)}+z\left[\tfrac12(5-t^2)g^{(z-1)}+2At\,g^{(z)}\right]
                  +3z(z-1)A g^{(z-1)}.
\end{aligned}
$$

Terms with zero multipliers are omitted, including terms with negative derivative index at $z=0$. At $j=p+1$, the only nonzero derivatives in (L7) are $f^{(p)}$ and $g^{(p-1)}$, which are both positive constants. The integrand in the second integral then has the positive multiplier $z(5-t^2)/2+3z(z-1)A$ for $0<u<1$. This gives $c_{p+1}>0$.

For $1\le j\le p$, put $d=p-j$. Let $H_i=\int_0^1 A^i(f^{(i)})^2$ and let $F,G$ be the leading coefficients in $t$ of $f^{(z)},g^{(z)}$, respectively. Both are positive. Formula (L7) gives

$$
\frac{z!\,F c_j}{G H_z}=
\frac{D(d,z)}{8(d+1)(2p-3)(2p+3)},                               \tag{L8}
$$

where

$$
\begin{aligned}
D(d,z)={}&-24+6d+79d^2+62d^3+13d^4\\
 &+z(-34+187d+209d^2+54d^3)\\
 &+z^2(124+221d+81d^2)+z^3(74+52d)+12z^4.
\end{aligned}
$$

Here is the coefficient extraction for (L8). The monic form in $t$ of $L_{i+k}^{(i)}$ is orthogonal to lower degrees with weight $A^i$, by $i$ integrations by parts. Its next coefficient below the leading term is

$$
[t^{k-2}]\frac{L_{i+k}^{(i)}}{\operatorname{lc}_t(L_{i+k}^{(i)})}
=-\frac{k(k-1)}{2(2(i+k)-1)}.
$$

This follows from the coefficient of degree $k-2$ in the differentiated Legendre equation in $t$. If $T$ has degree at most $k+2$ and parity $k$, its coefficient along this monic polynomial for the $A^i$ inner product is

$$
E_{i,k}(T)=[t^k]T+\frac{(k+2)(k+1)}{2(2(i+k)+3)}[t^{k+2}]T.
$$

Subtracting the degree-$k+2$ monic polynomial times the leading coefficient removes the only possible higher orthogonal term. For $R$ use $i=j,k=d$, and for $S$ use $i=z,k=d+1$. The leading coefficient of $f^{(j)}$ is $2(d+1)F$ and $H_j/H_z=(p+j)(d+1)$ by the differentiated equation and integration by parts. Consequently the left side of (L8) equals

$$
\frac{p+j}{2G} E_{j,d}(R)+\frac1G E_{z,d+1}(S).
$$

To expand this expression, the coefficients of $g^{(z-1)}$ in degrees $d+1,d-1$ are $G/(2(d+1))$ times $1,-(d+1)d/[2(2p-3)]$, and those of $g^{(z)}$ in degrees $d,d-2$ are $G$ times $1,-d(d-1)/[2(2p-3)]$. Those of $g^{(j)}$ in degrees $d-1,d-3$ are $2dG$ times $1,-(d-1)(d-2)/[2(2p-3)]$. Use $A=(1-t^2)/4$ in $R,S$ and $p=d+z+1$ to obtain $D(d,z)$ above. Coefficients of negative degree are zero, and $g^{(j)}=0$ when $d=0$.

For $d\ge1$ the constant and linear coefficients of $D(d,z)$ as a polynomial in $z$ are positive, and the higher coefficients are positive as well. If $d=0$, then $z=p-1\ge2$ and the positive term $124z^2$ exceeds $24+34z$. This proves $c_j>0$ for all $1\le j\le p+1$. The expansion (L4) proves the lemma. $\square$

### 4.4. Recovering the block multiplicities

Suppose both pair-space restrictions commute for shapes $\lambda,\gamma$ with common largest two parts $a,b$ as in Proposition 7. Put $p=a-1$. For a shape $\eta$ write $m$ and $h$ for its numbers of parts of sizes $a$ and $a-1$, and use

$$
Z_q(\eta)=\sum_{c\text{ a part of }\eta} F_q(c)-F_q(a),\quad
\alpha=F_{p-1}(a),\quad H_\eta=F_{p-1}(a-1)\, h/m,\quad
D_q=F_q(a)-F_q(a-1).
$$

Here $Z_0=n-a$ and $Z_q>0$ for $0\le q<b$. From (L1), by first choosing a block of size $a$ or $a-1$,

$$
W_{p,q}/m=F_p(a)Z_q,\qquad
W_{p-1,q}/m=(\alpha+H_\eta)Z_q+H_\eta D_q.                       \tag{L9}
$$

All coordinates below have degree between $p$ and $N$, because $N=n-2\ge p+b-1$. Their weights are positive: the first two blocks can supply the indices, including for $(p-1,2)$ since $b\ge3$. The criterion (L2), Lemma 8 and identity (L3) make the weight ratio at $(p,0)$ agree with those at $(p,q)$ for even $q$ and $(p-1,q)$ for odd $q$, for $1\le q<b$. The anchor ratio is $m_\lambda/m_\gamma$ by $Z_0=n-a$. In particular $Z_2(\lambda)=Z_2(\gamma)$, and the values of $(\alpha+H_\eta)Z_1+H_\eta D_1$ agree.

By Lemma 9 and (L3), the weight ratios at $(p,1)$ and $(p-1,2)$ agree. For $p=2$ this agreement holds because the two coordinates coincide after exchanging indices. Write $s=Z_1(\lambda)/Z_1(\gamma)$ and denote the common value of $Z_2$ by $Z_2$. The two comparisons and (L9) give

$$
\begin{aligned}
(s-1)(\alpha+H_\lambda)Z_1(\gamma)
    &=(H_\gamma-H_\lambda)(Z_1(\gamma)+D_1),\\
(s-1)((\alpha+H_\gamma)Z_2+H_\gamma D_2)
    &=(H_\lambda-H_\gamma)(Z_2+D_2).
\end{aligned}
$$

All factors multiplying the two differences are positive. In particular $D_1,D_2>0$ by the product formula for $F_q$. The equations force $s=1$ and $H_\lambda=H_\gamma$. The anchor comparisons now give $Z_q(\lambda)=Z_q(\gamma)$ through $q=b-1$, using the first formula of (L9) for even $q$ and the second for odd $q$. The resulting system determines the part counts. If $b<a$, remove the unique part of size $a$ from each shape. In either case all remaining sizes are at most $b$. In decreasing order of $q$ from $b-1$ to zero, only parts of size at least $q+1$ contribute, and $F_q(q+1)>0$. The equalities determine the counts successively down to the singletons. This proves Proposition 7.

To finish Theorem 1, use Reiner, Saliola and Welker's two within-family theorems for the positive cases. Section 2 treats every remaining pair with a hook operand. A remaining pair outside the two families has at least one mixed type. Proposition 5 treats a mixed type paired with a type with parts at most two, mixed pairs with differing largest two parts, and mixed pairs with common second part two. Proposition 7 treats the other mixed pairs. [Reiner, Saliola and Welker, Theorems 1.1 and 1.6](https://arxiv.org/pdf/1102.2460v2#page=5)

## 5. Irrationality for one triple

### 5.1. Placements and the two omitted tokens

Label the tokens of the triple, then those of the $k$ doubles, then the $m$ singleton tokens. Within a block the labels give the prescribed order. Let $T$ be the sum of all bijections of tokens to positions that are increasing on each block. In any orthogonal representation,
\[
 \nu_{(3,2^k,1^m)}=\frac{TT^*}{k!m!}.
\tag{T1}
\]
Indeed, the coefficient of $w$ in $TT^*$ counts increasing placements $x$ for which $wx$ is increasing too. Each eligible set partition admits $k!m!$ such labellings. This is the placement form of the source's factorization. [Reiner, Saliola and Welker, Proposition 2.15](https://arxiv.org/pdf/1102.2460v2#page=15)

Write $c=2k+3$ for the number of nonsingleton tokens, $r=c-2$, and $F=T/(m!(k-1)!)$. Work first on $\bigwedge^r \mathbb R^n$. Put $u=\sum_i e_i$, $V_0=u^\perp$, and $P=I-u\wedge\iota_u/n$, where $\iota_u$ is contraction. Then $P$ projects onto $\bigwedge^r V_0$, since contraction and exterior multiplication by $u$ are adjoint and their anticommutator is $nI$. Write $R$ for position reversal in each representation. Reversing the ranks in each nonsingleton block gives a token permutation $J$ with $RT=TJ$, by the bijection $x\mapsto RxJ$ of placements. We work in the reversal eigenspace with eigenvalue $(-1)^k$. Position reversal on sorted wedges of degree $r$ has orientation sign $(-1)^{\binom r2}=(-1)^k$, so this projection averages the values at reversed gap lists.

A column indexed by $r$ nonsingleton tokens leaves two nonsingleton tokens unmarked. Given sorted marked positions, number their $r+1$ gaps $0,\ldots,r$, and let $g_a$ be the number of positions in gap $a$. Place the two unmarked tokens in sorted order. If their gaps are $a\le b$, their placement count is $g_a g_b$ for $a<b$, and $\binom{g_a}{2}$ for $a=b$. Denote this count by $M_{ab}$. The three intervals of marked positions separated by the two unmarked positions have lengths $a,b-a,r-b$. Write $x,y,z$ for the integer parts of half of those lengths. Their parity pattern has either one odd interval or three. Call the patterns $100,010,001,111$ in interval order. Define
\[
 H=\sum_{a\le b}M_{ab},\qquad
 U=\sum_{a\le b} U_{ab}M_{ab},\qquad
 V=\sum_{a\le b} V_{ab}M_{ab},
\]
with the following coefficients.

| Pattern | $100$ | $010$ | $001$ | $111$ |
| --- | ---: | ---: | ---: | ---: |
| $U_{ab}$ | $2x+y$ | $x+z$ | $y+2z$ | $x+2y+z$ |
| $V_{ab}$ | $0$ | $1$ | $0$ | $-1$ |

These vectors are invariant under reversal of the gap list. The vector $H$ has constant coefficients $\binom{n-r}{2}$ and is killed by $P$, since the exterior product of $u$ with a constant even-degree wedge has constant coefficients.

The columns of $F$ indexed by nonsingleton tokens, after projection to reversal parity $(-1)^k$ and before applying $P$, are as follows. Rank indices start at zero within each block.

| Omitted tokens | Resulting column |
| --- | --- |
| Two in the triple, with retained rank $0$ or $2$ | $k(H-V)/2$ |
| Two in the triple, with retained rank $1$ | $kV$ |
| Both in one double | $kH$ |
| One triple rank and one double rank, $(0,0)$ or $(2,1)$ | $U/2$ |
| One triple rank and one double rank, $(0,1)$ or $(2,0)$ | $kH-U/2$ |
| One triple rank $1$ and one double rank | $0$ |
| One in each of two different doubles | $0$ |

Here is the signed count proving the table. On the marked positions let $s_i$ be the sum of the position vectors in interval $i$ and let $\omega_i$ be the sum of their increasing two-wedges. For the union of the intervals write $s=\sum_i s_i$ and $\omega=\sum_i\omega_i+\sum_{i<j}s_i\wedge s_j$. The coefficient of each increasing $2j$-wedge in $\omega^j/j!$ is one. To see this, pair the first selected index with its possible partners, whose signs alternate and sum to one, and induct on $j$. For odd wedges $s\wedge\omega^j/j!$ the extra alternating sum is again one. The homogeneous part of the exponential of $\omega$ accounts for the fully marked doubles, divided by the factorial of their number. It may be computed as
\[
 \prod_{i=0}^2 \exp(\omega_i)\left(1+\sum_{i<j}s_i\wedge s_j\right).
\tag{T2}
\]
Here exponential means its finite exterior series. A monomial in the interval sums must use exactly the odd intervals to contribute. An extra $\omega_i$ multiplies the coefficient by $\lfloor |I_i|/2\rfloor$, with $|I_i|$ the length of interval $i$.

When both omissions are in the triple, the retained token is in the interval of its own rank. The coefficient from its interval sum is one for that single odd interval, $(-1)^i$ in the all-odd pattern for interval $i$, and zero otherwise. The reflection averages the two outer cases. When both omitted tokens form a double, the fully marked triple contributes $s\wedge\omega$ and the remaining exponential contributes the factor $k$ in the normalization of $F$. When the omissions are one each in different doubles, the same fully marked triple supplies a factor $s$. Modulo this factor, the sum of positions before an omission and the sum after it are negatives of each other. Interchanging the assignments of the two omission positions to the two doubles reverses their wedge of remaining single marks, so the two contributions cancel.

For mixed omissions assign one omitted position to the triple and the other to the double, in both possible orders. If $B$ and $A$ are the marked positions before and after the triple omission, respectively, the two retained triple tokens contribute $\omega_A$, $s_B\wedge s_A$, or $\omega_B$ for omitted rank $0,1,2$. The remaining double token contributes the sum after its own omission for rank zero and the sum before it for rank one. Multiply these factors in triple-first order and use (T2). For omitted ranks $(0,0)$ and $(2,1)$ together the four coefficients are $2x+y,x+z,y+2z,x+2y+z$. For ranks $(0,1)$ and $(2,0)$ together they are $y+2z,x+2y+z,2x+y,2+x+z$. The sum of the two rows is $2k$ in each pattern. For triple rank one, the terms for the two possible omission orders cancel. The two rank pairs in each row are exchanged by reflection, with the input orientation sign $(-1)^k$. This gives the last mixed rows of the table.

### 5.2. Decks with singletons

Assume $m>0$. Columns of $F$ with at least two marked singleton tokens vanish, by exchanging their labels in the placement sum. For a fixed $(r-1)$-subset $D$ of the nonsingleton tokens, projected columns indexed by $D$ and one marked singleton all agree when the singleton is placed last in the input wedge. Their sum over singleton labels is the negative of the sum over nonsingleton labels, since $P F(e_D\wedge u)=0$. Write $L$ for the two rows of coefficients of $PU,PV$ in the nonsingleton columns of the table, and write $B$ for the matrix of exterior multiplication by the sum of the nonsingleton tokens from degree $r-1$ to $r$. The sum of outer products of all projected columns of $F$ is therefore $D_0 W D_0^{\mathsf T}$ with $D_0=(PU,PV)$ and
\[
 W=L(I+BB^{\mathsf T}/m)L^{\mathsf T}
 =\begin{pmatrix}k&0\\0&3k^2/2\end{pmatrix}
   +\frac{3k}{m}\begin{pmatrix}1&k\\k&k^2\end{pmatrix}.
\tag{T3}
\]
To check the incidence term, the first row of $L$ is supported on omissions consisting of a triple endpoint and a double token. It is $d/2$ for the first triple rank and $-d/2$ for the last, with $d=1$ for the first rank of a double and $-1$ for its second. The second row is supported on omissions of two triple tokens, with coefficients $k(-1/2,1,-1/2)$ ordered by the retained triple rank. Contraction of the first row is supported only on omissions of two triple tokens and a double token. Its values there are $d(1/2,-1,1/2)$ ordered by the retained triple rank. For omissions of one triple token and two double tokens its two contributions cancel, by the alternating contraction sign and the alternating double-rank coefficient. Contraction of the second row has the same support, with values $k$ times those of the first. Its possible term on three triple omissions vanishes by the sum of the three coefficients. This gives (T3).

The projected Gram matrix is
\[
 G=D_0^{\mathsf T}D_0=\frac{\binom nc(n+1)(k+1)}{12n(2k+5)}\Gamma,
\tag{T4}
\]
where with $Z=8k^2+32k+30$ the entries of $\Gamma$ are
\[
 \begin{split}
 \Gamma_{11}&=k^2 Z+mk(8k^2+30k+3)+m^2k(2k+7),\\
 \Gamma_{12}&=-kZ-mk(4k+22),\\
 \Gamma_{22}&=Z+16m+2m^2.
 \end{split}
\]
The exact gap sum proof of (T4), including the finite polynomial certificate, is given in §5.5. The nonzero eigenvalues of the projected operator are those of $WG$. Put $q=\binom nc\,k^2(k+1)(n+1)/(6(2k+5))$. Multiplication of (T3) and (T4) gives
\[
\begin{aligned}
 \operatorname{tr}(WG)&=q((k+5)n-5k-6),\\
 \operatorname{tr}(WG)^2-4\det(WG)&=q^2\left(((k+2)(n+1)-14)^2+48k(k+4)\right).
\end{aligned}
\tag{T5}
\]
The scalar relating $FF^*$ to the original operator in (T1) is positive and rational, so it preserves irrationality.

Set $K=k+2$. If the integer in parentheses in (T5) is a square, its root has the same parity as $X=K(n+1)-14>0$. Writing the root as $X+2d$ gives $d(X+d)=12K^2-48$. Since $n\ge2K$, one has $1\le d\le5$. Rearrangement yields
\[
 dK(n+1)=12K^2-[48-d(14-d)].
\]
Thus $K\ge3$ divides one of $35,24,15,8,3$, in order of increasing $d$. Testing these divisors in the displayed equation and imposing $n\ge2K$ gives precisely
\[
 (k,n)\in\{(1,6),(1,13),(2,20),(3,18),(3,52),(4,33),(5,78),(10,70),(33,418)\}.
\tag{T6}
\]
§5.4 supplies an irrational eigenvalue for each pair.

### 5.3. Decks without singletons

Assume $n=c$. The Hodge map from $\bigwedge^{n-2}\mathbb R^n$ to $\bigwedge^2\mathbb R^n$ is equivariant after twisting the target by the sign representation. In the sorted bases it replaces an index set by its complement with the sign $(-1)^{i+j-1}$, where $i<j$ are the omitted indices. Thus, up to column signs and a common sign, it transforms a column in §5.1 to an ordinary pair vector whose entries are those of the column at gaps $(a,b)=(i,j-1)$ multiplied by $(-1)^{i+j}$. Apply the orthogonal projection to $\bigwedge^2 V_0$ in this target, retaining the reversal sector already selected in §5.1. It is invariant for the sign-twisted action of (T1). In this section denote the three transformed projected vectors by $\widehat H,\widehat U,\widehat V$.

One has $\widehat U=(k-1/2)\widehat H+(3/2)\widehat V$. In fact, before projection the difference has pair entry $f(i)-f(j)$ with $f(i)=i/2$ for even $i$ and $f(i)=k+1-i/2$ for odd $i$. This follows by substituting $a=i,b=j-1$ in the four parity columns of the first table. Such a difference is killed by projection. Before projection the pair entries of $\widehat H$ are $(-1)^{i+j}$. Its contraction is zero by the alternating sum on either side of $i$. The entries for $\widehat V$ before projection are one on even-even pairs, minus one on odd-odd pairs, and zero otherwise. Its contraction on a parity class of size $s$ has squared norm $s(s^2-1)/3$, by summing the squares of $2j-s+1$ for $0\le j<s$. The two parity classes have sizes $k+2,k+1$, so the Gram matrix of $\widehat H,\widehat V$ is
\[
 G_0=(k+1)\begin{pmatrix}2k+3&1\\1&(2k+1)/3\end{pmatrix}.
\]
The projected columns still use the table in §5.1, now with hats. Summing their outer products in the basis $\widehat H,\widehat V$ gives
\[
 W_0=\begin{pmatrix}
 2k^3+k^2/2+k/4 & -k^2/2-3k/4\\
 -k^2/2-3k/4 & 3k^2/2+9k/4
 \end{pmatrix}.
\]
In detail the contributions are from two copies of $k(\widehat H-\widehat V)/2$, one copy of $k\widehat V$, $k$ copies of $k\widehat H$, and $2k$ copies each of $\widehat U/2$ and $k\widehat H-\widehat U/2$.

The trace of $W_0G_0$ is $k^2(k+1)(2k+1)(2k+3)$. Its determinant is $k^4(k+1)^2(k+2)(4k^2+20k/3+1)$. The discriminant equals $[k^2(k+1)/3]^2$ times
\[
 Q(k)=144k^4+432k^3+264k^2-84k+9.
\]
For $S=12k^2+18k-3$ we have $Q(k)-S^2=12k(k+2)>0$ and $Q(k)-(S+1)^2=5-12k(k+1)<0$. Hence this restriction supplies irrational eigenvalues for every $k\ge1$.

### 5.4. The nine exceptional decks with singletons

We compute on the reversal-odd part of $\bigwedge^2 V_0$ using placement columns normalized by the total number of labelled increasing words. For $i<j$ let the three gaps be $x=i,y=j-i-1,z=n-j-1$. Put $g=P\mathbf 1$ for the projection of the vector with all pair entries one, and write
\[
 f=y\left(\binom x2+\binom z2\right)+(x+z)\binom y2,
 \qquad C=(n-3)(n-4),\qquad h=Pf/C.
\]
In the reversal-odd sector the signed pair coefficients are symmetric in $x,z$. The contribution of the triple and singleton columns is proportional to $g g^{\mathsf T}$. Indeed the internal triple columns are $((n-1)/2,-1,(n-1)/2)g/\binom n3$ in rank-pair order $01,02,12$. To derive them, average the raw gap entries $z,y,x$ with their reflection and use $Py=-g$. At $k=0$ the singleton incidence identity then gives magnitudes $1/[2\binom n3],0,1/[2\binom n3]$ along $g$ for a fixed singleton. The same marginal probabilities apply to every singleton with $k>0$.

For columns involving only double blocks and singletons, let $C'=2/[n(n-1)]$ and $D'=C'/(n-2)$. One double gives $C'g$, a double and a singleton give $\pm D'g$, and two distinct doubles give zero for equal ranks and $\pm2D'g$ for unequal ranks. To check the last case, the oriented placement difference for one first and one second rank is $(y+z)(x+y)-y-xz=(n-3)y$. The count of placements for four labelled tokens respecting the double orders is $n(n-1)(n-2)(n-3)/4$. The double and singleton case has placement difference $y$ and denominator $n(n-1)(n-2)/2$. Projection sends $y$ to $-g$ in both cases. Singleton pairs contribute zero. Summing yields the coefficient $k(C'^2+2(n-5)D'^2)$ of $g g^{\mathsf T}$.

The six triple-double columns can be computed by the ten interleavings of the fully labelled triple and double. Before applying $P$, a representative in each reflected pair, with the common factor $1/[2M]$ removed, has the following entries, where $M=10\binom n5$.

| Triple rank, double rank | Pair coefficient |
| --- | --- |
| $0,0$ | $f$ |
| $0,1$ | $f+2(x+z)\binom y2+6\binom y3+2xyz$ |
| $1,0$ | $-2f$ |

For the count, order the five labels according to one of the ten interleavings. Place the two retained labels with their orientation sign at $i,j$, fill the three gaps in their prescribed orders, and add $\binom{x}{a}\binom{y}{b}\binom{z}{d}$ for the gap counts $(a,b,d)$ with the orientation sign. Average with the reversed gaps. The two columns in each reflected pair are negatives of one another in this sector. The sum of the first two displayed entries is $Cy$, so they project to $Ch$ and $-C(h+g)$.

Multiply the normalized Gram operator by $M^2/C^2$, which preserves rationality of the spectrum. In the basis $g,h$ the resulting weight matrix and the Gram matrix are
\[
 W_2=\begin{pmatrix}n(n-1)/8+k(n^2-2n+3)/36&k/2\\ k/2&3k\end{pmatrix},
\]
\[
 G_2=\frac{(n-1)(n-2)}6
 \begin{pmatrix}
 1&(n-5)/30\\
 (n-5)/30&(7n^4-50n^3+263n^2-856n+840)/(2520C)
 \end{pmatrix}.
\tag{T7}
\]
The gap identities in §5.5 give (T7) by taking raw and contracted products of $\mathbf 1$ and $f$. For $(k,n)$ in (T6), the rational discriminant $\operatorname{tr}(W_2G_2)^2-4\det(W_2G_2)$ is positive and nonsquare in every case. The replay evaluates the nine rational numbers and tests their reduced numerators and denominators by integer square roots. Appendix A gives the exact certificate. This proves the first assertion of Theorem 2, since every eigenvalue in a representation of a finite group occurs in its regular representation.

### 5.5. Gap identities

A gap monomial on sorted wedges of degree $j$ is a product $\prod_i\binom{g_i}{a_i}$. Its sum over all sorted wedges is $\binom{n}{j+\sum_i a_i}$ by summing the product of the binomial generating functions for the $j+1$ gaps. A product in one coordinate uses the overlap identity
\[
 \binom{g}{a}\binom{g}{b}=\sum_{t=0}^{\min(a,b)}\binom{a+b-t}{a}\binom{a}{t}\binom{g}{a+b-t},
\]
which counts the size $t$ of the intersection of two subsets. For contraction, the terms merging adjacent gaps $i,i+1$ have sign $(-1)^i$ and new exponent $a_i+a_{i+1}+1$ by the binomial convolution over the omitted position. The projected inner product is the raw one minus $1/n$ times the contracted one.

For (T4), the raw gap exponents total two and the contracted exponents total three. The three raw products are linear combinations of $\binom n{c+2-t}$ for $0\le t\le2$, and the contracted products are combinations of $\binom n{c+3-t}$ for $0\le t\le3$. As functions of $k$ their coefficients are polynomials of degree at most six and eight, respectively. To see this, group the gap indices into consecutive pairs. In a raw product at most four indices occur. Fix the order and equality pattern of their pair numbers and their parities. The product of column coefficients is a polynomial of degree at most two in the pair numbers and $k$. A contracted monomial involves at most three indices, each preimage obtained by splitting one of its nonzero exponents between the adjacent gaps merged in contraction. The preimage gap indices are affine in the chosen indices on each order pattern, with parity determined there. Thus the same argument applies, with at most six indices in a product and with a possible final unpaired gap. For a fixed pattern, summing a degree-$b$ polynomial over $s$ distinct ordered pair indices gives a polynomial of degree at most $s+b$. For example, write the increasing indices as gaps between choices and expand powers in the binomial basis. The binomial sum then has at most $s+b$ as its lower argument and applies also when there are fewer than $s$ available pairs. This justifies the bounds for every $k\ge1$.

Multiply the desired identity (T4) by $n(c+1)(c+2)(c+3)/\binom nc$. Each side is now a polynomial of degree at most eleven in $k$ and at most three in $m$. For the gap calculation this follows from the coefficient bounds and $\binom{n}{c+s}/\binom nc=(m)_{\underline{s}}/((c+1)\cdots(c+s))$ for $0\le s\le3$. The certificate in Appendix A computes the raw and contracted gap inner products by the identities above and checks equality at exactly $k=1,\ldots,12$ and $m=0,\ldots,3$. These 48 exact evaluations certify the polynomial identity. One can verify the trace and discriminant in (T5) directly from (T3) and (T4). 

For (T7), the coefficients of $\binom nj$ in the raw and contracted pair products are as follows. These follow from the same three gap operations.

| Inputs | Raw | Contracted |
| --- | --- | --- |
| $\mathbf1,\mathbf1$ | $\binom n2$ | $2\binom n2+2\binom n3$ |
| $\mathbf1,f$ | $4\binom n5$ | $20\binom n5+20\binom n6$ |
| $f,f$ | $4\binom n5+50\binom n6+142\binom n7+112\binom n8$ | $10\binom n5+220\binom n6+1050\binom n7+1680\binom n8+840\binom n9$ |

### 5.6. A single double and exterior degree three

We now establish the exterior-power assertions of Theorem 2 for $k=1$. Label a triple $0,1,2$ and a double $3,4$ in their respective internal orders, and label the $m=n-5$ singleton tokens. An increasing placement is a bijection from all tokens to the positions $0,\ldots,n-1$ that respects the internal orders in the triple and double. Let $T$ be the sum of those bijections, viewed as permutation matrices in the representation under consideration once the token and position bases are identified. For a fixed permutation $w$ of the positions, the coefficient of $w$ in $TT^*$ counts placements $x$ for which $wx$ is also increasing. Each set partition counted by $\mathrm{noninv}_{(3,2,1^m)}(w)$ gives exactly $m!$ such placements, since its singleton blocks can be labeled in any order. Consequently $\nu_{(3,2,1^m)}=TT^*/m!$. This is the stable-placement form of the source's Gram factorization. [Reiner, Saliola and Welker, Proposition 2.15](https://arxiv.org/abs/1102.2460v2)

In the $r$th exterior power let $u$ be the sum of the position basis vectors. Write $\iota_u$ for contraction by $u$. Its adjoint is exterior multiplication by $u$, and
\[
 P=I-\frac1n u\wedge\iota_u
\]
is the orthogonal projection onto $\bigwedge^r(u^\perp)$. This follows from $\iota_u(u\wedge f)=nf-u\wedge\iota_u f$. Let $R$ be reversal of positions acting on exterior vectors. Let $J$ reverse the ranks inside the triple and double and fix the singleton tokens. The placement bijection $x\mapsto R x J$ shows $RT=TJ$. Thus $\nu_{(3,2,1^m)}$ commutes with $R$ and preserves the reversal-odd subspace of $\bigwedge^r(u^\perp)$. Write $P_-=P(I-R)/2$ for the projection onto this subspace.

Let $F=T/m!$. The normalized operator $\nu_{(3,2,1^m)}/m!$ is $FF^*$. For a subset $A$ of the five core tokens of size $r$, put $f_A=F e_A$, using increasing order for the exterior basis. This column counts signed placements of the core tokens with no singleton labels to track. Columns with two or more singleton tokens vanish because transposing two such labels reverses the input wedge sign and permutes the placements. For $r-1$ core tokens indexed by $D$, columns $F(e_D\wedge e_s)$ are identical over the $m$ singleton labels $s$. Also $P_-F(e_D\wedge u)=0$, since $F$ commutes with exterior multiplication by $u$ between degrees and $P_-$ kills its image. With $B$ the incidence matrix of the map $e_D\mapsto u_{\mathrm{core}}\wedge e_D$, where $u_{\mathrm{core}}$ is the sum of the five core token basis vectors, the contribution of the singleton columns is therefore determined by $B$. In detail, their sum over $s$ equals $-P_-F(e_D\wedge u_{\mathrm{core}})$, whose sign relative to $-P_-F(u_{\mathrm{core}}\wedge e_D)$ depends only on $r$. If $C$ has columns $P_-f_A$, the normalized operator on the odd subspace is
\[
 C(I+BB^{\mathsf T}/m)C^{\mathsf T}\quad(m>0).
\tag{U1}
\]
For $m=0$ it is $CC^{\mathsf T}$.

#### Two nonzero eigenvalues

Take $r=3$ and $n\ge6$. For an increasing triple of positions let $g_0,g_1,g_2,g_3$ be its four gaps, including the two outer gaps. Their sum is $n-3$. Define two vectors by their entries
\[
 U=2\binom{g_0}{2}+2\binom{g_3}{2}+(g_0+g_3)(g_1+g_2),\qquad
 V=g_2g_3-g_1g_2+g_0g_3+g_0g_1.
\]
Both are invariant under reversal of the gaps. Position reversal on a sorted three-element exterior basis vector also contributes a sign $-1$, so $U$ and $V$ are reversal-odd. The constant exterior vector $H$ with all entries $\binom{n-3}{2}$ is killed by $P$, since it is $u\wedge$ the constant two-index vector with that same entry.

The next table computes $F$ on the unnormalized odd basis in the core-token domain. In a label such as $013$, the three digits denote the exterior basis vector with those indices.

| Odd input | Image under $F$ |
| --- | --- |
| $012$ | $H$ |
| $013+124$ | $U$ |
| $014+123$ | $2H-U$ |
| $023+024$ | $0$ |
| $034+234$ | $H-V$ |
| $134$ | $V$ |

To obtain an entry of the table, take the ten interleavings of the ordered core triple and double. For each interleaving, record the ordered slots of the three marked tokens, let $h_j$ count unmarked tokens in gap $j$, and add $\prod_j\binom{g_j}{h_j}$ times the sign of the permutation that sorts the three marked slots. For example, input $013+124$ gives coefficient two on each outer same-gap term and coefficient one on each outer-inner pair of gaps, giving $U$.

Write $D$ for the matrix with columns $PU,PV$. The table gives $C=DL$, where the first row of $L$ has entries $1/2$ at $013,124$ and $-1/2$ at $014,123$, and the second has entries $-1/2$ at $034,234$ and $1$ at $134$. The other entries vanish. The incidence definition gives
\[
 W=L(I+BB^{\mathsf T}/m)L^{\mathsf T}
   =\begin{pmatrix}1&0\\0&3/2\end{pmatrix}
     +\frac3{n-5}\begin{pmatrix}1&1\\1&1\end{pmatrix}.
\tag{U2}
\]
Indeed $LL^{\mathsf T}$ is the displayed diagonal matrix, and the two rows of $LB$ both have squared norm three and inner product three. The nonzero spectrum of (U1) is that of $WD^{\mathsf T}D$.

Here are the inner-product calculations for $G=D^{\mathsf T}D$. With $b_j=\binom{n}{j}$, the raw and contracted inner products are

| Inputs | Raw inner product | Inner product after contraction by $u$ |
| --- | --- | --- |
| $U,U$ | $12b_5+104b_6+156b_7$ | $50b_5+636b_6+1698b_7+1176b_8$ |
| $U,V$ | $2b_5+28b_6+42b_7$ | $20b_5+216b_6+516b_7+336b_8$ |
| $V,V$ | $4b_5+16b_6+16b_7$ | $10b_5+92b_6+190b_7+112b_8$ |

For the raw inner product, expand the product of two binomial gap monomials with
\[
 \binom{g}{a}\binom{g}{b}=\sum_{k=\max(a,b)}^{a+b}
   \binom{k}{a}\binom{a}{a+b-k}\binom{g}{k}.
\]
For $r$ selected positions, the sum of $\prod_j\binom{g_j}{k_j}$ over all their gap vectors is $\binom{n}{r+\sum_j k_j}$ by the binomial generating function. For a contracted inner product first apply contraction to each monomial. It merges adjacent indices $h_j,h_{j+1}$ into the index $h_j+h_{j+1}+1$ with coefficient $(-1)^j$, numbering slots from zero. This uses $\sum_{t=0}^{G-1}\binom{t}{a}\binom{G-1-t}{b}=\binom{G}{a+b+1}$ for an available gap of length $G$. Then use the same gap sum with $r=2$. Subtracting $1/n$ times the contracted inner product from the raw inner product gives
\[
 G=\frac{(n+1)(n-1)(n-2)(n-3)(n-4)}{2520}
 \begin{pmatrix}
  (9n^2-49n+90)/2 & 30-13n\\
  30-13n & n^2-2n+20
 \end{pmatrix}.
\tag{U3}
\]

Set $q=(n+1)n(n-1)(n-2)(n-3)(n-4)/2520$. Equations (U2) and (U3) give
\[
\begin{aligned}
 \operatorname{tr}(WG)&=q(6n-11),\qquad
 \det(WG)=q^2\frac{27n^2-66n-240}{4},\\
 \operatorname{tr}(WG)^2-4\det(WG)&=q^2(9n^2-66n+361).
\end{aligned}
\tag{U4}
\]
The determinant is positive for $n\ge6$. Thus the two eigenvalues on this image in the original normalization are
\[
 \frac{(n-5)!\,q}{2}\left(6n-11\ \pm\sqrt{(3n-11)^2+240}\right).
\]
Any eigenvalue in this representation occurs in the regular representation, by complete reducibility over $\mathbb C$.

#### The exceptional degrees

For $n\ge5$, the integer $x=3n-11$ is positive. If $x^2+240=y^2$ with $y>0$, then $y$ and $x$ have the same parity. The two positive integers $a=(y-x)/2$ and $b=(y+x)/2$ satisfy $ab=60$ and $b-a=3n-11$. The factor pairs with $a\le b$ are $(1,60),(2,30),(3,20),(4,15),(5,12),(6,10)$. The resulting integer degrees at least five are $13,6,5$.

For those three degrees use (U1) with $r=2$, with no singleton term when $n=5$. Here is the full finite computation. List the ten core interleavings, and for each increasing five-subset of positions place the five tokens in that order. For each core pair add its oriented image to its column. For each marked core token and a marked singleton, add the oriented images over all unused positions to a separate column. Apply $P_-$ to each column. Form the matrix of pairwise inner products, with row weight one for core-pair columns and $1/m$ for the accumulated singleton columns when $m>0$. These weights follow because the singleton columns are identical, and each accumulated column is $m$ times a single such column. This weighted Gram matrix has the same nonzero spectrum as the normalized operator. If $t_j$ is its $j$th power trace, its first three elementary symmetric functions are $t_1$, $(t_1^2-t_2)/2$, and $(t_1^3-3t_1t_2+2t_3)/6$. The exact values are as follows.

| $n$ | First | Second | Third | Quadratic discriminant |
| --- | ---: | ---: | ---: | ---: |
| 5 | 30 | 140 | 0 | 340 |
| 6 | 626 | 43,248 | 0 | 218,884 |
| 13 | 4,537,962 | 1,065,873,451,500 | 0 | 16,329,605,307,444 |

The irrationality at $n=5$, for the type $(3,2)$, was recorded by Grinberg. [Grinberg, §3.1, p. 15](https://darijgrinberg.gitlab.io/algebra/da2026.pdf#page=15)

The Gram operator is positive semidefinite, so the positive second and vanishing third elementary symmetric functions certify rank two. The three discriminants lie strictly between the squares of, respectively, $18$ and $19$, $467$ and $468$, and $4{,}040{,}990$ and $4{,}040{,}991$. Multiplying the operator by $(n-5)!$ preserves irrationality. This completes the proof.

## 6. Irrationality for one block of size four

### 6.1. Alternating-pair columns

Label the blocks and the tokens within each block. Let $T$ be the sum of the placements of the tokens into the deck which are increasing within each block. The coefficient of $w$ in $TT^*$ counts placements $x$ for which $wx$ is also increasing on each block. Each eligible set partition admits $k!m!$ such labellings. Consequently
\[
\nu_{(4,2^k,1^m)}=\frac{TT^*}{k!m!}.
\tag{A1}
\]
Here $*$ is induced by inversion in the group algebra and acts as the adjoint in an orthogonal representation. This is the placement form of the source's factorization. [Reiner, Saliola and Welker, Proposition 2.15](https://arxiv.org/pdf/1102.2460v2#page=15)

Let $u=\sum_{i=0}^{n-1}e_i$ in the permutation representation $\mathbb R^n$. Its zero-sum subspace is $V_0=u^\perp$. On exterior pairs the orthogonal projection onto $\bigwedge^2 V_0$ is $P=I-u\wedge\iota_u/n$, where $\iota_u$ is contraction. Let $R$ be position reversal and $J$ the simultaneous reversal of the token order within each block. The bijection $x\mapsto RxJ$ of placements shows that $RT=TJ$. Thus $TT^*$ commutes with $R$. We project the columns of $T$ first onto the $+1$ eigenspace of $R$ and then apply $P$. On a sorted pair $i<j$, the first projection antisymmetrizes the three gaps $(i,j-i-1,n-j-1)$ under interchange of the outer gaps. The two projections commute, and $P$ commutes with every permutation because each one fixes $u$.

Write $M=15\binom n6$ and use the projected columns of $MT/|T|$, where $|T|$ denotes the number of placements. This gives a positive rational multiple of (A1). The marginal law of the placements of the one or two blocks containing specified tokens is uniform on the increasing placements of those blocks alone. Indeed one can extend each such placement in the same number of ways by labeling the remaining positions.

For a pair of marked tokens, let an unnormalized marginal be the signed sum of the placements of their blocks alone onto the $n$ positions. Define $A$ as the projected unnormalized marginal for a singleton followed in the input wedge by the first token of the four-block. Define $B$ as the projected unnormalized marginal for the first token of a double followed by the first token of the four-block. The definition of $A$ uses the singleton-and-four marginal even on decks with no singleton blocks. Put $d=n-5$, $X=dA$, and $Y=B$.

Before normalizing each marginal, the projected columns are given by the following table. Within each indicated block the ranks start at zero. For different blocks use the smaller block first in the input wedge. Reversing this order only negates the column.

| Marked tokens | Projected unnormalized marginal |
| --- | --- |
| Neither token in the four-block | $0$ |
| Both in the four-block, in order $01,02,03,12,13,23$ | $A/(n-4)$ times $(n-2,-2,0,0,2,2-n)$ |
| A singleton and four-block ranks $0,1,2,3$ | $A,-A,-A,A$ |
| Double rank $0$ and four-block ranks $0,1,2,3$ | $Y,X-3Y,-2X+3Y,X-Y$ |
| Double rank $1$ and four-block ranks $0,1,2,3$ | $X-Y,-2X+3Y,X-3Y,Y$ |

Here is an exact certificate for the table. For each interleaving of the marked tokens' complete blocks, put the marked tokens at the given positions $i,j$, ordered by position. If the unmarked ranks of the interleaving have counts $(a,b,c)$ before, between and after, its contribution is
\[
 \epsilon\binom{x}{a}\binom{y}{b}\binom{z}{c},\qquad
 (x,y,z)=(i,j-i-1,n-j-1),
\]
where $\epsilon$ is $1$ if the two specified input ranks appear in their input wedge order and $-1$ otherwise. Subtract the reversed-gap value and divide by two. This constructs every unprojected column from at most 15 interleavings. Two such pair vectors agree after $P$ exactly when the curl of their difference vanishes. For a vector with entries $f(i,j)$, the curl is $f(i,j)+f(j,\ell)-f(i,\ell)$ for $i<j<\ell$. A vector with zero curl has entries $v_j-v_i$ by taking $v_0=0$ and $v_j=f(0,j)$, so it lies in $u\wedge V_0$.

For a triple of positions with four gaps $(a,b,c,d')$, the three relevant pair gaps are $(a,b,c+d'+1)$, $(a+b+1,c,d')$ and $(a,b+c+1,d')$, with $n=a+b+c+d'+3$. After clearing $n-4$, the curl identities in the table are polynomials of total degree at most five in those four gaps. They are certified by evaluation at $(3,0,0,0)+\alpha$ for $\alpha\in\mathbb Z_{\ge0}^4$ and $\sum \alpha_i\le5$. In the product binomial basis of shifted variables, evaluation at an index $\alpha$ sees only basis indices coordinatewise at most $\alpha$, and the diagonal values are one. Thus this simplex is unisolvent. The replay evaluates the 26 identities, including the cases with neither marked token in the four-block.

The normalizing placement counts for one four-block, a singleton and four-block, and a double and four-block are $\binom n4$, $5\binom n5$, and $M$, respectively. Divide the table by the relevant count and multiply by $M$. The resulting column coefficients in the basis $X,Y$ have outer-product sum
\[
 W=\begin{pmatrix}
 n(n-2)/2+10k & -20k\\
 -20k & 40k
 \end{pmatrix}.
\tag{A2}
\]
Indeed the inside-four columns contribute $((n-2)^2+4)/2$ to the first diagonal entry. Each singleton contributes one to that entry. Each double contributes the matrix with entries $12,-20,40$. Substitute $m=n-4-2k$.

### 6.2. The alternating discriminant

Set
\[
 a_0=\frac{(n+1)(n-1)(n-2)(n-3)(n-4)^2}{480},\qquad
 r=\frac{42-n}{84},\qquad
 j=\frac{n(n+2)(n+3)(27n-112)}{105840(n-4)(n-5)} .
\]
The Gram entries of $A,B$ are $a_0$, $a_0dr$, and $a_0d^2(r^2+j)$, in order. These identities follow from the same interleaving formula and $P$. For sorted pair vectors $L,K$ before applying $P$, the projected product is $\langle L,K\rangle-\langle \iota_u L,\iota_u K\rangle/n$. Summing a monomial $\prod_{i=1}^3\binom{g_i}{a_i}$ over gaps of sorted pairs gives $\binom n{2+\sum a_i}$ by binomial generating functions. The raw products have degree at most eight in the gaps. A contracted pair polynomial of degree at most four becomes a polynomial of degree at most five in the remaining position and $n$, since it sums over partner positions on either side. Summing a product of two contractions over the remaining position raises the degree by at most one. For example, each such summation can be evaluated on the basis of powers by the identity $\sum_{i=0}^{z-1}\binom i a=\binom z{a+1}$. Thus after multiplication by $n$ the Gram identities are polynomials of degree at most eleven. The displayed expressions have this bound as well, as the factors of $n-4$ and $n-5$ in the denominators cancel. The replay evaluates both sides at exactly $n=6,\ldots,17$.

Replace $Y$ by $Y-rX$. In this orthogonal basis the Gram matrix is $a_0d^2\operatorname{diag}(1,j)$ and the matrix of column weights (A2) becomes
\[
 W'=\begin{pmatrix}
 n(n-2)/2+5kn^2/882 & -10kn/21\\
 -10kn/21 & 40k
 \end{pmatrix}.
\]
In particular the basis vectors are independent because $a_0>0$ and $j>0$ for $n\ge6$. The restriction of the projected Gram operator to their span has matrix $W'$ times their diagonal Gram matrix. Its discriminant, divided by the positive square $(a_0d^2)^2$, is
\[
 (W'_{11}-jW'_{22})^2+4j(W'_{12})^2 .
\]
Multiplying by the square of $2646(n-4)(n-5)/n$ gives
\[
\begin{aligned}
 D(n,k)&=\big[1323(n-2)(n-4)(n-5)-2k(6n^3+79n^2-349n-336)\big]^2\\
 &\quad+60k^2 n(n+2)(n+3)(27n-112)(n-4)(n-5).
\end{aligned}
\tag{A3}
\]
Both expressions for the scaled discriminant are polynomials of degree at most six in $n$ and two in $k$. The replay checks the identity at $n=6,\ldots,12$ and $k=0,1,2$. Therefore a nonsquare $D(n,k)$ proves that (A1) has irrational eigenvalues on this subspace. Every eigenvalue of a group algebra element in a finite group representation occurs in the regular representation, since each irreducible representation occurs there. All scalar normalizations used here were positive rational numbers.

### 6.3. Fixed numbers of singletons

Write $P_m(n)=D(n,(n-m-4)/2)$, an integer polynomial because $2k$ is replaced by $n-m-4$ and $60k^2$ by $15(n-m-4)^2$. Define
\[
\begin{split}
8F_m(n)={}&168n^4-(168m+4144)n^3+(448m+292964)n^2\\
 &+(306572m+406448)n+306180m^2+6693288m-184864813 .
\end{split}
\]
The coefficients of $n^8$ through $n^4$ in $P_m-F_m^2$ vanish by expansion, so the difference has degree at most three in $n$. The replay checks this cancellation via fourth differences in $n$ at nine consecutive integer arguments for each of $m=0,\ldots,4$. A fourth difference is of degree at most four in $n$ and at most four in $m$, so the grid certifies the cancellation for all $m$.

For integer $n,m$, the integer $8F_m(n)$ is odd, so $F_m(n)$ is at distance at least $1/8$ from every integer. For fixed $m$, $F_m(n)$ is eventually positive and has leading term $21n^4$, while $P_m(n)-F_m(n)^2$ is cubic at most. Thus the difference of the positive square root of $P_m(n)$ from $F_m(n)$ is $O_m(1/n)$. This excludes squares for all sufficiently large admissible $n$. For an explicit threshold, let $S_m$ be the sum of the absolute values of the coefficients of $P_m-F_m^2$. The displayed formula gives $F_m(n)>20n^4$ for $n\ge1000(m+1)$. For these $n$ the difference of the two roots is at most $S_m/(20n)$, so $n>2S_m/5$ suffices as well. This proves the eventual assertion of Theorem 3.

For $m=0,1$, $(n-4-m)^2$ divides $P_m(n)$. After removing it the sextic is $C_m(n)^2-E_m(n)$, with the following polynomials.

| $m$ | $C_m(n)$ | $E_m(n)$ |
| --- | --- | --- |
| 0 | $21n^3-434n^2+69769n/2+190344$ | $3754249905n^2/4+13522112520n+36046801980$ |
| 1 | $21n^3-434n^2+69013n/2+261660$ | $3515377845n^2/4+18223886940n+68346709200$ |

For $n\ge50{,}000{,}000$, both satisfy $C_m(n)>20n^3$ and $0<E_m(n)<10^9n^2$. In particular $E_m(n)<C_m(n)-1/4$, so the root of the sextic lies in $(C_m(n)-1/2,C_m(n))$. For admissible even $n$ when $m=0$, $C_0(n)$ is an integer. When $m=1$, admissible $n$ is odd and $C_1(n)$ is a half-integer. Neither interval contains an integer.

For $6+m\le n<50{,}000{,}000$ and $n\equiv m\pmod2$, the modular certificate retains an index $n$ only if the corresponding sextic is a square or zero modulo every prime from 11 through 199 (both endpoints inclusive). The final survivor count is zero for each $m$. Appendix A specifies the exact inputs and algorithm. This proves the zero- and one-singleton cases of Theorem 3.

### 6.4. The symmetric discriminant

Write
\[
 F(n,k)=[15(n-4)+10k(n-3)]^2+96k^2(n+3)(n-2).
\tag{S1}
\]


Use the space of unordered pairs of distinct positions, with its orthonormal pair basis. Let $R$ be position reversal and let $P$ project onto the space of functions with all vertex sums zero. The orthogonal complement consists of additive functions $f_{ij}=a_i+a_j$. For an odd pair vector $f$ under $R$, put $r_i(f)=\sum_{j\ne i} f_{ij}$. Then $\sum_i r_i(f)=0$ and
\[
 (Pf)_{ij}=f_{ij}-\frac{r_i(f)+r_j(f)}{n-2}.
\tag{S2}
\]
Indeed, the additive function in the second term has vertex sums $r_i(f)$. The placement operator $T$ intertwines position reversal and internal rank reversal, so $TT^*$ preserves the odd subspace. The projection $P$ is equivariant under all permutations. We use the columns of $MT/|T|$ on pairs, projected to the intersection of these subspaces, where $M=15\binom n6$ and $|T|$ is the number of placements. The Gram operator is a positive rational multiple of $\nu_{(4,2^k,1^m)}$ on this intersection by the placement factorization.

For marked ranks in one or two blocks, take the placements of those blocks alone. This is the correct marginal because every placement of those blocks has the same number of completions. For $i<j$, put $(x,y,z)=(i,j-i-1,n-1-j)$. An interleaving with $a,b,c$ unmarked tokens before, between and after the two marked ranks gives $\binom{x}{a}\binom{y}{b}\binom{z}{c}$. To take the odd part, subtract the value at $(z,y,x)$ and divide by two. Define $A$ to be the projection by $P$ of this unnormalized odd marginal for a singleton and the first token of the four-block. Define $Y$ the same way for the first tokens of a double and the four-block. Put $X=(n-5)A/2$. These vectors are defined even on decks with no singleton blocks.

The following are the coefficients of the normalized, projected columns. Ranks start at zero. The all-zero row includes the case of two tokens from the same double.

| Marked ranks | Columns |
| --- | --- |
| Neither rank in the four-block | $0$ |
| Four-block ranks $01,02,03,12,13,23$ | $(n-4)X\cdot(1,-2,0,0,2,-1)$ |
| Singleton and four-block ranks $0,1,2,3$ | $X,-3X,3X,-X$ |
| Double rank $0$ and four-block ranks $0,1,2,3$ | $Y,-2X-Y,4X-Y,-2X+Y$ |
| Double rank $1$ and four-block ranks $0,1,2,3$ | $2X-Y,-4X+Y,2X+Y,-Y$ |

To verify the table, compare the three sums $f_{ij}+f_{hl}$, $f_{ih}+f_{jl}$ and $f_{il}+f_{jh}$ for ordered positions $i<j<h<l$, using the difference between the two sides of each identity. These sums agree for all quadruples exactly for additive functions. To see the reverse implication, fix $r,s$ and use the equalities to show that $f_{ir}-f_{is}$ is constant outside $r,s$. Choose $a_r,a_s$ with this difference and sum $f_{rs}$. Set $a_i=f_{ir}-a_r$ at the other positions, and use $f_{ij}+f_{rs}=f_{ir}+f_{js}$ to finish. Thus the contrast test is equivalent to equality after applying $P$.

The placement counts for the three nonzero rows are $\binom n4$, $5\binom n5$ and $15\binom n6$, respectively. Dividing by those counts and multiplying by $M$ gives the respective factors $(n-4)(n-5)/2$, $(n-5)/2$ and $1$. Cancel the common factor $(n-4)(n-5)/2$ or $(n-5)/2$ for the rows that use those factors. The resulting contrast identities have total degree at most four in the five gaps about the four positions. For each double and four-block pair this bound uses the degree-three marginal defining $A$ multiplied by $(n-5)/2$. The exact certificate evaluates both contrasts at $(2,0,0,0,0)+\alpha$ for every nonnegative integer five-tuple $\alpha$ of total size at most four. The product binomial basis of the shifted variables shows the grid is unisolvent. Its evaluations in increasing total degree are triangular with diagonal one. There are 126 grid points and 26 column identities.

In the basis $X,Y$, summing the column outer products gives the weight matrix
\[
 \begin{pmatrix}10(n-4)(n-2)+8k&-8k\\-8k&8k\end{pmatrix}.
\]
The inside-four columns contribute $10(n-4)^2$ to the first diagonal entry, each singleton contributes $20$, and each double contributes the entries $48,-8,8$. The displayed matrix uses $m=n-4-2k$.

Put
\[
 g=\frac{(n-5)^2\binom{n+2}{7}}{8(n-2)},\qquad j=\frac{(n+3)(n-2)}6.
\]
The Gram entries of $X,Y$ are $g,(n-1)g,((n-1)^2+j)g$ in order. For the degree certificate, use the unprojected vectors $f,h$ defining $X,Y$ and the identity
\[
 (n-2)\langle Pf,Ph\rangle=(n-2)\sum_{i<j}f_{ij}h_{ij}-\sum_i r_i(f)r_i(h).
\]
Both vectors are gap polynomials of degree at most four. The pair sum has degree at most ten in $n$. Each vertex sum is a polynomial of degree at most five in $i,n$, by summing separately over partners to its left and right. Every such sum follows by expanding in binomial polynomials and using $\sum_{i=0}^{x-1}\binom ia=\binom x{a+1}$. The final sum over $i$ has degree at most eleven. After multiplication by $n-2$, the claimed expressions are also polynomials of degree at most eleven. The certificate evaluates the three identities at $n=6,\ldots,17$.

Now set $Z=Y-(n-1)X$. In the orthogonal basis $X,Z$ the Gram matrix is $g\operatorname{diag}(1,j)$ and the weight matrix has entries
\[
 a=10(n-4)(n-2)+8k(n-2)^2,\qquad b=8k(n-2),\qquad c=8k
\]
on its first diagonal, off diagonal and second diagonal, respectively. Both matrices are positive definite for $n\ge6$ and $k\ge1$. The restriction to this two-dimensional image has discriminant $g^2[(a-jc)^2+4jb^2]=[2g(n-2)/3]^2 F(n,k)$ by expansion. An eigenvalue in a finite group representation occurs in the regular representation because every irreducible occurs there. An integer with rational square root has integer square root, so a nonsquare in (S1) gives irrational eigenvalues of the shuffle.

### 6.5. The divisor bound

Set $a_0=7n-9$, $b_0=75(n-4)(n-3)$ and $C=5400(n-4)^2(n+3)(n-2)$. The leading coefficient of $F(n,k)$ in $k$ is $4a_0^2$. Completing the square gives
\[
 a_0^2 F(n,k)=(2a_0^2 k+b_0)^2+C.
\tag{S3}
\]
If $F(n,k)=y^2$, take the positive factors $u=a_0 y-(2a_0^2 k+b_0)$ and $v=a_0 y+(2a_0^2 k+b_0)$. Conversely, for each positive divisor pair $uv=C$ with $u<v$, use
\[
 k=\frac{v-u-2b_0}{4a_0^2},\qquad y=\frac{u+v}{2a_0}.
\]
Keep the pairs for which both values are integers and $1\le k\le (n-4)/2$. Equation (S3) proves that this lists precisely the admissible $k$ with a square symmetric discriminant. Requiring the alternating discriminant to be square gives a second necessary test.

Write $\tau$ for the number of divisors. The count at fixed $n$ is at most $\tau(C)\le \tau(5400)\tau(n-4)^2\tau(n+3)\tau(n-2)$. By Hölder with exponents $2,4,4$, the sum of this bound is $O(N(1+\log N)^{15})$. Indeed $\tau(d)^4\le d_{16}(d)$, where $d_{16}$ counts ordered factorizations with 16 positive factors. At a prime power this is $(e+1)^4\le\binom{e+15}{15}$, by induction using $(x+1)^4\le (x+15)x^3$ for $x\ge1$. Summing $d_{16}$ up to $X$ and summing the reciprocal of each of the first 15 factors gives at most $X(1+\log X)^{15}$. This proves Theorem 4. It also implies the weaker bound $O(N^{5/3}(1+\log N)^{2/3})$ from the alternating discriminant alone.

### 6.6. An infinite square locus and its alternating witness

Take $n=14t+4$, $k=3t$, $m=8t$ with $t\ge1$. Equation (S1) gives $F(n,k)=[t(42n+96)]^2$. In contrast, the alternating discriminant (A3) reduces on this line to $(6t)^2 L(n)$, where
\[
\begin{aligned}
 L(n)={}&(-6n^3+3008n^2-21260n+31206)^2\\
 &+15n(n+2)(n+3)(27n-112)(n-4)(n-5).
\end{aligned}
\tag{S4}
\]
Write $L(n)=H(n)^2-E(n)$ with
\[
\begin{aligned}
H(n)&=21n^3-938n^2+401065n/2+5904164,\\
E(n)&=113989510705n^2/4+2369280615380n+34858178724460.
\end{aligned}
\]
For $n\ge 10^9$ we have $H(n)>20n^3$ and $0<E(n)<29\cdot10^9 n^2<2H(n)-1$. Since $n$ is even on the line, $H(n)$ is an integer and $L(n)$ lies strictly between $(H(n)-1)^2$ and $H(n)^2$. Below $10^9$, test the $71{,}428{,}571$ positive indices $t$ in $n=14t+4$. For each prime from 11 to 53 inclusive, discard the residue classes $t\bmod p$ for which $L(14t+4)$ is outside $\{i^2\bmod p:0\le i<p\}$. This leaves $206{,}591$ indices. Taking the integer square root of the positive value $L(14t+4)$ at each of those indices yields zero squares. The arithmetic proof and finite certificate together give the all-degree assertion on this line.

## Appendix: Verification

## Carried forward
| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.25021058 | Hook-operand classification, Theorem 1 of the first edition | §§2.1–2.3 and Appendix A replay |
| Stage 2 | Mixed-type noncommutativity criteria, Theorem 1 | Proposition 5 in §3 and Appendix A replay |
| Stage 2 | Alternating-pair rank and eigenvalue, Proposition 2 | Proposition 6 in §3.4 and Appendix A replay |
| Stage 5 | Noncommutativity with the same two largest parts, Theorem 1 | Proposition 7 in §4 and Appendix A replay |
| Stage 5 | Full commutativity classification, Corollary 2 | Theorem 1, §§2–4 and Appendix A replay |
| Stage 6 | Triple and one double, including exterior-power witnesses, Theorem 1 | Theorem 2, §5.6 and Appendix A replay |
| Stage 7 | Triple and any positive number of doubles, Theorem 1 | Theorem 2, §§5.1–5.5 and Appendix A replay |
| Stage 8 | Size-four fixed-singleton and density results, Theorem 1 | Theorem 3, §§6.1–6.3, and stronger Theorem 4 in §6.5, with Appendix A replay |
| Stage 9 | Symmetric discriminant, divisor criterion, exception bound and the affine family | Theorems 3–4, §§6.4–6.6 and Appendix A replay |

## Certificates and replay

The commutativity proof uses the cited hook eigenbasis and the pair-space arguments in §§2–4. The finite computations for that theorem corroborate the proofs. For the spectral theorems, the stated polynomial degree bounds and unisolvent grids certify the indicated identities for all parameters. The finite spectrum checks and the bounded parts of the square sieves are exact. All scripts use integer and rational arithmetic in Python 3.14.4. The replays ran under Linux x86-64 at niceness 10.

- §2 `nice -n 10 python3 -I -B code/redteam_hook.py`. Direct permutation and set-partition enumeration for 88 admissible hook pairs in degrees four through seven, and 133 two-block expectations.
- §3 `nice -n 10 python3 -B code/stage2_pair_degrees.py`. Contrast degrees and matrices through degree eleven. Direct comparison with the defining coefficients through degree six.
- §4 `nice -n 10 python3 -B code/stage5_legendre.py`. All 796 coefficients in 77 anchor and 14 neighboring overlap comparisons.
- §§5.1–5.5 `nice -n 10 python3 -I -B code/stage7_triple_doubles.py`. Three Gram entries on a 12 by 4 interpolation grid, complete placement checks, and nine exceptional discriminants.
- §5.6 `nice -n 10 python3 -I -B code/stage6_exterior.py`. Direct placement comparison for the two exterior powers and the three exceptional discriminants.
- §§6.1–6.3 `nice -n 10 python3 -I -B code/stage8_four_doubles.py`. Column, Gram and discriminant identities and both fixed-singleton sieves.
- §§6.4–6.6 `nice -n 10 python3 -I -B code/stage9_symmetric_pairs.py`. Symmetric-pair identities, direct group-algebra checks at deck sizes six and seven, divisor filter and the affine-family sieve.

The nine inputs in (T6) for the triple family are evaluated with the rational matrices in (T7). For each input, calculate $d=\operatorname{tr}(W_2G_2)^2-4\det(W_2G_2)$, reduce it to positive coprime numerator and denominator, and test both by integer square roots. None has a rational square root. The exact values are listed below.

| Doubles | Deck size | Reduced discriminant |
| ---: | ---: | ---: |
| 1 | 6 | 54721/324 |
| 1 | 13 | 50400016381/202500 |
| 2 | 20 | 254246778505/18496 |
| 3 | 18 | 10814384116516/1500625 |
| 3 | 52 | 13957168604148693625/271063296 |
| 4 | 33 | 65314385067771136/42575625 |
| 5 | 78 | 619142765912675264689/277222500 |
| 10 | 70 | 375585596219917129825/175986756 |
| 33 | 418 | 540371923158705135707806174864/20499080625 |

For the fixed-singleton certificate, index the admissible sizes as $n=6+m+2i$, $0\le i<24{,}999{,}997$, for each of $m=0,1$. Use the sextics $C_m(n)^2-E_m(n)$ in §6.3. For each prime $p$ from 11 through 199, remove the residue classes $i\bmod p$ for which the corresponding sextic is outside the squares or zero modulo $p$. There are zero survivors for each value of $m$. The affine-family certificate uses (S4) and the index range and prime set given in §6.6.

For a separate finite check on the symmetric-pair reduction, the divisor procedure and direct square-root tests agreed on all admissible pairs through deck size 2,500. There were 238 symmetric-square cases, 178 of them on the affine line. Their alternating discriminants were all nonsquares. The unbounded conclusion off the line is the exception-count bound in Theorem 4.

A separate exact check uses `nice -n 10 python3 -I -B code/redteam9_direct.py`. It tests all 317 admissible pairs through degree eight, 15 matching eigenlines and scalars, ten mixed spectral shapes, and 264 Legendre overlaps. On an Intel Core i5-10400 x86-64 system, the direct check took 34 seconds and the folded-coefficient replay took 1.6 seconds. The archive includes the exact output.

Written proofs with independent machine review and exact arithmetic certificates. Human expert review and Lean kernel verification are pending.

OpenAI Codex (GPT-6, December 2026) derived the arguments, searched the literature and prepared the proofs and certificates. A separate Codex (GPT-6) session independently reviewed the proofs, replayed the certificates and wrote direct exact checks. The author takes responsibility for the content as published.

## References

- Sarah Brauner, Patricia Commins, Darij Grinberg, and Franco Saliola. *A left ideal Gelfand model for the symmetric group*. Working draft, 15 April 2026. [Draft](https://darijgrinberg.gitlab.io/algebra/dyadic.pdf)
- Sarah Brauner, Patricia Commins, Darij Grinberg, and Franco Saliola. *The $q$-deformed random-to-random family in the Hecke algebra*. arXiv:2503.17580v4, 28 October 2026. [Preprint](https://arxiv.org/abs/2503.17580v4)
- Tomás Correia. *Commutativity classification for symmetrized shuffling operators with a hook operand*. Version 1.0, Zenodo, 9 December 2026. [DOI](https://doi.org/10.5281/zenodo.25021058)
- Darij Grinberg. *Tales of the descent algebra*. Richard P. Stanley Seminar in Combinatorics, MIT, 20 March 2026. [Handout](https://darijgrinberg.gitlab.io/algebra/da2026.pdf)
- Nadia Lafrenière. *Eigenvalues of symmetrized shuffling operators*. Séminaire Lotharingien de Combinatoire 82B (2019), Article 78, 12 pp. [Journal](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2019/78.html)
- Nadia Lafrenière. *Valeurs propres des opérateurs de mélanges symétrisés*. PhD thesis, Université du Québec à Montréal, 2019. arXiv:1912.07718v1. [Thesis](https://arxiv.org/abs/1912.07718v1)
- Leonard C. Maximon. *$3j$, $6j$, $9j$ symbols*. NIST Digital Library of Mathematical Functions, Chapter 34, version 1.2.8, 2026. [Equations 34.3.5 and 34.3.19](https://dlmf.nist.gov/34.3)
- Victor Reiner, Franco Saliola, and Volkmar Welker. *Spectra of symmetrized shuffling operators*. Memoirs of the American Mathematical Society 228 (2014), no. 1072. [Publisher DOI](https://doi.org/10.1090/memo/1072) · [Preprint with theorem numbering used here](https://arxiv.org/abs/1102.2460v2)

