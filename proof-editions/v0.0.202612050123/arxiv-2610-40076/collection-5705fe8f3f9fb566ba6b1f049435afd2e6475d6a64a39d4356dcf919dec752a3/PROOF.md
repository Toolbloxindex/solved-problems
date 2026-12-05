# The type $D_4$ Reeb word-coordinate model over $\mathbb C$ has degree-two dimension at most 35 at $q=2$, a counterexample to classical dimension

## Source and exact scope

Antonio Del Donno's problem asks whether the maximal prolongation of the type $D_4$ contact calculus with the Reeb direction adjoined has classical dimension. [*A Dolbeault complex for the contact quantised flag manifolds of type C₂ and D₄*](https://arxiv.org/abs/2610.40076)

The upstream Lean statement comes from the repository at commit `ae27933512517071023c18255fd9dbc80e5a1c98` (statement credited to @marcusbuffett). It asserts that for every nonzero complex parameter that is not a root of unity, the model has the dimensions of an exterior algebra on nine generators in every degree. At $q=2$, the model has at most 35 independent classes in degree two, below the classical value of 36.

This is a supporting result for Del Donno's problem. The upstream comments describe the intended identification with the paper's maximal prolongation. The checked conclusion is confined to the explicit word-coordinate model.

Use nodes $0,1,2,3$, with central node $1$, and write $J=\{0,\ldots,8\}^2$ for the ordered pairs of frame indices. Word coefficients are functions on words in the four nodes. The coefficient space is the complex span of coordinate coefficients from tensor products of two finite-dimensional type-one weight modules with a Levi-fixed input, together with the products of such coefficients. In the model a product is the coordinate coefficient on the tensor product of the two pairs, with the tensor product of their inputs. Levi-fixed means supported in weight zero and annihilated by both the positive and the negative operators at the three outer nodes. The classifying subspace consists of elements of that span that vanish on the empty word and on each of the nine frame expansions. Write $R_q\subseteq\mathbb C^J$ for its image under evaluation on the 81 ordered frame products. Let $I_{q,k}$ be the span of functions of $k$ frame indices obtained by evaluating a relation in $R_q$ on two adjacent indices and setting the function to zero unless all other indices match a prescribed word.

**Counterexample.** The complex parameter $q=2$ is nonzero and is not a root of unity. In the word-coordinate model it gives $\dim_{\mathbb C}(\mathbb C^J/R_2)\le35$. It therefore refutes the assertion that every nonzero $q\in\mathbb C$ with $q^n\ne1$ for all positive integers $n$ satisfies both dimension requirements below.

$$
\dim_{\mathbb C}(\mathbb C^J/R_q)=36
\quad\text{and}\quad
\dim_{\mathbb C}\bigl(\mathbb C^{\{0,\ldots,8\}^k}/I_{q,k}\bigr)=\binom{9}{k}
\quad\text{for every }k\in\mathbb N\text{ with }k\ne2.
$$

## Proof

### Frame and weight module

Write $E_i,F_i$ for the positive and negative operators and $K_i$ for multiplication by $q^{\lambda_i(x)}$ on a basis element $e_x$ of weight $\lambda(x)$. Weights add on tensor products, and the operators act by

$$
E_i(v\otimes u)=E_i v\otimes K_i u+v\otimes E_i u,\qquad
F_i(v\otimes u)=F_i v\otimes u+K_i^{-1}v\otimes F_i u.
$$

A word $w=i_1\cdots i_s$ acts by $E_w=E_{i_1}\cdots E_{i_s}$, so its last letter acts first. The empty word acts as the identity. For a finite word expansion $P=\sum_w a_w w$, evaluation on a coefficient $f$ is $\sum_w a_w f(w)$, counting all terms of the expansion.

For frame indices $0$ through $7$, start with the one-letter word for the central node $1$ and apply the operation $P\mapsto Pi-qiP$ successively along the respective lists

$$
(),\ (0),\ (2),\ (3),\ (0,2),\ (0,3),\ (2,3),\ (0,2,3).
$$

For the ninth expansion, put $t=q+q^{-1}$. Its terms are given below, where strings of digits denote words.

| Coefficient | Words |
| --- | --- |
| $25$ | $13201$ |
| $-25/t$ | $01321,12013,13012,13210,21301,31201$ |
| $50/t^2$ | $10132,21013,31012,32101$ |

An ordered frame product concatenates the words and multiplies their coefficients.

Work over $\mathbb Q$ at $q=2$ for the construction. Use a space $V$ with basis $e_0,\ldots,e_7$. In the table an arrow $y\to x$ means $E_i e_y=e_x$. Reverse the arrows in row $i$ to obtain $F_i$, and assign zero to all unlisted inputs for each operator.

| Node $i$ | Arrows for $E_i$ | Weights $\lambda_i(0),\ldots,\lambda_i(7)$ |
| --- | --- | --- |
| 0 | $1\to0,\ 7\to6$ | $1,-1,0,0,0,0,1,-1$ |
| 1 | $2\to1,\ 6\to5$ | $0,1,-1,0,0,1,-1,0$ |
| 2 | $3\to2,\ 5\to4$ | $0,0,1,-1,1,-1,0,0$ |
| 3 | $4\to2,\ 5\to3$ | $0,0,1,1,-1,-1,0,0$ |

Let $a_{ij}$ be the Cartan matrix, with diagonal 2, entry $-1$ between the central node and each outer node, and entry zero between distinct outer nodes. Lean verifies all five type-one conditions for every $(i,j,x,y)\in\{0,1,2,3\}^2\times\{0,\ldots,7\}^2$. A nonzero $(x,y)$ entry of $E_j$ or $F_j$ has weight change in component $i$ equal to $a_{ij}$ or $-a_{ij}$, respectively. The $(x,y)$ entry of $E_iF_j-F_jE_i$ is zero unless $i=j$ and $x=y$, when it is $(2^{\lambda_i(x)}-2^{-\lambda_i(x)})/(2-2^{-1})$. When $a_{ij}=0$, the like-sign operators commute. When $a_{ij}=-1$, Lean verifies the following entrywise equality for each of $A=E$ and $A=F$.

$$
\bigl(A_i^2 A_j-(2+2^{-1})A_i A_j A_i + A_j A_i^2\bigr)_{xy}=0.
$$

In $T=V\otimes V$ take

$$
v=-2e_0\otimes e_7+e_1\otimes e_6.
$$

Lean checks the weight condition for all four nodes and all 64 tensor coordinates. Every coordinate on the support of $v$ has weight zero. For each of the outer nodes $0,2,3$, Lean also checks that both $E_iv$ and $F_iv$ vanish at all 64 coordinates.

Index the sample coordinates of $T$ in frame order.

$$
(s_0,\ldots,s_8)=
((1,5),(0,5),(1,4),(1,3),(0,4),(0,3),(1,2),(0,2),(0,1)).
$$

For $a=(h,l)\in J$, let $f_a(w)$ be the $(s_h,s_l)$ coordinate of $E_w(v\otimes v)$ in $T\otimes T$. Under the embedding $\mathbb Q\hookrightarrow\mathbb C$, each $f_a$ belongs to the product set in the model. Indeed, the embedding preserves the entries of all actions, since those actions are finite sums of products and the tensor entries also use integer powers of the nonzero parameter. It preserves the type-one identities, and a nonzero complex entry must come from a nonzero rational entry, so the weight-change conditions carry over. It also preserves the two Levi-fixed conditions. Taking four copies of the resulting complex module, with input $v$ in each pair and output at $(s_h,s_l)$, gives the required product coefficient. Induction on word length gives the same coefficient whether the entries are embedded before or after evaluating the word. The embedding therefore also commutes with evaluation on the frame expansions.

### Grading and choice of relations

Give nodes $0,1,2,3$ grades $2,10,50,250$ and give the eight basis positions of $V$ grades

$$
(162,160,150,100,-100,-150,-160,-162).
$$

Grades add on tensor positions and on letters in a word. The machine check over each node and each of the eight output positions verifies that every positive arrow raises grade by that node's grade. A tensor action moves one position in one factor at a time, so it raises the total grade by the same amount. The two support coordinates of $v$ were machine-checked to have grade zero, and hence $v\otimes v$ also has grade-zero support. Inductively, $E_w(v\otimes v)$ is supported in grade equal to the sum of the letter grades of $w$. For the induction step, applying the first letter increases the grade of every surviving coordinate of the suffix action by the grade of that letter.

Lean checks that sample $s_j$ and every word term in frame expansion $j$ have grade $g_j$, for all nine indices.

$$
(g_0,\ldots,g_8)=(10,12,60,260,62,262,310,312,322).
$$

Put $d(h,l)=g_h+g_l$. The coefficient $f_a$ vanishes on words of grade different from $d(a)$, and all terms of the product indexed by $b$ have grade $d(b)$ by concatenation. Thus the rational evaluation $M_{ab}$ of $f_a$ on frame product $b$ is zero whenever $d(a)\ne d(b)$.

The 20 singleton blocks have the following indices.

$$
\begin{gathered}
(0,0),(0,1),(0,2),(0,3),(1,1),(1,4),(1,5),(2,2),(2,4),(2,6),\\
(3,3),(3,5),(3,6),(4,4),(4,7),(5,5),(5,7),(6,6),(6,7),(7,7).
\end{gathered}
$$

The other 13 blocks have two indices each.

$$
\begin{gathered}
\{(0,4),(1,2)\},\ \{(0,5),(1,3)\},\ \{(0,6),(2,3)\},\\
\{(1,7),(4,5)\},\ \{(2,7),(4,6)\},\ \{(3,7),(5,6)\},\\
\{(0,8),(8,0)\},\ \{(1,8),(8,1)\},\ \{(2,8),(8,2)\},\ \{(3,8),(8,3)\},\\
\{(4,8),(8,4)\},\ \{(5,8),(8,5)\},\ \{(6,8),(8,6)\}.
\end{gathered}
$$

The machine checks verify that every selected index has the grade of the first index in its block, that any two of the 33 blocks with the same grade coincide, and that each of the 46 selected indices has grade different from zero and from each $g_j$, $0\le j\le8$. It follows that every selected $f_a$ vanishes on the empty word and on each single frame expansion. Together with product membership, these vanishings place its complex image in the classifying subspace. Evaluating it on all 81 frame products gives a vector in $R_2$. Restrict those vectors to the 46 selected columns. Their entries are the complex images of $M_{ab}$, and the grading makes the restricted matrix block diagonal.

### Integer evaluation and independence

The finite determinant checks use integer arithmetic. Each of the 32 node and output position combinations in $V$ was machine-checked to have only positive-action entries of coefficient 1 in its list of moves and to have weight at least $-1$. The tensor weights of $T$ are therefore at least $-2$. In the action on $T$, scaling the entries by 2 gives the integer multiplier $2^{\lambda_i(x_2)+1}$ for an arrow in the first factor at output $(x_1,x_2)$, and 2 for an arrow in the second factor. In the action on $T\otimes T$, scale the entries by 8. Multiply the already scaled moves in the first copy of $T$ by $2^{\lambda_i(X_2)+2}$ at output $(X_1,X_2)$, and those in the second copy by 4, where $\lambda_i(X_2)$ is the sum of the two weights. Dividing by 8 recovers the tensor action because the pair moves already have the factor 2 and the first-factor multiplier has the additional factor 4.

For an output coordinate $X$ of $T\otimes T$, let $N_w(X)$ be the integer obtained by starting with the coordinates of $v\otimes v$ and using these scaled actions. In detail, $N_{\varnothing}(X)=(v\otimes v)_X$ and

$$
N_{iw}(X)=\sum_{(Y,b)} b\,N_w(Y),
$$

where the sum uses the list of scaled moves from inputs $Y$ to output $X$ for node $i$, with multipliers $b$. Induction on $w$ gives $N_w(X)=8^{|w|}(E_w(v\otimes v))_X$ because each new letter contributes exactly the factor 8.

The machine check on every term of the nine frame expansions verifies that its length is at most 5 and that its coefficient has the form $nq^e/(q+q^{-1})^p$ with integers $n,e,p$ satisfying $e\ge0$ and $0\le p\le2$. Word lengths and exponents add under concatenation, so every term of a pair expansion has $|w|\le10$, $e\ge0$, and $p\le4$. Set $D=8^{10}5^4$. At $q=2$ the contribution of the term $(w,n,e,p)$ to $D M_{ab}$, for $a=(h,l)$, is the integer

$$
n\,2^{e+p}5^{4-p}\,N_w(s_h,s_l)\,8^{10-|w|}.
$$

This follows by substituting $2+2^{-1}=5/2$ and the scaling identity for $N_w$. The computation assigns zero directly to terms whose word ends at an outer node. Such a final letter acts first and kills $v\otimes v$, since the tensor formula expresses its action as a sum of two terms, each with a factor $E_i v=0$.

For each of the 20 singleton indices $a$, the integer sum defining $D M_{aa}$ was machine-checked to be nonzero. For each of the 13 double blocks $\{a,b\}$, Lean verifies the integer inequality

$$
(D M_{aa})(D M_{bb})-(D M_{ab})(D M_{ba})\ne0.
$$

Since $D$ is nonzero, the rational diagonal entries and two-by-two determinants are nonzero. The embedding into $\mathbb C$ is injective and preserves products and differences, so the same tests hold for the complex matrix.

Now suppose a linear combination of the selected relation vectors vanishes. Evaluating at the column of a singleton block leaves just its coefficient times the nonzero diagonal entry, so that coefficient is zero. In a double block, let $\alpha,\beta$ be the two coefficients and write the entries in row order as $(a,b),(c,d)$. The two columns give $\alpha a+\beta c=0$ and $\alpha b+\beta d=0$. Multiplying the first equation by $d$ and subtracting the second times $c$ gives $\alpha(ad-bc)=0$. Multiplying the second by $a$ and subtracting the first times $b$ gives $\beta(ad-bc)=0$. The determinant is nonzero, so both coefficients vanish. This proves independence of all $20+2\cdot13=46$ vectors in $R_2$.

### Dimension obstruction

The coordinate dimension of $\mathbb C^J$ is the cardinality of $J$, machine-checked as $9^2=81$. The dimension bound for an independent family gives $\dim R_2\ge46$. The finite-dimensional quotient formula applies to the subspace $R_2\subseteq\mathbb C^J$ and yields

$$
\dim(\mathbb C^J/R_2)=81-\dim R_2\le35.
$$

The complex number 2 is nonzero. If $2^n=1$ over $\mathbb C$ for a positive integer $n$, injectivity of the real embedding would give the same equality over $\mathbb R$, where $2^n>1$. Thus $q=2$ meets both parameter hypotheses. The proposed universal assertion would give dimension 36 at this parameter, contradicting the bound.

## Lean statements

- `OMA.S_arxiv_2610_40076.main` is the proposed universal assertion. Its first conjunct specifies dimension 36 in degree two, and its second specifies the binomial dimensions for every degree other than two. The declarations `classifying`, `quadraticMap`, `relations`, and `tensorIdeal` in the same namespace define the vanishing conditions, the evaluation map, its image on the classifying subspace, and the degreewise ideal. [Lean statement](statement.lean)
- `OMA.D4Counterexample.vectorModule_typeOne` and `OMA.D4Counterexample.invariantVector_fixed` verify the rational module and its Levi-fixed tensor input. In the same namespace, `row_mem_relations` places the selected complex vectors in the relation space, `entryNum_eq` proves the integer scaling identity, and `single_num_nonzero` and `double_num_nonzero` certify the block tests. [Lean proof](proof.lean)
- `OMA.D4Counterexample.row_independent` proves independence of the selected relations, and `OMA.D4Counterexample.rank_lower_bound` gives the lower bound of 46 on their ambient relation space at $q=2$. `OMA.disproof` combines this rank bound with the quotient dimension formula and the parameter checks at $q=2$ to negate the proposition stated by `OMA.S_arxiv_2610_40076.main`. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2610.40076>) — Antonio Del Donno  
Formal statement — credited to @marcusbuffett
