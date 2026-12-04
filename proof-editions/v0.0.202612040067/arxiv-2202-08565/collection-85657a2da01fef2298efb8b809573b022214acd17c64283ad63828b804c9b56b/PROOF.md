# Veronese substitution maps the degree-$t$ piece onto the degree-$td$ piece

## Source and exact scope

In *Complete intersections on Veronese surfaces*, Stefano Canino and Enrico Carlini classify reduced complete intersection sets of points on Veronese surfaces. They also formulate a conjecture about complete intersection subvarieties of any dimension and prove it for the quadratic Veronese threefold. [Source problem](https://arxiv.org/abs/2202.08565)

The homogeneous-piece equality identified in the Lean statement as Lemma 2.3(2) is a supporting result for the source problem. The formal declaration uses the statement from LeftToSolve's open-math-agents repository (commit 08aa66f4de98f295d7f83f4f4cb2e288c4c444b9).

Write $x_0,\ldots,x_n$ for the target variables. An exponent vector $a$ is a vector of nonnegative integers, with total degree $|a|=\sum_{j=0}^n a_j$ and monomial $x^a=\prod_{j=0}^n x_j^{a_j}$. The source ring has one variable $Y_b$ for each vector $b$ with $|b|=d$. Substitution sends $Y_b$ to $x^b$ and fixes the coefficients. In each ring the degree-$r$ homogeneous piece is the vector subspace of polynomials whose monomials with nonzero coefficients have total degree $r$. Each source variable has degree one in this grading, and the zero polynomial belongs to every piece.

Over any algebraically closed field of characteristic zero, take finitely many target variables, at least two, and a positive integer $d$. For every nonnegative integer $t$, substituting the indexing monomials sends degree-$t$ homogeneous polynomials into the degree-$td$ homogeneous piece and reaches every polynomial in that piece.

**Theorem.** Let $K$ be any algebraically closed field of characteristic zero. For all positive integers $n,d$ and all integers $t\ge 0$, let $R=K[Y_b: b\in\mathbb N^{n+1},\ |b|=d]$, let $S=K[x_0,\ldots,x_n]$, and let $\phi\colon R\to S$ be the $K$-algebra homomorphism specified by $\phi(Y_b)=x^b$. If $R_t$ and $S_{td}$ denote the homogeneous pieces of the indicated total degrees, then $\phi(R_t)=S_{td}$ as $K$-subspaces of $S$.

## Proof

### Splitting an exponent vector

If $|a|\ge d$, then $a=b+e$ for nonnegative exponent vectors $b,e$ with $|b|=d$. We prove this by induction on $d$. For $d=0$, take $b=0$ and $e=a$. For the step, suppose $|a|\ge d+1$. Then some coordinate $a_j$ is positive. Let $u_j$ be the vector with a one in coordinate $j$ and zeros elsewhere. Since $u_j\le a$ coordinatewise, $a-u_j$ has nonnegative entries and $(a-u_j)+u_j=a$. Additivity of total degree gives $|a-u_j|=|a|-1\ge d$. The induction hypothesis writes $a-u_j=b'+e$ with $|b'|=d$. Thus $b=b'+u_j$ has degree $d+1$ and $b+e=a$.

### Images of source monomials

For a source exponent vector $\alpha$, write $|\alpha|=\sum_b\alpha_b$. We show that $\phi(cY^\alpha)$ belongs to $S_{|\alpha|d}$ by induction on the finite support of $\alpha$. For empty support the monomial is the constant $c$, which is fixed by $\phi$ and belongs to degree zero. Otherwise choose an index $b$ in the support, put $k=\alpha_b$, and let $\beta$ be obtained by setting that exponent to zero. Then $cY^\alpha=Y_b^k(cY^\beta)$ and
$$
\phi(cY^\alpha)=(x^b)^k\phi(cY^\beta).
$$
The first factor has degree $kd$ because $|b|=d$, and the second belongs to degree $|\beta|d$ by induction. Products of homogeneous polynomials are homogeneous of the sum of their degrees since monomial multiplication adds exponent vectors and hence their total degrees. Here the sum is $(k+|\beta|)d=|\alpha|d$.

### Preimages of target monomials

Let $a$ have degree $td$ and let $c\in K$. We construct a preimage of $cx^a$ in $R_t$ by induction on $t$. If $t=0$, the nonnegative entries of $a$ sum to zero, so $a=0$. The constant $c$ is the required preimage.

For the step, suppose $|a|=(t+1)d=td+d$. Since this is at least $d$, the splitting argument gives $a=b+e$ with $|b|=d$. Additivity gives $|e|=td$, so the induction hypothesis provides $p\in R_t$ with $\phi(p)=cx^e$. The condition $|b|=d$ makes $Y_b$ a source variable. Thus $pY_b$ belongs to $R_{t+1}$ and
$$
\phi(pY_b)=\phi(p)x^b=cx^{e+b}=cx^a.
$$

### Equality of the homogeneous pieces

A homogeneous polynomial is the finite sum of its monomials with their coefficients, and each summand has the specified total degree. By linearity, the inverse image of $S_{td}$ under $\phi$ is a subspace. The source monomial argument puts every degree-$t$ term in this subspace, so closure under finite sums gives $\phi(R_t)\subseteq S_{td}$. Conversely, the preimage argument puts every degree-$td$ term in the image subspace $\phi(R_t)$. This subspace also contains finite sums of those terms, including the empty sum for zero, so $S_{td}\subseteq\phi(R_t)$.

## Lean statements

- `OMA.S_arxiv_2202_08565.VeroneseVariables` indexes the source variables by degree-$d$ exponent vectors on $n+1$ variables, and `OMA.S_arxiv_2202_08565.substitution` defines the algebra homomorphism that sends each variable to its indexing monomial.
- `OMA.S_arxiv_2202_08565.main` states the equality of homogeneous subspaces under the hypotheses in the theorem.
- `veronese_split_degree` gives the exponent-vector splitting, and `veronese_substitution_X` gives the value of substitution on a source variable.
- `veronese_monomial_image` places the image of each degree-$t$ source monomial in the degree-$td$ homogeneous piece. `veronese_monomial_preimage` constructs a homogeneous degree-$t$ preimage of a target monomial of degree $td$.
- `veronese_homogeneous_le` shows that a submodule containing all monomials of a given degree contains the whole homogeneous piece. `OMA.solution` proves the type of `main` by two inclusions, using the inverse image of the target homogeneous piece for the forward inclusion.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
