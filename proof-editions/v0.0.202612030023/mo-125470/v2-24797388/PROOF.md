# The complex convolution algebra of a finite group is commutative exactly when the group is abelian

## Source and exact scope

The source problem asks what information about a locally compact group $G$ is encoded in its reduced group $C^*$-algebra $C_r^*(G)$ that is absent from $L^1(G)$. The theorem below formalizes a supporting observation from the discussion in the finite discrete case. The statement was generated with Codex and submitted by @Genbox. The Lean proof is credited to @Toolbloxindex. [MathOverflow problem 125470](https://mathoverflow.net/questions/125470)

For a finite group $G$ with counting measure, $L^1(G)$ consists of all complex-valued functions on $G$. In Lean, `MonoidAlgebra ℂ G` consists of finitely supported complex-valued functions on $G$, so in this setting it contains all such functions. For $x\in G$, let $\delta_x$ be the function with value $1$ at $x$ and $0$ elsewhere. Convolution is the bilinear multiplication determined by $\delta_x*\delta_y=\delta_{xy}$, with $xy$ taken in that order in $G$.

**Theorem.** For every finite group $G$,

$$
\bigl(\forall a,b\in\operatorname{MonoidAlgebra}_{\mathbb C}(G),\ a*b=b*a\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall x,y\in G,\ xy=yx\bigr).
$$

## Proof

Suppose convolution is commutative. Fix $x,y\in G$ and apply the hypothesis to $\delta_x$ and $\delta_y$. The singleton multiplication rule multiplies the coefficients and takes the ordered product of the indices. Since $1\cdot 1=1$, the resulting equality is $\delta_{xy}=\delta_{yx}$. The index of a singleton with coefficient $1$ is determined by the function. Indeed, evaluating both sides at $xy$ gives $1$ on the left, while the right would give $0$ if $yx\ne xy$. Thus $xy=yx$ for every $x,y\in G$.

Conversely, suppose $xy=yx$ for every $x,y\in G$. This law equips the given group with a commutative group structure using its existing multiplication. Lean then uses the Mathlib result that the monoid algebra over a commutative coefficient ring and a commutative monoid has commutative multiplication. Here $\mathbb C$ is a commutative ring, and the commutative group structure on $G$ supplies the commutative monoid. By bilinearity, the product of functions $a,b$ expands as

$$
a*b=\sum_{x\in G}\sum_{y\in G} a(x)b(y)\,\delta_{xy}.
$$

The sums are finite. Commuting $a(x)$ with $b(y)$ and replacing $xy$ by $yx$ turns each term into the corresponding term of $b*a$ indexed by $(y,x)$. Exchanging the order of summation gives $a*b=b*a$.

## Lean statements

- `OMA.S_mo_125470.main` states the equivalence for every type $G$ equipped with `Group G` and `Fintype G` instances. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_125470.main`. In the forward implication, `MonoidAlgebra.single_mul_single` multiplies two singletons, `one_mul` simplifies the coefficient, and `MonoidAlgebra.single_left_inj` recovers the index using `one_ne_zero`. In the reverse implication, the hypothesis supplies the multiplication law for a local `CommGroup G` instance, and `mul_comm` applies to the resulting commutative monoid algebra. [Lean proof](proof.lean)
