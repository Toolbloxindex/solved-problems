# The real line gives a counterexample to ind-representability of smooth families

## Source and exact scope

[The MathOverflow problem (2015)](https://mathoverflow.net/questions/220406) asks whether, for every smooth manifold $M$, the presheaf $F_M(S)=C^\infty(S\times M,\mathbb R)$ is a filtered direct limit of representable presheaves. Here the category consists of finite-dimensional, Hausdorff, second-countable smooth real manifolds without boundary, with smooth maps. The presheaf acts on a map $f:S\to Y$ by pullback along $f\times\operatorname{id}_M$. The direct limit is a colimit indexed by a small filtered category. For a manifold $Z$, its representable presheaf sends $S$ to the set of smooth maps $S\to Z$.

**Counterexample.** For $M=\mathbb R$, the presheaf $F_M$ is not a filtered colimit of representable presheaves on this category.

## Proof

Suppose a presheaf $F_M$ is such a colimit. Its category of elements has objects $(Y,q)$ with $q\in F_M(Y)$ and arrows $(X,p)\to(Y,q)$ given by maps $f:X\to Y$ with $f^*q=p$. This description follows from the Yoneda lemma, which identifies $q$ with a natural transformation from the presheaf represented by $Y$ to $F_M$.

The category of elements of a filtered colimit of representables is filtered. In particular, two maps $f_0,f_1:X\to Y$ with $f_0^*q=f_1^*q$ can be equalized by a map $g:Y\to Z$ for which $q=g^*r$ for some $r\in F_M(Z)$. For this specific consequence, represent $q$ in one stage of the colimit by a map from $Y$ to the manifold at that stage. Composing with $f_0,f_1$ gives two representatives of the same element of $F_M(X)$. A filtered colimit of sets identifies such representatives at a common later stage, so the resulting map $g$ and the family $r$ represented by that stage have the required properties.

Take $M=X=\mathbb R$, $Y=\mathbb R^2$, $f_0(s)=(s,0)$ and $f_1(s)=(0,0)$. Choose a smooth bump function $\beta$ equal to one on $[-1/4,1/4]$ and zero for $|x|\ge1/2$. Lean checked the radius conditions $0<1/4<1/2$. The smooth family
$$
q((s,t),x)=t\,\beta(s-x)
$$
pulls back to zero along both maps. If a pair $(g,r)$ as above existed, $g$ would take a common value $z=g(0,0)$ on the whole horizontal axis, and
$$
r(g(s,t),x)=t\,\beta(s-x).
$$

Let $d=\dim Z$. For $i,j\in\{0,\ldots,d\}$ take the smooth curves $c_i(t)=g(i,t)$ and evaluation functions $e_j(y)=r(y,j)$. Each $c_i(0)=z$. Also,
$$
e_j(c_i(t))=t\,\beta(i-j)=t\,\delta_{ij}.
$$
Indeed, the argument of $\beta$ is zero when $i=j$ and has absolute value at least one otherwise. The chain rule gives $(de_j)_z(c_i'(0))=\delta_{ij}$. Consequently the linear map $T_zZ\to\mathbb R^{d+1}$ with components $(de_j)_z$ has every standard basis vector in its image, so is surjective. A $d$-dimensional vector space cannot surject onto a $(d+1)$-dimensional one. This contradiction proves the claim.

## Lean statements

`OMA.S_mo_220406.smoothPresheaf` defines the pullback presheaf of smooth families. `OMA.S_mo_220406.main` states ind-representability for every $M$. `OMA.disproof` uses the real line as $M$ and the derivative obstruction above to negate the universal statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-220406/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-220406/proof.lean)
