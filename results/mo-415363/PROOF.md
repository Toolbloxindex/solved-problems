# Representable lifts up to bijection for types in $u$ fail in $u$-small categories and hold for the singleton in the opposite category of types in $u$

## Source and exact scope

Alec Rhea’s 2022 MathOverflow problem asks for literature on representable presheaves that are fibrations as functors to sets and on categories in which every representable presheaf has that property. It also asks about the analogous lifting condition for the Yoneda embedding. [MathOverflow problem](https://mathoverflow.net/questions/415363)

The Lean statement comes from the upstream repository at commit `5f82666eef71fbd2b8085ecf7327fdb35694d815` (statement credited to @marcusbuffett).

The MathOverflow answer posted on 4 February 2022 gives the representable forgetful functors from topological spaces and from categories to sets as examples, allowing identification up to isomorphism. It observes that a fibration with a nonempty value must hit every set up to isomorphism and that a representable functor has a nonempty value because the representing object has an identity. The small-category obstruction below applies Cantor’s theorem to that necessary condition. [MathOverflow answer](https://mathoverflow.net/a/415379)

The checked condition uses a specified bijection where the problem writes literal equality of the prescribed set and the hom-set. If the objects are indexed by a type in the same universe as the hom-types and prescribed types, every representable presheaf misses some prescribed type even up to bijection. For the presheaf represented by the singleton in the opposite category of types in that universe, every prescribed map into a value of the presheaf has a cartesian lift with its domain identified by a bijection. The object type of this opposite category lies in the next universe. The obstruction and the example constitute a supporting result for the lifting question.

Fix a universe $u$ and write $\mathrm{Type}_u$ for the category of types in it, with functions as morphisms. Use $g\circ f$ for composition in the order first $f$, then $g$. For a category $C$ with hom-types in $u$ and an object $X\in C$, the representable presheaf $C(-,X)$ acts on arrows by precomposition. Say it *has representable lifts* if for every $A\in C$, every type $Y'$ in $u$, and every function $f'\colon Y'\to C(A,X)$, there are $Y\in C$, an arrow $f\colon A\to Y$, and a bijection $i\colon C(Y,X)\to Y'$ such that

$$
a\circ f=f'(i(a))\qquad\text{for every }a\in C(Y,X).
$$

The arrow $f$ must also satisfy the following cartesian property. For every $Z\in C$, every $g\colon A\to Z$, and every function $v'\colon C(Z,X)\to C(Y,X)$ with $v'(a)\circ f=a\circ g$ for every $a\in C(Z,X)$, there is a unique arrow $v\colon Y\to Z$ such that $v\circ f=g$ and $v'(a)=a\circ v$ for every $a\in C(Z,X)$.

**Theorem.** For every universe $u$ and every category $C$ whose object type and hom-types lie in $u$, the representable presheaf $C(-,X)$ fails to have representable lifts for every $X\in C$. For every $u$, in $C=(\mathrm{Type}_u)^{\mathrm{op}}$, the presheaf represented by the opposite of the singleton type in $u$ has representable lifts.

## Proof

### The small-category obstruction

Fix $C$ and $X$ as in the first assertion. Form the disjoint union

$$
S=\coprod_{Y\in C} C(Y,X),
$$

whose elements are pairs $(Y,a)$ with $a\colon Y\to X$. The object type and the hom-types lie in $u$, so $S$ lies in $u$, as does the type $\mathcal P(S)$ of subsets of $S$. Suppose that $C(-,X)$ has representable lifts. Take $A=X$, $Y'=\mathcal P(S)$, and $f'$ to be the constant function with value $\mathrm{id}_X$. The lift supplies an object $Y$ and a bijection $i\colon C(Y,X)\to\mathcal P(S)$.

The function $j\colon\mathcal P(S)\to S$ given by $j(T)=(Y,i^{-1}(T))$ is injective. Equality of two such pairs gives equality of their arrows in the summand indexed by $Y$, and applying $i$ gives equality of the two subsets. This contradicts Cantor’s theorem in its no-injection form. Indeed, for an injection $j$ the subset $D=\{s\in S\mid s=j(T)\text{ for some }T\subseteq S\text{ with }s\notin T\}$ would satisfy $j(D)\in D$ exactly when $j(D)\notin D$, since the only subset sent to $j(D)$ is $D$ itself.

### The lift in the opposite category of types

Let $C=(\mathrm{Type}_u)^{\mathrm{op}}$ and $X$ be the opposite of the singleton $1=\{*\}$. For an object $B$ of $C$, write $B_0$ for its underlying type. An arrow $h\colon B\to D$ in $C$ is a function $h_0\colon D_0\to B_0$. Composition reverses this correspondence, so $(k\circ h)_0=h_0\circ k_0$ for composable arrows $h,k$. Equality of these functions at every input gives equality of the arrows by function extensionality.

An arrow $a\colon B\to X$ corresponds to a function $1\to B_0$. Evaluation at $*$ gives a bijection $p_B\colon C(B,X)\to B_0$, with inverse sending $b$ to the arrow corresponding to the constant function with value $b$. Both inverse identities follow because $*$ is the only input. In particular, if $h\colon B\to D$ and $a\colon D\to X$, then

$$
p_B(a\circ h)=h_0(p_D(a)).
$$

Given $A$, $Y'$, and $f'\colon Y'\to C(A,X)$, take $Y$ to be the opposite of $Y'$ and $i=p_Y$. Define $f\colon A\to Y$ by the function $f_0(y)=p_A(f'(y))$ on $Y'$. For every $a\colon Y\to X$,

$$
p_A(a\circ f)=f_0(p_Y(a))=p_A(f'(i(a))).
$$

Injectivity of $p_A$ gives the required lifting equation.

For the cartesian property, fix $Z$, $g$, and $v'$ satisfying $v'(a)\circ f=a\circ g$ for every $a\colon Z\to X$. Define $v\colon Y\to Z$ by

$$
v_0(z)=p_Y\bigl(v'(p_Z^{-1}(z))\bigr)\qquad (z\in Z_0).
$$

For each $a\colon Z\to X$, evaluating $a\circ v$ under $p_Y$ gives $v_0(p_Z(a))=p_Y(v'(a))$. Injectivity of $p_Y$ gives $a\circ v=v'(a)$. To show $v\circ f=g$, take any $z\in Z_0$ and choose $a\colon Z\to X$ with $p_Z(a)=z$, using surjectivity of $p_Z$. Then

$$
a\circ(v\circ f)=(a\circ v)\circ f=v'(a)\circ f=a\circ g.
$$

Applying $p_A$ gives $(v\circ f)_0(z)=g_0(z)$, so the arrows are equal. Finally, if $w\colon Y\to Z$ also satisfies the required equations, then $a\circ w=v'(a)=a\circ v$ for each $a\colon Z\to X$. For any $z\in Z_0$, again write $z=p_Z(a)$ and apply $p_Y$ to obtain $w_0(z)=v_0(z)$. Function extensionality gives $w=v$, completing the cartesian property.

## Lean statements

- `OMA.S_mo_415363.HasRepresentableLifts` defines the lift up to a specified equivalence together with its cartesian property. `OMA.S_mo_415363.main` states the conjunction of the obstruction and the singleton example. [Lean statement](statement.lean)
- `OMA.Mo415363.noSmallLifts` proves the obstruction using the dependent sum of the hom-types and Mathlib’s `Function.cantor_injective`. `OMA.Mo415363.oppositeTypeHom_ext` gives pointwise extensionality for arrows in the opposite category of types, and `OMA.Mo415363.pointEquiv` identifies arrows to the singleton with elements of the domain’s underlying type. `OMA.Mo415363.oppositeTypeLifts` constructs the lifts and proves their cartesian property. `OMA.solution` combines the two proofs to establish the type of `OMA.S_mo_415363.main`. [Lean proof](proof.lean)
