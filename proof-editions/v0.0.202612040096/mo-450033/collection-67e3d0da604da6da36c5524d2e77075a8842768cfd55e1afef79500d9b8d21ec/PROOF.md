# A counterexample to global identity for smooth diffeomorphisms of the Euclidean plane that fix the origin and have the identity infinite jet there

## Source and exact scope

R. Rankin’s MathOverflow problem asks whether higher-order jet groups approximate the stabilizer of a point on a possibly pseudo-Riemannian manifold and whether the infinite jet group coincides with that stabilizer via the jet map. It also asks about a tower of vector bundles and discusses higher-order frames built from local diffeomorphisms. [MathOverflow problem](https://mathoverflow.net/questions/450033)

In two comments dated 4 July 2023, Igor Khavkine discussed Borel and Whitney extension and pointed out that a given infinite jet can have many holonomic extensions. The checked proof exhibits nonuniqueness for global diffeomorphisms by giving an explicit shear of the plane. [First comment](https://mathoverflow.net/questions/450033#comment1163339_450033) [Continuation](https://mathoverflow.net/questions/450033#comment1163340_450033)

Statement credited to @futurum-dev in Formal Conjectures, upstream commit `5f82666eef71fbd2b8085ecf7327fdb35694d815`.

On the Euclidean plane, knowing the value and every derivative of a global smooth diffeomorphism at a fixed point does not determine the diffeomorphism elsewhere. The shear below lies in the kernel of every finite-order jet map at the origin and gives a negative answer to the source’s injectivity question for the global point stabilizer. Here the stabilizer uses all smooth diffeomorphisms fixing the point, independently of any metric. The shear has the identity germ at the origin. The questions about local diffeomorphisms and approximation by towers of bundles lie outside the checked claim.

**Counterexample.** Let $E$ range over finite-dimensional real normed vector spaces and $M$ over Hausdorff, second-countable smooth manifolds modeled without boundary on all of $E$. For $p\in M$ and a global smooth diffeomorphism $f\colon M\to M$, write $e_p$ for the extended chart at $p$ and $\widehat f_p$ for $f$ written in that chart on both source and target. Write $\widehat{\mathrm{id}}_p$ for the same chart expression of the identity map on $M$. The following implication is false when asserted for every $E$, $M$, $p$, and $f$ as above.

$$
\left[
f(p)=p \;\land\;
\bigl(\forall n\in\mathbb N,\ 
D^n\widehat f_p(e_p(p))=D^n\widehat{\mathrm{id}}_p(e_p(p))\bigr)
\right]
\quad\Longrightarrow\quad
\bigl(\forall q\in M,\ f(q)=q\bigr).
$$

Here $D^n$ is the iterated Fréchet derivative, with order zero recording the value.

## Proof

Take $E=M=\mathbb R\times\mathbb R$ with its usual product norm and standard smooth structure. This is a finite-dimensional real normed space. Its metric topology is Hausdorff, and balls with rational centers and positive rational radii give a countable base. The standard chart is the identity on the whole plane, so it provides the required smooth structure without boundary and is also the extended chart at the origin.

Let $T$ be Mathlib’s `Real.smoothTransition`. It is smooth on $\mathbb R$, equals $0$ for $t\le 0$, and equals $1$ for $t\ge 1$. Define

$$
S(x,y)=(x,y+T(x-1)),\qquad
R(x,y)=(x,y-T(x-1)).
$$

Both maps preserve the first coordinate, so composing them in either order adds and subtracts the same $T(x-1)$. Thus $R=S^{-1}$. Both maps are smooth because their coordinates are built from smooth projections, a translation, the smooth function $T$, and addition or subtraction. For the standard smooth structure on the plane, these smooth coordinate formulas give smooth manifold maps. Hence $S$ is a global smooth diffeomorphism.

Set $p=(0,0)$. For every $(x,y)$ with $x\le 1$, the inequality $x-1\le 0$ gives $T(x-1)=0$, so $S(x,y)=(x,y)$. In particular, $S(p)=p$. The half-plane $x<1$ is open by continuity of the first projection and contains $p$. On that neighborhood the chart expressions of $S$ and the identity coincide because the extended chart is the identity. At each point of the half-plane, the first Fréchet derivative depends only on the values in a neighborhood of that point, so the first derivatives agree throughout the half-plane. Applying locality inductively gives the equality of the iterated derivatives there in every order. Lean applies the locality lemma for `iteratedFDeriv` to the neighborhood equality and evaluates at $p$.

At $q=(2,0)$ the argument of $T$ is $2-1=1$, so $T(2-1)=1$ and $S(q)=(2,1)$. The universal implication would force $S(q)=q$, whose second coordinates would give $0+1=0$. The calls to `norm_num` verify the real inequalities $0<1$, $0\le 1$, and $1\le 2-1$, and close the contradiction from $0+1=0$ over $\mathbb R$.

## Lean statements

- `OMA.S_mo_450033.main` negates the universal implication from fixing a point and matching the identity in every iterated Fréchet derivative in the extended chart to fixing every point. [Lean statement](statement.lean)
- `OMA.P_mo_450033.shear` defines the global smooth shear on the plane with the inverse displayed above. `OMA.P_mo_450033.shear_eq_id` proves that it fixes every point with first coordinate at most $1$, and `OMA.P_mo_450033.shear_eventuallyEq_id` proves that it agrees with the identity on a neighborhood of the origin. [Lean proof](proof.lean)
- `OMA.solution` proves the type of `OMA.S_mo_450033.main` by taking the origin as the fixed point and using $(2,0)$ to contradict global identity. [Lean proof](proof.lean)
