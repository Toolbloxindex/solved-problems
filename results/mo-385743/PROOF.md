# The infinite dihedral group embeds in itself at every nonzero integer scale

## Source and exact scope

The problem asks for all possible indices of scaled copies of each Euclidean Coxeter group in itself. The supplied source text comes from the LeftToSolve API, and the catalogue credits Daniel Sebald for the problem. [Indices of Coxeter groups in themselves](https://mathoverflow.net/questions/385743)

The Lean statement comes from the upstream Lean repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox). It uses the infinite dihedral group $D$ (the rank-one affine Coxeter group), written in the two disjoint forms $r_z$ and $sr_z$ for $z\in\mathbb Z$. Here $r_z=r^z$ for a generator $r$ of the infinite cyclic rotation subgroup, and $sr_z=sr^z$ for a fixed reflection $s$. In Lean, the integer labels are written as $\mathrm{ZMod}\,0$.

The theorem gives a supporting result for the index problem. It shows how to embed the infinite dihedral group into itself at any nonzero integer scale by multiplying every rotation and reflection label by that scale. The checked claim is confined to these embeddings. The indices of their image subgroups lie outside its conclusion.

**Theorem.** For every $m\in\mathbb Z$ with $m\ne 0$, there exists an injective group homomorphism $\varphi\colon D\to D$ such that for every $z\in\mathbb Z$,
$$
\varphi(r_z)=r_{mz}
\qquad\text{and}\qquad
\varphi(sr_z)=sr_{mz}.
$$

## Proof

Fix an integer $m\ne 0$. Define $\varphi$ by the two formulas in the theorem. Each element has exactly one of the two forms and its label is unique, so this defines a function on all of $D$. It preserves the identity $1=r_0$ because $m\cdot 0=0$.

The dihedral multiplication rules, in the convention with the reflection on the left in $sr_z$, are
$$
\begin{aligned}
r_xr_y &= r_{x+y}, & r_x(sr_y) &= sr_{y-x},\\
(sr_x)r_y &= sr_{x+y}, & (sr_x)(sr_y) &= r_{y-x}.
\end{aligned}
$$
Indeed, powers of $r$ add their exponents, and $r^xs=sr^{-x}$ follows from the reflection relation $srs=r^{-1}$ and $s^2=1$. Moving the second factor's reflection to the left when it is present accounts for $y-x$. If both factors have a leading $s$, the two adjacent copies of $s$ then cancel by $s^2=1$.

These four rules cover every pair of elements. When the second factor is a rotation, applying $\varphi$ to the product gives label $m(x+y)$, and multiplying the images gives label $mx+my$. When the second factor is a reflection, the labels are $m(y-x)$ and $my-mx$, respectively. In each rule the two computations give the same form, rotation or reflection, and distributivity gives equal labels. Thus $\varphi$ preserves multiplication.

Suppose two elements have the same image. Since $\varphi$ preserves the rotation and reflection forms and these forms are disjoint, the two elements have the same form. If their labels are $x$ and $y$, uniqueness of the label in that form gives $mx=my$. Multiplication by a nonzero integer is cancellable in $\mathbb Z$, so $x=y$ and the original elements coincide. This proves injectivity and completes the proof.

## Lean statements

- `OMA.S_mo_385743.main` states the existence of an injective homomorphism for each nonzero scale and gives its values on both constructors of the infinite dihedral group. [Lean statement](statement.lean)
- `OMA.solution` proves that statement. The Lean proof credits @Toolbloxindex. It defines the map on the two constructors, checks the identity and the four multiplication rules, and uses constructor disjointness and cancellation by the nonzero scale to prove injectivity. [Lean proof](proof.lean)
