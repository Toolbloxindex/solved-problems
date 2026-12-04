# A compact Hausdorff smooth two-point manifold without boundary with the $C_2$ swap action and an equivariant stable framing by zero-dimensional normed real representations gives a counterexample to equivariant smooth embedding after finite trivial real stabilization

## Source and exact scope

The MathOverflow problem asks whether an equivariant stable framing guarantees a smooth equivariant embedding into the framing representation after adjoining trivial real directions. It also asks for the smallest representation that permits such an embedding and whether its orbit-type and fixed-point tangent conditions together suffice. The catalogue credits ybk for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/507140)

The Lean statement submitted by @FarzanAhmedHossain comes from the upstream repository at commit `a6955ee74b54dd6a5a17c7ee915f3a61a996b845`. It uses finite groups, compact Hausdorff smooth manifolds without boundary, and finite-dimensional normed real representations. An equivariant stable framing identifies $TM\oplus\underline W$ with $\underline V$ by a smooth bundle isomorphism that intertwines the derivative action on $TM$ and the representation actions on the product bundles $\underline W$ and $\underline V$. An embedding for some finite $n$ gives one for every larger $n$ by appending zero coordinates.

In the checked example the tangent fibers and both framing representations are zero, so the stable framing is automatic. The group exchanges the two points of the manifold and fixes every point of the proposed target. Consequently, any equivariant map sends the two points to the same point, however many trivial real coordinates are added. This gives a negative answer to the stable-framing sufficiency question and is a supporting result for the overall problem.

The source problem already points to $M=G$ as a possible obstruction to the orbit-type condition. The checked example is of this form. Its free orbit cannot occur in the trivial target, even though its zero tangent fibers satisfy the fixed-point tangent condition. Under the checked conventions, this also disproves the problem’s tentative suggestion that stable framing forces the orbit-type condition for $C_p$, taking $p=2$.

**Counterexample.** There exist a finite group $G$, a compact Hausdorff smooth manifold $M$ of dimension $d\geq 0$ without boundary, a smooth action of $G$ on $M$, and finite-dimensional normed real representations $V,W$ of $G$ with an equivariant stable framing $TM\oplus\underline W\cong\underline V$, such that for every nonnegative integer $n$ there is no equivariant smooth embedding $M\to V\oplus\mathbb R^n$ with trivial $G$-action on $\mathbb R^n$. Take $d=0$, let $M$ be the disjoint union of two copies of $\mathbb R^0$, and let $G$ be its full permutation group, isomorphic to $C_2$, acting by evaluation. Take $V=W=\mathbb R^0$ with the trivial action.

## Proof

Write $x$ and $y$ for the points in the two copies of $\mathbb R^0$. Each copy is an open singleton and has the unique chart onto $\mathbb R^0$. These charts make $M$ a smooth $0$-manifold without boundary, since all chart transitions are smooth. Its topology is discrete, so it is Hausdorff, and its finiteness makes it compact. The full permutation group $G$ has two elements and acts on $M$ by permuting the points. Every action map is smooth because its domain is a discrete manifold.

The spaces $V=W=\mathbb R^0$ are zero-dimensional normed real vector spaces, on which $G$ acts by the identity. At each point $z\in M$ the chart identifies $T_zM$ with $\mathbb R^0$. There is therefore a unique linear isomorphism $e_z\colon T_zM\times W\to V$, continuous in both directions. The map on total spaces sending $(z,v,w)$ to $e_z(v,w)$ is smooth because its target is a singleton. For every $g\in G$, $z\in M$, $v\in T_zM$ and $w\in W$, both $e_{gz}(D(g\cdot)_z v,g\cdot w)$ and $g\cdot e_z(v,w)$ equal the unique point of $V$. Thus the family defines the required equivariant stable framing.

Let $n$ be a nonnegative integer and suppose $f\colon M\to V\oplus\mathbb R^n$ is an equivariant smooth embedding for the prescribed action. Both factors of the target carry the trivial action. If $g$ is the permutation swapping $x$ and $y$, then equivariance gives

$$
f(y)=f(g\cdot x)=g\cdot f(x)=f(x).
$$

A smooth embedding is a topological embedding and hence injective. This forces $y=x$, although the two points lie in distinct summands. The contradiction holds for every $n$.

## Lean statements

- `OMA.S_mo_507140.E` is the Euclidean model of dimension $d$.
- `OMA.S_mo_507140.SmoothAction` requires each group element to act by a smooth map.
- `OMA.S_mo_507140.EquivStableFraming` packages the continuous linear fiber isomorphisms, smoothness of the map on total spaces, and equivariance for the derivative action on the tangent fibers.
- `OMA.S_mo_507140.main` states the universal embedding assertion for the finite-group setting above. [Lean statement](statement.lean)
- `OMA.disproof` negates that assertion by constructing the two-point example and deriving a contradiction from injectivity. [Lean proof](proof.lean)
