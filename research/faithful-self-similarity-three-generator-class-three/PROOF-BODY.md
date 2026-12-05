### Positive rational gradings

**Theorem.** Let $L$ be a finite-dimensional nilpotent Lie algebra of class at most three over $\mathbb Q$. If $\dim L/[L,L]\leq 3$, then $L$ has a positive integer grading over $\mathbb Q$: $L=\bigoplus_{i\geq1}L_i$, with $[L_i,L_j]\subseteq L_{i+j}$.

We may assume the class is exactly three: in class two take any complement to $[L,L]$ in degree one and put $[L,L]$ in degree two, and the abelian case is immediate. Choose lifts of a basis of $V=L/[L,L]$. They generate $L$: modulo the next lower-central term, every lower-central term is spanned by iterated brackets of the lifts, so one recovers $L$ from the last term upwards. Use these lifts to write $L=F/I$, with $F=V\oplus F_2\oplus F_3$ free nilpotent of class three on $V$, $F_2=\bigwedge^2 V$, and $F_3=(V\otimes\bigwedge^2 V)/\text{Jacobi}$ in the outer-first bracket convention. Here $I\subset F_2\oplus F_3$. Let $P$ be the projection of $I$ to $F_2$ and $Q=I\cap F_3$. Since $[V,P]\subseteq Q$, we can first quotient by $[V,P]$. For each basis element $p$ of $P$, the remaining mixed relations can be written as $p=t_p$ for some $t_p\in F_3/[V,P]$, defined modulo $Q/[V,P]$; these relations and $Q/[V,P]$ generate the remaining ideal as a vector space. In particular an assignment of positive weights to free generators yielding homogeneous relations throughout gives a positive grading. We allow changes both of the basis of $V$ and of its chosen lifts; after making a change, we use the free presentation on the new lifts.

If $P=0$, the usual bracket-length grading descends. If $P=F_2$, then $L^2=L^3$ for the lower central series, contradicting class three. This already covers $\dim V\leq2$. Below $\dim V=3$.

#### The degree-two kernel has dimension two

Every nonzero bivector in dimension three is decomposable. Two independent bivectors span distinct two-planes in $V$, which meet in a line. Choose a basis $x,y,z$ with $P=\langle [x,y],[x,z]\rangle$. In $F_3/[V,P]$ all brackets with inner bracket in $P$ vanish, as does $[x,[y,z]]$ by Jacobi. Thus this quotient is spanned by $[y,[y,z]]$ and $[z,[y,z]]$. Assign weights $(2,1,1)$ to $(x,y,z)$. The pure relation space $Q/[V,P]$ is homogeneous (it is in weight three), and both $[x,y]-t_{[x,y]}$ and $[x,z]-t_{[x,z]}$ have weight three. The subspace $[V,P]$ itself is spanned by homogeneous brackets.

#### The degree-two kernel has dimension one

Write $P=\bigwedge^2 X$ where $X$ is a two-plane, and choose $z$ outside $X$. In $F_3/[V,P]$ put
$$
s(u,v)=[u,[v,z]],\qquad j(u)=[z,[u,z]]\qquad(u,v\in X).
$$
Jacobi gives $s(u,v)=s(v,u)$; these are all the relations among these symbols besides bilinearity and linearity. Indeed in the degree-three tensor presentation the inner brackets are $[x,y],[x,z],[y,z]$; removing $[V,P]$ kills the first column, and the single Jacobi relation identifies $s(x,y)$ with $s(y,x)$. Thus $F_3/[V,P]= S\oplus j(X)$ with $S\cong\operatorname{Sym}^2 X$. Let $R=Q/[V,P]$, $R_0=R\cap S$, and let $E\subset X$ be the projection of $R$ along $S$ identified via $j$. The sole mixed relation on a basis $x,y$ of $X$ reads $[x,y]=t$, with $t$ taken modulo $R$.

Two operations will be used:

* By changing the lifts $x,y$ by elements of $L^2$ one can change $[x,y]$ by any prescribed element in the image of $S$ in $L^3$, without changing any triple bracket. In fact shifts by linear combinations of $[x,z],[y,z]$ yield $[x,v]+[u,y]$ on changing $x$ by $u$ and $y$ by $v$. These corrections span the images of $s(x,x),s(x,y),s(y,y)$. The quadratic-in-the-shifts term vanishes since $[L^2,L^2]=0$.
* Replacing $z$ by $z+h$, $h\in X$, leaves $s(u,v)$ unchanged and changes $j(u)$ to $j(u)+s(h,u)$. This follows since $[X,X]$ has central image, or directly in $F_3/[V,P]$. This change preserves $X$, $R_0$ and the projected subspace $E$.

If $t$ has zero image modulo $R+S$, the first operation makes $[x,y]=0$ in $L$, and the usual bracket-length grading works. This covers $E=X$. If $E=0$, then $R\subseteq S$ and the first operation leaves $t$ in $j(X)$. Assign weights $(2,2,1)$ to $(x,y,z)$; $S$ has weight five, and $j(X)$ and $[x,y]$ both have weight four.

It remains to consider $E=\mathbb Q x$ with $t$ nonzero modulo $R+S$. Choose $y$ complementary to $x$; then $R$ is spanned by $R_0$ and $j(x)-s_0$ for some $s_0\in S$. Using the mixed relation modulo $R$ and changing the lifts by the first operation we can arrange $[x,y]=\lambda j(y)$ with $\lambda\in\mathbb Q^\times$. We do this after any further changes of $z$ and of the complementary $y$: the property $t\ne 0$ modulo $R+S$ is unaffected, since these changes are invertible on the complementary quotient and $x\wedge y$ only changes by a nonzero scalar.

* If $s_0\in R_0+s(x,X)$, change its representative modulo $R_0$ and use $z\mapsto z+h$ to obtain $j(x)=0$. (If $s_0=s(x,h_0)$ modulo $R_0$, take $h=-h_0$.) Again weights $(2,2,1)$ make all relations homogeneous.
* Otherwise, $R_0\subset s(x,X)$: the latter is a hyperplane in $S$, so any vector outside it would give $R_0+s(x,X)=S$. Pick $y$ so that $R_0$ is spanned by a subset of $\{s(x,x),s(x,y)\}$. This is automatic in dimensions zero and two, and in dimension one a line other than $\mathbb Qs(x,x)$ is spanned by $s(x,y+\alpha x)$ for some $\alpha$. The change $z\mapsto z+h$ then removes the $s(x,X)$ component of $s_0$, leaving $j(x)=\mu s(y,y)$ with $\mu\in\mathbb Q^\times$. Normalize the mixed relation $[x,y]=\lambda j(y)$ as above. Now assign weights $(4,3,2)$ to $(x,y,z)$. The last two displayed relations are homogeneous of weights eight and seven, respectively. The possible pure generators $s(x,x)$ and $s(x,y)$ are each homogeneous (weights ten and nine). As before $[V,P]$ itself is spanned by homogeneous brackets.

This proves the theorem in every case. In particular, in any class-three rational Lie algebra of this rank, inverse grading dilations rule out the proposed integer-multiplier central-line obstruction: an invariant rational line must be an eigenspace line for a dilation with all eigenvalues strictly between zero and one.

### From the Lie algebra to every lattice

Let $G$ be finitely generated torsion-free nilpotent of class three and generated by at most three elements. Regard $G$ as a cocompact lattice in its real simply connected nilpotent Mal'cev Lie group $N$; let $L$ be its rational Lie algebra. We use the Mal'cev facts in [Mathieu, §§5.1–5.2 and 9.3](https://arxiv.org/abs/2101.11291v1) that the rational structure is generated by the logs of any group generating set, that class is preserved, and that lattices in $N$ with the same rational Mal'cev completion are commensurable in $N$. For the generator count one can also project $\log G$ to $L/[L,L]$, where BCH becomes addition; the projected generator logs span since $\log G$ rationally spans $L$. The theorem gives a positive $\mathbb Q$-grading. Let $D$ be the automorphism of $L$ acting as $2^{-i}$ on weight $i$, and use the same symbol for the group automorphism of $N$ via exponential coordinates.

Since $D$ is rational, $G$ and $D^{-1}G$ are commensurable. Take $H=G\cap D^{-1}G$ and $f=D|_H:H\to G$. If $K\leq H$ satisfies $f(K)\subseteq K$, then $D^n(g)\in G$ for every $g\in K$ and $n\geq0$. In exponential coordinates $D^n(g)\to 1$. Discreteness of $G$ and invertibility of $D$ give $g=1$. In particular the normal $f$-core is trivial. Also $H\ne G$ for nontrivial $G$, by the same argument with $K=G$. The single-orbit case of [Dantas–Santos–Sidki, Proposition A](https://doi.org/10.1016/j.jalgebra.2020.09.033) gives a faithful state-closed action on the regular $[G:H]$-ary rooted tree, transitive on level one. Alternatively, with a stronger conclusion, [Mathieu's Theorem 3](https://arxiv.org/abs/2101.11291v1) gives a freely and densely self-similar action since the complexified positive grading is very special (zero degree-zero part). Neither argument assumes $G/[G,G]$ is torsion-free or asks for an integral grading of the given lattice.

### The sharp generator bound

Together with the non-self-similarity of the Bludov–Gusev group $N_{3,4}$, established by [Berlatto–Santos, Theorem 6.3](https://arxiv.org/abs/2509.16947v1), this gives four as the least generator count for a class-three torsion-free counterexample. The replay archive includes exact regression checks of the rank-three normalizations and independent derivation calculations. The written proof covers all rational presentations in the stated range.
