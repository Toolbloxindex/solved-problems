# Essential extensions survive the quotient by graded torsion

Let $R$ be a right Noetherian ring graded in nonnegative degrees. In the category of graded right modules, call an element torsion if all homogeneous scalars of sufficiently large degree annihilate it. The canonical functor to the Serre quotient by torsion modules takes essential monomorphisms to essential monomorphisms.

## A cyclic submodule criterion

Identify an essential monomorphism with an inclusion $M\subseteq N$. If $y\in N$ is homogeneous and $yR\cap M$ is torsion, then $y$ is torsion. Indeed $yR\cap M$ is a finitely generated graded module, as a submodule of the Noetherian cyclic module $yR$. It consequently has finitely many homogeneous generators. If one generator has degree $d$ and is killed by ring degrees at least $k$, the module it generates is zero in degrees at least $d+k$. Thus the whole intersection vanishes above some bound.

The high-degree tail of $yR$ is a graded submodule because the ring grading is nonnegative. Starting at the bound just found, this tail misses $M$, so it is zero by essentiality. The products of $y$ by homogeneous scalars of large enough degree all lie in this tail, proving the criterion.

## Applying the criterion in the quotient

Write $Q$ for the quotient functor. It is exact, so $Q(M)\to Q(N)$ is monic. Suppose $g:Q(N)\to Q(Z)$ is a morphism with monic composite from $Q(M)$. Represent $g$ by a right fraction with a torsion equivalence $s:N'\to N$ and a map $t:N'\to Z$, so that $gQ(s)=Q(t)$. A torsion equivalence has torsion kernel and cokernel. Form the pullback $M'=s^{-1}(M)$. The map $M'\to M$ is again a torsion equivalence. Therefore $Q(t|_{M'})$ is monic. By exactness the graded kernel of $t$ on $M'$ is torsion.

Take a homogeneous $y\in\ker t$. Any element of $s(y)R\cap M$ comes from some $yr\in M'\cap\ker t$, and is torsion. The cyclic criterion shows that $s(y)$ itself is torsion. The inverse image under $s$ of a torsion module is torsion, since the kernel of $s$ is torsion and torsion modules are closed under extensions. Hence $y$ is torsion. Each homogeneous component of any element of $\ker t$ also belongs to the kernel, so the full kernel is torsion. This makes $Q(t)$ monic. Because $Q(s)$ is invertible, $g$ is monic, as required for essentiality.

[Source problem](https://mathoverflow.net/questions/143998)
