# A compact smooth homogeneous manifold with no homogeneous Riemannian metric

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/410547) (2021).

**Counterexample.** A compact smooth seven-dimensional manifold with fundamental group $\mathbb Z^4$ admits a jointly smooth, transitive action by a finite-dimensional real Lie group. No smooth Riemannian metric on it has a transitive group of metric-preserving diffeomorphisms, although the commutator subgroup of its fundamental group is trivial.

## Proof

### The manifold and the action

Use coordinates numbered from $0$ to $3$ on $\mathbb R^4$. Write $B(x,y)=x_0 y_2+x_1 y_3$ and $E(t)=\exp(2\pi i t)$ in the unit quaternions $S^3$. Let $M$ be the quotient of $\mathbb R^4\times S^3$ by the action

$$
n\cdot(x,q)=(x+n,q E(B(x,n))),\qquad n\in\mathbb Z^4.
$$

Composing two translations adds the phases and contributes the integer $B(n,m)$, whose exponential is $1$. Thus this is a group action. The lattice translation on the first factor makes it free and properly discontinuous, and the image of $[0,1]^4\times S^3$ covers the quotient. Thus $M$ is compact, connected, and smooth. The simply connected covering space gives $\pi_1(M)\cong\mathbb Z^4$.

Give $\mathbb R^4\times\mathbb R$ the Heisenberg multiplication $(a,s)(b,t)=(a+b,s+t+B(a,b))$. Its product with the group of nonzero quaternions acts on the cover by

$$
((a,s),v)\cdot(x,q)=(x+a,(v/|v|)q E(s+B(a,x))).
$$

In composing two such actions the extra term in the phase is $B(a,b)$, as required by the multiplication law. Acting before or after a deck translation by $n$ gives the same phase because $B(a,x+n)=B(a,x)+B(a,n)$ and $B(x+a,n)=B(x,n)+B(a,n)$. Taking $a$ to be the desired base displacement and then choosing the quaternion factor to send one fiber point to the other proves transitivity. The formulas give a smooth action on the quotient.

### A restriction on maps from the four-torus

There is no map $\mathbb T^4\to M$ inducing $N$ times the identity on the four fundamental group generators for any nonzero integer $N$. A lift to the covering spaces would have the form $(b(x),q(x))$ with

$$
b(x+e_j)=b(x)+Ne_j,\qquad q(x+e_j)=q(x)E(B(b(x),Ne_j)).
$$

The correction $Q(x)=q(x)E(-B(b(x)-Nx,Nx))$ would satisfy

$$
Q(x+e_j)=Q(x)E(N^2 B(x,e_j)).
$$

One may assume $Q$ smooth. For a small smooth nonnegative bump $\rho$ of integral one, convolve using the integrand $Q(x-y)E(N^2B(y,x))\rho(y)$. The extra phase makes the convolution obey the same translation rule. In the variable $z=x-y$, derivatives fall on the smooth compactly supported kernel and phase. A small support gives uniform approximation on the unit cube. The norm is periodic, so the approximation is nowhere zero and normalizing it retains the rule.

For smooth $Q$ set $\alpha=\langle dQ,Qi\rangle$ and $c=2\pi N^2$. The translation rule implies that $\alpha-c(x_2\,dx_0+x_3\,dx_1)$ is a periodic one-form. The two-form $d\alpha$ is the pullback of a two-form on $S^3$, so $d\alpha\wedge d\alpha=0$. On the other hand, integrating over the unit cube gives the square of the constant two-form $c(dx_2\wedge dx_0+dx_3\wedge dx_1)$. Writing $\beta$ for the periodic one-form and $\Omega$ for the constant two-form, the other terms are $d(2\Omega\wedge\beta+\beta\wedge d\beta)$ and integrate to zero by Stokes' theorem on the torus. The constant term has integral $-2c^2$ in coordinate order, a contradiction.

### Why a compact transitive group would give such a map

There is a continuous interpolation between sufficiently close points of $M$ that fixes the point along the diagonal. To construct it, lift nearby points to $(x,q),(x+\delta,r)$ with small $\delta$, interpolate the first coordinates linearly, and interpolate the quaternions by normalizing the chord from $q$ to $rE(-B(\delta,x))$. At time $t$ multiply by $E(B(t\delta,x))$. For small enough displacements the chord is nonzero. The formula is equivariant under simultaneous lattice translation and descends to a neighborhood of the diagonal. On a short subarc of the coordinate loop $[te_j,1]$ based at $o=[0,1]$, it gives that very subarc.

Suppose a compact topological group acts continuously and transitively on $M$. A small identity neighborhood moves every point only within this interpolation neighborhood, by compactness of $M$. The orbit map onto $M$ is open, since it is the quotient by the stabilizer. For an identity neighborhood $U$, choose a smaller open neighborhood $V$ with $VV^{-1}\subseteq U$. For any $y\in M$, two points in the open set $V\cdot y$ differ by the action of a member of $U$. These open sets cover the coordinate loop, which therefore has a finite subdivision whose successive endpoints are joined by elements of $U$. Compose these actions successively and interpolate between consecutive action maps. This gives a path of self-maps from the identity to the action of an element $a$ fixing $o$, with evaluation at $o$ tracing the coordinate loop.

Some positive power $a^n$ lies in the same identity neighborhood $U$. Choose $V$ with $V^{-1}V\subseteq U$ and cover the compact group by finitely many left translates of $V$. Two powers of $a$ lie in the same translate, so their quotient is a positive power in $U$. Concatenate the path with copies obtained by composing on the right with the successive powers of $a$. Evaluation traces the coordinate loop at each stage because those powers fix $o$. Close the path back to the identity by the interpolation. Because both maps fix $o$, the closing path evaluates constantly at $o$.

Do this for all four coordinates. Repeating the resulting loops of self-maps yields a common positive exponent $N$ in their evaluations. Compose the four loops of self-maps in coordinate order and evaluate at $o$. This defines a map from $\mathbb T^4$ because each loop starts and ends at the identity. Its coordinate loops induce $N$ times the four generators, which was proved impossible.

Finally, the isometry group of a compact Riemannian manifold is compact in the uniform topology and acts continuously. The Riemannian length distance induces the manifold topology, and each metric-preserving diffeomorphism preserves lengths and hence that distance. Arzelà–Ascoli applies to the isometries of this compact metric space because they are all $1$-Lipschitz. A uniform limit preserves distances and is surjective, since inverse images of a fixed point under the approximating isometries have a convergent subsequence. Thus the group of distance isometries is compact. A homogeneous metric would therefore supply the forbidden compact transitive group.

## Lean statements

- `OMA.S_mo_410547.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-410547/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-410547/proof.lean).
