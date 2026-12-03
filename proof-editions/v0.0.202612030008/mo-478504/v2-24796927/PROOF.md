# Automorphisms of a type IV domain extend holomorphically past its closure

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/478504) (2024).

**Theorem.** Let $Q(z)=\sum_j z_j^2$ and $r(z)=\sum_j |z_j|^2$. For every $n\ge1$, each biholomorphic automorphism of

$$
D=\{z\in\mathbb C^n:r(z)<1,\ 1-2r(z)+|Q(z)|^2>0\}
$$

extends as a map into $\mathbb C^n$ holomorphic on an open neighborhood of $\overline D$, agreeing with the automorphism on $D$.

## Proof

### Projective normalization has no poles on the closure

Work with vectors $(a,b,z)$ and the complex quadratic form $a^2+b^2-Q(z)$. The null lift of $z$ is

$$
L(z)=\bigl((1+Q(z))/2,\ i(1-Q(z))/2,\ z\bigr).
$$

Write $d=a-ib$, $u=a+ib$ and $H=|a|^2+|b|^2-r(z)$. On this lift $d=1$, $u=Q(z)$ and $2H=1-2r(z)+|Q(z)|^2$. The quadratic and Hermitian forms are preserved by real isometries of the form of signature $(2,n)$, extended complex linearly. For an interior point the real and imaginary parts of its null lift are orthogonal with equal positive norm for the real form. Completing their normalized pair to an orthogonal basis gives an isometry $T$ taking its lift to a nonzero multiple of $L(0)$.

The domain is star-shaped about zero. Under scalar multiplication of squared modulus $t\in[0,1]$ its defining expression becomes $1-2tr+t^2|Q|^2$, which is nonincreasing in $t$ since $|Q|\le r<1$. In particular $D$ is connected. On any null vector, $d u=Q(z)$, so $|d||u|\le r(z)$. If $|d|=|u|$ then $H\le0$. Thus on the connected domain $D$, the image lift $T L(z)$ keeps the strict inequality $|u|<|d|$, as it holds at the point sent to zero. The same applies to $T^{-1}$ using zero as its test point. Dividing the image lift by $d$ gives a unique point in the original affine chart, with $r(z/d)<1$ there since $2r(z)<|d|^2+|u|^2$. The projective maps therefore induce inverse automorphisms of $D$.

On $\overline D$, the image lift satisfies $|u|\le|d|$ and $H\ge0$. If $d=0$ then $u=0$, so $a=b=0$ and $H\ge0$ forces $z=0$. The image lift cannot vanish since $T$ is invertible. This proves that the projective formulas for $T$ and its inverse are holomorphic on open sets containing the closure.

### An automorphism fixing the origin is linear

The domain lies in the Euclidean unit ball, is invariant under scalar multiplication by complex numbers of modulus at most one, and contains the complex unit disk in every real unit direction. Suppose $f:D\to D$ fixes zero and has derivative the identity there. For each real unit vector $e$, the function $\lambda\mapsto\langle f(\lambda e),e\rangle$ is a holomorphic disk self-map with derivative one at zero. Equality in the Schwarz lemma makes it $\lambda$. Writing $f(\lambda e)=\lambda e+h(\lambda)$ with $h$ orthogonal to $e$, the bound $\|h(\lambda)\|^2\le1-|\lambda|^2$ and the maximum principle on circles of radius tending to one give $h=0$. Hence $f$ fixes a real open ball. Its holomorphic Taylor series then gives equality near zero in the complex domain, and the identity theorem extends that equality throughout $D$.

For any automorphism fixing zero, its commutator with a scalar rotation has derivative the identity at zero, so the preceding argument makes the commutator trivial. Then, for each $z\in D$, the two maps $\lambda\mapsto f(\lambda z)$ and $\lambda\mapsto\lambda f(z)$ agree on the unit circle. They are holomorphic on a neighborhood of the closed disk because every $\lambda z$ with $|\lambda|\le1$ lies in $D$. The maximum principle makes them agree on the disk. Differentiating at zero gives $f(z)=Df_0z$. For an arbitrary automorphism compose it with a projective normalization taking its value at zero to zero. The composition is linear and maps $\overline D$ onto itself. Composing that linear map with the extension of the inverse normalization gives the required extension.

## Lean statements

- `OMA.S_mo_478504.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-478504/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-478504/proof.lean).
