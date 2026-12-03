# Eliminating subspace translations in least squares and solving the invariant case for rotations about the $z$-axis

## Source and exact scope

The MathOverflow problem *Constrained absolute orientation of 3D point sets* asks how to fit a rotation and translation to paired points by least squares when the allowed transformations are constrained. It gives rotations in the $xy$-plane and translations in the $z$ direction as examples. [MathOverflow problem](https://mathoverflow.net/questions/220367)

The statement formalized by @jonradoff gives a reduction and a closed form for one case of the problem. For translations in any linear subspace, it reduces the fit to optimization over the allowed maps. This part uses only linearity and allows an arbitrary set of linear maps, so it applies to any family of rotations. In particular, with arbitrary rotations and translations along the $z$-axis, a rotation optimization remains. The closed form applies to rotations in the $xy$-plane with a translation subspace invariant under every such rotation. The theorem addresses linear-subspace translation constraints.

Let $E=\mathbb R^3$ with its Euclidean norm and coordinates $x,y,z$. For a positive integer $n$, index the paired points by $i=0,\ldots,n-1$, and write $\bar p=n^{-1}\sum_i p_i$ and $\bar q=n^{-1}\sum_i q_i$. For a linear subspace $W\subseteq E$, let $P$ and $P_\perp$ be orthogonal projection onto $W$ and $W^\perp$, respectively. For a map $R$ and a vector $v$, put

$$
L(R,v)=\sum_i\|q_i-Rp_i-v\|^2.
$$

The rotation in the $xy$-plane through angle $\theta\in\mathbb R$ is

$$
R_\theta(x,y,z)=(x\cos\theta-y\sin\theta,\ x\sin\theta+y\cos\theta,\ z).
$$

**Theorem.** For every integer $n\ge 1$ and all $n$ pairs of points $p_i,q_i\in E$, both of the following hold.

1. For every set $G$ of real linear maps $E\to E$, every linear subspace $W\subseteq E$, every $R\in G$, and every $v\in W$, the inequality $L(R,v)\le L(A,w)$ holds for every $A\in G$ and $w\in W$ if and only if $v=P(\bar q-R\bar p)$ and $F(R)\le F(A)$ for every $A\in G$, where

   $$
   F(A)=\sum_i\|(q_i-\bar q)-A(p_i-\bar p)\|^2+n\|P_\perp(\bar q-A\bar p)\|^2.
   $$

2. For every linear subspace $W\subseteq E$ such that $R_\phi w\in W$ for all $\phi\in\mathbb R$ and $w\in W$, put $p'_i=p_i-P\bar p$ and $q'_i=q_i-P\bar q$. Define

   $$
   \begin{aligned}
   C&=\sum_i(p'_{i,x}q'_{i,x}+p'_{i,y}q'_{i,y}),\\
   S&=\sum_i(p'_{i,x}q'_{i,y}-p'_{i,y}q'_{i,x}).
   \end{aligned}
   $$

   For every $\theta\in\mathbb R$ and $v\in W$, the inequality $L(R_\theta,v)\le L(R_\phi,w)$ holds for every $\phi\in\mathbb R$ and $w\in W$ if and only if $v=P(\bar q-R_\theta\bar p)$ and, if $(C,S)\ne(0,0)$, there is an integer $k$ with

   $$
   \theta=\arg(C+\mathrm{i}S)+2\pi k.
   $$

   Here $\mathrm{i}$ is the imaginary unit and $\arg$ is the principal argument in $(-\pi,\pi]$. When $C=S=0$, the translation formula applies at every angle.

## Proof

### Eliminate the translation

Fix a linear map $A$. Write $\mu_A=\bar q-A\bar p$, $t_A=P\mu_A$, and $r_i=(q_i-\bar q)-A(p_i-\bar p)$. Since $n>0$, the centroid definitions give $n\bar p=\sum_i p_i$ and $n\bar q=\sum_i q_i$. Thus both centered point lists sum to zero. Linearity allows $A$ to pass through the sum, so $\sum_i r_i=0$. Also, $q_i-Ap_i-v=r_i+\mu_A-v$. Expanding the squared norms and summing, the cross term is $2\langle\sum_i r_i,\mu_A-v\rangle=0$. Hence

$$
L(A,v)=\sum_i\|r_i\|^2+n\|\mu_A-v\|^2.
$$

The orthogonal projection identities give $\mu_A=P_\perp\mu_A+P\mu_A$, with the two components in $W^\perp$ and $W$. As $v\in W$, the vectors $P_\perp\mu_A$ and $t_A-v$ are orthogonal. Expanding their squared sum gives

$$
L(A,v)=F(A)+n\|t_A-v\|^2. \tag{1}
$$

Since $t_A\in W$, the value $F(A)$ is attained at $v=t_A$. The factor $n>0$ and the vanishing criterion for the norm give equality only there. If $(R,v)$ minimizes the joint cost, comparison with $(R,t_R)$ forces $v=t_R$. Comparison with $(A,t_A)$ for every $A\in G$ then gives $F(R)\le F(A)$. Conversely, if $v=t_R$ and $F(R)\le F(A)$ for all $A\in G$, (1) gives $L(R,v)=F(R)\le F(A)\le L(A,w)$ for all $A\in G$ and $w\in W$. This proves part 1.

### Reduce the angle dependence to a sine and a cosine

The coordinate formula for $R_\theta$ is linear. In Lean, additivity and compatibility with real scalar multiplication are checked coordinate by coordinate. Over the exact index set $\{0,1,2\}$, the tests are $(R_\theta(u+v))_j=(R_\theta u)_j+(R_\theta v)_j$ and $(R_\theta(au))_j=a(R_\theta u)_j$ for arbitrary real $a,\theta$ and vectors $u,v$. Both identities are machine-checked by algebra in each of the three cases.

The Euclidean inner product is the sum of the three coordinate products. Substitution of the rotation formula, using that cosine is even and sine is odd, gives $\langle R_\theta u,v\rangle=\langle u,R_{-\theta}v\rangle$. If $u\in W^\perp$ and $v\in W$, the right side is zero since the invariance hypothesis applies at $-\theta$. Thus $R_\theta$ preserves $W^\perp$ as well as $W$. In the decomposition $R_\theta x=R_\theta Px+R_\theta P_\perp x$, the first term lies in $W$ and the second in $W^\perp$. Projecting therefore gives $PR_\theta x=R_\theta Px$.

For each real $\phi$, let $t_\phi=P(\bar q-R_\phi\bar p)$ and $b(\phi)=L(R_\phi,t_\phi)$. By (1) applied to $R_\phi$, the cost at any $w\in W$ is $b(\phi)+n\|t_\phi-w\|^2$. The same comparisons used in part 1 show that joint minimization is equivalent to $v=t_\theta$ and $b(\theta)\le b(\phi)$ for every real $\phi$. In evaluating (1) at $t_\phi$, Lean uses `decide` to check the single natural-number proposition $2\ne 0$. It returns true, allowing the square of the zero norm to simplify to zero.

Linearity of $P$ and its commutation with $R_\phi$ give $t_\phi=P\bar q-R_\phi P\bar p$. Consequently the residual at this translation is

$$
q_i-R_\phi p_i-t_\phi=(q_i-P\bar q)-R_\phi(p_i-P\bar p)=q'_i-R_\phi p'_i.
$$

Squaring and adding the first two coordinates of $R_\phi x$ cancels their mixed terms and multiplies $x_x^2+x_y^2$ by $\cos^2\phi+\sin^2\phi=1$. The third coordinate is fixed, so $\|R_\phi x\|^2=\|x\|^2$. Substituting the same coordinates into the inner product gives

$$
\langle y,R_\phi x\rangle=(x_x y_x+x_y y_y)\cos\phi+(x_x y_y-x_y y_x)\sin\phi+y_zx_z.
$$

It follows from $\|y-R_\phi x\|^2=\|y\|^2+\|x\|^2-2\langle y,R_\phi x\rangle$ that

$$
\begin{aligned}
b(\phi)&=K-2(C\cos\phi+S\sin\phi),\\
K&=\sum_i\bigl(\|q'_i\|^2+\|p'_i\|^2-2q'_{i,z}p'_{i,z}\bigr).
\end{aligned}
$$

The quantity $K$ is independent of $\phi$. Thus minimizing $b$ is equivalent to maximizing $C\cos\phi+S\sin\phi$.

### Find all maximizing angles

If $C=S=0$, the last expression vanishes for every angle. Otherwise let $z=C+\mathrm{i}S$, $\rho=|z|$, and $\alpha=\arg z$. The real and imaginary parts are $C$ and $S$, so $z\ne0$ and $\rho>0$. The complex argument identities give $\cos\alpha=C/\rho$ and $\sin\alpha=S/\rho$. Using the cosine subtraction formula,

$$
C\cos\phi+S\sin\phi=\rho\cos(\phi-\alpha).
$$

Cosine is bounded above by $1$ and attains $1$ at $0$. Comparing a maximizing angle $\theta$ with $\alpha$ and dividing by $\rho>0$ forces $\cos(\theta-\alpha)=1$. By the real cosine equality criterion, this holds exactly when $\theta-\alpha=2\pi k$ for some $k\in\mathbb Z$. Conversely, each such angle attains the upper bound $\rho$. Combining this characterization with the translation comparison proves part 2.

## Lean statements

- `OMA.S_mo_220367.main` states the conjunction of the translation reduction and the characterization for rotations about the $z$-axis with an invariant translation subspace. `E3`, `rotZ`, `cost`, `centroid`, and `rotCost` define the ambient space, rotations, joint cost, centroid, and reduced cost. `shifted`, `sumC`, and `sumS` define the projected-centroid shifts and the two angle coefficients. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_220367.main`. The private declarations `centroid_sum`, `centered_sum`, `norm_sum_centered`, and `projection_split` give the centering and orthogonality identities used in `cost_split`. The lemma `minimize_translation` turns that cost decomposition into the comparison of minimizers. [Lean proof](proof.lean)
- In the same proof, `inner_coords`, `rot_adjoint`, and `rotLinear` supply the coordinate inner product, adjoint identity, and linear map used by `rot_projection` to prove commutation. The lemmas `rot_norm_sq`, `rot_inner`, and `rot_residual_sq` expand the rotated residual. The lemma `shifted_cost` sums the expansion at the optimal translation, and `harmonic_maximizer` characterizes all maximizing angles. [Lean proof](proof.lean)
