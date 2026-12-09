# Positive hyperbolic periodic orbits in fully open reaction paths with everywhere Hurwitz Jacobians

## Abstract

A fully open reaction network has an inflow and an outflow for every species. For every species count of at least four, we construct a fully open path network whose Jacobian has eigenvalues with strictly negative real parts at every positive concentration for all positive general kinetics. These kinetics make each reaction rate positive and strictly increasing in its reactants, with dependence on reactants alone. Smooth rates that vanish exactly when a reactant is absent give a positive hyperbolic periodic orbit on which every species varies. A diagonal similarity establishes the spectral property, and resonant averaging of a return map proves the existence of the orbit. The example disproves Murad Banaji's conjecture even when reaction rates can be scaled independently. We also prove spectral exclusion results for two planar kinetic classes and construct a three-species example when scaling closure is required only for each marginal set of allowed rates. The analytic proofs have received independent AI review.

## Introduction

Murad Banaji asked whether a fully open reaction network can have a positive periodic orbit when its Jacobian has no purely imaginary eigenvalues at any positive concentration for any rate vector in a scaling-invariant family. The test governs the Jacobian throughout state space. A fully open network contains a separate inflow and outflow for every species. For positive general kinetics each reaction rate is positive and continuously differentiable in the positive orthant, depends only on its reactants, and has strictly positive partial derivatives in those reactants. General kinetics also requires a continuously differentiable extension to the closed orthant that vanishes exactly when at least one reactant is absent. A complete class permits every choice of rates in the class. In such a class every rate can be multiplied by a positive constant independently. Definition 3.10 in the source explicitly requires closure of each reaction's marginal set of rates under positive scaling. [Banaji, Definitions 3.4–3.6 and 3.10, Remark 3.11 and Conjecture 5.2](https://arxiv.org/pdf/1706.00684v2#page=16).

Banaji proved special cases for fully open two-species networks with one non-flow reaction. Angeli, Banaji and Pantea give graph conditions excluding a nonzero imaginary pair. Vassena's outflow perturbation and the criterion of Blokhuis, Stadler and Vassena address conditions that imply oscillation from the spectrum of a Jacobian at an equilibrium. The question here is whether the spectral exclusion forbids all positive periodic orbits. [Banaji, Proposition 5.1 and Appendix B](https://arxiv.org/pdf/1706.00684v2#page=16) · [Angeli, Banaji and Pantea, §1](https://arxiv.org/abs/1301.7076v4) · [Vassena, Theorem 8.2 and Remark 8.3](https://arxiv.org/abs/2402.18188v3) · [Blokhuis, Stadler and Vassena, Theorem 2.4](https://arxiv.org/abs/2508.15273v2).

**Theorem 1.** For every integer $n\ge4$, let the network on $X_1,\ldots,X_n$ consist of the $2n$ separate inflow and outflow reactions and the following two reactions for each $1\le i<n$:

$$
X_{i+1}\longrightarrow X_{i+1}+X_i,
\qquad
X_i+X_{i+1}\longrightarrow X_i.
$$

For every positive general rate vector, at every positive concentration its Jacobian is Hurwitz, meaning all its eigenvalues have strictly negative real parts. For some smooth rate vector the network has a positive hyperbolic periodic orbit on which every species varies. The chosen rates vanish on the nonnegative boundary exactly when one of their reactants is absent.

Theorem 1 disproves Conjecture 5.2 for the complete positive general kinetic family and for the complete general kinetic family. It gives a counterexample even when the spectral premise excludes zero. Its realizing rates are nonmonomial. The mass-action and physical power-law restrictions in general dimension remain open here.

Theorem 4 proves the proposed implication for two planar classes. In one class, all reactant derivatives can be prescribed independently at any positive point. In the other, rates can be independently scaled, all mixed rates share a monomial, and the consuming unary rates satisfy a logarithmic slope condition. Theorem 7 extends the corresponding complete kinetic families to networks with at most two species in each strongly connected component. For mass action in that extension each mixed source projected to a two-species block must contain one copy of each species. Corollary 8 identifies periodic-orbit capacity with local Hopf capacity in the two complete derivative families under the same graph hypothesis. These results, which exclude nonzero imaginary eigenvalues and permit zero, appeared as Theorems 1 and 4 and Corollary 5 of the [preceding edition](https://doi.org/10.5281/zenodo.25013108), published on 9 December 2026. Theorem 9 and Corollary 10 give a fully open three-species example and an extension to all larger species counts under marginal scaling, with an attracting positive hyperbolic orbit.

In Section 1 a diagonal similarity proves the spectral conclusion directly from the path. A resonance produces a periodic orbit in a four-dimensional oscillator with the same Jacobian signs. Smooth reaction rates realize the oscillator, and hyperbolic continuation adds species. The matrix sign argument is classical. Kaszkurewicz and Hsu displayed a tridiagonal feedback example based on Fitts's numerical oscillator, and Willems used resonant averaging in a different fourth-order feedback system. Here the section map proves a hyperbolic orbit for the displayed path equations, and the reaction realization gives a uniform spectral assertion for the complete class. [Jeffries, Klee and van den Driessche, Theorems 1–2 and proof of sufficiency](https://doi.org/10.4153/CJM-1977-035-3) · [Kaszkurewicz and Hsu, equation (3.6), p. 611](https://doi.org/10.1016/0005-1098(79)90009-8) · [Willems, §§7.4–7.5](https://doi.org/10.7551/mitpress/1258.001.0001).

In Section 2 column scaling and outflow subtraction convert a sign condition into an imaginary pair. Stoichiometric signs then give monotonicity or a Dulac multiplier. Póta used the multiplier $1/(xy)$ for planar bimolecular systems, and Banaji, Boros and Hofbauer used it for quadratic trimolecular systems and gave a product form for rank-two quadratic networks. Their planar work also gives the mass-action Jacobian factorization and classifies local bifurcations for low reaction counts and low molecularities. The planar results here use a spectral condition and allow arbitrary product complexes and reaction counts. In Section 3 coefficient splitting realizes a polynomial oscillator due to Castañeda and Rebollo-Perdomo. The realization gives the required marginal scaling laws and translates both explicit orbits into the positive orthant. [Póta, pp. 1621–1622](https://doi.org/10.1063/1.444861) · [Banaji, Boros and Hofbauer, equation (4), Lemmas 13 and 16 and Theorem 30](https://doi.org/10.1007/s11071-024-10068-1) · [Banaji, Boros and Hofbauer, Lemma 3](https://doi.org/10.1111/sapm.12639) · [Castañeda and Rebollo-Perdomo, equation (6) and Lemmas 1–3](https://arxiv.org/abs/2610.09176v1).

## 1. The fully open path

### 1.1. The path Jacobian

**Lemma 2.** A real tridiagonal matrix with strictly negative diagonal, strictly positive superdiagonal and strictly negative subdiagonal is Hurwitz.

Write its superdiagonal entries as $b_i>0$ and its subdiagonal entries as $-c_i$ with $c_i>0$. Choose a positive diagonal matrix $P$ by $P_{11}=1$ and $P_{i+1,i+1}=P_{ii}\sqrt{c_i/b_i}$. The superdiagonal and subdiagonal entries of $P^{-1}JP$ are $\sqrt{b_i c_i}$ and $-\sqrt{b_i c_i}$. Its Hermitian part is the original strictly negative diagonal. Multiplying an eigenvector equation by the conjugate transpose of the eigenvector gives a strictly negative real part for the eigenvalue. This is the path case of classical matrix sign stability. [Jeffries, Klee and van den Driessche, Theorem 1 and its sufficiency proof](https://doi.org/10.4153/CJM-1977-035-3).

The catalytic production reaction on edge $i$ increases only $X_i$ and its rate depends only on $x_{i+1}$. The second reaction consumes only $X_{i+1}$ and its rate increases in both $x_i$ and $x_{i+1}$. Inflows have constant rates, and the outflow of each species contributes strictly negatively to its own diagonal entry. Thus the Jacobian has exactly the signs of Lemma 2 for all positive general rates, regardless of their magnitudes.

### 1.2. A resonant oscillator

**Proposition 3.** For all sufficiently small $\varepsilon>0$, set $a=\sqrt3$, $b=2+9\varepsilon/8$ and $d=3\varepsilon/32$. The system

$$
\begin{aligned}
\dot z_1&=a z_2-dz_1,\\
\dot z_2&=-a z_1+b z_3-dz_2,\\
\dot z_3&=-b z_2+a z_4-dz_3+\varepsilon z_2^3,\\
\dot z_4&=-a z_3-dz_4
\end{aligned}
\tag{1}
$$

has a hyperbolic periodic orbit in $(-4,4)^4$ on which each coordinate varies. Its period tends to $2\pi$ as $\varepsilon$ tends to zero.

At $\varepsilon=0$ the linear part $K$ is skew-symmetric. For $(\omega,k)=(1,1)$ and $(3,-1)$ use

$$
u_{\omega}=(0,1,0,ak/\omega),\qquad
v_{\omega}=(a/\omega,0,k,0).
$$

The four vectors are orthogonal, $Ku_{\omega}=\omega v_{\omega}$ and $Kv_{\omega}=-\omega u_{\omega}$. Write $N_1=4$ and $N_3=4/3$ for the squared lengths. In a neighborhood where both modal amplitudes $A,B$ are positive, write

$$
z=A(u_1\cos\theta+v_1\sin\theta)
 +B(u_3\cos(3\theta+\phi)+v_3\sin(3\theta+\phi)).
$$

The unperturbed equations have $\dot\theta=1$ and fixed $A,B,\phi$. For small $\varepsilon$ the section $\theta=0$ has a smooth first return obtained by increasing $\theta$ to $2\pi$. The reduced variables $w=(A,B,\phi)$ satisfy $dw/d\theta=\varepsilon H(\theta,w,\varepsilon)$ with $H$ smooth and periodic in $\theta$. Consequently the return map $\Pi_\varepsilon$ has the expansion

$$
\Pi_\varepsilon(w)=w+2\pi\varepsilon\overline H(w)+O(\varepsilon^2),
\qquad
\overline H(w)=\frac1{2\pi}\int_0^{2\pi}H(\theta,w,0)\,d\theta.
\tag{2}
$$

The expansion holds with first derivatives in $w$ by smooth dependence of the section flow. In fact the quotient $(\Pi_\varepsilon(w)-w)/(2\pi\varepsilon)$ extends smoothly through zero by integrating $H$ along the section flow.

For the projection calculation put $s=3\theta+\phi$ and $U=A\cos\theta+B\cos s$. The perturbation in (1), divided by $\varepsilon$, is

$$
-\frac3{32}z+\frac98(e_2z_3-e_3z_2)+e_3 U^3,
$$

where $e_i$ denotes the coordinate unit vector. For either mode, radial projection is onto $u_\omega\cos\theta_\omega+v_\omega\sin\theta_\omega$ divided by $N_\omega$. Angular projection is onto $-u_\omega\sin\theta_\omega+v_\omega\cos\theta_\omega$ divided by the product of its squared length and the amplitude. In the linear perturbation, terms involving distinct frequencies have zero average. The diagonal damping contributes $-3A/32$ and $-3B/32$ to the radial components. The central skew perturbation contributes $-9/(8N_1)$ and $9/(8N_3)$ to the angular components. In the cubic term the third coordinate of each projection vector is $k\sin\theta_\omega$ or $k\cos\theta_\omega$, respectively.

With angle brackets denoting the average over $0\le\theta\le2\pi$, expansion of $U^3$ gives

$$
\begin{array}{c|l}
\text{Average}&\text{Value}\\ \hline
\langle U^3\sin\theta\rangle&-3A^2B\sin\phi/8\\
\langle U^3\sin s\rangle&A^3\sin\phi/8\\
\langle U^3\cos\theta\rangle&3A^3/8+3AB^2/4+3A^2B\cos\phi/8\\
\langle U^3\cos s\rangle&3B^3/8+3A^2B/4+A^3\cos\phi/8.
\end{array}
$$

Taking the difference of the fast angular equation and three times the slow one yields

$$
32\overline H(A,B,\phi)=
\begin{pmatrix}
-3A-3A^2B\sin\phi\\
-3B-3A^3\sin\phi\\
54-27(A^2+B^2)-(3A^3/B+9AB)\cos\phi
\end{pmatrix}.
\tag{3}
$$

The point $w_0=(1,1,-\pi/2)$ is a zero. The derivative there is

$$
D\overline H(w_0)=\frac1{32}
\begin{pmatrix}3&3&0\\9&-3&0\\-54&-54&-12\end{pmatrix}.
$$

Its eigenvalues are $3/16,-3/16,-3/8$. The implicit function theorem applied to the extended displacement quotient in (2) gives a nearby fixed point of the return map for all sufficiently small $\varepsilon>0$. Its three return multipliers are $1+2\pi\varepsilon(\lambda+o(1))$, with $\lambda$ running over those three distinct real eigenvalues. Thus the orbit is hyperbolic and of saddle type. The unperturbed orbit at $w_0$ has each coordinate nonconstant, with coordinates bounded by $2$ or $4\sqrt3/3$. Continuity gives the claimed box, nonconstancy, and period limit.

### 1.3. Realization by reaction rates

Use the four-species path from Theorem 1 and the parameters of Proposition 3. Let $\theta_0$ be a smooth nondecreasing function on $[0,\infty)$ that vanishes at zero, is positive on $(0,\infty)$ and equals one on $[1,\infty)$. Integrate a smooth bump supported on $[0,1]$ and strictly positive on $(0,1)$, and normalize its integral to one. Choose a smooth function $\chi$ on the real line with values in $[0,1]$, equal to one on $[-4,4]$ and zero outside $[-5,5]$. Define

$$
f(t)=\int_0^t3s^2\chi(s)\,ds,\qquad
g_1(t)=g_3(t)=at,\qquad g_2(t)=bt-\varepsilon f(t).
$$

Here $f(t)=t^3$ on $[-4,4]$ and $0\le f'(t)\le75$. Take $\varepsilon<1/75$ so that every $g_i$ is strictly increasing with positive derivative. Put $L=6$, $M=100$, $\ell_1=\ell_3=a$, $\ell_2=b$ and $\ell_4=0$. Define the following rates.

| Reaction | Rate |
| --- | --- |
| Inflow of $X_i$ | $M(1+\mathbf{1}_{i>1})+L(d-\ell_i)$ |
| Outflow of $X_i$ | $\theta_0(x_i)(M+e_i^*x_i)$, where $e_1^*=d$ and $e_i^*=d/2$ for $i>1$ |
| $X_{i+1}\to X_{i+1}+X_i$ | $\ell_i x_{i+1}$ |
| $X_i+X_{i+1}\to X_i$ | $\theta_0(x_i)\theta_0(x_{i+1})(M+g_i(x_i-L)+(d/2)x_{i+1})$ |

All inflows are positive. Each $g_i$ is increasing and $g_i(-L)\ge-6\max(a,b)>-18$, since $f(-L)\le0$. Every factor in the outflow and mixed sink rates is positive on its positive reactant domain. The derivatives of the cutoff factors are nonnegative, and the derivatives of the bracketed terms are strictly positive in every relevant reactant. The rates have strictly positive reactant partials and vanish on the boundary exactly when a reactant is absent.

On the box $x=L(1,1,1,1)+z$ with $z\in(-4,4)^4$, every $\theta_0$ factor is one. In row $i>1$ the two losses together contribute $-2M-g_{i-1}(x_{i-1}-L)-dx_i$. In row 1 there is just the loss $-M-dx_1$. Combining these losses with the stated inflows and catalytic production yields (1) in the translated coordinates. Proposition 3 therefore gives the periodic orbit of the fully open four-species network.

### 1.4. Extension to longer paths

Suppose the conclusion holds for the path on $n$ species. Add species $X_{n+1}$ with unit constant inflow and unit linear outflow. Give the two new reactions on its edge rates $\eta x_{n+1}$ and $\eta x_n x_{n+1}$, respectively. At $\eta=0$ the product of the old orbit with $x_{n+1}=1$ is hyperbolic. The appended direction multiplies by $\exp(-T)$ over the old period $T$, and the old nontrivial return multipliers are unchanged. The implicit function theorem on a transverse section preserves the positive hyperbolic periodic orbit for small $\eta>0$. Every old concentration remains nonconstant by continuity. The new equation $\dot x_{n+1}=1-(1+\eta x_n)x_{n+1}$ forces $x_{n+1}$ to vary along this orbit, since $x_n$ varies. Lemma 2 applies to the longer path with the same universal quantifiers. This proves Theorem 1.

## 2. Planar exclusion and small components

### 2.1. The planar theorem

Write the two concentrations as $x,y>0$ and call the species $X,Y$. For a reaction $r$ from one complex to another, let $\gamma_r$ be the product complex minus the reactant complex, in species coordinates. A positive general rate $v_r$ is positive and continuously differentiable in the positive quadrant, with strictly positive partial derivatives in reactant species and zero partial derivatives in the other species. The vector field is $F=\sum_r\gamma_r v_r$. Full openness means that $0\to X$, $X\to 0$, $0\to Y$, and $Y\to 0$ are all present. Independent scaling means that the family contains the rate vector obtained by multiplying each of the rates of any member by an arbitrary positive constant for that reaction.

**Theorem 4.** Suppose a fully open two-species network with positive general kinetics has no Jacobian eigenvalue of the form $i\omega$, with real $\omega\ne0$, for any positive concentration and any member of its rate family. Under either of the following conditions, no member has a nonconstant periodic orbit in the positive quadrant.

1. At every positive concentration, every assignment of strictly positive values to the rate derivatives in reactant species is realizable by a member of the family. This includes complete physical power-law kinetics and complete positive general kinetics in the sense of [Banaji, Definitions 3.4 and 3.6 and Remark 3.7](https://arxiv.org/pdf/1706.00684v2#page=16).
2. The family allows independent scaling. For some fixed $p,q>0$, all rates of reactions with both reactants are positive multiples of $h(x,y)=x^p y^q$. A reaction with sole reactant $X$ and negative $X$ stoichiometric change has rate $r(x)$ with $x r'(x)\ge p r(x)$ for every $x>0$. A reaction with sole reactant $Y$ and negative $Y$ change satisfies $y r'(y)\ge q r(y)$. The requirements apply to the outflows. This includes the complete mass-action family when every mixed reactant complex is $X+Y$. Unary reactant complexes may contain any number of copies of their species.

Here and below, the absence or presence of a periodic orbit means a nonconstant orbit. The theorem covers centers as well as isolated periodic orbits.

### 2.2. Outflows and planar dynamics

Let $A$ denote the contribution to a planar Jacobian from all reactions other than the four required inflows and outflows. The inflows contribute zero and the outflows subtract a diagonal matrix with positive entries.

**Lemma 5.** Suppose the family of Jacobians consists of the matrices $AE-D$ with $A$ in a set of real two-by-two matrices and with $E,D$ arbitrary positive diagonal matrices. It admits a nonzero purely imaginary eigenvalue exactly when some
$$
A=\begin{pmatrix}a&b\\ c&d\end{pmatrix}
$$
has $bc<0$ and at least one of $a,d$ is positive.

**Proof.** An imaginary pair gives trace zero and positive determinant. At trace zero, the diagonal entries are of the form $s,-s$, so the determinant is $-s^2-bc E_{11}E_{22}$. This requires $bc<0$. The trace condition and positivity of $D$ require a positive diagonal entry in $A$.

For the converse, exchange the coordinates if necessary so that $a>0$. Choose $t>0$ so small that
$$
\max(0,-td)<\min(a,\sqrt{-tbc}).
$$
Such a choice exists since $\sqrt{-tbc}$ decreases more slowly than $t$ as $t$ tends to zero. Pick $s$ strictly between the two sides. With $E=\operatorname{diag}(1,t)$ and $D=\operatorname{diag}(a-s,td+s)$, the resulting matrix has diagonal $s,-s$ and determinant $-s^2-tbc>0$. Both entries of $D$ are positive. $\square$

In both cases of Theorem 4, every matrix $AE-D$ formed from an admissible non-flow matrix is admissible. In case 1 we prescribe the non-flow derivatives after multiplying the two columns by the entries of $E$. We also prescribe the outflow derivatives independently. For physical power-law kinetics and any fixed concentration $z$, normalize each rate to have value one at $z$. Its derivative in a reactant coordinate $i$ is its exponent divided by $z_i$, so any positive assignment is possible. Complete positive general kinetics contains these rates.

In case 2, starting from concentrations $x,y$, set the new concentrations to $x/E_{11},y/E_{22}$. Scale each mixed rate so that its value is unchanged at the new point. Its derivatives, which are its value times $p/x,q/y$ at the original point, then change by the required factors. Scale each unary rate by the ratio of its desired derivative to its derivative at the new point. This ratio is positive. Both outflow derivatives can be chosen independently by scaling their rates. For mass action, column scaling also follows from the factorization of the Jacobian in [Banaji, Boros and Hofbauer, equation (4)](https://doi.org/10.1007/s11071-024-10068-1). Taking $E=I$ shows that this describes the whole matrix family in each case.

We may construct non-flow matrices by temporarily setting some allowed rate derivatives or rate multipliers to zero. The signs in Lemma 5 are strict, so sufficiently small positive values give an admissible matrix with the same signs.

**Lemma 6.** A continuously differentiable planar vector field on a product of open intervals has no periodic orbit if its two off-diagonal derivatives are everywhere nonnegative, are everywhere nonpositive, or one vanishes identically. It also has no periodic orbit if it has strictly negative divergence after multiplication by a positive continuously differentiable function.

**Proof.** For nonnegative off-diagonal derivatives, the flow preserves the coordinatewise order. To see this, the difference between two solutions obeys a linear equation whose matrix is the mean Jacobian on the line segment joining them. The off-diagonal entries are nonnegative. On any compact time interval, adding a large scalar multiple of the identity makes the matrix entrywise nonnegative. The integral series for this shifted linear equation preserves nonnegative vectors, and the scalar integrating factor is positive. If both off-diagonal derivatives are nonpositive, reflecting the second coordinate reduces to the nonnegative case.

A periodic orbit is a simple closed curve and contains two distinct points with the same first coordinate, for example intersections with a vertical line through its interior. Label the points $u<v$ in the coordinatewise order and write $v=\phi_s(u)$ for some $s>0$. Then $\phi_{ks}(u)\ge v$ for every integer $k\ge1$. By the pigeonhole principle, the forward rotations of zero by $s$ on the circle of times modulo the period have a subsequence converging to zero. The corresponding orbit points converge to $u$, which contradicts the inequality. If one off-diagonal derivative vanishes identically, one coordinate obeys a scalar autonomous equation. Periodicity makes that coordinate constant, and then the other is constant as well.

For the last assertion, a periodic orbit has zero outward flux for the rescaled vector field, which is tangent along the orbit. Green's theorem contradicts strictly negative divergence on the bounded region inside the orbit. The region lies in the product of intervals. $\square$

### 2.3. Proof of Theorem 4

Call a reaction *self-increasing* in a species if it has that species as a reactant and has positive stoichiometric change in that species. A negative stoichiometric change requires that species to be a reactant.

#### Independently prescribable derivatives

If there is no self-increasing reaction, every non-flow diagonal derivative is nonpositive, and the outflows make the divergence strictly negative. Now suppose that a reaction with change vector $P=(P_1,P_2)^\top$ is self-increasing in $X$, after exchanging species if needed. Thus $P_1>0$. Each reactant derivative of a reaction can be selected independently. In particular a derivative with respect to $x$ inserts a positive multiple of its change vector into the first column of $A$.

If $P_2<0$, both reactants are present. Using the reaction alone with both derivatives positive gives $a>0,b>0,c<0$, contrary to Lemma 5. If $P_2=0$, increasing just its first-column contribution raises $a$ without changing $b,c$. Lemma 5 then forces $bc\ge0$ for every choice of columns. Since the choices in each column are independent, either one off-diagonal is always zero, or both off-diagonals have a common fixed weak sign. Indeed, any strictly positive value in one column rules out a strictly negative value in the other, and conversely. Lemma 6 applies.

It remains to consider $P_2>0$. Put a positive multiple of $P$ in the first column. It gives $a,c>0$, so no negative $b$ can be obtained from the second column. If $b$ always vanishes, apply Lemma 6. Otherwise some second-column choice gives $b>0$. If some first-column generator $Q$ gives $c<0$, then $Q_2<0$ and $Y$ is a reactant of that reaction. Thus $Q_1\ge0$, since a negative $Q_1$ would give a negative $b$. With $Q_1>0$, its first-column contribution already gives $a>0,c<0$. With $Q_1=0$, add a small first-column contribution of $P$ to obtain the same strict signs. In both cases the independent second column with $b>0$ contradicts Lemma 5. Hence $c\ge0$ everywhere, and Lemma 6 applies.

#### A common mixed monomial

Consider first the case where no unary reaction is self-increasing. Multiply the vector field by $1/h$. All mixed reactions become constant vectors and have zero divergence. Each inflow contributes strictly negative divergence. For a unary reaction with reactant $X$ and rate $r(x)$, its contribution is
$$
\nabla\cdot(\gamma r/h)
= \frac{1}{h}\left[\gamma_1\left(r'(x)-\frac{p}{x}r(x)\right)-\gamma_2\frac{q}{y}r(x)\right].
$$
Here $\gamma_1\le0$ and $\gamma_2\ge0$. If $\gamma_1<0$, the growth condition makes the first summand nonpositive. If $\gamma_1=0$, that summand vanishes. The second summand is nonpositive. The same argument for unary reactions of $Y$ shows that the rescaled divergence is strictly negative. When $p=q=1$, this is the classical multiplier $1/(xy)$ [Póta, p. 1621](https://doi.org/10.1063/1.444861), also used by Banaji, Boros and Hofbauer [Banaji, Boros and Hofbauer, Lemma 16](https://doi.org/10.1007/s11071-024-10068-1).

Now choose a unary self-increasing reaction of $X$ with vector $P$, so $P_1>0$ and $P_2\ge0$. First suppose $P_2>0$. This reaction contributes to $a$ and $c$ with positive signs and contributes zero to $b$. If any reaction with $Y$ as a reactant had negative first coordinate, its contribution could give $b<0$ while $P$ is scaled up to make $a,c>0$. This would contradict Lemma 5. Thus $b\ge0$ for all rates. If $b$ always vanishes, apply Lemma 6. Otherwise suppose a reaction $Q$ gives a negative contribution to $c$. Then $Q_2<0$ and both reactants occur, so $Q_1\ge0$. If $Q_1>0$, that reaction alone gives $a>0,b>0,c<0$, which is forbidden. If $Q_1=0$, use $Q$ and a small positive contribution from $P$ to get $a>0,c<0$. A sufficiently small amount of any reaction that contributes positively to $b$ then gives the forbidden pattern. Hence $c\ge0$ and Lemma 6 applies.

Finally suppose $P_2=0$. Increasing the rate of $P$ changes only $a$, so Lemma 5 gives $bc\ge0$ for every rate vector at every point. Fix the mixed rate coefficients. Let $(B,C)^\top$ be the sum of their change vectors weighted by those coefficients. Each remaining off-diagonal contribution comes from a unary reaction producing the other species. Thus
$$
b=U(y)+B h_y(x,y),\qquad c=V(x)+C h_x(x,y),
$$
with $U,V$ sums of nonnegative unary contributions. At each point, if $U$ is nonzero then its value can be any strictly positive number by scaling its contributing unary reactions. Otherwise its value is zero. The same is true of $V$, with independent scales because the two sets of unary reactions are disjoint. Both $h_x$ and $h_y$ are positive. The possible signs of $b$ thus depend only on $B$ and whether there is a unary contribution to $U$, and likewise for $c$. If neither is identically zero, their independence and the condition $bc\ge0$ force a common fixed weak sign. This holds for each fixed choice of mixed coefficients. Apply Lemma 6 to each vector field. $\square$

### 2.4. Networks with small strongly connected components

Put a directed edge from species $j$ to a different species $i$ when some reaction has $j$ as a reactant and changes the amount of $i$. A strongly connected component is a maximal group in which every vertex can reach every other by directed paths.

**Theorem 7.** Let a fully open reaction network have only one- and two-species strongly connected components in this graph. Assume complete physical power-law kinetics, complete positive general kinetics, or complete mass-action kinetics. In the mass-action case assume that every reactant complex containing both species of a two-species component has coefficient one on each of them. If no Jacobian over the entire allowed family and positive orthant has a nonzero purely imaginary eigenvalue, then the family admits no positive periodic orbit.

**Proof.** Order the components so that edges between components go from earlier to later. The Jacobian is block triangular in this order, and each diagonal block has the spectral exclusion because its eigenvalues occur in the full matrix. On a hypothetical periodic solution, the first component is autonomous. A singleton is constant by scalar autonomy. For a two-species component its projected network keeps the two inflows and outflows and inherits the rate family and spectral exclusion. More generally, after earlier components have been shown constant, project each reaction to the current component and freeze all concentrations outside the component at fixed positive values, using their known constants for the earlier components. Derivatives of the current vector field in later components vanish by the definition of the graph, so their frozen values have no effect. Discard reactions with zero projected change and allow repeated projected reactions. Freezing preserves the reactant support inside the component. At a fixed full concentration, the two complete derivative classes can prescribe all derivatives in the projected reactant coordinates independently. For mass action it only changes positive rate constants by positive factors, and a mixed projected reactant is $X+Y$. Thus Theorem 4 applies to the autonomous system for any two-species component. Induction makes every concentration constant. $\square$

### 2.5. Periodic orbit capacity and Hopf bifurcation

**Corollary 8.** Under the graph hypothesis of Theorem 7, with either complete physical power-law kinetics or complete positive general kinetics, the following are equivalent.

1. Some admissible system has a positive periodic orbit.
2. Some admissible Jacobian at a positive concentration has a nonzero purely imaginary eigenvalue.
3. Some one-parameter family of admissible systems undergoes a local Hopf bifurcation at a positive equilibrium, with a simple imaginary pair crossing the imaginary axis transversely and all other eigenvalues off the imaginary axis.

**Proof.** Theorem 7 gives $1\Rightarrow2$, and the local Hopf theorem gives $3\Rightarrow1$ [Vassena, Theorem 8.1](https://arxiv.org/abs/2402.18188v3). To prove $2\Rightarrow3$, fix the concentration $z$ of a spectral witness. Its imaginary pair belongs to a two-species diagonal block. Keep all non-flow derivatives from the witness and keep the two outflow derivatives for that block. In other blocks increase the outflow derivatives enough to make each negative diagonal entry larger in magnitude than its row sum of absolute off-diagonal entries within the block. The eigenvector equation at a component of largest modulus shows that every eigenvalue of these other blocks has strictly negative real part.

At $z$, any rate with reactants can have a prescribed value $v_*>0$ and prescribed positive derivatives $r_j$ in its reactants. Set its power-law exponents to $z_j r_j/v_*$ and choose the rate constant to give value $v_*$ at $z$. In particular, choose the non-flow rate values arbitrarily, then choose the outflow rate values large enough that positive inflows make $z$ an equilibrium. This produces the specified derivatives with complete physical power-law kinetics. Now vary the two outflow exponents in the critical block so that each outflow derivative increases by the same real parameter $\mu$, with the rate constants adjusted to keep the values at $z$ fixed. For sufficiently small $|\mu|$, all exponents and constants remain positive. The equilibrium remains at $z$, the pair translates by $-\mu$, and the other blocks retain their eigenvalues. The crossing is transverse, as in the outflow perturbation of [Vassena, Theorem 8.2](https://arxiv.org/abs/2402.18188v3). Complete positive general kinetics admits the same power-law path. $\square$

## 3. A three-species family with marginal scaling

**Theorem 9.** There is a three-species, twelve-reaction, fully open network with a set of positive general kinetics satisfying the marginal scaling condition of Banaji's Definition 3.10. Every allowed vector field has a Hurwitz Jacobian everywhere in the positive orthant. One member has an attracting positive hyperbolic periodic orbit and a positive hyperbolic periodic orbit of saddle type.

The shared scale in the construction is part of the rate family. The independent-outflow test for this family appears in Appendix A.3.

### 3.1. Realizing a polynomial field

Let $H$ be a polynomial vector field on $\mathbb R^n$. Use concentrations $x=(x_1,\ldots,x_n)$ and let $E_i$ denote the $i$th standard unit vector used to specify a complex. Let $B=(1,\ldots,1)$ as a complex. Include $0\to E_i$, $E_i\to0$, $B\to B+E_i$, and $B\to B-E_i$ for each $i$. For $n\ge2$ these $4n$ reactions are distinct. Their net changes are $E_i,-E_i,E_i,-E_i$, respectively.

Put $G_i(x)=H_i(x)-1+x_i$. Write $G_i=G_i^+-G_i^-$ by separating its positive and negative coefficients, with each of $G_i^\pm$ having nonnegative coefficients. For $S=1+\sum_j x_j$ define $q_i^\pm=S+G_i^\pm$. Let the four rates for species $i$, in reaction order, be

$$
c_i,\qquad \lambda x_i,\qquad \lambda q_i^+(x),\qquad \lambda q_i^-(x),
$$

with all $c_i>0$ independently and a shared $\lambda>0$. Each inflow rate is a positive constant. Each outflow rate has strictly positive derivative in its sole reactant and zero derivative in every other species. Every non-flow rate is positive with all partial derivatives at least $\lambda$, and every species is a reactant in those reactions. This verifies Definition 3.4. The allowable scalar rates for each inflow are all positive constants. For every other reaction its set is the complete positive ray generated by the displayed rate shape. These sets satisfy Definition 3.10. Equivalently, if $\pi_R$ denotes projection to reaction $R$, then $a\pi_R(K)=\pi_R(K)$ for every $a>0$ and every $R$.

Summing the four contributions in species $i$ gives

$$
c_i-\lambda x_i+\lambda q_i^+(x)-\lambda q_i^-(x)
=\lambda H_i(x)+c_i-\lambda.
$$

Thus the vector field is $\lambda H(x)+c-\lambda\mathbf 1$ and its Jacobian is $\lambda DH(x)$. The family contains $H$ at $\lambda=c_1=\cdots=c_n=1$.

### 3.2. The two explicit periodic orbits

Take $n=3$ and $H(x)=F(x-p)$ with $p=(3,3,1/2)$. In the coordinates $(u,v,z)$ of $F$, put $s=u^2+v^2$ and

$$
a(s,z)=-\frac{21s^2-125s+400z^2+100}{21000},\qquad b(s,z)=1+\frac z{10}+\frac s{100},
$$
$$
F(u,v,z)=\big(a(s,z)u-b(s,z)v,\ a(s,z)v+b(s,z)u,\ -z-s/10\big).
$$

This is the field of Castañeda and Rebollo-Perdomo [Castañeda and Rebollo-Perdomo, equation (6), Lemmas 1–3](https://arxiv.org/abs/2610.09176v1). Their Lemma 3 proves $DF(u,0,z)$ is Hurwitz for every real $u,z$. Their Lemma 2 extends this to all of $\mathbb R^3$ by rotational similarity. Translation of the argument preserves this conclusion and multiplication by $\lambda>0$ multiplies the eigenvalues by $\lambda$. Thus the entire fully open family satisfies the spectral hypothesis, also if zero is counted as purely imaginary.

For $r\in\{1,2\}$, evaluating at $s=r^2$ and $z=-r^2/10$ gives $a=0$ and $b=1$. The curves

$$
x(t)=\big(3+r\cos t,\ 3+r\sin t,\ 1/2-r^2/10\big)
$$

therefore solve the ODE at $c=(1,1,1)$ and $\lambda=1$. Their smallest possible coordinates are at least $1$, $1$, and $1/10$ respectively. Each has period $2\pi$. In the variables $(s,z)$ the equations are $\dot s=2sa(s,z)$, $\dot z=-z-s/10$, and the angular equation is $\dot\theta=b(s,z)$. At either circle, the transverse $2\times2$ linearization has trace $-1-2s(42s-125)/21000$ and determinant $s(2s-5)/420$. The determinant is negative at $s=1$, and at $s=4$ the trace is negative and determinant positive. In a neighborhood of either circle the angular equation is smooth and independent of the angle. The nontrivial Floquet multipliers are the exponentials of $2\pi$ times the two transverse eigenvalues. The first orbit is of saddle type and the second is attracting. This proves Theorem 9. $\square$

### 3.3. Extension in dimension

**Corollary 10.** For every $n\ge3$, a fully open $n$-species network with $4n$ reactions has marginally scaling-invariant positive general kinetics with everywhere-Hurwitz Jacobians and an allowed system with a positive attracting hyperbolic periodic orbit.

For $n>3$ use the same realization and append the coordinates $H_j(x)=1-x_j$ for $j=4,\ldots,n$ before splitting coefficients. At nominal rates the two explicit trajectories extend by $x_j=1$. The Jacobian of the enlarged field is block diagonal with the three-dimensional block and $n-3$ diagonal entries equal to $-1$. The new Floquet multipliers are $e^{-2\pi}$, so the attracting orbit retains its stability. $\square$

## Appendix: Verification

### Carried forward

| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.25013108 | Theorem 1 | Section 2.1, proof and supporting lemmas in Sections 2.2–2.3, planar replay in Appendix A.1 |
| 10.5281/zenodo.25013108 | Theorem 4 | Section 2.4, statement and proof, planar replay in Appendix A.1 |
| 10.5281/zenodo.25013108 | Corollary 5 | Section 2.5, statement and proof, planar replay in Appendix A.1 |
| Earlier unpublished three-species manuscript | Theorem 1 | Section 3, proof in Sections 3.1–3.2, certificate and replay in Appendix A.2 |
| Earlier unpublished three-species manuscript | Corollary 2 | Section 3.3, statement and proof, base certificate replay in Appendix A.2 |

### A.1. Path and planar checks

Theorem 1 is proved by the diagonal similarity and the analytic return-map argument. The exact Fourier check uses the two modal frequencies, the cubic perturbation in (1), and the section point $(1,1,-\pi/2)$ from (3). It gives the three reduced displacement eigenvalues $3/16,-3/16,-3/8$. The second check uses Cartesian spectral projectors, real trigonometric moments, and the section time correction. Both confirm the same three eigenvalues. The proof gives a sufficiently small positive parameter interval by the implicit function theorem, without a numerical endpoint. The planar results use exact sign and comparison arguments. Their replay tests examples and finite sign cones by rational arithmetic. The analytic proofs in Section 2 give the universal conclusions.

From the root of the companion replay archive, use CPython 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_stage4.py
nice -n 10 python3 -I -B code/redteam_4.py
nice -n 10 python3 -I -B code/redteam_2.py
```

### A.2. Three-species spectral certificate

The proof uses the published Hurwitz result of Castañeda and Rebollo-Perdomo. A second verification on the domain required by the reaction construction uses exact rational arithmetic. It checks the reaction identities, the periodic solutions and the spectra of all members of the family. For the spectral check it uses rotational similarity and the matrix at $(\sqrt{s},0,z)$

$$
\begin{pmatrix}
a+2s a_s&-b&\sqrt{s}\,a_z\\
b+2s b_s&a&\sqrt{s}\,b_z\\
-\sqrt{s}/5&0&-1
\end{pmatrix}.
$$

Write its characteristic polynomial as $t^3+a_1t^2+a_2t+a_3$. The cubic Routh–Hurwitz test requires positivity of $a_1$, $a_3$ and $a_1a_2-a_3$. These are rational polynomials in $s$ and $w=z+1/2$. Split at $16$ on each axis of $s,w\ge0$. Cover the corner where both coordinates are at least $16$ by $(h,k)\mapsto(16+h+k,16+k)$ and $(h,k)\mapsto(16+h,16+h+k)$ for $h,k\ge0$. Use shifted ordinary powers on unbounded axes and the Bernstein basis on bounded axes, bisecting the longest bounded side if needed. After rescaling the bounded interval to $[0,1]$, the coefficient of index $i$ for a term $t^j$ in degree $d$ is $\binom{i}{j}/\binom{d}{j}$ when $i\ge j$, and zero otherwise. All leaf coefficients are nonnegative. The minimum over coefficients at degree zero on every unbounded axis is strictly positive on each leaf, which bounds the polynomial there because the Bernstein basis functions on each bounded axis sum to one.

| Polynomial | Cover leaves | Smallest certified lower bound |
| --- | ---: | ---: |
| $a_1$ | 5 | $11/21$ |
| $a_3$ | 5 | $159217/176400$ |
| $a_1a_2-a_3$ | 16 | $5583614873/2778300000000$ |

Run `nice -n 10 python3 -B code/counterexample.py` and compare the exact outputs with `data/counterexample.json`. The elapsed time can differ. The appended scalar directions in Corollary 10 are checked by the block argument in Section 3.3.

### A.3. Independent outflow changes in the three-species family

At $x=(3,3,1/2)$ and unit shared scale the Jacobian of Theorem 9 is

$$
\begin{pmatrix}-1/210&-1&0\\1&-1/210&0\\0&0&-1\end{pmatrix}.
$$

If the first two outflow coefficients can be changed independently, replacing both by $209/210$ adds $1/210$ to their diagonal entries. The resulting eigenvalues are $i,-i,-1$, so this enlarged family fails the spectral premise. The rates of Theorem 9 meet Definition 3.4 on the open orthant. Theorem 1 supplies the separate counterexample under independent scaling and the boundary requirement of Definition 3.5. [Banaji, Definitions 3.4–3.5 and 3.10](https://arxiv.org/pdf/1706.00684v2#page=16).

### A.4. Assurance and availability

Machine-reviewed only. Independent AI review by Gemini 4 Neon covered the consolidated proof and the three-species construction. Human specialist review and Lean 4 formalization are pending. OpenAI Codex (GPT-6, December 2026) assisted with the literature search, mathematical derivation, replay code, verification, writing and release preparation. Separate Codex sessions checked the component proofs. Gemini 4 Neon independently reviewed the consolidated proof and the three-species construction and ran separate mathematical and numerical checks.

In the independent review, a separate Fourier calculation reproduced the modal averages. Fourth-order Runge–Kutta integration and Newton shooting on a Poincaré section tested the actual smooth-cutoff reaction systems with four and five species. The respective shooting residuals were below $2\times10^{-14}$ and $3\times10^{-14}$. These numerical checks are supplementary to the analytic proof.

The preceding edition is available at [DOI 10.5281/zenodo.25013108](https://doi.org/10.5281/zenodo.25013108). The companion archive `banaji-fully-open-crn-no-imaginary-eigenvalues-replay.tar.gz` has the following SHA-256 digest.

```text
a22393915b9ec6411bb369d27940d1fdf46535b42a5852f097a431657fad4051
```

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and replay code under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

See the [paper bibliography](paper/references.bib).
