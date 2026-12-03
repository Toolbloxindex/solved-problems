# A counterexample to strong causality for standard Wick-rotatable spacetimes in $3+1$ dimensions

## Source and exact scope

Bastam Tajik's MathOverflow problem asks which formulations of Wick rotatability imply strong causality. It singles out the Helleland–Hervik formulation and the $3+1$-dimensional case. It also asks whether a spacetime with a closed timelike curve can admit a Wick rotation. [MathOverflow problem 462304](https://mathoverflow.net/questions/462304)

The statement in the upstream repository (statement credited to @aishiker) is from commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. It uses Helleland and Hervik's standard Wick rotation to a positive-definite slice. The tangent space of that slice supplies the Euclidean member of the compatible triple at the common point. [Wick rotations and real GIT](https://arxiv.org/abs/1703.04576)

In this case, a spacetime with three spatial dimensions and one time dimension admits a standard Wick rotation to a Riemannian manifold, yet there is a point with an open neighborhood that contains no chronological diamond about it. The same example has a closed timelike curve, as the curve formula below shows.

Write $a\prec b$ if there is a smooth curve $c\colon\mathbb R\to P$ with $c(0)=a$ and $c(1)=b$, whose velocity satisfies $g(\dot c,\dot c)<0$ and $g(T,\dot c)<0$ at every parameter in $[0,1]$. A chronological diamond about $p$ is the set of all $x$ with $a\prec x\prec b$ for some fixed $a,b$ satisfying $a\prec p\prec b$. Strong causality in the statement requires every open neighborhood of every point to contain such a diamond.

**Counterexample.** There exists a connected, Hausdorff, second-countable smooth real four-manifold $P$ with a smooth symmetric nondegenerate metric $g$ and a smooth field $T$ such that at every point $g(T,T)<0$ and $g(v,v)>0$ for every nonzero $v$ with $g(T,v)=0$. There also exist a connected, Hausdorff, second-countable complex four-manifold $A$, smooth in its underlying real charts, with a holomorphic symmetric nondegenerate complex bilinear metric $h$, and a connected, Hausdorff, second-countable smooth real four-manifold $Q$ with a smooth symmetric positive-definite metric. There are smooth embeddings $P\to A$ and $Q\to A$ that pull $h$ back to their respective metrics. At a common image point their tangent images are the fixed spaces of two commuting real-linear involutions of the complex tangent space that each anticommute with multiplication by $i$. For some $p\in P$ and some open $U\subseteq P$ containing $p$, every pair $a,b\in P$ with $a\prec p\prec b$ admits an $x\in P\setminus U$ with $a\prec x\prec b$.

## Proof

### The manifolds and their metrics

Use coordinates indexed by $0,1,2,3$ and set $r_e(x)=x_0^2+e x_1^2$. The three manifolds are

$$
\begin{aligned}
 P&=\{x\in\mathbb R^4:r_1(x)\ne0\},\\
 A&=\{x\in\mathbb C^4:r_1(x)\ne0\},\\
 Q&=\{x\in\mathbb R^4:x_0+x_1>0,\ x_0-x_1>0\}.
\end{aligned}
$$

These are open by continuity of the defining polynomials and linear forms. Their inherited charts make them Hausdorff and second-countable, with $P,Q$ smooth and $A$ complex analytic and also smooth over $\mathbb R$. In these charts the coordinate map is inclusion and the inverse is the identity in coordinates on its open target, so its derivative there is the identity. Smoothness and derivatives of maps into these open sets can therefore be checked in the ambient coordinates.

For $P$, identify the first two real coordinates with $z=x_0+i x_1$. Then $r_1(x)=|z|^2$. The map $(w,u,v)\mapsto(\operatorname{Re}\exp w,\operatorname{Im}\exp w,u,v)$ from $\mathbb C\times\mathbb R^2$ is continuous and onto $P$, since the complex exponential is nonzero everywhere and $\exp(\log z)=z$ for $z\ne0$. Thus $P$ is connected by the continuous-image theorem. For $A$, use the complex linear coordinates $z=x_0+i x_1$ and $w=x_0-i x_1$, with inverse $x_0=(z+w)/2$, $x_1=(z-w)/(2i)$. In these coordinates $r_1=zw$. Taking exponentials in the first two coordinates and then applying the inverse change of coordinates gives a continuous surjection from $\mathbb C^4$ onto $A$, proving connectedness in the same way. The set $Q$ is convex because each strict linear inequality is preserved by convex combinations. It contains $o=(1,0,0,0)$ and is therefore connected. On $Q$ the product $r_{-1}(x)=(x_0+x_1)(x_0-x_1)$ is strictly positive.

Define the linear forms

$$
 R_e(x;v)=x_0v_0+e x_1v_1,\qquad L(x;v)=x_0v_1-x_1v_0
$$

and the symmetric bilinear form

$$
 B_e(x;v,w)
 =R_e(x;v)R_e(x;w)-eL(x;v)L(x;w)
   +r_e(x)^2(v_2w_2+v_3w_3).
$$

Use $B_1$ on $P$ and $A$, and $B_{-1}$ on $Q$. The coefficients are polynomial, hence smooth over $\mathbb R$ and holomorphic over $\mathbb C$. To verify nondegeneracy when $e\ne0$ and $r_e(x)\ne0$, consider the coordinates on vectors given by $(R_e(x;v),L(x;v),v_2,v_3)$. The first two forms have determinant $r_e(x)$ in the first two coordinates. In particular, testing $B_e(x;v,\cdot)$ on $(x_0,x_1,0,0)$, $(-e x_1,x_0,0,0)$ and the coordinate vectors in positions $2,3$ gives respectively $r_e R_e(x;v)$, $-e r_e L(x;v)$, $r_e^2v_2$ and $r_e^2v_3$, with $r_e=r_e(x)$. If these all vanish, the four vector coordinates vanish, so $v=0$. On $Q$ the diagonal expression is a sum of squares with positive coefficients in these coordinates, so it is positive for every nonzero $v$.

On $P$ take $T(x)=(-x_1,x_0,0,0)$. The tangent bundle in the inherited charts has base coordinates $x$ and ordinary vector coordinates, since the chart transitions have identity derivative. The section $x\mapsto(x,T(x))$ is smooth in these coordinates. Now $R_1(x;T)=0$ and $L(x;T)=r_1(x)$, so

$$
 g_x(T,v)=-r_1(x)L(x;v),\qquad g_x(T,T)=-r_1(x)^2<0.
$$

For $v$ orthogonal to $T$, the angular form $L(x;v)$ vanishes. The remaining squares in $B_1(x;v,v)$ are strictly positive in sum unless $R_1(x;v)=v_2=v_3=0$, which together with $L(x;v)=0$ would force $v=0$. This gives the required Lorentzian signature and time orientation.

### The standard Wick rotation

Embed $P$ by the real inclusion and $Q$ by the restriction of $F(x)=(x_0,i x_1,x_2,x_3)$. The first image lies in $A$ because its $r_1$ equals the original $r_1$. For the second, $r_1(Fx)=r_{-1}(x)>0$. Both maps are restrictions of real-linear maps with continuous left inverses given by taking real parts, after dividing the coordinate in position $1$ by $i$ for the second map. They are therefore topological embeddings, and they are smooth with derivatives equal to the respective linear maps. The real inclusion induces $B_1$ by the same polynomial formula. For $F$, the pullback identities are $R_1(Fx;Fv)=R_{-1}(x;v)$ and $L(Fx;Fv)=iL(x;v)$. Together with the identity for $r_1(Fx)$, these change the negative angular term in $B_1$ to the positive angular term in $B_{-1}$, so $F$ induces the metric of $Q$.

The point $o$ belongs to both domains, since $r_1(o)=1$ and both defining linear forms of $Q$ equal $1$ there. Lean checks the equality of the two images at $o$ over all four coordinate indices $0,1,2,3$, obtaining the values $1,0,0,0$ for each image. The tangent images at this common point are $\mathbb R^4$ and $\mathbb R\times i\mathbb R\times\mathbb R^2$. Ordinary coordinatewise conjugation fixes exactly the first space. Coordinatewise conjugation followed by a sign change in position $1$ fixes exactly the second, since a complex number equals its negative conjugate exactly when it is purely imaginary. These maps are real-linear involutions and both anticommute with multiplication by $i$. Their two compositions are the same sign change, because the sign is real. This verifies the standard Wick rotation condition.

### Timelike curves and failure of strong causality

Take any $a,b\in P$. Write $z_a=a_0+i a_1$, $z_b=b_0+i b_1$, $\alpha=\log z_a$ and $\delta=\log z_b-\alpha$. Both logarithms satisfy the exponential identity because neither planar coordinate is zero. Set $d=b_2-a_2$, $f=b_3-a_3$ and $M=(\operatorname{Re}\delta)^2+d^2+f^2$. Choose a natural number

$$
 n>\frac{M+1-\operatorname{Im}\delta}{2\pi}
$$

by the Archimedean property, which applies since the right side is a real number and $2\pi>0$. Put $\sigma=\delta+2\pi i n$. Its imaginary part is greater than $M+1\ge1$, so $\operatorname{Im}\sigma>0$ and $(\operatorname{Im}\sigma)^2>M$. Its real part is unchanged from $\delta$.

Define

$$
 z(s)=\exp(\alpha+s\sigma),\qquad
 c(s)=(\operatorname{Re}z(s),\operatorname{Im}z(s),a_2+sd,a_3+sf).
$$

The curve lies in $P$ for every real $s$ because the exponential never vanishes. It is smooth by smoothness of the complex exponential, the real and imaginary projections, and the affine coordinate functions. The exponential identity at $\alpha$ gives $c(0)=a$. At $s=1$ the exponent is $\log z_b+2\pi i n$, which exponentiates to $z_b$ by the $2\pi i$ period, so $c(1)=b$.

The derivative of the exponential and the chain rule give $z'(s)=z(s)\sigma$. Thus the first two coordinates of $\dot c(s)$ are the real and imaginary parts of $z(s)\sigma$, and the last two are $d,f$. Substituting these into the two linear forms gives $R_1(c;\dot c)=r_1(c)\operatorname{Re}\sigma$ and $L(c;\dot c)=r_1(c)\operatorname{Im}\sigma$. In fact, for $z=x+iy$ and $\sigma=u+iv$, the planar velocity has entries $xu-yv$ and $xv+yu$, yielding $(x^2+y^2)u$ and $(x^2+y^2)v$ in the two forms. It follows that

$$
 \begin{aligned}
 g_c(\dot c,\dot c)&=r_1(c)^2\big(M-(\operatorname{Im}\sigma)^2\big)<0,\\
 g_c(T,\dot c)&=-r_1(c)^2\operatorname{Im}\sigma<0 .
 \end{aligned}
$$

The inequalities hold for all real $s$, so $a\prec b$. The same formula with $\alpha=0$, $d=f=0$ and $\sigma=2\pi i$ gives a closed timelike curve through $o$. Its planar coordinate $\exp(2\pi i s)$ has period $1$, and both timelike inequalities hold because $\operatorname{Im}\sigma=2\pi>0$ and $M=0$.

Finally, take $p=o$ and $U=\{x\in P:x_2\ne1\}$. This set is open by continuity of the coordinate projection and contains $p$ because $p_2=0$. The point $q=(1,0,1,0)$ lies in $P$ because $r_1(q)=1$, and it lies outside $U$ because $q_2=1$. For any $a,b\in P$, the curves just constructed prove $a\prec q\prec b$. Every chronological diamond therefore contains $q$, so no diamond about $p$ is contained in $U$.

## Lean statements

- `OMA.S_mo_462304.main` states the upstream implication for every `Space`. Its hypothesis is the existence of a `WickPair` satisfying `StandardWickRotation`, and its conclusion is `StronglyCausal`. The latter uses `chronoBefore` and `futureTimelike` with the curve convention above. [Lean statement](statement.lean)
- `WickCounterexample.spacetime` defines the Lorentzian manifold and time orientation. `WickCounterexample.wick` gives the ambient manifold, positive-definite slice and two metric-inducing embeddings. `WickCounterexample.standard` proves that this pair satisfies the shared-point and commuting-conjugation conditions. [Lean proof](proof.lean)
- `WickCounterexample.all_chrono` proves that every ordered pair of points is chronologically related. `WickCounterexample.not_strongly_causal` uses that fact to refute the diamond condition. `OMA.disproof` proves the negation of the proposition stated by `OMA.S_mo_462304.main`. [Lean proof](proof.lean)
