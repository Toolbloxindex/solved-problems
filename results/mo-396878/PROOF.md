# The displayed quaternionic polynomial has a unique complex zero

## Source and exact scope

Hvjurthuk’s MathOverflow problem asks for a Bézout-type criterion for complex solutions of $n$ homogeneous polynomials in $n+1$ variables, with quaternionic coefficients on both sides of the variables. [MathOverflow problem](https://mathoverflow.net/questions/396878)

This supporting result concerns the displayed example $jx_1j-x_1x_0+ix_0i+kx_0$. The product $-x_1x_0$ has degree two and the other terms are linear, so the example falls outside the homogeneous class in the problem. The Lean statement comes from repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` with the credit “statement submitted by @Genbox”.

The coordinate rule agrees with ordinary multiplication for any two real quaternions. When both inputs to the example lie in the complex plane spanned by $1$ and $i$ inside the quaternions, the only way for the example to vanish is for both inputs to be zero.

Write $\mathbb{H}$ for the real quaternions and list coordinates in the order $1,i,j,k$. For real $a,b$, put $C(a,b)=a+bi$. Let $Q$ denote the coordinate multiplication used in the statement. In coordinates, for $x=(r,s,t,u)$ and $y=(R,S,T,U)$, it is

$$
Q(x,y)=\bigl(
  rR-sS-tT-uU,\;
  rS+sR+tU-uT,\;
  rT-sU+tR+uS,\;
  rU+sT-tS+uR
\bigr).
$$

Define $P(x,y)=Q(Q(j,y),j)-Q(y,x)+Q(Q(i,x),i)+Q(k,x)$, with the usual quaternion addition and subtraction.

**Theorem.** For all $x,y\in\mathbb H$, $Q(x,y)=xy$. For all $a,b,c,d\in\mathbb R$,

$$
P(C(a,b),C(c,d))=0
\quad\Longleftrightarrow\quad
a=0\ \land\ b=0\ \land\ c=0\ \land\ d=0.
$$

## Proof

The Lean definition of $Q$ uses the four coordinate expressions of ordinary quaternion multiplication, including the zero factors and signs simplified in the display above. Unfolding the definitions gives $Q(x,y)=xy$ by reflexivity for arbitrary $x$ and $y$.

Set $x=C(a,b)$ and $y=C(c,d)$. To compute $P(x,y)$, use $i^2=j^2=-1$, $ji=-k$, $kj=-i$, and $ki=j$, all given by the coordinate multiplication formula. In particular, $jy=cj-dk$ and $ix=-b+ai$. Multiplying the four terms gives

$$
\begin{aligned}
(jy)j &= -c+di,\\
yx &= (ca-db)+(cb+da)i,\\
(ix)i &= -a-bi,\\
kx &= ak+bj.
\end{aligned}
$$

Addition and subtraction operate coordinate by coordinate. Thus

$$
P(C(a,b),C(c,d))=\bigl(-c-(ca-db)-a,\ d-(cb+da)-b,\ b,\ a\bigr).
$$

Lean proves this identity by quaternion extensionality, which reduces equality to equality of the four coordinates. Expanding the product and sum formulas and simplifying gives the $j$ and $k$ coordinates directly. In the real and $i$ coordinates, ring normalization verifies the polynomial identities by expanding and collecting terms over $\mathbb{R}$.

Suppose $P(C(a,b),C(c,d))=0$. Projecting onto the $k$ and $j$ coordinates gives $a=0$ and $b=0$, respectively. With these values the real and $i$ coordinates reduce to $-c$ and $d$. Both must be zero, so $c=0$ and $d=0$. Conversely, if $a=b=c=d=0$, substitution gives zero in all four coordinates, hence $P(C(a,b),C(c,d))=0$.

## Lean statements

- `OMA.S_mo_396878.H` abbreviates the real quaternions. `OMA.S_mo_396878.cplx` gives the embedding $C$, and `OMA.S_mo_396878.qi`, `OMA.S_mo_396878.qj`, and `OMA.S_mo_396878.qk` are the basis units $i,j,k$.
- `OMA.S_mo_396878.qmul` defines $Q$, and `OMA.S_mo_396878.examplePoly` defines $P$ using it.
- `OMA.S_mo_396878.main` states the conjunction of the multiplication identity and the equivalence describing the unique complex zero. [Lean statement](statement.lean)
- The private lemma `mo396878_coordinates` gives the four coordinates of $P$ on complex inputs. `OMA.solution` proves both parts of `OMA.S_mo_396878.main`. [Lean proof](proof.lean)
