# A counterexample to the quadratic Veronese formula over the rational quaternions

## Source and exact scope

The MathOverflow problem credited in the catalogue to Darius Alexander asks whether there is a Veronese-type embedding of the quaternionic projective line $\mathbb{H}P^1$ into $\mathbb{H}P^n$. It gives a cubic formula over $\mathbb{C}$ and points out that noncommutativity makes the usual Veronese formula ill-defined over the quaternions. [Quaternionic Veronese Embedding](https://mathoverflow.net/questions/57501)

This supporting result gives an explicit instance of that obstruction for the quadratic rule $(z,w)\mapsto(z^2,zw,w^2)$, with the mixed product in the displayed order. The inputs $(j,1)$ and $(ji,i)$ represent the same point in right homogeneous coordinates because the second is obtained by right multiplication by $i$. There is no single rational quaternion, even allowing zero, that right-multiplies the three coordinates of the first output into those of the second. The calculation is in the rational quaternion algebra $\mathbb{H}_{\mathbb{Q}}$, with rational coordinates in the basis $1,i,j,k$ and the usual Hamilton multiplication.

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

**Counterexample.** Fix $i=(0,1,0,0)$ and $j=(0,0,1,0)$ in $\mathbb{H}_{\mathbb{Q}}$. No $q\in\mathbb{H}_{\mathbb{Q}}$ satisfies the following three equations simultaneously.

$$
\begin{aligned}
(jj)q &= (ji)(ji),\\
(j\cdot 1)q &= (ji)(1\cdot i),\\
(1\cdot 1)q &= (1\cdot i)(1\cdot i).
\end{aligned}
$$

## Proof

The pair $(j,1)$ has nonzero second coordinate, and multiplying both its coordinates on the right by $i$ gives $(ji,i)$. The multiplier is invertible, with inverse $-i$ since $i^2=-1$. Thus the second pair is also nonzero and both pairs represent the same right projective point. Applying the quadratic rule gives the triples in the displayed equations. Both triples are nonzero, since their last coordinates are $1$ and $i^2=-1$, respectively.

Suppose that $q$ satisfies the three equations. The last equation and the left identity law force $q=i^2$. Substitute this value into the first equation. By $j^2=i^2=-1$, its left side is

$$
(jj)(ii)=(-1)(-1)=1.
$$

The Hamilton multiplication rules give $ji=-k$ and $k^2=-1$, so its right side is

$$
(ji)(ji)=(-k)(-k)=-1.
$$

Taking real coordinates in the rewritten first equation gives $1=-1$ in $\mathbb{Q}$. The finite computation in the Lean proof is a single comparison over $\mathbb{Q}$ of the real coordinates of the two fixed rational quaternions $(jj)(ii)$ and $(ji)(ji)$. The kernel decision procedure confirms that these coordinates are unequal. The first and last equations already give a contradiction, so the two output triples represent distinct right projective points.

## Lean statements

- `OMA.S_mo_57501.qi` and `OMA.S_mo_57501.qj` define the rational quaternions $i$ and $j$ by their four coordinates.
- `OMA.S_mo_57501.main` states that no rational quaternion satisfies the three coordinate equations. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition by forcing the scalar from the last equation and comparing the real coordinates in the first. [Lean proof](proof.lean)
