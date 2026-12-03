# A counterexample to compact contractible enlargement of a Peano continuum

## Source and exact scope

The source asks two enlargement problems for Peano continua in connected, locally path-connected metrizable spaces. One asks whether trivial homotopy through degree $n$ in the ambient space can be retained in a compact enlargement. This means path connectedness and vanishing of every based homotopy group in degrees $1,\ldots,n$. The second asks for a compact contractible enlargement in a contractible ambient space. The checked proposition conjoins the two universal assertions, and the disproof refutes the second. A Peano continuum here is nonempty, compact, connected, and locally connected in its subspace topology. [MathOverflow 362194 (2020)](https://mathoverflow.net/questions/362194).

**Counterexample.** There is a contractible, connected, locally path-connected metrizable space $X$ containing a Peano continuum $K$ such that no compact subset of $X$ which contains $K$ is contractible.

## Proof

### The telescope

On the unit circle write $a(z)=\pi(1-\operatorname{Re}z)$ and $f(z)=e^{ia(z)}$. The continuous function $a$ takes every value in $[0,2\pi]$ by connectedness and its values at $1,-1$, so $f$ is onto. Form the mapping telescope of $f$ with stages $S^1\times[0,1]$ for $n=0,1,\ldots$, identifying $(z,1)$ in stage $n$ with $(f(z),0)$ in stage $n+1$. The stage maps into $\mathbb R\times\mathbb C^2$ are
$$
(z,s)\longmapsto (n+s,(1-s)z+sf(z),s(1-s)(z-1)).
$$
The height coordinate determines the stage and parameter away from seams, and the third coordinate recovers $z$ for $0<s<1$. The second coordinate at $s=0$ is $z$ and at $s=1$ is $f(z)$, so precisely the prescribed seam identifications occur. The compact stage images form a locally finite closed cover by their height ranges. Thus the map from the disjoint union of stages is a closed surjection, since the image of a closed set is a locally finite union of compact images of its stage restrictions. The subspace topology agrees with the telescope quotient topology and is metrizable. For any open set in the quotient, the preimage of each of its path components is a union of path components of the open preimage. These are open in the disjoint union of cylinders, so the path components are open in the quotient. This gives local path connectedness.

Here is a contraction. Move $(z,s)$ of stage $n$ upward from height $n+s$ to $n+1+\min(2s,1)$ by linear interpolation of heights. Retain the angular coordinate $z$ until crossing the first seam and use $f(z)$ in the next stage. These rules agree at the seam in the interpolation and for the two original representations of a seam point. They give a homotopy to the map sending $(z,s)$ to $(f(z),\min(2s,1))$ of stage $n+1$.

Now put $b_\tau(z)=e^{i(1-\tau)a(z)}$. For $2s\le1$, move the shifted point to $(b_\tau(z),2s)$ of stage $n+1$. For $2s\ge1$ put it at the bottom of stage $n+2$, with angular coordinate
$$
\exp\!\left(i\big[(2-2s)a(b_\tau(z))+(2s-1)(1-\tau)a(f(z))\big]\right).
$$
At $2s=1$ the two formulas agree by the glue map $f$. At $s=1$ the formula equals the next stage's bottom formula at $f(z)$, so the stage maps give a continuous homotopy by locally finite gluing. At $\tau=0$ it starts at the shifted map. At $\tau=1$ it lands on the ray of angular coordinate $1$, since $a(1)=0$ and $f(1)=1$. This ray contracts to its endpoint. The space is thus contractible and connected.

### Forcing every level into an enlargement

Suppose a contractible subset contains the level-$n$ circle but misses a point of the level-$n+1$ circle, say the point with angular coordinate $c$. Choose $b$ on the circle with $f(b)=c$. On the punctured telescope define a map to the circle. In stage $n$ for $s<1$, put $w=z/b$ and use
$$
-w^{-1}\frac{w-s}{\overline{w-s}}.
$$
The denominator vanishes only at the excluded point $(b,1)$. The bottom value is $-z/b$. At $s=1$ wherever defined, $(w-1)/\overline{w-1}=-w$, so the formula extends with value one on the remaining top. Use the constant one on the later stages. On stage $n-1$, if present, use $-e^{isa(z)}/b$, and on all earlier stages use the constant $-1/b$. These values agree at every seam and are continuous by the closed, locally finite stage cover restricted to the punctured space. Multiply the map by $-b$ to obtain the identity on the angular coordinates at level $n$.

This would factor the identity of the circle through a contractible subset, making it nullhomotopic. For completeness, a nullhomotopy of the circle identity would lift along the covering $t\mapsto e^{it}$, starting with a constant lift. Ending at the identity would then give a continuous real function $s$ on the circle with $e^{is(z)}=z$. By uniqueness of lifts, $s(e^{it})=t+s(1)$ for every real $t$, contrary to periodicity at $2\pi$. Thus any contractible subset containing the level-$n$ circle contains the whole level-$n+1$ circle. The level-zero circle is a Peano continuum, and a contractible enlargement therefore meets arbitrarily high levels by induction. Compactness would give bounded height by continuity. This proves the counterexample.

## Lean statements

`OMA.S_mo_362194.main` conjoins the finite-homotopy and contractible enlargement assertions. `S66Telescope.retraction_punctured` gives the punctured-space map, `S66Telescope.no_compact_telescope_enlargement` excludes compact contractible supersets of the initial circle, and `OMA.disproof` refutes the conjunction using the contractible case. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-362194/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-362194/proof.lean).
