# Scaling the leading volume of an interior Minkowski sausage

## Source and exact scope

The source problem is the conjecture of Anna Rozanova-Pierrat, Alexander Teplyaev, Steffen Winter, and Martina Zähle that fractal curvatures and their scaling exponents appear in the short-time heat content asymptotics of domains with fractal boundary. [Fractal curvatures and short-time asymptotics of heat content](https://arxiv.org/abs/2502.02989)

The theorem uses the statement from LeftToSolve's open-math-agents repository (commit 08aa66f4de98f295d7f83f4f4cb2e288c4c444b9). It is a supporting result for the heat-content problem through its estimate on interior boundary-layer volume.

For a bounded set $\Omega\subseteq\mathbb R^n$, write $\partial\Omega$ for its topological boundary and define its interior sausage volume by
$$
V_\Omega(r)=\operatorname{vol}\{x\in\Omega : \operatorname{dist}(x,\partial\Omega)<r\}.
$$
The layer lies in a bounded set, so its Lebesgue volume is finite and can be taken as a real number. Lean uses infimum distance to the boundary, with value zero for an empty boundary. All limits in the width are taken through positive real numbers. For functions $f$ and $g$ with $g(r)\ne 0$ for all sufficiently small $r>0$, the notation $f(r)=o(g(r))$ as $r\to0^+$ means $f(r)/g(r)\to0$.

Suppose the interior boundary-layer volume of a bounded, open, connected set in dimension $n$ has a positive finite limit after division by the width to the power $n-d$, where $n-1\le d<n$. Multiplying the width by a fixed positive factor scales the leading volume by that factor raised to $n-d$. The error is negligible compared with the original width raised to $n-d$.

**Theorem.** For every $n\in\mathbb N$, every open, connected, bounded set $\Omega\subseteq\mathbb R^n$, and all real $d,z,M$ satisfying $n-1\le d<n$, $z>0$, and $M>0$, assume
$$
\lim_{r\to0^+}\frac{V_\Omega(r)}{r^{n-d}}=M.
$$
Then, as $r\to0^+$,
$$
V_\Omega(zr)-z^{n-d}V_\Omega(r)=o(r^{n-d}).
$$

## Proof

Set $s=n-d$ and let $A(r)=V_\Omega(r)/r^s$ for $r>0$. By hypothesis, $A(r)\to M$ as $r\to0^+$. Because $z>0$, the map $r\mapsto zr$ sends positive widths to positive widths and tends to zero as $r\to0^+$ by continuity. Thus $zr\to0^+$, so composing with the assumed limit gives $A(zr)\to M$.

Multiplying both limits by the constant $z^s$ and subtracting gives
$$
z^s A(zr)-z^s A(r)\longrightarrow z^sM-z^sM=0.
$$
For each $r>0$, both $r^s$ and $z^s$ are positive. The real power law for positive factors gives $(zr)^s=z^s r^s$, which lets us cancel $z^s$ in the first term and combine the fractions to get
$$
z^s A(zr)-z^s A(r)
=\frac{z^s V_\Omega(zr)}{(zr)^s}-\frac{z^s V_\Omega(r)}{r^s}
=\frac{V_\Omega(zr)-z^s V_\Omega(r)}{r^s}.
$$
This quotient tends to zero, which is the claimed little-$o$ relation. The argument uses the assumed volume limit and positivity of the scaling factor.

## Lean statements

- `OMA.S_arxiv_2502_02989.sausageVolume` defines the interior sausage volume using points of $\Omega$ whose infimum distance to its boundary is strictly less than $r$.
- `OMA.S_arxiv_2502_02989.main` states the little-$o$ estimate under the domain, parameter, and volume-limit hypotheses in the theorem.
- `OMA.solution` proves that exact statement. It composes the assumed limit with positive rescaling and uses the quotient characterization of little-$o$ with the eventually positive denominator $r^{n-d}$.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
