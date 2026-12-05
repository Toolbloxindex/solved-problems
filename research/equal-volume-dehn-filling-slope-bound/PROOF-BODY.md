### Equal-volume partner bound

Write $Q_*=\max\{Q(s),7.584^2\}$. Choose a rational $\lambda\geq1$ with $7.5832^2<\lambda^2Q(s)\le Q_*$. Density gives this choice for $L(s)<7.584$. Otherwise take $\lambda=1$. The generalized coefficient $c=\lambda s$ has length $\lambda L(s)$. Hodgson and Kerckhoff’s §1 and Theorem 5.11 give a compact hyperbolic cone metric $Z$ on the topological filling $M(s)$ with angle $2\pi/\lambda\le2\pi$. Its smooth sectional curvature is $-1$. Since the underlying manifold is homeomorphic to the closed hyperbolic $M(s)$, Storm’s Corollary 6.3 gives $\operatorname{vol}(Z)\ge\operatorname{vol}(M(s))$.

Put $w=\alpha^2$ and $T=4\pi^2$, where $\alpha$ is the radial deformation parameter and the cone angle is $\alpha/\lambda$. Hodgson and Kerckhoff’s Proposition 5.5 and (40)–(43) give the differential estimate for the visual area $\mathcal A$,
$$
\lim_{w\downarrow0}\frac{w}{\mathcal A(w)}=L(c)^2,\qquad
\frac{d}{dw}\frac{w}{\mathcal A(w)}
\le \frac{(1+z^2)^2}{2(3.3957)z^3(3-z^2)} .
$$
For $1/\sqrt3\le z<1$, the displayed function is decreasing, with maximum $\sqrt3/3.3957$. This follows by logarithmic differentiation, which gives numerator $(z^2-1)(z^2+9)$ over the positive denominator $z(1+z^2)(3-z^2)$. Then $w/\mathcal A(w)\le L(c)^2+w\sqrt3/3.3957$. Schläfli’s formula, Hodgson and Kerckhoff’s (44), and Jensen’s inequality give
$$
\operatorname{vol}(M)-\operatorname{vol}(Z)
=\int_0^T\frac{\mathcal A(w)}{4w}\,dw
\ge \frac{\pi^2}{L(c)^2+2\pi^2\sqrt3/3.3957}
>\frac{\pi^2}{Q_*+11}.
$$
The strict step uses $L(c)^2\le Q_*$ and $2\pi^2\sqrt3/3.3957<11$. The volume comparison therefore gives the same strict lower bound on $D_s=\operatorname{vol}(M)-\operatorname{vol}(M(s))$.

For a normalized length above $8.5$, Hodgson and Kerckhoff’s upper envelope in Theorem 5.12 gives a volume drop below $0.155$, certified by a rational upper Riemann sum at $z=0.76$. The squared length is also above $57.5041$. Hodgson and Masai’s Remark 2.3(b), (2.6), then gives $Q(t)\le\pi^2/D_t+7.05$ if $L(t)>8.5$. With $D_s=D_t$ this yields $Q(t)<Q_*+18.05$. If $L(t)\le8.5$, then $Q(t)\le72.25<Q_*+18.05$. When both lengths exceed $8.5$, subtract the two endpoints of the Hodgson–Masai correction interval at the common drop to obtain $12.87$. For the short row, $Q(t)<90.30<9.503^2$. The new window improves the $9.97$ disjunct in Futer–Purcell–Schleimer’s Theorem 3.24(2) on the stated domain.

### Parent-induced reversing pairs

A reversing parent isometry preserves the primitive homological longitude up to sign. In a marked basis $(e,h)$ with longitude $h$ and determinant one, a representative modulo overall sign sends $e$ to $e+kh$ and $h$ to $-h$. For the associated unit-area cusp translations $E,H$, preserving the mixed Gram entry requires $k=-2\langle E,H\rangle/|H|^2$ to be an integer. The verified interval excludes every integer for 20,597 parents. The verified canonical retriangulations of o10_104401 and o10_136536 have no reversing automorphisms. The remaining parent supplies an exact reversing simplicial map with the swap action. Its two fixed primitive slopes are its only exceptional slopes, by Li’s complete list. Each distinct swap pair therefore gives reversing hyperbolic fillings. Composing any reversing filling homeomorphism on this parent with the inverse of the reflection gives an orientation-preserving comparison. Goerner, Haraway, Hoffman and Trnková’s Theorem 1.1 forces its slopes to agree.

### Finite census coverage

The shorter-slope systole bound from Futer–Purcell–Schleimer’s Theorem 3.24(1) and Goerner et al.’s Table 1 give a uniform radius below 106. Lemma 3.4 of Futer–Purcell–Schleimer places both slopes of a pair on the same longitudinal intersection line $p>0$. In the above basis, with $A=|H|^2$ and $b=\langle E,H\rangle/A$, one has $Q(p,q)=p^2/A+A(q+pb)^2$. When both slopes are long, the exact difference for $q<k$ is $A(k-q)|q+k+2pb|$. The interval enumeration bounds the integer sum and difference outward, retaining all candidates when the reflection factor can vanish. The archive gives the complete rational rectangles and an expansion command.

The exact exceptional ledger contributes 60,393 slopes and 68,448 same-parent pairs with zero reversing matches on this stratum. The hyperbolic receipts record 14,713 disjoint-volume comparisons and clear 2,649 parents including the amphichiral parent. The compact ledger records 17,951 bounded parents with non-induced comparisons pending. The three paired controls used 65, 67 and 68 filled-volume calls with measured short anchors and zero with the new length bound. Both routes retained the published reversing control o9_39009, which has an exact signed closed triangulation match. The PDF gives the full source locators, the independent replay limits, and the data and code manifest.
