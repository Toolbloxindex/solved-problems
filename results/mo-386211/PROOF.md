# Modular law of weight $-1$ and index $1/2$ for the totalized Weierstrass sigma expression under $\mathrm{SL}_2(\mathbb Z)$, with $\operatorname{Im}\tau>0$ and $z\in\mathbb C$

## Source and exact scope

In a 2021 MathOverflow problem, xir asks for the weight and index of the Weierstrass sigma function used to orient $\mathrm{tmf}$ and whether the weight given for its reciprocal in Zagier’s note is a typo. The problem already derives the modular factors for weight $-1$ and index $1/2$. The answer of 2 April 2021 writes Zagier’s expression as $\eta^3/\vartheta_{11}$. Since $\eta$ and $\vartheta_{11}$ each have weight $1/2$, the quotient has weight $1$, and the answer concludes that the printed weight appears to be a typo. [MathOverflow problem](https://mathoverflow.net/questions/386211) · [MathOverflow answer](https://mathoverflow.net/a/389176)

The formalization uses the statement from LeftToSolve's open-math-agents repository (commit 3e76d417c9f939fd63e52ddfcbe03eb427fdcda4). Write $\mathcal H=\{\tau\in\mathbb C:\operatorname{Im}\tau>0\}$. For $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$, put $D=c\tau+d$ and $\gamma\cdot\tau=(a\tau+b)/D$. Thus $D\ne 0$ and $\gamma\cdot\tau\in\mathcal H$.

For natural numbers $m\ge 4$, let $L_m(\tau)$ be the totalized sum of $(r\tau+s)^{-m}$ over integer pairs, with the zero pair contributing zero. The problem uses the coordinate $w=2\pi iz$. In the problem’s normalization, substitution gives $2G_m(q)w^m/m!=E_m(\tau)z^m/m$ for even $m\ge4$, where $q=\exp(2\pi i\tau)$ and $E_m$ is the Eisenstein series used in that normalization. The formal definition uses $L_m$ for the higher weights and Mathlib’s unnormalized quasimodular series $G_2^{\mathrm{lat}}$ for the quadratic term.

Define, for $n\ge0$,

$$
T_n(\tau,z)=
\begin{cases}
L_{n+4}(\tau)z^{n+4}/(n+4), & n+4\text{ even},\\
0, & n+4\text{ odd},
\end{cases}
\qquad
S(\tau,z)=G_2^{\mathrm{lat}}(\tau)z^2/2+\sum_{n\ge0}T_n(\tau,z).
$$

The function in the theorem is $\Sigma(\tau,z)=2\pi iz/\exp(S(\tau,z))$. All infinite sums in these definitions use Lean’s convention of assigning zero when the family has no sum in the usual topology on $\mathbb C$.

For any determinant-one integer matrix and any upper half-plane point, applying the modular substitution and rescaling any complex input by the inverse modular denominator multiplies $\Sigma$ by one inverse power of that denominator and a quadratic exponential. These are the modular factors for weight $-1$ and index $1/2$. This gives a supporting result for the modular calculation in the source problem. The checked scope excludes analytic identification with the source function, holomorphy, the elliptic law, and the question about Zagier’s printed weight.

**Theorem.** For every $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$, $\tau\in\mathcal H$, and $z\in\mathbb C$, the expression $\Sigma$ defined by the totalized Eisenstein sums above satisfies

$$
\Sigma\left(\gamma\cdot\tau,\frac{z}{D}\right)
= D^{-1}\exp\left(\frac{\pi i c z^2}{D}\right)\Sigma(\tau,z),
\qquad D=c\tau+d.
$$

## Proof

### Lattice reindexing

Fix $\gamma$, $\tau$, and $z$ as in the theorem. Mathlib’s nonvanishing result for the modular denominator applies to $\gamma$ and $\tau$. Indeed, if $c\ne0$, then $D$ has nonzero imaginary part $c\operatorname{Im}\tau$, and if $c=0$, the determinant identity gives $ad=1$.

Right multiplication by $\gamma$ permutes the integer rows. Its inverse is right multiplication by $\gamma^{-1}$, which also has integer entries since $\det\gamma=1$. Associativity of row multiplication with matrix multiplication and the two inverse identities verify both compositions. In coordinates,

$$
r(\gamma\cdot\tau)+s
=\frac{(ra+sc)\tau+(rb+sd)}{D}.
$$

Mathlib’s transformation identity for the lattice summand applies to each integer row and each integer exponent. For a natural exponent $m$, it expresses the summand at $\gamma\cdot\tau$ as $D^m$ times the summand at $\tau$ indexed by $(r,s)\gamma$. At positive $m$, this is the inverse-power identity from the displayed formula, with both summands zero at the zero row. Pulling out the constant $D^m$ and reindexing by the row permutation therefore gives

$$
L_m(\gamma\cdot\tau)=D^mL_m(\tau)\qquad(m\ge4).
$$

Both scalar multiplication and reindexing are applied through Mathlib’s identities for totalized sums.

### The two parts of the exponent

If $m=n+4$ is even, the lattice transformation gives

$$
T_n\left(\gamma\cdot\tau,\frac zD\right)
=\frac{D^m L_m(\tau)(z/D)^m}{m}
=\frac{L_m(\tau)z^m}{m}.
$$

Here $D^m$ cancels because $D\ne0$. If $m$ is odd, both terms are zero by definition. Thus the two higher sums agree by equality at every index.

For weight $2$, the proof uses Mathlib’s slash-action theorem for $G_2^{\mathrm{lat}}$. This theorem holds for every $\gamma\in\mathrm{SL}_2(\mathbb Z)$, and evaluating it at $\tau\in\mathcal H$ gives the weight-$2$ slash value as $G_2^{\mathrm{lat}}(\tau)-2\pi i c/D$ after expanding the correction term. By the formula for the weight-$2$ slash action, that same value is $G_2^{\mathrm{lat}}(\gamma\cdot\tau)/D^2$. Multiplying by $D^2$ yields

$$
G_2^{\mathrm{lat}}(\gamma\cdot\tau)
=D^2G_2^{\mathrm{lat}}(\tau)-2\pi i cD.
$$

After multiplying by $(z/D)^2/2$, the first term becomes $G_2^{\mathrm{lat}}(\tau)z^2/2$ and the correction becomes $-\pi i c z^2/D$. Together with the equality of the higher sums, this gives

$$
S\left(\gamma\cdot\tau,\frac zD\right)
=S(\tau,z)-\frac{\pi i c z^2}{D}.
$$

### The modular factors

At the transformed arguments the numerator is $2\pi iz/D$. Using $\exp(A-B)=\exp(A)/\exp(B)$ and the nonvanishing of the complex exponential, the denominator contributes the factor $\exp(\pi i c z^2/D)$ when inverted. In full,

$$
\Sigma\left(\gamma\cdot\tau,\frac zD\right)
=\frac{2\pi iz/D}{\exp(S(\tau,z))/\exp(\pi i c z^2/D)}
=D^{-1}\exp\left(\frac{\pi i c z^2}{D}\right)\Sigma(\tau,z).
$$

The exponent on $D$ is the weight $-1$, and the coefficient $\pi i$ in the exponential is $2\pi i$ times the index $1/2$.

## Lean statements

- `OMA.S_mo_386211.higherTerm` defines $T_n$, and `OMA.S_mo_386211.sigmaL` defines $\Sigma$. `OMA.S_mo_386211.main` states the modular transformation law. [Lean statement](statement.lean)
- `mo386211Rows` gives the equivalence on integer rows, and `mo386211Lattice` proves the transformation of the lattice sum for every natural exponent. `mo386211Higher` proves invariance of each higher term, and `mo386211G2` gives the weight-$2$ correction. `OMA.solution` proves the type of `OMA.S_mo_386211.main`. [Lean proof](proof.lean)
