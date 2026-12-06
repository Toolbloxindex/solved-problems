# The essential-corner residual is ±1/(1−x₇) and never squares to 1 at admissible critical points of the fixed downward-oriented 8₁₆ braid

**Theorem.** Fix the downward-oriented open $8_{16}$ braid described below, with the essential-corner omissions of Garoufalidis and Yoon, Figures 5–6, and the specified one-hot edge flattening. For every solution $(x_1,\ldots,x_7)$ of its seven multiplicative Yokota critical equations with all $x_i$ and all $1-z_j$ nonzero, the normalization residual $R$ satisfies

$$R=\pm\frac{1}{1-x_7},\qquad R^2\ne 1.$$

Here $z_j$ are the sixteen surviving shapes and $R$ is the product of the two diagram normalization factors, the flattening factor, and all sixteen shapes.

## Source and scope

Alexander R. Pierson isolated the normalization question after Theorem 3.1 on 19 November 2026. The two-bridge comparison is due to Ohtsuki and Takata and to Garoufalidis and Yoon. The 6 December 2026 project probe supplied the initial fixture and numerical discrepancy. The exact residual and root exclusion are the present contribution. The result concerns this orientation, essential-corner prescription and flattening on one diagram. The original cut normalization, Pierson’s literal Figure 8 normalization, certification of the complete geometric root and the invariant comparison remain unresolved. [Pierson, note after Theorem 3.1](https://arxiv.org/html/2611.26790v1#S3)

## Proof

### Diagram and normalization

Use the braid word $(-1,-1,2,-1,-1,2,-1,2)$, nested right returns on positions 2 and 3, and an opening on position 1. Number the crossings from top to bottom. The overpass is NW–SE at positive crossings and NE–SW at negative crossings. [KnotInfo, $8_{16}$, braid notation](https://knotinfo.org/results.php?searchmode=singleknot&singleknot=8_16&submittype=singleknot)

| Crossing | NW | NE | SE | SW |
|---:|---|---|---|---|
| 1 | open | $1$ | $\infty$ | $1$ |
| 2 | $1$ | $\infty$ | $a$ | $1$ |
| 3 | $a$ | $b$ | $c$ | $d$ |
| 4 | $1$ | $d$ | $e$ | $1$ |
| 5 | $1$ | $e$ | $f$ | $1$ |
| 6 | $f$ | $c$ | $g$ | $0$ |
| 7 | $1$ | $0$ | $1$ | open |
| 8 | $1$ | $g$ | $b$ | $1$ |

Write $(a,b,c,d,e,f,g)=(x_1,\ldots,x_7)$ and $F(u,v)=1-u/v$. Order the essential sectors by crossing, then N, E, S, W. An essential sector has two distinct labels from $1,a,\ldots,g$. For its clockwise pair $(u,v)$ use $z=u/v$ and potential term $\operatorname{Li}_2(z)$ if the first ray is under, or $-\operatorname{Li}_2(z^{-1})$ if it is over. [Pierson, Figures 4–5 and 9](https://arxiv.org/pdf/2611.26790v1#page=9)

The crossing factors of $\Omega_1$ are $F(b,c)F(d,a)F(e,d)F(f,e)F(c,g)F(g,b)$. The cap and cup on return 2 give $1$ and $1/F(1,b)$. On return 3 they give $F(b,a)/F(b,c)$ and $F(1,b)/F(g,b)$. The first cap meets the cut and both of its selected corners are omitted. The downward $\Omega_2$ multiplies $(c/b)^2$, $(g/c)^2$ and $(b/g)^2$, giving $1$. Reversal gives $(a/f)^2$ instead, and the literal Figure 8 recipe gives $f/a$ instead. [Ohtsuki–Takata, §4.1, pp. 896–897](https://msp.org/gt/2015/19-2/gt-v19-n2-p03-p.pdf#page=45) · [Garoufalidis–Yoon, Figures 5–6](https://arxiv.org/pdf/2411.03801v2#page=8) · [Pierson, Figure 8](https://arxiv.org/pdf/2611.26790v1#page=11)

Select the flattening slots $(0,1,0,0,2,0,1,0,0,1,0,0,0,0,2,0)$ in the sector order, where slots $0,1,2$ select $\zeta=1/z$, $\zeta'=1/(1-z)$, $\zeta''=1/(z(z-1))$, respectively. Both checkers reconstruct the 16 collapsed edge classes and verify the flattening count 2 in each. Multiplying the selected factors by the shapes gives slot contributions $1$, $z/(1-z)$ and $1/(z-1)$, respectively. Their product with $\Omega_1\Omega_2$ cancels to $-(1-c/g)/(1-g/b)$ for the displayed sign convention. [Garoufalidis–Yoon, §3.2 and Appendix B](https://arxiv.org/pdf/2411.03801v2#page=12)

### Critical equations and exclusion

Exponentiating the logarithmic derivatives of the signed potential terms and clearing the nonzero denominators gives

$$\begin{aligned}
a-d &=(1-a)(a-b),\\
c(a-b)(b-g)&=a(1-b)(b-c),\\
g(b-c)(c-f)+f(c-d)(c-g)&=0,\\
a(1-d)(c-d)+c(a-d)(d-e)&=0,\\
d-e+d(e-f)&=0,\\
f(e-f)+e(1-f)(c-f)&=0,\\
b(1-g)(c-g)+g(b-g)&=0.
\end{aligned}$$

The last equation is $(1-g)(1-c/g)=1-g/b$, giving the residual up to sign. Since $g\ne0$, its square could be $1$ only at $g=2$. Then equations 7 and 2 give $c=4(b-1)/b$ and $a=4b/(b+2)$. Here $b,b-1,b-2$ are nonzero by admissibility, and $(b+2)a=4b$ excludes $b=-2$. Equations 1, 4 and 5 give

$$\begin{aligned}
d&=\frac{b(4+12b-3b^2)}{(b+2)^2},\\
e&=d+\frac{a(1-d)(c-d)}{c(a-d)},\\
f&=e+\frac{d-e}{d}.
\end{aligned}$$

The remaining divisors $c,a-d,d$ are nonzero by admissibility. The independent checker substitutes these expressions in equations 3 and 6 over $\mathbb Q(b)$. The reduced numerators have degrees 12 and 16 and monic gcd $(3b^3-2b^2+4b+8)/3$. The numerator of $c-d$ is $(b-2)(3b^3-2b^2+4b+8)$. Every common root therefore forces $c=d$, making the south shape $c/d$ at crossing 3 equal to $1$, contrary to admissibility. The original verifier independently checks the exclusion using cleared integer polynomials and a negative control.

## Credits and license

OpenAI Codex (GPT-6 family) assisted the derivation, implementation, exposition and independent machine review in separate sessions. Tomás Correia takes responsibility for the published content.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Machine-reviewed only. Two independent Python 3.14.4 checkers verify the edge flattening and the exact root exclusion. Human expert and Lean verification remain outstanding. [Replay instructions](https://github.com/Toolbloxindex/solved-problems/blob/main/research/ohtsuki-takata-alternating-braids/REPLAY.md).

## References

- Alexander R. Pierson (19 November 2026), *The 1-Loop and Ohtsuki-Takata Invariants for Alternating Braids*, Theorem 3.1 and the following note. [arXiv v1](https://arxiv.org/html/2611.26790v1#S3)
- Tomás Correia, statement and exact calculation (6 December 2026), following the same day's numerical probe.
- Stavros Garoufalidis and Seokbeom Yoon (2026), *1-loop equals torsion for two-bridge knots*, Figures 5–6, Lemma 4.9 and Appendix B. [arXiv v2](https://arxiv.org/pdf/2411.03801v2#page=8)
- Tomotada Ohtsuki and Toshie Takata (2015), *On the Kashaev invariant and the twisted Reidemeister torsion of two-bridge knots*, §4.1, pp. 896–897. [Geometry & Topology](https://msp.org/gt/2015/19-2/gt-v19-n2-p03-p.pdf#page=45)
- Charles Livingston and Allison H. Moore, *KnotInfo*, $8_{16}$ entry, braid notation. [KnotInfo](https://knotinfo.org/results.php?searchmode=singleknot&singleknot=8_16&submittype=singleknot)
