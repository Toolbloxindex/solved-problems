# The unique nonintegral boundary slope and its Euler spectrum in a family of mixed-parity pretzel knots

Tomás Correia, Independent researcher, www.tomdco.com

9 December 2026, version 1.0

**Abstract.** We classify the nonintegral finite boundary slopes of a family of three-strand pretzel knots with one even twist parameter. Each exterior has exactly one such slope, and every essential surface at this slope has the same Euler characteristic per meridian intersection. The colored Jones degree selects that slope and has two periodic linear coefficients. One coefficient agrees with the surface ratio, and the other is excluded for every essential surface at that slope. This explains the discrepancy in Lee and van der Veen's pretzel example and gives infinitely many failures of their residue-by-residue refinement of the Strong Slope Conjecture.

## Introduction

Garoufalidis's Slope Conjecture relates the quadratic term of the colored Jones degree to the boundary slopes of essential surfaces. Kalfagianni and Tran's Conjecture 1.6 asks, for each such slope, for a surface whose Euler characteristic per sheet is twice **some** linear coefficient. Lee and van der Veen's Conjecture 1.4(b) asks for the quadratic and linear coefficients of **each** residue class to be realized together. Their later degree formula computes two linear values for certain pretzel knots and points out the discrepancy with the topology. Baker, Motegi and Takata credit Christine Lee with communicating counterexamples to the residue-by-residue form. We determine exactly which value is realizable throughout an explicit family, including the example discussed by Lee and van der Veen. [Kalfagianni and Tran, Conjectures 1.1 and 1.6](https://nyjm.albany.edu/j/2015/21-41v.pdf#page=4), [Lee and van der Veen, Conjecture 1.4 and following paragraph](https://nyjm.albany.edu/j/2016/22-59v.pdf#page=4), [Lee and van der Veen, Theorem 1.3 and Example 1.1](https://arxiv.org/pdf/2006.01303), [Baker, Motegi and Takata, p. 679](https://nyjm.albany.edu/j/2021/27-26v.pdf#page=4).

**Theorem 1.** Let \(r,c\ge3\) be odd integers and \(b\ge2\) be even. In the Montesinos convention let \(K=P(-r,b,c)=K(-1/r,1/b,1/c)\). Put \(B=b-1\), \(C=c-1\) and \(H=BC/(B+C)\). Assume

\[
  r-1>H,\qquad r>\min(B,C),\qquad B+C\nmid 2C^2.
\]

Then \(R=2C^2/(B+C)\) is the only nonintegral finite boundary slope of \(K\), and the set of Euler characteristics per sheet of essential surfaces at slope \(R\) is \(\{2-r\}\). The maximum degree of the zero-framed unreduced colored Jones polynomial has \(R\) as its sole Jones slope. Twice its linear coefficient is \(2-r\) except on colors divisible by \((B+C)/\gcd(B,C)\), where it is \(2-r-2\min(B,C)/(B+C)\). The maximum-degree assertion of Kalfagianni and Tran's Conjecture 1.6 holds for \(K\). The exceptional colors fail Lee and van der Veen's Conjecture 1.4(b).

For \(P(-5,4,3)\), the slope is \(8/5\), and the Euler characteristic per sheet is always \(-3\). The residue class of multiples of five requires \(-19/5\). For \(P(-3,2,p)\), where \(p\ge5\) is odd, the slope is \(2(p-1)^2/p\), and the Euler characteristic per sheet is always \(-1\). Multiples of \(p\) require \(-1-2/p\). The latter knots are pairwise distinct since their unique nonintegral slopes have distinct reduced denominators. Kalfagianni and Tran already proved their conjecture for these knots and their mirrors. Garoufalidis, §4.7, Equation (25), records the complete slope set for the mirrors from Hatcher and Oertel and Dunfield. Callahan, Theorem 3.1 with the plus sign and m = 1, constructs a surface with the ordinary ratio. [Lee and van der Veen, Example 1.1](https://arxiv.org/pdf/2006.01303v1#page=4), [Garoufalidis, §4.7, Equation (25)](https://guests.mpim-bonn.mpg.de/stavros/publications/printed/the_jones_slopes_of_a_knot.pdf#page=22), [Callahan, Theorem 3.1](https://arxiv.org/pdf/1301.6298v2#page=5), [Kalfagianni and Tran, Corollary 5.6 and Example 6.3](https://nyjm.albany.edu/j/2015/21-41v.pdf).

We determine the possible slopes by solving the endpoint equations for the Hatcher–Oertel edgepaths. The common endpoint determines the twist and Euler characteristic per sheet. Lee and van der Veen's degree theorem then supplies the two linear values.

## Proof of Theorem 1

### Edgepath systems for nonintegral slopes

First consider connected orientable essential surfaces of finite slope. Hatcher and Oertel's Proposition 1.1 gives a candidate edgepath system for every such surface with nonempty boundary. A vertex \(\langle a/d\rangle\) has coordinates \((u,v)=(1-1/d,a/d)\). A path starts at its tangle's vertex or is constant on the horizontal edge at that vertex. Nonconstant paths travel weakly leftward, never backtrack, and never take two sides of the same triangle successively. Endpoints share their \(u\) coordinate and their \(v\) coordinates sum to zero. [Hatcher and Oertel, §1, conditions (E1)–(E4) and Proposition 1.1](https://pi.math.cornell.edu/~hatcher/Papers/MontesinosKnots.pdf).

An endpoint with \(u\le0\) gives integral twist. For \(u<0\), the edges with nonzero twist are complete, since edges to infinity contribute zero. Augmenting a type III system preserves its twist. At \(u=0\), the nonvertical edges are complete. Each vertical terminal path contributes a signed twist equal to twice its signed vertical displacement up to an overall sign. Those displacements sum to an integer because the vertical parts start at integer vertices and the final heights sum to zero. The meridian–longitude slope subtracts the integer twist of a spanning Seifert surface, which we compute below. Thus a nonintegral slope requires \(u>0\). [Hatcher and Oertel, §1, “Computing boundary slopes,” and Proposition 2.10](https://pi.math.cornell.edu/~hatcher/Papers/MontesinosKnots.pdf), [Ichihara and Mizushima, §3, twist formula](https://arxiv.org/pdf/math/0503190v3#page=10).

For a tangle \(1/d\) with \(d\ge2\), the left neighbors of \(\langle1/j\rangle\) are \(\langle0\rangle\) and \(\langle1/(j-1)\rangle\), for \(j\ge2\). The triangle rule prohibits a step to \(\langle0\rangle\) once the chain toward \(\langle1\rangle\) is chosen. For \(0<u<1-1/d\), the heights are \(u/(d-1)\) on the direct edge and \(1-u\) on that chain. The first is strictly smaller. Above this interval the only height is \(1/d\). Reflection in the horizontal axis gives the possibilities for the negative tangle.

Set \(u_*=H/(1+H)\). It lies strictly below each tangle's starting vertex because \(H<\min(r-1,B,C)\). On \(0<u\le u_*\), the negative direct edge has height \(-u/(r-1)\). Adding even the smallest positive heights gives a positive sum, since \(1/B+1/C=1/H>1/(r-1)\). With the negative chain, either positive chain cancels the negative height \(u-1\) and leaves the other positive height. There remains just the negative chain and the two positive direct edges. Their sum \(u-1+u/B+u/C\) vanishes exactly at \(u_*\).

For all \(u>0\) the minimum heights of the two positive paths are \(\min(u/B,1/b)\) and \(\min(u/C,1/c)\). The minimum height of the negative path is \(-\max(1-u,1/r)\). Their sum is nondecreasing. It increases strictly immediately to the right of \(u_*\), while all three arguments are still below their tangle vertices. Hence every endpoint sum is positive for \(u>u_*\). This proves uniqueness of the type I system.

### Twist and Euler characteristic

The unique system is admissible and its final edges all travel downward. The Hatcher–Oertel essentiality criterion therefore applies. Clearing the edge-length denominators takes \((B+C)/\gcd(B,C)\) sheets, and at most doubling gives an orientable candidate. Its negative Euler characteristic gives a component of negative Euler characteristic. A closed incompressible component would be a peripheral torus. The negative component therefore has boundary and is boundary-incompressible by the torus-boundary criterion. [Hatcher and Oertel, Corollary 2.4 and Propositions 2.6–2.7](https://pi.math.cornell.edu/~hatcher/Papers/MontesinosKnots.pdf), [Oertel, Lemma 2.1 and proof of Corollary 4(a)](https://msp.org/pjm/1984/111-1/pjm-v111-n1-p15-s.pdf). Its endpoint has \(D=1/(1-u_*)=1+H\). The length of a partial edge from denominator \(q\) toward denominator \(d<q\) is \((q-D)/(q-d)\), so the negative chain has length \(r-D\) and the two positive direct edges have lengths \(1-H/B\) and \(1-H/C\). The last two lengths add to one. With three nonconstant paths, the normalized Euler characteristic is

\[
  \frac{\chi(S)}{\#\text{sheets}}=-\sum_i|\gamma_i|+3-D
    =-(r-D+1)+3-D=2-r.
\]

The formula holds for every candidate surface carried by this system. All edges descend, giving twist \(2(r-D+1)=2(r-H)\). For a Seifert reference extend the negative chain to \(\langle-1\rangle\), take the even positive tangle directly to \(\langle0\rangle\), and extend the odd positive chain to \(\langle1\rangle\). Extend each path to infinity. The reductions modulo two use one edge of the parity triangle in each path. The integer vertices are \(-1,0,1\), with two odd, so Callahan's Lemma 2.4 gives a Seifert surface. Its twist is \(2(r-1)+2-2(c-1)=2(r-c+1)\). Subtraction gives the claimed slope \(2(C-H)=2C^2/(B+C)\), nonintegral by assumption. [Callahan, Lemmas 2.2, 2.4 and 2.5](https://arxiv.org/pdf/1301.6298v2#page=4), [Ichihara and Mizushima, (3.1) and (3.5)](https://arxiv.org/pdf/math/0503190v3#page=10).

At reduced slope \(a/d\), the number of sheets is \(d|\partial S|\). If the surface is nonorientable, the orientable frontier of its regular neighborhood preserves the ratio and the slope. Taking a union of boundary-bearing components of the same slope preserves the ratio. In a three-tangle Montesinos knot the only closed incompressible surfaces are peripheral tori, with Euler characteristic zero. The ratio therefore also covers disconnected surfaces. [Callahan, arXiv v2 §2 and proof of Theorem 3.1](https://arxiv.org/pdf/1301.6298v2#page=4), [Oertel, proof of Corollary 4(a), p. 228](https://msp.org/pjm/1984/111-1/pjm-v111-n1-p15-s.pdf#page=21).

### Colored Jones degree

Apply Lee and van der Veen's Theorem 1.3 to \((w_0,w_1,w_2)=(-r,b,c)\). Its even positive twist and inequalities are precisely satisfied: \(r>\min(B,C)\) and \(s=1-r+H<0\). Substitution into the formula there gives \(s_1=2H-r-1\). Their skein variable is the square root of the Kalfagianni–Tran degree variable, up to an overall sign convention on the polynomial. Hence their quadratic coefficient corresponds to half the Jones slope, and their linear coefficient corresponds to twice the linear coefficient in the Kalfagianni–Tran variable. Their formulas yield

\[
  R=2(-s-r+c)=2(C-H),\qquad -s_1+2s-1=2-r.
\]

On multiples of \((B+C)/\gcd(B,C)\), the linear value decreases by \(2\min(B,C)/(B+C)>0\). It is therefore excluded from the complete set of surface ratios at \(R\), while all other residue classes realize \(2-r\). [Lee and van der Veen, Theorem 1.3, formulas (2)–(3), and Definition 2.5](https://arxiv.org/pdf/2006.01303v1#page=4), [Kalfagianni and Tran, §1.1](https://nyjm.albany.edu/j/2015/21-41v.pdf#page=2).

## Verification

The symbolic proof received independent AI review. Supplementary computations check a finite sample. Human specialist review and Lean kernel verification remain outstanding. [Reproduction instructions](REPLAY.md).

OpenAI Codex (GPT-6, December 2026) developed the proof, ran the finite checks and prepared the manuscript and website summary. Gemini 4 Neon independently reviewed the proof, attribution and scope and ran separate computations. The author takes responsibility for the content as published.

Text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and original replay code under [Apache-2.0](LICENSE-APACHE-2.0.txt).
