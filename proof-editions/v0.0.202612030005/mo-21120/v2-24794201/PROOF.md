# Undecidability of the existence of an integer-polynomial certificate

## Source and exact scope

[Sidney Raffer's MathOverflow problem (2010)](https://mathoverflow.net/questions/21120) asks whether one can decide if an integer-coefficient polynomial takes values strictly between zero and one throughout a set defined by integer polynomial inequalities. The input is a natural dimension $n$ and a finite list of simultaneous strict or weak polynomial inequalities with integer coefficients, each comparing a polynomial to zero. Monomials are encoded as lists of coordinate indices with repetitions for powers. A decision procedure would be a single total computable Boolean function of the natural-number encoding of the system, for every dimension and system.

**Theorem.** There is no total computable function that returns true on the encoding of a system with real solution set $S\subseteq\mathbb R^n$ exactly when
$$
\exists h\in\mathbb Z[X_1,\ldots,X_n]\quad\forall p\in S,\qquad 0<h(p)<1.
$$

## Proof outline

The complete reduction, from the halting problem through the polynomial compatibility identities, is in the checked Lean proof.

### From halting to connectivity of exponent vectors

Fix a universal stack machine that on the encoded input of a partial computable program $c$ simulates $c$ on input zero and reaches a specified terminal configuration with output zero exactly when that computation halts. Encode each stack as a natural number using the four symbols as digits, with the recursive encoding of adding a symbol given by $x\mapsto 4x+d+1$ for digit $d\in\{0,1,2,3\}$. This makes a push affine and a pop its reverse on the appropriate residue class. Empty-stack tests and tests of the top symbol are semilinear relations on the codes. A semilinear set is a finite union of translates of finitely generated additive submonoids. Closing these relations under finite union and composition, and adding a finite control tag, gives a semilinear relation of one-step transitions on the encoded configurations.

The directed computation is deterministic and the specified target is terminal. Across a directed edge, eventual arrival at that target is equivalent for its two endpoints. Thus connectivity to the target in the graph with edge directions forgotten is equivalent to reaching it by computation. The forward implication uses invariance along an undirected path, and the reverse uses the actual computation path.

Each linear component of the semilinear relation parametrizes an edge by a pair of affine images of the same tuple of nonnegative integers. Add a finite block of exponent coordinates for the parameters of each component and inject configuration codes additively into the remaining coordinates. This represents the edge endpoints as $L_e(u),R_e(u)$ for a finite set of affine maps of exponent vectors, with $u$ ranging over nonnegative exponent vectors. The start configuration is $v+g(c)b$ for fixed vectors $v,b$, where the computable function $g$ packs the encoded input onto the main stack. Write $w$ for the target exponent vector.

### From connectivity to polynomial equations

An affine map $u\mapsto a+Mu$ on exponent vectors acts on polynomials by sending $X^u$ to $X^{a+Mu}$, or equivalently by monomial substitution followed by multiplication by $X^a$. For each edge type $e$ let $F_e$ be the polynomial whose coefficients describe a finite integer combination of edges of that type. The difference between the two pushed polynomials records its endpoint imbalance. For a path from $v'$ to $w$, summing each path edge with its traversal sign gives
$$
\sum_e\bigl((L_e)_*F_e-(R_e)_*F_e\bigr)=X^{v'}-X^w.
$$
Conversely even an imbalance $d(X^{v'}-X^w)$ for any nonzero integer $d$ forces connectivity. Summing coefficients over the component of $v'$ gives zero for every edge contribution, and would give $d$ on the right if $w$ were outside that component.

The checked construction encodes these identities in a certificate problem. A chart specifies two polynomial endpoint maps $a(u),b(u)$ on a real box of parameters $u$. Its points with $t\ge2$ have coordinates
$$
\bigl(t,(1-t)a(u),t\,b(u),t(1-t)u\bigr).
$$
A bounded certificate restricts to a constant polynomial in $t$ on each such ray; evaluating at $0,1$ gives compatible endpoint polynomials. Since the identities hold on products of intervals with infinitely many points, they are polynomial identities. Conversely compatible integer endpoint polynomials can be extended along the rays by homogenizing with $1-t$ and $t$ and using their coprimality. With the added coordinate $w_0\in[1/2,3/4]$ on the rays, the modification $w_0(1-w_0)+(1-w_0)^m h$ brings the values strictly between zero and one for sufficiently large $m$, since $h$ is bounded on the parameter box. At the added sample point $w_0=0$ it preserves the chosen value.

The charts are chosen so that differentiating endpoint identities in one common tangent parameter extracts linear equations on integer-polynomial marker derivatives. The sample uses a half-integer on a distinguished marker axis. A polynomial taking a value strictly between zero and one there cannot have zero derivative at every integer on that axis: otherwise it is constant on the axis and takes an integer value. Pick an integer with nonzero derivative. Identification charts make the two derivative families agree, and a normalization chart forces the distinguished derivative to be a nonzero constant $d$. The edge charts identify their two auxiliary polynomials with the two pushforwards of $F_e$. The balance chart imposes the displayed imbalance with multiplier $d$. Conversely a path gives those identities with $d=1$, and putting the polynomials as coefficients of linear marker terms produces compatible endpoints with sample value $1/2$. This gives the certificate equivalence with connectivity.

### Uniform finite inequality systems

The rays and the sample form a set described by a finite list of weak polynomial inequalities with integer coefficients. For the rays one clears the denominators used to recover the parameters, since $t(1-t)\ne0$ for $t\ge2$. Membership in one of finitely many chart images can be expressed using a product of the sums of squared defining equations, with a product equal to zero when at least one factor vanishes. The sample is described by a sum of squares pinning down twice each coordinate.

The proof fixes the chart system and incorporates the varying input $N=g(c)$ by inserting an equation of the form $p_a p_k^N=p_k p_b^N$, encoded as two opposite weak inequalities. The three coordinates encode a specialization of the balance chart by $(X^b)^N$. Under that specialization its exponent is $v'=v+Nb$. This yields a computable map from program codes to encoded systems, since the only varying terms are finite lists of repeated variable indices. The system has a certificate precisely when the original program halts on zero. Composing with an assumed decision procedure would decide that halting problem, a contradiction.

## Lean statements

`OMA.S_mo_21120.main` states existence of the decision procedure. In namespace `OMA.Mo21120`, `affineHalting` encodes computations as exponent connectivity, `certificate_iff_connected` proves the certificate equivalence for a graph instance, and `graphFamily` gives the uniform computable family of inequality systems. `OMA.disproof` turns the assumed procedure into a halting decider. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-21120/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-21120/proof.lean)
