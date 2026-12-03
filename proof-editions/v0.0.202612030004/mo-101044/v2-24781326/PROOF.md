# Exact rational comparison of projected semialgebraic volume is undecidable

## Source and exact scope

The 2012 MathOverflow problem takes a finite conjunction of integer-polynomial equations and inequalities defining $V\subseteq\mathbb R^n$. The projected set $W$ consists of points of the closed cube $[0,1]^n$ that differ by an integer vector from some point of $V$. The comparison is with the real value of Lebesgue volume. The checked input format allows any natural dimension, integer-polynomial terms with natural exponents, and comparisons with zero by equality, disequality, weak inequality or strict inequality. [MathOverflow 101044](https://mathoverflow.net/questions/101044)

**Theorem.** There is no total computable function that, on every triple $(n,\mathcal S,q)$ of a dimension, a finite system in this format and a rational number, reports correctly which of $q=\operatorname{vol}(W)$, $q>\operatorname{vol}(W)$ or $q<\operatorname{vol}(W)$ holds.

## Proof outline

The complete argument, including the arithmetic encoding of computation and the polynomial conversion, is in the checked Lean proof. The reduction uses one fixed dimension and the threshold $q=1$.

### Natural-number certificates for computation

Number the codes for partial recursive functions by natural numbers. The undecidable predicate used in Lean is whether code $k$ halts on input zero. The bounded evaluator for a code is primitive recursive. The proof encodes its graph by finite traces, using natural-number pairing and the remainder-based operation $\beta(c,i)$ to read entry $i$ of a packed trace. Finite lists can be packed this way by the Chinese remainder theorem. The graph construction proceeds through the primitive recursive operations. At primitive recursion, the trace records successive values and the bounded checks enforce the initial condition, each recursion step and the final value.

This first gives a certificate consisting of a natural number $a$ and a bounded list of arithmetic checks on it. The next coding step represents a failed check by a finite test of polynomial comparisons on the inputs $k,a$ and auxiliary natural numbers $z=(z_j)$. Pairing, unpairing, remainder and conditional selection are handled by polynomial tests for their graphs; the auxiliary numbers can be bounded by a polynomial in the inputs. In particular there are a polynomial $B$ with nonnegative integer coefficients and a fixed test $T$, built from comparisons by conjunction and disjunction, such that
$$
k\text{ halts on }0
\quad\Longleftrightarrow\quad
\exists a\in\mathbb N\ \neg\exists z\in\mathbb N^m\
\bigl(T(k,a,z)\ \land\ (\forall j,\ z_j\le B(k,a))\bigr).
$$
A code that halts thus has a certificate label $a$ at which every bounded challenge fails.

### A real domain with either full coverage or a gap

The domain has a radius coordinate $r$, a second coordinate $y$, and data coordinates $x_0,x_1,\ldots,x_m$. It requires $0<r<1$. One branch admits points when $r>1/4$ or some $x_i$ lies strictly between $r$ and $1$. The other branch requires $0<y<1$, $x_0>0$,
$$
x_0+\tfrac12<1/y<x_0+2,\qquad
0<x_j<B(k,x_0)+\tfrac12\quad(1\le j\le m),
$$
and a relaxed form of the test $T$.

The relaxation is polynomial. For a polynomial expression $P$ built using nonnegative constants, variables, sums and products, the upper evaluation $P^+$ is ordinary substitution at a real tuple $x$. The lower evaluation $P^-$ uses $x_i-r$ at a variable, adds lower evaluations for a sum, and uses $P^-Q^++P^+Q^--P^+Q^+$ for a product. These bound the value at a natural tuple $w$ if $w_i\le x_i\le w_i+r$. For a product the lower bound follows by writing the product in terms of the two nonnegative deficits from the upper evaluations. Each comparison $P\le Q$ is relaxed to $2P^-<2Q^++1$; equality uses both directions and natural-number strict inequalities are first written using $P+1\le Q$. At zero offset the closure of the relaxed condition implies the original comparison because the values are integers.

If $k$ fails to halt, every label $a$ has a bounded challenge. A point of the open unit cube either satisfies the first branch or has $r\le1/4$ and all data coordinates at most $r$. In the second case, choose $a=\lfloor1/y\rfloor-1$, shift $x_0$ up by $a$, and shift each $x_j$ up by its corresponding challenge coordinate $z_j$. The reciprocal inequalities follow from the choice of floor and $0<x_0\le1/4$. The shifts create offsets from the integer tuple of size at most $r$, so the polynomial bounds and the relaxed test hold. Thus every point of the open cube has an integer translate in the domain.

If $k$ halts, choose a label $a$ at which all bounded challenges fail. Use an open box with $y$ in $(1/(a+3/2),1/(a+5/4))$, radius in $(2d,3d)$ and all data coordinates in $(0,d)$, for sufficiently small $d>0$. Any shifted radius or data coordinate still in $(0,1)$ has shift zero. Since $r<1/4$ and the unshifted data coordinates are below $r$, the first branch is impossible, and the reciprocal inequalities force the shift of $x_0$ to be exactly $a$. Positivity and the upper bounds on the other coordinates leave only finitely many possible natural-number shifts, since $B(k,a+1)$ bounds the polynomial at the shifted label. For every such tuple, the closed version of the relaxed test together with the closed upper bounds fails at zero offset, since there it would give a genuine bounded challenge. The intersection of the finitely many open neighborhoods where each test still fails allows one choice of $d$. No point of the box then has an integer translate in the domain.

### Converting the domain to the prescribed input format

The domain conditions form a positive Boolean expression in strict integer-polynomial inequalities after clearing positive denominators. To eliminate a disjunction, the construction gives each pair of inequalities $P>0,Q>0$ its own two new coordinates. For arbitrary fractional parts $u,v$, there are integers $i,j$ with $P\,(u+i)^2+Q\,(v+j)^2>0$ exactly when $P>0$ or $Q>0$. One positive coefficient allows its square to be made arbitrarily large, whereas two nonpositive coefficients prevent positivity. For a disjunction of two conjunctions, apply this to every pair consisting of one clause from each conjunction. The new coordinates for different pairs can be shifted independently. For fixed values of the other coordinates, if one clause in the first conjunction fails, then every clause in the second must hold. Conversely, if either conjunction holds, every pair has a positive member. Induction over the Boolean expression gives one finite conjunction of strict integer-polynomial inequalities, with the original condition equivalent to solvability by integer shifts of the added coordinates for every choice of their fractional parts.

Substituting the code number $k$ in this fixed polynomial system is computable by the arithmetic of the integer coefficients. The added coordinates preserve both conclusions. In the nonhalting case the whole open cube in the final dimension is covered, so the projected volume is one. In the halting case the missing box extends across the open unit intervals of the added coordinates and still has positive volume, so the projected volume is strictly less than one. A correct comparison with $q=1$ would return “greater” exactly for the halting codes. This contradicts undecidability.

## Lean statements

`OMA.S_mo_101044.main` states existence of the comparison algorithm for the encoded inputs. In `MoTrace`, `halt_normal` gives the bounded challenge formulation, `domain_full` and `domain_gap` give the geometric alternatives, and `realize` gives the computable conversion and the volume comparison. `OMA.disproof` refutes `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-101044/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-101044/proof.lean)
