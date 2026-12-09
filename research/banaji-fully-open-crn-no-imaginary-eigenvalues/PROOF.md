# A Jacobian criterion excluding periodic orbits in two classes of fully open planar reaction networks

A fully open reaction network contains a separate inflow and outflow for every species. For such networks with two species, we prove that the absence of nonzero purely imaginary Jacobian eigenvalues at all positive concentrations and for all allowed rates excludes nonconstant positive periodic orbits in two cases. In the first, the rate derivatives with respect to the reactants can be prescribed independently. In the second, the rates can be scaled independently, all reactions using both species share a power-law monomial, and each rate of a reaction that consumes its sole reactant has logarithmic slope at least the corresponding exponent of that monomial. The results extend to the corresponding complete kinetic families when each strongly connected component of the reaction dependency graph contains at most two species. For the complete physical power-law and positive general families under this graph condition, periodic-orbit capacity is equivalent to local Hopf bifurcation capacity. The proof uses outflow derivatives to turn a Jacobian sign pattern into an imaginary pair, then applies planar monotonicity or the Bendixson–Dulac criterion. This partial result on Banaji’s conjecture has received independent AI review.

## Introduction

In 2017, Murad Banaji asked whether a fully open reaction network can have a positive periodic orbit when its Jacobian has no purely imaginary eigenvalues at any positive concentration for any allowed kinetics [1, Conjecture 5.2, preprint p. 16]. The hypothesis tests derivatives throughout state space. Its conclusion would exclude periodic orbits regardless of how they arise. Angeli, Banaji and Pantea developed graph tests for the spectral condition [2, §1]. Vassena used equal increases in outflow derivatives to characterize local Hopf bifurcation in fully open mass-action networks [3, Theorem 8.2]. Banaji proved special cases for fully open two-species networks with one non-flow reaction [1, Proposition 5.1 and Appendix B]. Banaji, Boros and Hofbauer derived the mass-action Jacobian factorization, applied the multiplier $1/(xy)$ to quadratic trimolecular systems, and classified Hopf bifurcations for quadratic trimolecular networks with four reactions [4, equation (4), Lemmas 13 and 16 and Theorem 30]. Blokhuis, Stadler and Vassena obtained sufficient conditions for periodic orbits through changes in spectral inertia under diagonal scalings [5, Theorem 2.4].

Theorem 1 proves Banaji's implication for two planar classes. One includes complete physical power-law kinetics and allows arbitrary reactant and product complexes. The other allows arbitrarily high unary reactant orders and a common power-law monomial for all reactions with both reactants, subject to the stated growth condition. Póta used $1/(xy)$ to exclude limit cycles in the bimolecular setting [6, pp. 1621–1622]. Banaji, Boros and Hofbauer used its product form for rank-two quadratic networks [7, Lemma 3]. Our contribution is the spectral sign obstruction and the resulting global exclusion for the two kinetic classes. These conclusions allow arbitrary product complexes and any number of reactions. Theorem 4 extends the corresponding complete kinetic classes to networks of arbitrary size with no strongly connected block larger than two species. Corollary 5 proves that the complete physical power-law and positive general families in Theorem 4 admit a periodic orbit exactly when they admit a local Hopf bifurcation. Throughout, the spectral exclusion permits zero eigenvalues.

The proof first finds a sign condition on the non-flow Jacobians by varying the two species' concentration scales and outflows. In the first class, the reaction vectors and the independent choices of derivatives then force either negative divergence or monotone planar dynamics. In the second class, the common monomial gives a Dulac multiplier unless there is a unary reaction that increases its reactant. When there is such a reaction, the same sign condition implies monotonicity.

## Main theorem

Write the two concentrations as $x,y>0$ and call the species $X,Y$. For a reaction $r$ from one complex to another, let $\gamma_r$ be the product complex minus the reactant complex, in species coordinates. A positive general rate $v_r$ is positive and continuously differentiable in the positive quadrant, with strictly positive partial derivatives in reactant species and zero partial derivatives in the other species. The vector field is $F=\sum_r\gamma_r v_r$. Full openness means that $0\to X$, $X\to 0$, $0\to Y$, and $Y\to 0$ are all present. Independent scaling means that the family contains the rate vector obtained by multiplying each of the rates of any member by an arbitrary positive constant for that reaction.

**Theorem 1.** Suppose a fully open two-species network with positive general kinetics has no Jacobian eigenvalue of the form $i\omega$, with real $\omega\ne0$, for any positive concentration and any member of its rate family. Under either of the following conditions, no member has a nonconstant periodic orbit in the positive quadrant.

1. At every positive concentration, every assignment of strictly positive values to the rate derivatives in reactant species is realizable by a member of the family. This includes complete physical power-law kinetics and complete positive general kinetics in the sense of [1, Definitions 3.4 and 3.6 and Remark 3.7].
2. The family allows independent scaling. For some fixed $p,q>0$, all rates of reactions with both reactants are positive multiples of $h(x,y)=x^p y^q$. A reaction with sole reactant $X$ and negative $X$ stoichiometric change has rate $r(x)$ with $x r'(x)\ge p r(x)$ for every $x>0$. A reaction with sole reactant $Y$ and negative $Y$ change satisfies $y r'(y)\ge q r(y)$. The requirements apply to the outflows. This includes the complete mass-action family when every mixed reactant complex is $X+Y$. Unary reactant complexes may contain any number of copies of their species.

Here and below, the absence or presence of a periodic orbit means a nonconstant orbit. The theorem covers centers as well as isolated periodic orbits.

## Outflows and planar dynamics

Let $A$ denote the contribution to a planar Jacobian from all reactions other than the four required inflows and outflows. The inflows contribute zero and the outflows subtract a diagonal matrix with positive entries.

**Lemma 2.** Suppose the family of Jacobians consists of the matrices $AE-D$ with $A$ in a set of real two-by-two matrices and with $E,D$ arbitrary positive diagonal matrices. It admits a nonzero purely imaginary eigenvalue exactly when some
$$
A=\begin{pmatrix}a&b\\ c&d\end{pmatrix}
$$
has $bc<0$ and at least one of $a,d$ is positive.

**Proof.** An imaginary pair gives trace zero and positive determinant. At trace zero, the diagonal entries are of the form $s,-s$, so the determinant is $-s^2-bc E_{11}E_{22}$. This requires $bc<0$. The trace condition and positivity of $D$ require a positive diagonal entry in $A$.

For the converse, exchange the coordinates if necessary so that $a>0$. Choose $t>0$ so small that
$$
\max(0,-td)<\min(a,\sqrt{-tbc}).
$$
Such a choice exists since $\sqrt{-tbc}$ decreases more slowly than $t$ as $t$ tends to zero. Pick $s$ strictly between the two sides. With $E=\operatorname{diag}(1,t)$ and $D=\operatorname{diag}(a-s,td+s)$, the resulting matrix has diagonal $s,-s$ and determinant $-s^2-tbc>0$. Both entries of $D$ are positive. $\square$

In both cases of Theorem 1, every matrix $AE-D$ formed from an admissible non-flow matrix is admissible. In case 1 we prescribe the non-flow derivatives after multiplying the two columns by the entries of $E$. We also prescribe the outflow derivatives independently. For physical power-law kinetics and any fixed concentration $z$, normalize each rate to have value one at $z$. Its derivative in a reactant coordinate $i$ is its exponent divided by $z_i$, so any positive assignment is possible. Complete positive general kinetics contains these rates.

In case 2, starting from concentrations $x,y$, set the new concentrations to $x/E_{11},y/E_{22}$. Scale each mixed rate so that its value is unchanged at the new point. Its derivatives, which are its value times $p/x,q/y$ at the original point, then change by the required factors. Scale each unary rate by the ratio of its desired derivative to its derivative at the new point. This ratio is positive. Both outflow derivatives can be chosen independently by scaling their rates. For mass action, column scaling also follows from the factorization of the Jacobian in [4, equation (4)]. Taking $E=I$ shows that this describes the whole matrix family in each case.

We may construct non-flow matrices by temporarily setting some allowed rate derivatives or rate multipliers to zero. The signs in Lemma 2 are strict, so sufficiently small positive values give an admissible matrix with the same signs.

**Lemma 3.** A continuously differentiable planar vector field on a product of open intervals has no periodic orbit if its two off-diagonal derivatives are everywhere nonnegative, are everywhere nonpositive, or one vanishes identically. It also has no periodic orbit if it has strictly negative divergence after multiplication by a positive continuously differentiable function.

**Proof.** For nonnegative off-diagonal derivatives, the flow preserves the coordinatewise order. To see this, the difference between two solutions obeys a linear equation whose matrix is the mean Jacobian on the line segment joining them. The off-diagonal entries are nonnegative. On any compact time interval, adding a large scalar multiple of the identity makes the matrix entrywise nonnegative. The integral series for this shifted linear equation preserves nonnegative vectors, and the scalar integrating factor is positive. If both off-diagonal derivatives are nonpositive, reflecting the second coordinate reduces to the nonnegative case.

A periodic orbit is a simple closed curve and contains two distinct points with the same first coordinate, for example intersections with a vertical line through its interior. Label the points $u<v$ in the coordinatewise order and write $v=\phi_s(u)$ for some $s>0$. Then $\phi_{ks}(u)\ge v$ for every integer $k\ge1$. By the pigeonhole principle, the forward rotations of zero by $s$ on the circle of times modulo the period have a subsequence converging to zero. The corresponding orbit points converge to $u$, which contradicts the inequality. If one off-diagonal derivative vanishes identically, one coordinate obeys a scalar autonomous equation. Periodicity makes that coordinate constant, and then the other is constant as well.

For the last assertion, a periodic orbit has zero outward flux for the rescaled vector field, which is tangent along the orbit. Green's theorem contradicts strictly negative divergence on the bounded region inside the orbit. The region lies in the product of intervals. $\square$

## Proof of Theorem 1

Call a reaction *self-increasing* in a species if it has that species as a reactant and has positive stoichiometric change in that species. A negative stoichiometric change requires that species to be a reactant.

### Independently prescribable derivatives

If there is no self-increasing reaction, every non-flow diagonal derivative is nonpositive, and the outflows make the divergence strictly negative. Now suppose that a reaction with change vector $P=(P_1,P_2)^\top$ is self-increasing in $X$, after exchanging species if needed. Thus $P_1>0$. Each reactant derivative of a reaction can be selected independently. In particular a derivative with respect to $x$ inserts a positive multiple of its change vector into the first column of $A$.

If $P_2<0$, both reactants are present. Using the reaction alone with both derivatives positive gives $a>0,b>0,c<0$, contrary to Lemma 2. If $P_2=0$, increasing just its first-column contribution raises $a$ without changing $b,c$. Lemma 2 then forces $bc\ge0$ for every choice of columns. Since the choices in each column are independent, either one off-diagonal is always zero, or both off-diagonals have a common fixed weak sign. Indeed, any strictly positive value in one column rules out a strictly negative value in the other, and conversely. Lemma 3 applies.

It remains to consider $P_2>0$. Put a positive multiple of $P$ in the first column. It gives $a,c>0$, so no negative $b$ can be obtained from the second column. If $b$ always vanishes, apply Lemma 3. Otherwise some second-column choice gives $b>0$. If some first-column generator $Q$ gives $c<0$, then $Q_2<0$ and $Y$ is a reactant of that reaction. Thus $Q_1\ge0$, since a negative $Q_1$ would give a negative $b$. With $Q_1>0$, its first-column contribution already gives $a>0,c<0$. With $Q_1=0$, add a small first-column contribution of $P$ to obtain the same strict signs. In both cases the independent second column with $b>0$ contradicts Lemma 2. Hence $c\ge0$ everywhere, and Lemma 3 applies.

### A common mixed monomial

Consider first the case where no unary reaction is self-increasing. Multiply the vector field by $1/h$. All mixed reactions become constant vectors and have zero divergence. Each inflow contributes strictly negative divergence. For a unary reaction with reactant $X$ and rate $r(x)$, its contribution is
$$
\nabla\cdot(\gamma r/h)
= \frac{1}{h}\left[\gamma_1\left(r'(x)-\frac{p}{x}r(x)\right)-\gamma_2\frac{q}{y}r(x)\right].
$$
Here $\gamma_1\le0$ and $\gamma_2\ge0$. If $\gamma_1<0$, the growth condition makes the first summand nonpositive. If $\gamma_1=0$, that summand vanishes. The second summand is nonpositive. The same argument for unary reactions of $Y$ shows that the rescaled divergence is strictly negative. When $p=q=1$, this is the classical multiplier $1/(xy)$ [6, p. 1621], also used by Banaji, Boros and Hofbauer [4, Lemma 16].

Now choose a unary self-increasing reaction of $X$ with vector $P$, so $P_1>0$ and $P_2\ge0$. First suppose $P_2>0$. This reaction contributes to $a$ and $c$ with positive signs and contributes zero to $b$. If any reaction with $Y$ as a reactant had negative first coordinate, its contribution could give $b<0$ while $P$ is scaled up to make $a,c>0$. This would contradict Lemma 2. Thus $b\ge0$ for all rates. If $b$ always vanishes, apply Lemma 3. Otherwise suppose a reaction $Q$ gives a negative contribution to $c$. Then $Q_2<0$ and both reactants occur, so $Q_1\ge0$. If $Q_1>0$, that reaction alone gives $a>0,b>0,c<0$, which is forbidden. If $Q_1=0$, use $Q$ and a small positive contribution from $P$ to get $a>0,c<0$. A sufficiently small amount of any reaction that contributes positively to $b$ then gives the forbidden pattern. Hence $c\ge0$ and Lemma 3 applies.

Finally suppose $P_2=0$. Increasing the rate of $P$ changes only $a$, so Lemma 2 gives $bc\ge0$ for every rate vector at every point. Fix the mixed rate coefficients. Let $(B,C)^\top$ be the sum of their change vectors weighted by those coefficients. Each remaining off-diagonal contribution comes from a unary reaction producing the other species. Thus
$$
b=U(y)+B h_y(x,y),\qquad c=V(x)+C h_x(x,y),
$$
with $U,V$ sums of nonnegative unary contributions. At each point, if $U$ is nonzero then its value can be any strictly positive number by scaling its contributing unary reactions. Otherwise its value is zero. The same is true of $V$, with independent scales because the two sets of unary reactions are disjoint. Both $h_x$ and $h_y$ are positive. The possible signs of $b$ thus depend only on $B$ and whether there is a unary contribution to $U$, and likewise for $c$. If neither is identically zero, their independence and the condition $bc\ge0$ force a common fixed weak sign. This holds for each fixed choice of mixed coefficients. Apply Lemma 3 to each vector field. $\square$

## Networks with small strongly connected components

Put a directed edge from species $j$ to a different species $i$ when some reaction has $j$ as a reactant and changes the amount of $i$. A strongly connected component is a maximal group in which every vertex can reach every other by directed paths.

**Theorem 4.** Let a fully open reaction network have only one- and two-species strongly connected components in this graph. Assume complete physical power-law kinetics, complete positive general kinetics, or complete mass-action kinetics. In the mass-action case assume that every reactant complex containing both species of a two-species component has coefficient one on each of them. If no Jacobian over the entire allowed family and positive orthant has a nonzero purely imaginary eigenvalue, then the family admits no positive periodic orbit.

**Proof.** Order the components so that edges between components go from earlier to later. The Jacobian is block triangular in this order, and each diagonal block has the spectral exclusion because its eigenvalues occur in the full matrix. On a hypothetical periodic solution, the first component is autonomous. A singleton is constant by scalar autonomy. For a two-species component its projected network keeps the two inflows and outflows and inherits the rate family and spectral exclusion. More generally, after earlier components have been shown constant, project each reaction to the current component and freeze all concentrations outside the component at fixed positive values, using their known constants for the earlier components. Derivatives of the current vector field in later components vanish by the definition of the graph, so their frozen values have no effect. Discard reactions with zero projected change and allow repeated projected reactions. Freezing preserves the reactant support inside the component. At a fixed full concentration, the two complete derivative classes can prescribe all derivatives in the projected reactant coordinates independently. For mass action it only changes positive rate constants by positive factors, and a mixed projected reactant is $X+Y$. Thus Theorem 1 applies to the autonomous system for any two-species component. Induction makes every concentration constant. $\square$

## Periodic orbit capacity and Hopf bifurcation

**Corollary 5.** Under the graph hypothesis of Theorem 4, with either complete physical power-law kinetics or complete positive general kinetics, the following are equivalent.

1. Some admissible system has a positive periodic orbit.
2. Some admissible Jacobian at a positive concentration has a nonzero purely imaginary eigenvalue.
3. Some one-parameter family of admissible systems undergoes a local Hopf bifurcation at a positive equilibrium, with a simple imaginary pair crossing the imaginary axis transversely and all other eigenvalues off the imaginary axis.

**Proof.** Theorem 4 gives $1\Rightarrow2$, and the local Hopf theorem gives $3\Rightarrow1$ [3, Theorem 8.1]. To prove $2\Rightarrow3$, fix the concentration $z$ of a spectral witness. Its imaginary pair belongs to a two-species diagonal block. Keep all non-flow derivatives from the witness and keep the two outflow derivatives for that block. In other blocks increase the outflow derivatives enough to make each negative diagonal entry larger in magnitude than its row sum of absolute off-diagonal entries within the block. The eigenvector equation at a component of largest modulus shows that every eigenvalue of these other blocks has strictly negative real part.

At $z$, any rate with reactants can have a prescribed value $v_*>0$ and prescribed positive derivatives $r_j$ in its reactants. Set its power-law exponents to $z_j r_j/v_*$ and choose the rate constant to give value $v_*$ at $z$. In particular, choose the non-flow rate values arbitrarily, then choose the outflow rate values large enough that positive inflows make $z$ an equilibrium. This produces the specified derivatives with complete physical power-law kinetics. Now vary the two outflow exponents in the critical block so that each outflow derivative increases by the same real parameter $\mu$, with the rate constants adjusted to keep the values at $z$ fixed. For sufficiently small $|\mu|$, all exponents and constants remain positive. The equilibrium remains at $z$, the pair translates by $-\mu$, and the other blocks retain their eigenvalues. The crossing is transverse, as in the outflow perturbation of [3, Theorem 8.2]. Complete positive general kinetics admits the same power-law path. $\square$


## Verification

The proofs use exact sign and comparison arguments. They use no numerical or symbolic computation as a mathematical dependency. The spectral claim concerns nonzero imaginary eigenvalues of Jacobians over the whole family, including at points away from equilibria. For example, with $X+Y\to X$ and $Y\to X+Y$ in addition to the four flow reactions, both mixed slopes are allowed to vary independently in the complete physical power-law family. There is no self-increasing reaction. In the mass-action family, taking both non-flow constants equal to one, outflow constants two and one respectively, and concentrations both one gives Jacobian $\left(\begin{smallmatrix}-2&1\\-1&-2\end{smallmatrix}\right)$. Throughout either family the diagonal entries are strictly negative. Hence this example illustrates the spectral condition in a case with nonreal eigenvalues and off-diagonal entries of opposite signs.

Machine-reviewed only. The written proof received independent AI review and targeted exact rational checks. The finite checks are supplementary to the proof. General planar mass action with several mixed reactant orders and networks with larger strongly connected components remain outside the scope of the proof. Human specialist review and Lean kernel verification are pending.

OpenAI Codex (GPT-6, December 2026) assisted with the literature search, mathematical derivation, verification code, exposition and release preparation. A separate Codex session independently reviewed the proof and ran exact rational spot checks.

## References

1. Murad Banaji, *Inheritance of oscillation in chemical reaction networks*, Applied Mathematics and Computation 325 (2018), 191–209. [Journal DOI](https://doi.org/10.1016/j.amc.2017.12.012) · [arXiv v2](https://arxiv.org/abs/1706.00684v2).
2. David Angeli, Murad Banaji, and Casian Pantea, *Combinatorial approaches to Hopf bifurcations in systems of interacting elements*, Communications in Mathematical Sciences 12 (2014), 1101–1133. [Journal PDF](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cms/2014/0012/0006/CMS-2014-0012-0006-a005.pdf).
3. Nicola Vassena, *Mass Action Systems: Two Criteria for Hopf Bifurcation Without Hurwitz*, SIAM Journal on Applied Mathematics 85 (2025), 1046–1066. [Journal DOI](https://doi.org/10.1137/24M1666859) · [arXiv v3](https://arxiv.org/abs/2402.18188v3).
4. Murad Banaji, Balázs Boros, and Josef Hofbauer, *Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity*, Nonlinear Dynamics 112 (2024), 21425–21448. [Journal DOI](https://doi.org/10.1007/s11071-024-10068-1).
5. Alexander Blokhuis, Peter F. Stadler, and Nicola Vassena, *Stoichiometric recipes for periodic oscillations in reaction networks*, arXiv:2508.15273v2 (2025). [arXiv v2](https://arxiv.org/abs/2508.15273v2).
6. Gy. Póta, *Two-component bimolecular systems cannot have limit cycles: A complete proof*, Journal of Chemical Physics 78 (1983), 1621–1622. [Journal article](https://doi.org/10.1063/1.444861).
7. Murad Banaji, Balázs Boros, and Josef Hofbauer, *Oscillations in three-reaction quadratic mass-action systems*, Studies in Applied Mathematics 152 (2024), 249–278. [Journal article](https://doi.org/10.1111/sapm.12639).
