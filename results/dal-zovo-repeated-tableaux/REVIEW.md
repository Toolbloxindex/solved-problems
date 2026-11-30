# Independent review of the fixed-diagram theorem

## Exact claim

Dal Zovo orders cells coordinatewise and uses every cell at least once. Every occurrence of a strictly smaller cell must precede every occurrence of a strictly larger one. For a fixed nonempty finite poset the proof gives the exponential generating function and a recurrence in word length. If the width is $w$ and the longest chain of maximum antichains ordered by inclusion of their generated ideals contains $h$ antichains, the count at length $m$ is asymptotic to a positive constant times $m^{h-1}w^m$. The proof evaluates the constant for every fixed positive number $r$ of rows of $N+1$ cells, $N\ge0$, translated as printed by $(1,-1)$. Section 4 also asks about growing diagrams. Those limits and the full transition sum remain open in this edition. [Dal Zovo, equations (2), (4)–(6) and §4](https://arxiv.org/html/2605.29520v1)

## Closest prior work

Lam and Pylyavskyy already gave exact coefficient formulas for set-valued partitions of arbitrary finite posets and a corner transfer for skew tableaux. The squarefree coefficients of Chan and Pflueger count the same standard set-valued skew tableaux. Matsumura's 2017 determinant gives the skew exponential generating function by specialization and implies the printed strip's hook constant. Shimazaki's September 2026 preprint independently gives the choices for optional entries at prescribed minima in a skew tableau. The manuscript's contribution is the direct interpretation of the dominant power in terms of chains of maximum antichains and its application to the source's precise coordinates. [Lam and Pylyavskyy](https://arxiv.org/abs/0705.2189) · [Chan and Pflueger](https://doi.org/10.5802/alco.144) · [Matsumura, Theorem 4.7](https://arxiv.org/abs/1701.03561) · [Shimazaki, Corollary 5.4](https://arxiv.org/html/2609.11233v2)

There is also a probabilistic antecedent. Write $F$ for the exponential generating function and $d$ for the number of cells. At positive $t$, $(-1)^d F(-t)$ is the probability that independent exponential durations of mean one have sum at most $t$ on every chain. The fibre calculation below gives this identification after scaling the chain polytope by $t$. Alberts and Cator's decomposition of the finishing time by successive available cells therefore supplies an earlier exponential mixture for this function. [Alberts and Cator, 2021, §6](https://par.nsf.gov/servlets/purl/10250710)

## Weakest step

The top pole could lose a power or gain a factorial if the argument counted only some of the admissible discovery orders. For the printed strip I checked the coefficient backwards. At an ideal of size $r+s$, divide its exponential series by $e^{rt}$. Deleting the last letter gives a differential equation whose diagonal coefficient is the number of maximal cells minus $r$. A strictly negative coefficient preserves the degree of the polynomial forcing term, while a zero coefficient allows one integration. Induction bounds the polynomial degree by $s$ and by $s-1$ when the ideal has fewer than $r$ maximal cells. At size $r$ the unique ideal reaching width $r$ consists of the first cells in all rows. Its series is $(e^t-1)^r$, with normalized leading coefficient one.

At width $r$, the final levels of the rows form a partition inside the rectangle. Only deletions that remove one positive corner of this partition retain width $r$ and can contribute at top degree. Consequently $s$ times the leading coefficient is the sum of its predecessors' coefficients. It is the ordinary tableau count of the partition divided by $s!$. Taking the full rectangle and extracting exponential coefficients gives precisely
$$
\frac{f^{(N^r)}}{(rN)!\,r^{rN}}\,m^{rN}r^m .
$$
In the forward count the first cells may appear in all $r!$ orders. The backward computation accounts for them in the initial coefficient one. The chain case $r=1$ and the antichain case $N=0$ agree separately.

## Independent check

I reviewed the frozen manuscript in a separate AI session. For the general growth theorem I checked that any nested list of ideals extends to a saturated ideal chain and that every maximal-order summand has strictly positive residue coefficient after multiplication by $(1-wz)^h$ at $z=1/w$. This establishes the pole order even for diagrams with holes. I also obtained a second counting identity. Replace each cell by a chain of its prescribed multiplicity, and sum the new chain-polytope coordinates over each original cell. The fibre is a product of simplices. Stanley's volume formula and the multinomial theorem then give, for $m\ge d$,
$$
\frac{f_P(m)}{m!}=\frac{1}{(m-d)!}\int_{C(P)}\left(\sum_{v\in P} y_v\right)^{m-d}dy .
$$
All 256 tested positive multiplicity vectors on the four-cell strip agreed with direct chronological words. [Stanley, *Two poset polytopes*](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Stanley/stanley.posetpolytopes.pdf)

The frozen companion reproduced the counts $5,32,131,438$ for lengths four through seven with the printed translation, and $1,4,10,20$ with the other sign. It compared the specialized determinant against deletion on 175 skew-shape instances and checked 30 rectangular hook evaluations. These finite checks supplement the argument for arbitrary fixed diagrams. [Proof](PROOF.md) · [Determinant derivation](PRIOR-FORMULAS.md) · [Reproducible finite checks](independent_checks.py)

## Verdict

Passed independent written review for the stated fixed-diagram scope. I assess this as a focused contribution given the earlier skew determinant, finite-poset coefficient formulas and exponential finishing-time decomposition. The general last-letter recurrence has a separate Lean replay. The growth and hook claims in this edition have written proofs.
