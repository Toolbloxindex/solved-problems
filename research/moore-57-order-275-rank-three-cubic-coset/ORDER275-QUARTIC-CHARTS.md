# A quartic leaf-chart restriction for the rotating order-275 action

Internal research note, Tomás Correia project, 5 December 2026 UTC. OpenAI Codex (GPT-6) derived the proof, implemented the finite checks and wrote the note.

## Result

Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by its order-11 subgroup. Use the fixed-point-free complement $t$ that rotates the pentagon by one edge and the leaf base with internal edge labels $t^{\pm2}$. Interpolate the central coordinate of the leaf chart of each of the ten regular far orbits by its unique polynomial of degree at most four over $\mathbf F_5$. Then the number of degree-four charts is **zero or at least four**.

More precisely, let $q$ be the vector of their fourth-degree coefficients and $B=C-2I$ over $\mathbf F_5$, where $C$ is the moving-to-moving block of the compressed orbit matrix. Then $q\in\operatorname{im}B$. When $\operatorname{rank} B=4$, one also has $q^\top u=0$ for every $u$ with $Bu=q$. If there are two edges in the stabilized matching, support five is impossible, and support four requires $\operatorname{rank}B=3$. In particular, with exactly five nonaffine charts and two stabilized edges, either $q=0$, or exactly four charts have degree four and $\operatorname{rank}B=3$.

The unrestricted group-action question remains open. The result applies regardless of the total number of nonaffine charts and covers both displacement profiles. It does not improve the earlier lower bound of five on the total number of nonaffine charts. [Ishida's order-275 tracker](https://yawara.github.io/moore57/orders/275.html) · [Earlier bound](https://doi.org/10.5281/zenodo.24873018)

## 1. Inputs and central derivative identity

Write $Z=\langle z\rangle=C_5$, $K=C_{11}$ and $H=ZK$. The $H$-leaf rows are $L_s=Ht^s y_0$. For a representative $w_j$ of a regular far orbit, its unique neighbor in $L_s$ has central coordinate $c_j(s)$ in the chart based at $t^s y_0$. A change of representative changes the argument by a cyclic shift and adds a constant, so the coefficient $q_j=[s^4]c_j(s)$ is well defined. It satisfies $\sum_s c_j(s)=-q_j$ in $\mathbf F_5$.

The stabilized far rows are $U_i$ for $i\ne0$, with a representative $x_i$ fixed by $tz^i$ and internal labels $z^{\pm i}$. The three blocks of the compressed quotient are $2I+5X$, $5V$ and $C$, with reverse mixed block $V^\top$. Let $\delta=0$ for displacement profile $(125;10,10,10,10)$, and let $\delta\ne0$ be the index of the displacement-85 class in profile $(50;85,10,10,10)$. We use the earlier rotating quotient and leaf theorems, the exhaustive list of compressed matrices and the mod-five rank cut. The list has 134 indexed completions, 91 of rank at most four for $B$, and every one of those 91 has rank three or four. [Rotating quotient and displacement](ORDER275-ROTATING-QUOTIENT.md) · [Leaf coordinates](ORDER275-LEAF-ANCHORS.md) · [Ordinary rank cut and coverage](STAGE-13.md)

For $h=1,2$ the values $c_j(s+h)-c_j(s)$ as $(j,s)$ varies contain ten of each residue. This follows by counting paths from $y_0$ to $L_h$, removing the artificial leaf contribution and the four stabilized contributions. For a fixed $j$, the two steps enumerate all ten unordered pairs of phases in the sum of squared differences. The identity
\[
 \sum_{s<t}(c_j(t)-c_j(s))^2
   =5\sum_s c_j(s)^2-\left(\sum_s c_j(s)\right)^2=-q_j^2
\]
therefore gives $q^\top q=0$. Consequently support size one or three is impossible, since every nonzero square in $\mathbf F_5$ is $1$ or $-1$. Support size two would have one square of each kind. [Central derivative argument](ORDER275-NONAFFINE-CHARTS.md#central-derivative-restriction)

## 2. A character sector selected by displacement

Let $A$ be the adjacency operator and $E_7$ its 7-eigenspace. Use $\zeta=e^{2\pi i/5}$. In the $K$-invariant function space consider the sector of functions satisfying $f(zx)=\zeta f(x)$ and $f(tx)=\zeta^{-\delta}f(x)$. It has a coordinate for each regular far orbit and for the regular leaf orbit. A stabilized row supports a coordinate exactly when its stabilizer $tz^i$ acts trivially, namely $i=\delta$ if $\delta\ne0$. The fixed pentagon gives zero because $z$ fixes it. Thus the sector has dimension $11+[\delta\ne0]$.

The 7-eigenspace character is $(8a_0+a_1-65)/15$. On the identity its value is 1729. On $H\setminus Z$ the value is 2 from the order-11 and cyclic-55 data. On $Z\setminus\{1\}$ it is 24, using displacement 385. Averaging over $K$ therefore gives character values 159 at the identity and 4 at each nontrivial $z^a$ on $E_7^K$. For $r\ne0$, every element of $z^a t^r K$ is conjugate to $z^a t^r$ by $K$, since the multiplier of $t^r$ is fixed-point-free on $K$. Its averaged character equals 4 if $a=\delta r$ and $-1$ otherwise, by the two displacement profiles and their fixed counts. In the projection onto the specified sector the nontrivial $z$ character cancels the baseline $-1$ for each $r\ne0$, and the exceptional increment is 5 with weight one. Thus its 7-multiplicity is
\[
 \frac{159-4+4\cdot5}{25}=7.
\]
The nontrivial central character excludes the all-ones eigenspace. Since the only remaining eigenvalue other than 7 is $-8$, the restriction $F$ of $A-7I$ to this sector has rank $4+[\delta\ne0]$. [Ishida v2, equation (12)](https://arxiv.org/html/2606.29183v2) · [Cyclic and rotation data](ORDER275-ROTATING-QUOTIENT.md)

## 3. Image and inverse form

Work over $R=\mathbb Z[\zeta]_{(\pi)}$ with $\pi=\zeta-1$. Its residue field is $\mathbf F_5$, $5$ has valuation four, and $\overline\pi/\pi\equiv-1\pmod\pi$. One has $5/\pi^4\equiv-1\pmod\pi$ from $\Phi_5(1+\pi)=0$. Use orbit vectors normalized by the square roots of their orbit sizes. Ratios between regular and stabilized orbit sizes contribute $\sqrt5$ in matrix entries incident with the one stabilized coordinate. Indeed, from a regular representative the sum into a stabilized row is a sum of roots of unity, multiplied by $\sqrt{275/55}=\sqrt5$, and the reverse entry is its conjugate. The number $\sqrt5=1+2(\zeta+\zeta^{-1})$ has valuation two. All entries of $F$ are in $R$ and $F$ is Hermitian.

Modulo $\pi$ its moving block is $B$ and all entries outside that block vanish. The moving-to-leaf entry is
\[
 g_j=\sum_{s\in\mathbf F_5}\zeta^{c_j(s)-\delta s}\equiv -q_j\pi\pmod{\pi^2}.
\]
If $\delta\ne0$, its stabilized diagonal is $\zeta^\delta+\zeta^{-\delta}-7\equiv\delta^2\pi^2\pmod{\pi^3}$ by the internal labels. The entire stabilized row is divisible by $\pi^2$. The leaf diagonal is $\zeta^{2\delta}+\zeta^{-2\delta}-7\equiv4\delta^2\pi^2\pmod{\pi^3}$. Its entry with the stabilized row has the form $\sqrt5$ times a root of unity, because each leaf has one neighbor in that row. Here the leaf depends on the fixed-point-free class $t^{\pm2}$, so no additional central exponent occurs on its diagonal.

Let $r=\operatorname{rank} B$. Lift a basis of the moving residue space adapted to $\ker B$ to integer vectors. The first $r$ coordinates give a Hermitian block $D$ invertible over $R$, and their couplings to the remaining coordinates are divisible by $\pi$. Let $S$ be the Schur complement of $D$. It has rank $4+[\delta\ne0]-r$ over the fraction field, and all its entries are divisible by $\pi$. The residue of $S/\pi$ is alternating because $S$ is Hermitian and conjugation negates $\pi$ modulo $\pi^2$. If this residue is nonzero, an off-diagonal entry gives an invertible principal two-by-two block in the residue. The rank bound makes this possible only for $r=3$ and $\delta\ne0$.

In that case take the corresponding two-by-two block of $S$ over the fraction field. Its inverse has entries in $\pi^{-1}R$. The stabilized row of $S$ is still divisible by $\pi^2$, and the first elimination changes its diagonal only modulo $\pi^4$. The new two-by-two elimination changes the stabilized diagonal by a multiple of $\pi^3$. Its coefficient $\delta^2$ at order two survives, which contradicts rank two for $S$. Thus in every case $S$ is divisible by $\pi^2$. On the moving radical and leaf, its first-order entry is the original entry since the correction from $D$ has order at least two. The congruence for $g_j$ proves that $q$ is orthogonal to $\ker B$, hence belongs to $\operatorname{im}B$.

Now suppose $r=4$. If $Bu=q$, the scalar $Q=q^\top u$ is independent of the chosen $u$. In the adapted basis, let $q_D$ be the first four coordinates of the covector $q$, so $Q=q_D^\top(D\bmod\pi)^{-1}q_D$. In $S/\pi^2$ modulo $\pi$, the leaf diagonal is $4\delta^2+Q$. The positive sign of $Q$ comes from conjugation negating the leading term of the leaf coupling before the Schur-complement subtraction. For $\delta=0$ the rank bound gives $S=0$, so $Q=0$. For $\delta\ne0$ the rank of the residue of $S/\pi^2$ is at most one. Its stabilized diagonal remains $\delta^2$, and the mixed leaf-to-stabilized entry retains its original second-order residue because one of the couplings to $D$ has order two. The square of that residue is $5/\pi^4\equiv-1$. The two-by-two determinant is consequently
\[
 \delta^2(4\delta^2+Q)-(-1)=\delta^2 Q.
\]
It vanishes, and $\delta\ne0$ again gives $Q=0$.

### A second-moment cut when $q=0$

If all charts have degree at most three, set
\[
 m_j(d)=-\sum_s(c_j(s)-ds)^2.
\]
This quantity is invariant under rephasing or a change of additive constant since $\sum_s c_j(s)=0$. Write $v_\delta$ for the column transpose of row $\delta$ of $V$ for $\delta\ne0$. The order-two leaf column of $S$ on the moving radical is the restriction of $-m(\delta)/2$, by expanding $g_j$ to second order. The first elimination does not affect it at that order since the leaf coupling then has order two. If $\delta=0$, the leaf diagonal of the symmetric residue $S/\pi^2$ is zero and its rank is at most one. Every entry in that leaf column is zero, by the two-by-two minors. Thus $m(0)\in\operatorname{im}B$.

For $\delta\ne0$ the residue has rank at most two. Eliminate the stabilized pivot $\delta^2$ in the residue. Its moving-radical coupling is the restriction of $(\sqrt5/\pi^2\bmod\pi)v_\delta$. Its leaf coupling has the same factor with coefficient one, and their product has factor $-1$. The remaining leaf diagonal is $4\delta^2+\delta^{-2}=0$. The remaining matrix is symmetric of rank at most one, so its leaf column vanishes. Consequently $m(\delta)-2\delta^{-2}v_\delta\in\operatorname{im}B$.

## 4. Finite checks and exactly-five leverage

For each of the 91 rank-eligible matrices, the [row-reduction check](code/stage17_image.py) tested all 360 isotropic vectors of support two and found none in $\operatorname{im}B$. The [separate span check](code/stage17_image_replay.cpp) enumerated a basis of actual columns and all its combinations, up to 625 per eligible matrix. It found no vector of support two and squared norm zero. Both checks also counted the unrestricted support spectrum after the inverse-norm test. For two stabilized edges they found twelve support-four vectors at rank three, none at rank four and no support-five vectors at either rank. This completes the support claims for any number of nonaffine charts. [Unrestricted counts, by matching size and rank](data/stage17/image.txt)

When exactly five charts are nonaffine, the two central derivative histograms have 1,400 admissible multisets of histogram pairs, giving 24,380 chart multisets modulo independent cyclic rephasings and constants. In every case the other five charts are affine with one of each slope. The counts by quartic support are 100, 4,560, 16,520 and 3,200 at supports 0, 2, 4 and 5. The central enumeration was reproduced using cyclic increment words and a meet-in-the-middle search. [Chart output](data/stage17/charts.txt) · [Independent replay](data/stage17/central-replay.txt)

For a separate baseline on these exactly-five profiles, the central first-moment rules give $Bq=Vq=0$. For the moving rows, sum the central coordinates over endpoints in each target leaf phase and compare coefficients of $s^4$. Each path through a regular neighbor translates its chart without changing the highest coefficient, and the direct and two leaf-intermediate paths supply $3q$. The stabilized terms have degree at most one. At $x_i$, one mixed label in orbit $b$ contributes $v+ir+c_b(s-r)$ across $r\in\mathbf F_5$ at fixed $s$, with sum $-q_b$. All other terms sum to zero. The [ledger](data/stage17/quartic-vectors.jsonl) joins the allowed nonzero quartic multisets to all indexed placements satisfying these two kernel conditions. It contains 15,764 indexed matrix–vector pairs, of which 876 pass the image test and 700 also pass the rank-four inverse norm. Both image implementations agree on the projections. In the two-edge matching case the only nonzero survivors at exactly five nonaffine charts are twelve support-four vectors in rank three. These are counts of a relaxation and do not give graph lifts. [Counts](data/stage17/image.txt) · [Independent span replay](data/stage17/image-replay.txt)

The one affine chart of each slope makes a leaf sum test available before enumerating coordinates over $\mathbf F_{11}$. For slope $d$, use $k_d$ for the stabilized first-coordinate anchor, with $k_0=0$ for the artificial endpoint, and $\beta_d$ for the first Fourier coefficient of the affine-center singleton. Let $S_h(d)$ be the sum of the five nonaffine weighted differences in normalized bin $d$ for step $h$. Then
\[
 \frac{S_1(d)}{\mu-1}=\frac{S_2(d)}{\mu^2-1}=-(5\beta_d+k_d),
\]
since the other contributions are the singleton's complete five differences and one stabilized endpoint. This identity is valid for all surviving profiles and can be joined to the first-harmonic equation on the full compressed quotient, with the $5X$ term retained. The stage did not run that full $\mathbf F_{11}$ join. A separate single-implementation central pilot for $q=0$ used the second-moment cut and stabilized row histograms. All three profiles by cubic count still have indexed placements satisfying those necessary tests. [Pilot](data/stage17/REPLAY.md#cubic-and-quadratic-pilot)

## Verification and provenance

The graph, character projection and local-ring proof are written mathematics. The finite chart and image tests have two implementations and exact matching evidence. Lean 4.33.1 checks the difference-square identity, the support-one and support-three arithmetic, and the last residue determinant. It does not check the graph reduction, the Schur complements or the matrix search. Independent mathematical review and human expert verification are pending. [Replay instructions](data/stage17/REPLAY.md) · [Lean receipt](data/stage17/lean.txt) · [Literature and project records](data/stage17/LITERATURE.md)
