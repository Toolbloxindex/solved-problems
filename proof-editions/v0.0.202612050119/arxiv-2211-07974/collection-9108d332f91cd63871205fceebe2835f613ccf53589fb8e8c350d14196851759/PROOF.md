# A global Morrey counterexample on $\mathbb R$ at $p=2$ and $\lambda=1/4$ with a nonnegative locally integrable weight, uniform restricted averaging bounds over all closed intervals of positive length, and an unbounded uncentered maximal operator on the locally integrable unit ball

## Source and exact scope

Andrei K. Lerner’s paper asks whether a Muckenhoupt-type condition characterizes boundedness of the Hardy–Littlewood maximal operator on global weighted Morrey spaces, where the norm ranges over all cubes. [A note on the maximal operator on weighted Morrey spaces](https://arxiv.org/abs/2211.07974)

The formal statement comes from the upstream repository at commit `ae27933512517071023c18255fd9dbc80e5a1c98`, with the statement credited to @marcusbuffett.

The formal implication ranges over $\mathbb R^{n+1}$ for $n\ge 0$, real $p>1$, real $0<\lambda<1$, and nonnegative locally integrable weights. Cubes are closed, axis-parallel and of positive side length. Write $|Q|$ for Lebesgue measure and use nonnegative lower Lebesgue integrals, allowing the value $+\infty$. Local integrability means measurability and finiteness of the unweighted integral on every cube. Both weights and inputs take values in $[0,\infty]$. The $p$th power of the global Morrey norm is
$$
E_{p,\lambda,w}(f)=\sup_Q |Q|^{-\lambda}\int_Q f^p w.
$$
Write $A_Q f=\mathbf 1_Q |Q|^{-1}\int_Q f$ for the average on $Q$ extended by zero off $Q$, and $Mf(x)=\sup_{Q\ni x}|Q|^{-1}\int_Q f$ for the uncentered maximal operator. The implication says that one finite bound for $E_{p,\lambda,w}(A_Q f)$ over all cubes $Q$ and locally integrable unit-ball inputs supported on $Q$ gives one finite bound for $E_{p,\lambda,w}(Mf)$ over all locally integrable unit-ball inputs. The unit-ball condition is $E_{p,\lambda,w}(f)\le 1$.

For the weight below, at $p=2$ and $\lambda=1/4$ on the line, averaging an input that vanishes outside an interval and keeping the average on that interval gives a Morrey norm bounded by the same constant for every interval and every locally integrable input of norm at most one. Taking the supremum of averages over intervals containing each point gives arbitrarily large Morrey norms from inputs in that same locally integrable unit ball. This counterexample rules out the sufficiency of this particular test and is a supporting result for Lerner’s broader characterization problem.

**Counterexample.** Fix $p=2$ and $\lambda=1/4$, and use all closed intervals of positive length in $\mathbb R$. There exists a measurable $w\colon\mathbb R\to[0,\infty]$ with $\int_I w<\infty$ for every such interval $I$ and with the following properties.

- There is a finite $C_{\mathrm{test}}\ge 0$ such that $E_{2,1/4,w}(A_I f)\le C_{\mathrm{test}}$ for every interval $I$ and every nonnegative locally integrable $f$ that vanishes off $I$ and satisfies $E_{2,1/4,w}(f)\le 1$.
- For every finite $C\ge 0$, there exist a nonnegative locally integrable $f$ with $E_{2,1/4,w}(f)\le 1$ and an interval $J$ such that $\int_J (Mf)^2 w>C|J|^{1/4}$.

## Proof

### The weight and its centers

Use the centers $c_j=4j^2$ for integers $j\ge 0$ and the weight
$$
w(x)=\inf_{j\ge 0}\bigl(\min\{1,|x-c_j|\}\bigr)^{9/8}.
$$
For $i<j$, the difference $c_j-c_i=4(j-i)(j+i)$ is at least $4$. Thus if $|x-c_j|\le 3$, every other center is at distance at least $1$, and the $j$th term gives $w(x)$. If all centers are at distance at least $1$, then $w(x)=1$. These formulas show that $w$ vanishes exactly at the countable set of centers and is positive almost everywhere. The countable infimum of these continuous functions is measurable and takes values in $[0,1]$, so its integral on any bounded interval is finite. Under the identification of $\mathbb R^1$ with $\mathbb R$ by its sole coordinate, the cube volume formula gives $|[a,b]|=b-a$ when $a\le b$. In particular singletons have measure zero.

For $I=[a,b]$ of length $L=b-a>0$, set
$$
H(I)=\{j\ge 0:a-1\le c_j\le b+1\}.
$$
This set is finite since $c_j\to\infty$, and contains every index with a center at distance at most $1$ from a point of $I$. If $L\le 1$, the interval $[a-1,b+1]$ has length at most $3$, so $\#H(I)\le 1$. If $L\ge 1$ and $H(I)$ is nonempty, let $i$ be its least index. For every $j\in H(I)$,
$$
4(j-i)^2\le c_j-c_i\le L+2\le 4L.
$$
The possible indices therefore lie between $i$ and $i+\lfloor\sqrt L\rfloor$, inclusive. It follows that $\#H(I)\le 2\sqrt L$, a bound that also holds for the empty set.

### Control of unweighted integrals

Let $f$ be nonnegative and measurable with $E_{2,1/4,w}(f)\le 1$. If $S\subseteq I$ is measurable and $w\ge B$ on $S$ for some $0<B<\infty$, the energy bound gives $B\int_S f^2\le\int_I f^2 w\le L^{1/4}$. Hölder's inequality with exponents $2,2$ for Lebesgue measure restricted to $S$, applied to $f$ and $1$, gives
$$
\int_S f\le \left(\int_S f^2\right)^{1/2}|S|^{1/2}
\le L^{5/8} B^{-1/2}.
$$
The square integral is finite by the energy bound, and $|S|\le L$ since $S\subseteq I$.

Put $U_j(t)=[c_j-t,c_j+t]$. On the measurable shell $U_j(t)\setminus U_j(t/2)$, for $0<t\le 3$, the distance to $c_j$ lies in $(t/2,t]$. The formula for $w$ within distance $3$ gives $w\ge(t/6)^{9/8}$ there, since $t/6\le 1$ and $t/6\le t/2$. Apply the preceding estimate inside the interval $U_j(t)$ of length $2t$. The integral of $f$ over the shell is at most
$$
\frac{(2t)^{5/8}}{(t/6)^{9/16}}
=2^{5/8}6^{9/16} t^{1/16}.
$$
For $0<r\le 3$, the shells with radii $t=r2^{-k}$ for integers $k\ge 0$ cover $U_j(r)$ except for the null singleton $\{c_j\}$. Indeed each positive distance at most $r$ lies between two successive radii, with the smaller endpoint excluded and the larger included. By countable subadditivity of the nonnegative integral and the geometric series with ratio $2^{-1/16}\in(0,1)$,
$$
\int_{U_j(r)} f\le K_0r^{1/16},
\qquad K_0=\frac{2^{5/8}6^{9/16}}{1-2^{-1/16}}.
$$

Set $K=1+3K_0$ and $D=4^{9/8}$. For each interval $I=[a,b]$ of length $L>0$, choose a finite $B>0$ so that
$$
w(x)\le DB\quad(x\in I),
\qquad \int_I f\le K L^{5/8} B^{-1/2}.
$$
If $L\ge 1$, take $B=1$. Outside the finite union of the $U_j(1)$ for $j\in H(I)$, the part of $I$ that remains has weight $1$ and contributes at most $L^{5/8}$ by Hölder's inequality as above. The contribution from the union is at most $2\sqrt L\,K_0$ by the shell estimate and the count of centers. Since $\sqrt L\le L^{5/8}$ for $L\ge 1$, these contributions sum to at most $K L^{5/8}$. If $L<1$ and $H(I)$ is empty, the weight is $1$ throughout $I$, so $B=1$ again works.

Suppose $L<1$ and $H(I)$ contains $j$. For any $x\in I$, the bounds $a-1\le c_j\le b+1$ imply $|x-c_j|\le L+1\le 3$. Write $d=|a-c_j|$. If $d\le 2L$, the triangle inequality gives $|x-c_j|\le 3L$ on $I$. Take $B=L^{9/8}$. Then $w(x)\le (3L)^{9/8}\le DB$, and the estimate on $U_j(3L)$ gives
$$
\int_I f\le K_0(3L)^{1/16}\le K L^{1/16}=K L^{5/8} B^{-1/2}.
$$
Here $3L\le 3$, as required for the shell estimate. If $d>2L$, the triangle inequality gives $d/2\le |x-c_j|\le 2d$ on $I$. Take $B=(\min\{1,d/2\})^{9/8}$. The formula for $w$ gives $B\le w(x)\le DB$, using $\min\{1,2d\}\le 4\min\{1,d/2\}$. Applying the integral estimate to $S=I$ gives the required bound since $K\ge 1$.

### Uniform bounds for the restricted averages

Suppose further that $f$ is locally integrable and vanishes off the test interval $I$. Write $A=L^{-1}\int_I f$. The estimates give $A\le K L^{-3/8} B^{-1/2}$ and $w\le DB$ on $I$. For any interval $Q$, the intersection $I\cap Q$ has measure at most $\min\{L,|Q|\}\le L^{3/4}|Q|^{1/4}$. The last inequality follows by writing the minimum as the product of its $3/4$ and $1/4$ powers and bounding each power separately. Hence
$$
\int_Q (A_I f)^2w
\le A^2 DB\,|I\cap Q|
\le K^2D |Q|^{1/4}.
$$
The factors $B$ and $L^{3/4}$ cancel against those from the squared average, so $C_{\mathrm{test}}=K^2D$ works for every interval and input in the test.

### Unit-ball inputs with large maximal output

For each integer $m\ge 1$, let $s=2m$, $r=s^{-16}$ and $h=s^{15}$. Take $f_m$ to equal $h$ on the union of the intervals $P_j=[c_j,c_j+r]$ for $0\le j<m^8$, and zero elsewhere. This function is measurable and bounded by $h$, hence locally integrable. Since $0<r\le 1$, the weight on each $P_j$ is at most $r^{9/8}$. Write $F=h^2 r^{9/8}$. The contribution from $P_j\cap I$ to $\int_I f_m^2w$ is at most $F\min\{r,L\}$. Every $P_j$ meeting $I$ has $j\in H(I)$ since its points are within $1$ of $c_j$. Thus the whole integral is at most $kF\min\{r,L\}$, where $k=\#(H(I)\cap\{0,\ldots,m^8-1\})$.

For $L\le 1$, we have $k\le 1$ and $\min\{r,L\}\le r^{3/4}L^{1/4}$. Since $F r^{3/4}=s^{30-18-12}=1$, the energy is at most $L^{1/4}$. For $L>1$, the bounds $k\le m^8$ and $k\le 2\sqrt L$ give $k^2\le 2m^8\sqrt L\le s^8\sqrt L$, hence $k\le s^4 L^{1/4}$. Now $F r=s^{30-18-16}=s^{-4}$. Using $\min\{r,L\}\le r$ gives the bound $L^{1/4}$ again. This verifies $E_{2,1/4,w}(f_m)\le 1$ on all intervals.

For $0\le j<m^8$, the interval $O_j=[c_j+1,c_j+2]$ has length $1$ and weight $1$ throughout. Its points are at distance at least $1$ from $c_j$ and at least $4-2=2$ from other centers. The interval $[c_j,c_j+2]$ contains both $P_j$ and $O_j$. The integral of $f_m$ on $P_j$ is $hr$, so the average on $[c_j,c_j+2]$ is at least $hr/2=1/(4m)$. This gives the same lower bound for $Mf_m$ on $O_j$. The $O_j$ are pairwise disjoint by the spacing of the centers and all lie in $J_m=[0,c_{m^8}+2]$. Additivity of the nonnegative integral over this finite disjoint family of measurable intervals yields
$$
\int_{J_m}(Mf_m)^2 w\ge \frac{m^8}{(4m)^2}.
$$
Since $|J_m|=4m^{16}+2\le 16m^{16}$ for $m\ge 1$, we have $|J_m|^{1/4}\le 2m^4$. Consequently
$$
|J_m|^{-1/4}\int_{J_m}(Mf_m)^2 w\ge \frac{m^2}{32}.
$$
Given any finite $C\ge 0$, choose an integer $m>32C+1$. Then $m^2\ge m>32C$, so $f_m$ and $J_m$ give the strict inequality in the counterexample. Since $p=2>1$ and $0<\lambda=1/4<1$, this instance refutes the universal implication.

## Lean statements

- In the namespace `OMA.S_arxiv_2211_07974`, `cubes` gives the positive-side-length closed cubes, `locIntegrable` specifies measurability and finiteness of the integral on each cube, and `avg` and `maximal` define the cube average and the supremum of averages over cubes containing a point. `energyBound` encodes a bound on the $p$th power of the Morrey norm. `testing` and `bounded` state the two uniform estimates on the unit ball. `OMA.S_arxiv_2211_07974.main` is the proposed universal implication from testing to maximal boundedness. [Lean statement](statement.lean)
- In `OMA.MorreyWells`, `center` and `weight` define the weight, and `weight_loc` proves its local integrability. `hits_card_small` and `hits_card_large` count centers in the enlarged interval. `localL1` is the estimate by Hölder's inequality, `shell_bound` and `well_integral` establish the shell and neighborhood estimates, and `average_local` supplies the constant $B$ used in `weight_testing`. [Lean proof](proof.lean)
- In the same namespace, `sample` defines the inputs, `sample_loc` and `sample_energy` put them in the locally integrable unit ball for positive $m$, and `maximal_sample_lower` and `out_integral_lower` give the pointwise and integrated lower bounds. `unbounded_weight` rules out a finite maximal bound. `OMA.disproof` negates the type of `OMA.S_arxiv_2211_07974.main` by specializing its dimension index to $0$ and its exponents to $2$ and $1/4$. It uses `weight_loc` and `weight_testing` to satisfy the hypotheses for the explicit weight, and `unbounded_weight` to refute the conclusion. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2211.07974>) — Andrei K. Lerner  
Formal statement — credited to @marcusbuffett
