# No bad configurations above four-fifths bias in one-dimensional random walk in random scenery

Tomás Correia · Independent researcher · Version 1.0

## Abstract

Consider a walk on the integers with independent, identically distributed steps that either hold or move one site. Assign independent fair binary colors to the sites, independently of the walk, and record the color at each visit. For every right-step probability conditional on moving strictly above four fifths and every holding probability below one, the conditional law of the initial color given the future record has a version continuous at every record. This proves Conjecture 1.4 of Blachère, den Hollander and Steif. The analytic proof bounds the effect of changing a finite record beyond a common prefix by an exponentially decreasing function of the prefix length. It unfolds the path at a prescribed edge while controlling conditional weights and newly created cut times.

## Introduction

A walk can return to a site and report its color again. An observer who sees only the colors has to infer whether each observation is a fresh sample or a repeat. The question is whether changing a remote part of the observed record can appreciably change the inferred color at time zero.

Let $S_0=0$, and let $S$ be a walk on $\mathbb Z$ with independent and identically distributed increments, with

$$
\mathbb P(\Delta S=1)=(1-\varepsilon)p,\qquad
  \mathbb P(\Delta S=-1)=(1-\varepsilon)(1-p),\qquad
  \mathbb P(\Delta S=0)=\varepsilon.
$$

Here $0\leq \varepsilon<1$. Independently of the walk, give each site a color $0$ or $1$, each with probability $1/2$, independently across sites. Write $Y_i$ for the color of $S_i$. For a word $w$ of length $n$, set

$$
g_n(w)=\mathbb P(Y_0=1\mid Y_{1:n}=w).
$$

Every word has positive probability because the first $n$ steps can all be right steps.

Blachère, den Hollander and Steif (Blachère, den Hollander and Steif 2011, Theorem 1.3) proved that with no holding, all configurations are bad when $1/2<p<4/5$, and all configurations are good when $p>p_*=(1+5^5/12^6)^{-1}$. Their all-good result also holds in a neighborhood of $(p,\varepsilon)=(1,0)$, and their Section 1.3 covers $p=1$ for every holding probability. They conjectured that every configuration is good whenever $p>4/5$, for every holding probability less than one (Blachère, den Hollander and Steif 2011, Conjecture 1.4 and (EG2)). Steif returned to both sides of the phase diagram in Question B of his Oberwolfach report (Steif 2020, p. 632, §2, Question B). Here goodness means that sufficiently long common initial segments make the conditional probabilities on finite cylinders arbitrarily close, as in their Definition 1.1.

**Theorem 1.** Fix $4/5<p\leq 1$ and $0\leq \varepsilon<1$. There is $c>0$, depending only on $p$ and $\varepsilon$, such that for every $n\geq m\geq 1$ and every two words $w,w'\in\{0,1\}^n$ agreeing on their first $m$ symbols,

$$
|g_n(w)-g_n(w')|\leq \exp(-cm).
$$

In particular every configuration is good, and the conditional law has a version continuous on the whole space of future color records.

A right cut separates all sites visited up to a time from the sites visited after that time. The use of cuts to compare cylinders is due to Blachère, den Hollander and Steif (Blachère, den Hollander and Steif 2011, Lemmas 2.2 and 2.3). We give a bound for missing an arbitrary deterministic set of cut times. At a prescribed time we unfold the two halves of the path away from the intervening edge. The decomposition at successive extrema comes from the bridge method of Hammersley and Welsh (Hammersley and Welsh 1962, pp. 108–110). Duminil-Copin, Ganguly, Hammond and Manolescu give a description in (Duminil-Copin et al. 2020, sec. 2.1). The use here is to preserve compatibility with the color record while gaining right steps. The new cuts are confined to a bounded number of spatial levels. This bound allows us to sum the cost of the operation against an exponential weight in the number of cuts and then compare cylinders using their first cut in a suitable set.

## Unfolding at the first minimum

For a path $x=(x_0,\ldots,x_N)$ with steps in $\{-1,0,1\}$, let $H(x)=\max_i x_i-\min_i x_i$. We say that a transformation from $x$ to $\widehat x$ preserves compatibility if $\widehat x_i=\widehat x_j$ implies $x_i=x_j$. Thus every color word compatible with $x$ is compatible with $\widehat x$.

**Lemma 2.** Let $x_0=0$ and let $-d=\min_i x_i$. There is a nonnegative path $\mathcal U(x)$ starting at $0$ with the same length and the same number of holds. It preserves compatibility. It comes with a list of strictly decreasing positive integer spans whose sum is $L\geq d$. Given $\mathcal U(x)$ and this list, one can recover $x$. Its total displacement exceeds that of $x$ by $L+d$, and $H(\mathcal U(x))\leq H(x)+L$.

*Proof.* For $d=0$, take the identity and the empty list. Otherwise, let $\tau$ be the first time at $-d$. Read the path to $\tau$ in reverse order, setting $u_j=x_{\tau-j}+d$ for $0\leq j\leq\tau$. Thus $u_0=0$ and $u_j>0$ for $j>0$.

Set $a_0=0$. Starting at $a_0$, take the last time $a_1$ at the maximum among the remaining positions, then the last time $a_2$ at their minimum, and so on, alternating until $a_r=\tau$. Let $h_i=|u_{a_i}-u_{a_{i-1}}|$. At each stage before termination every remaining position after the current time lies strictly on the same side of the current level. For the first stage this follows from $u_j>0$, and for later stages it follows from choosing the last visit to an extremal level. Hence the times strictly increase and the spans are positive. After $a_i$, the path cannot revisit the level at $a_{i-1}$, by the same strict inequality that held just after $a_{i-1}$. Therefore $h_{i+1}<h_i$.

Set $B_0=0$, $B_i=h_1+\cdots+h_i$ and $L=B_r$. On $[a_{i-1},a_i]$ define

$$
v_j=B_{i-1}+(-1)^{i-1}(u_j-u_{a_{i-1}}).
$$

The segment has range in $[B_{i-1},B_i]$, and after its first time all its positions exceed $B_{i-1}$. The segments agree at their endpoints. Two different segments can share a level only at a common boundary, and any visits to that level in either segment come from the same original level. This proves compatibility preservation for $u$ and $v$. It also shows that $a_i$ is the last time at $B_i$ in $v$, so the spans and $v$ recover the segment times and undo the reflections. In particular $v_j>0$ for $j>0$.

Define

$$
\mathcal U(x)_j =
 \begin{cases}
 L-v_{\tau-j}, & 0\le j\le\tau,\\
 L+x_j+d, & \tau\le j\le N.
 \end{cases}
$$

The join is at $L$. All positions before the join are strictly below it, and those after the join are at least $L$. Within the first part, the reflections preserve compatibility by the argument for $v$. The second part is a translation. The only possible equality across the join is with its level, and the translated visits to this level were all visits to the original minimum. Steps and holds have the required form. The inverse first finds $\tau$ as the first visit to $L$, then recovers $v$, the original reversed part and $d=u_\tau$. The maximum of $u$ is $h_1\geq u_\tau=d$. The terminal position has gained $L+d$ and the maximum of the transformed path is at most $L+\max_j x_j+d=L+H(x)$. Its minimum is zero. ◻

## A bound for missing cut times

For a path $s=(s_0,\ldots,s_n)$ with $s_0=0$, let $C_n(s)$ be the set of times $0\leq k<n$ for which

$$
\max_{i\leq k}s_i=s_k<\min_{j>k}s_j.
$$

We call these times right cuts. At a right cut $k$, the step at $k+1$ is a right step. The levels of all right cuts are distinct because every later position lies above the level at an earlier cut.

For a fixed word $w$ of length $n$, denote the joint mass of its observation and the path by $W_w(s)$. A compatible path has mass

$$
W_w(s)=\mathbb P(S_{0:n}=s)\,2^{-R(s)},
   \qquad R(s)=|\{s_1,\ldots,s_n\}|,
$$

and an incompatible path has mass zero.

**Lemma 3.** Fix $4/5<p<1$ and $0\leq\varepsilon<1$, and put $\rho=2\sqrt{(1-p)/p}$. For each $0\leq k<n$, a path $s$ can be sent to a path $s'$ with a right cut at $k$. The map is injective given two strictly decreasing lists of positive integers and the old step at $k+1$. If $L$ is the sum of the two lists, then

$$
W_w(s)\leq M\rho^L W_w(s'),\qquad
  |C_n(s')\setminus C_n(s)|\leq 3(L+1),
$$

where $M=8\max\{(1-\varepsilon)p,(1-\varepsilon)(1-p),\varepsilon\}/[(1-\varepsilon)p]$.

*Proof.* Take the reverse prefix $x_j=s_k-s_{k-j}$ for $0\leq j\leq k$ and the forward suffix $y_j=s_{k+1+j}-s_{k+1}$ for $0\leq j\leq n-k-1$. Write $-d_x,-d_y$ for their minima and $L_x,L_y$ for the sums of their lists in Lemma 2. Use the unfolded halves and a right step between them:

$$
s'_i =
  \begin{cases}
  \mathcal U(x)_k-\mathcal U(x)_{k-i}, & i\leq k,\\
  \mathcal U(x)_k+1+\mathcal U(y)_{i-k-1}, & i\geq k+1.
  \end{cases}
$$

Their ranges are disjoint, and the transformation preserves compatibility within each half. The formulas give both unfolded paths from $s'$ for fixed $k$. Inverting with their lists and reinstating the step at $k+1$ recovers $s$.

Let $D=d_x+d_y$ and $L=L_x+L_y$. Apart from the intervening step, the number of right steps has increased by $(L+D)/2$ and the number of left steps has decreased by the same amount. This follows from the displacement gains and preservation of the numbers of holds. The sign and time reversals in the definition of $x$ leave the count of steps of each type in the prefix unchanged. Thus for an input of positive mass, the ratio of walk probabilities is bounded by

$$
(M/8)\big[(1-p)/p\big]^{(L+D)/2}.
$$

Each half's range cardinality, counting time zero if present, increases by at most its unfolded span sum. The two original ranges have intersection of cardinality at most $D+2$ because their common sites lie between $s_{k+1}-d_y$ and $s_k+d_x$, and $|s_{k+1}-s_k|\leq 1$. The two output ranges are disjoint. Excluding the initial site from the range count when it is visited only at time zero changes the upper bound on the range increase by at most one. Hence $R(s')-R(s)\leq L+D+3$, and multiplying the walk ratio by the scenery ratio proves the first inequality since $\rho^{L+D}\leq\rho^L$.

For the cut count, let $a$ be the last time of the maximum of the prefix through $k$, and $b$ the first time of the minimum of the suffix from $k+1$. These are the times corresponding to the first minima in the two applications of Lemma 2. With an empty list the corresponding time is $a=k$ or $b=k+1$. The positions through $a$ are unchanged. The positions from $b$ onward are translated by a common amount. All the output positions on $[a,k]$ are in $[s_a,s_a+L_x]$, and those on $[k+1,b]$ are in $[s_a+L_x+1,s_a+L+1]$, with $s'_b=s_a+L+1$.

In the original path, the positions on $[a,k]$ lie between $s_a-L_x$ and $s_a$, and those on $[k+1,b]$ between $s_b$ and $s_b+L_y$. Indeed, each segment before a first minimum has width at most the sum of its spans by Lemma 2's construction. With $\delta=s_{k+1}-s_k$, we have $s_a-s_b=D-\delta\leq L+1$.

An output cut before $a$ is also an input cut if its level is strictly below $\min(s_a-L_x,s_b)$, since all input sites from $a$ onward are at least that minimum. Its level is strictly below $s_a$ in any case. Therefore there are at most $L+1$ new cuts before $a$, using distinctness of levels. On $[a,b-1]$ each output cut has level in $[s_a,s_a+L]$, since it precedes the visit to $s'_b$. Finally, for an output cut at or after $b$, the input and output comparisons among positions from $b$ onward agree by translation. The cut is already an input cut if its input level is at least $\max(s_a,s_b+L_y)$, since all earlier input sites before $b$ are at most that maximum. The input levels from $b$ onward are at least $s_b$ and are distinct at the output cuts. This gives at most $L+1$ new cuts at or after $b$, completing the proof. ◻

**Theorem 4.** For $4/5<p<1$ and $0\leq\varepsilon<1$ there is $\kappa>0$ such that, for each $n\geq1$, each word $w$ of length $n$, and each $A\subseteq\{0,\ldots,n-1\}$,

$$
\mathbb P(C_n(S)\cap A=\varnothing\mid Y_{1:n}=w)\leq e^{-\kappa |A|}.
$$

*Proof.* Let $N_A=|C_n(S)\cap A|$ and $F(u)=\mathbb E[e^{-uN_A}\mid Y_{1:n}=w]$. Choose $\theta>0$ with $r=\rho e^{3\theta}<1$, and set

$$
K=3M e^{3\theta}\prod_{j\geq 1}(1+r^j)^2<\infty.
$$

Convergence follows from $\log(1+r^j)\leq r^j$. For $0\leq u\leq\theta$, sum the map in Lemma 3 over all inputs and all $k\in A$ with weight $W_w(s)e^{-u N_A(s)}$. For fixed $k$ and fixed output $s'$, the input weight is at most

$$
M e^{3u} (\rho e^{3u})^L W_w(s')e^{-uN_A(s')}.
$$

There is at most one input for each pair of span lists and old step. A decreasing list is determined by its set of positive parts, so the sum of $r^L$ over both lists is $\prod_{j\geq 1}(1+r^j)^2$. The old step has three possible values. Thus all inputs for a fixed $k,s'$ contribute at most $K W_w(s')e^{-uN_A(s')}$, and they require $k\in C_n(s')$. Summing over the outputs and dividing by the probability of the cylinder gives

$$
|A| F(u)\leq K\mathbb E[N_A e^{-uN_A}\mid Y_{1:n}=w]=-K F'(u).
$$

Integrating from $0$ to $\theta$, with $F(0)=1$, gives $F(\theta)\leq e^{-\theta |A|/K}$. Since $e^{-\theta N_A}=1$ on $N_A=0$, the desired bound holds with $\kappa=\theta/K$. ◻

## Comparing cylinders

Fix $n$, two words $w,w'$ of length $n$ agreeing through time $m$, and $p<1$. Write $\mu,\nu$ for the conditional laws given the respective words. Among $0,\ldots,m-1$, take the times $k$ with $\mu(k\in C_n)\geq \nu(k\in C_n)$. If this set has fewer than $m/2$ elements, exchange the two laws and take the times with the opposite weak inequality. Call the resulting set $A$.

At any $k\in A$, the conditional law of the prefix path and its observed colors, including $Y_0$, given a right cut at $k$ and the word, depends only on the symbols through $k$. To see this, the cut requires the prefix to end at its maximum and the relative suffix path to stay strictly positive. For every such pair of paths the two observed spatial ranges are disjoint, including the site of $Y_0$ in the prefix. Independence of the increments, independence of the colors and translation invariance give a factorization of the joint mass with a suffix factor depending only on the suffix word. This factor cancels in computing the conditional law of the prefix. All these cut-conditioning events have positive probability from the all-right path.

On the event of a right cut at $k$, a time $j<k$ is a right cut for the full path if and only if it is one for the path through $k$. Indeed, a cut at $j$ in the truncated path has level strictly below $S_k$, and the rest of the full path lies above $S_k$. Thus the extra condition that $k$ is the first cut in $A$, when restricted to a cut at $k$, depends only on the prefix path. The factorization shows that, for each $i\in\{0,1\}$ and $k\in A$,

$$
\mu(Y_0=i,\ k=\min(C_n\cap A))
  \ \geq\ \nu(Y_0=i,\ k=\min(C_n\cap A)).
$$

Both sides are the same prefix factor times the corresponding probability of a cut at $k$.

Let $b_\mu,b_\nu$ be the probabilities of no cut in $A$ under the two laws. On summing the inequalities over $k$ and both colors, $b_\mu\leq b_\nu$. On the event of a cut in $A$, the mass difference for $Y_0=1$ is between $0$ and $b_\nu-b_\mu$. On the event of no cut it is between $-b_\nu$ and $b_\mu$. Hence the absolute total difference is at most $b_\nu\leq e^{-\kappa m/2}$ by Theorem 4.

For $p=1$, a first step to the right leaves the initial site forever, so its independent color has conditional mean $1/2$. A hold at the first step gives $Y_0=Y_1$. The law of the future word given the first-step type is the same in both cases by spatial translation invariance. Consequently $g_n(w)=\varepsilon w_1+(1-\varepsilon)/2$, which proves the bound for any $c>0$.

The bound rules out bad configurations in the sense of Definition 1.1 of Blachère, den Hollander and Steif (2011). It also gives a continuous version directly. For any record $\eta$, the value on its first $m$ symbols is a conditional average over all extensions of a fixed length $n\geq m$, so it differs from $g_n(\eta_{1:n})$ by at most $e^{-cm}$. Thus the cylinder functions converge uniformly to a continuous limit, which is a version of the conditional probability by convergence of conditional expectations along the increasing sequence of cylinder sigma-fields. This proves Theorem 1.

## Verification

Theorem 1 covers the exact parameter range of Conjecture 1.4 of Blachère, den Hollander and Steif (2011). The endpoint $p=4/5$ and the question below it for positive holding probability remain outside its scope. The proof is analytic. A Python 3.14.4 diagnostic checks the unfolding on every path of up to nine steps, including holds. It tests inverse recovery and the ingredients of the mass and cut-count comparisons at all 250,959 path-edge pairs. A direct enumeration of paths and colors checks the prefix factorization and 5,208 word-pair comparisons across four step laws through length six. These finite checks are supplementary to the proof. Replay with

`nice -n 10 python3 -I -B code/check_stage2.py`

from the root of the extracted replay archive. The diagnostic script's SHA-256 is

`85cf71c1967fa69928b8640e5028c9f4ec38244d1be4e60bca84a63cd00bdb7d`.

Written analytic proof with independent AI review and supplementary exact finite checks. Human expert review and Lean formalization remain pending.

OpenAI Codex (GPT-6, December 2026) derived the proof, implemented the finite diagnostics and prepared the exposition. Gemini 4 Neon independently reviewed the argument and ran separate diagnostics. The author takes responsibility for the content as published. [PDF and figure](blachere-hollander-steif-scenery.pdf). Text and PDF are licensed under CC BY 4.0 and code under Apache-2.0.

## References

- Sébastien Blachère, Frank den Hollander and Jeffrey E. Steif. “A crossover for the bad configurations of random walk in random scenery.” *Annals of Probability* 39 (2011), 2018–2041. [Journal article](https://doi.org/10.1214/11-AOP664)
- Hugo Duminil-Copin, Shirshendu Ganguly, Alan Hammond and Ioan Manolescu. “Bounding the number of self-avoiding walks: Hammersley–Welsh with polygon insertion.” *Annals of Probability* 48 (2020), 1644–1692. [Journal article](https://doi.org/10.1214/19-AOP1400)
- John M. Hammersley and Dominic J. A. Welsh. “Further results on the rate of convergence to the connective constant of the hypercubical lattice.” *Quarterly Journal of Mathematics* 13 (1962), 108–110. [Journal article](https://doi.org/10.1093/qmath/13.1.108)
- Jeffrey E. Steif. “Some results and open questions concerning Gibbs states, quasilocality and bilateral determinism.” *Oberwolfach Reports* 17 (2020), 632–633, in the workshop *One-sided and Two-sided Stochastic Descriptions*. [Report, Question B](https://ems.press/content/serial-article-files/46847#page=32)
