# Order-statistic and observation-match probabilities at every valid rank and time on finite paths of finite-state Markov chains with any initial distribution and time-homogeneous stochastic transitions

## Source and exact scope

Abhishek Halder’s MathOverflow problem asks for the probability that the $j$th order statistic equals a given state and the probability that the observation at time $t$ equals that order statistic. The first question lists both $i$ and $j$ in $1,\ldots,m$. The index $i$ labels a state, and the sorted sample defines ranks $j$ from $1$ to $n$. [MathOverflow problem](https://mathoverflow.net/questions/228385)

An October 2016 comment cites earlier work giving the law of the maximum, including Baxter’s result for discrete time. An April 2017 answer discusses a Markov renewal approach to the probability of matching the maximum. [2016 comment](https://mathoverflow.net/questions/228385#comment623042_228385) · [2017 answer](https://mathoverflow.net/a/268192)

The theorem below is the statement from LeftToSolve's open-math-agents repository (commit dd3cf696f673c65efade2c38da5d4525817537ea). For a finite sample from a discrete-time, finite-state chain, the initial distribution of the first observation and a time-homogeneous stochastic transition matrix determine a probability law on paths. Finite recurrences give both requested probabilities at every valid rank and observation time. Sorting keeps repeated observations, and any observation with the same value as the order statistic counts as a match. Adding one to the zero-based state, rank and time labels gives the problem’s one-based indexing.

Write $S_m=\{0,\ldots,m-1\}$ and $I_n=\{0,\ldots,n-1\}$, with the corresponding set empty when its size is zero. A path $w\colon I_n\to S_m$ of positive length has head $w(0)$ and tail $v$ given by $v(s)=w(s+1)$. Write $P_x(y)=P(x,y)$. Define the path weight $W_{P,p}(w)$ to be $1$ for the empty path and $p(x)W_{P,P_x}(v)$ for a path with head $x$ and tail $v$. For an event $E$, let $\Pr_{p,P}(E)=\sum_{w\in E}W_{P,p}(w)$. Write $K_j(w)$ for the value at zero-based rank $j$ after sorting the observations in ascending order.

Let $B\colon I_n\times S_m\to\{0,1\}$ specify the allowed observations at each time, so $w$ satisfies $B$ if $B(s,w(s))=1$ for every $s$. For $C\subseteq S_m$ and $r\in\mathbb N$, the recurrence $T_{P,C}(n,p,B,r)$ starts with
$$
T_{P,C}(0,p,B,r)=\mathbf 1_{\{r=0\}}.
$$
For a mask $B$ on $I_{n+1}$, put $B^+(s,y)=B(s+1,y)$ and set
$$
T_{P,C}(n+1,p,B,r)
=\sum_{x\in S_m:\, B(0,x)=1}
p(x)T_{P,C}\bigl(n,P_x,B^+,\max(0,r-\mathbf 1_C(x))\bigr),
$$
where $\mathbf 1_C(x)$ is $1$ if $x\in C$ and $0$ otherwise. For $i\in S_m$ let $C_{\le i}=\{x\in S_m\mid x\le i\}$ and $C_{<i}=\{x\in S_m\mid x<i\}$. Define
$$
D_{p,P}(B,j,i)=T_{P,C_{\le i}}(n,p,B,j+1)-T_{P,C_{<i}}(n,p,B,j+1).
$$
Write $B_{\mathrm{all}}$ for the mask allowing every observation and $B_{t,i}$ for the mask allowing $(s,x)$ exactly when $s\ne t$ or $x=i$.

**Theorem.** For all $m,n\in\mathbb N$, let $p\colon S_m\to\mathbb R$ and $P\colon S_m\times S_m\to\mathbb R$ satisfy $p(x)\ge 0$ for every $x$, $\sum_{x\in S_m}p(x)=1$, $P(x,y)\ge 0$ for every $x,y$, and $\sum_{y\in S_m}P(x,y)=1$ for every $x$. For every rank $j\in I_n$ and observation time $t\in I_n$, the path weights satisfy $W_{P,p}(w)\ge 0$ for every $w\colon I_n\to S_m$ and $\sum_w W_{P,p}(w)=1$. The order statistic has probability mass
$$
\Pr_{p,P}\bigl(K_j(w)=i\bigr)=D_{p,P}(B_{\mathrm{all}},j,i)
$$
at each $i\in S_m$. The probability of a value match at time $t$ is
$$
\Pr_{p,P}\bigl(w(t)=K_j(w)\bigr)=\sum_{i\in S_m}D_{p,P}(B_{t,i},j,i).
$$

## Proof

### The path weights

Every path of length $n+1$ corresponds to a unique pair of its head $x\in S_m$ and its length-$n$ tail $v$. Conversely, prepending $x$ to $v$ recovers the path. This bijection turns a sum over paths into a sum over $x$ followed by a sum over $v$.

Nonnegativity and normalization follow by induction on the length, allowing the initial vector in each induction to vary. At length zero the only path is the empty path, of weight $1$. For a path with head $x$, the factor $p(x)$ is nonnegative by hypothesis and the tail weight is nonnegative by induction because every entry of $P_x$ is nonnegative. For normalization, each $P_x$ has sum $1$ by hypothesis, so the sum of its tail weights is $1$ by induction. Summing by heads and tails gives
$$
\sum_{x\in S_m}p(x)\sum_{v\colon I_n\to S_m}W_{P,P_x}(v)
=\sum_{x\in S_m}p(x)=1.
$$
For $n\ge 1$, expanding the weight recursion gives
$$
W_{P,p}(w)=p(w(0))\prod_{\substack{s\in I_n\\s+1<n}}P(w(s),w(s+1)).
$$
The initial law and the Markov transition rule give exactly this product as the probability of observing the path $w$.

### What the recurrence counts

Let $N_C(w)=\sum_{s\in I_n}\mathbf 1_C(w(s))$. For every $C$, every mask $B$ and every $r\in\mathbb N$, $T_{P,C}(n,p,B,r)$ equals the sum of the weights of paths that satisfy $B$ and have $N_C(w)\ge r$. We prove this by induction on $n$, allowing $p$, $B$ and $r$ to vary. The empty path satisfies the empty mask and has zero visits, giving weight $1$ when $r=0$ and zero otherwise.

For length $n+1$, split each path into its head $x$ and tail $v$. The mask condition holds exactly when $B(0,x)=1$ and the tail satisfies $B^+$. Also $N_C(w)=\mathbf 1_C(x)+N_C(v)$. Since $N_C(v)\ge 0$, the required number of tail visits is $\max(0,r-\mathbf 1_C(x))$. If the mask permits the head, summing over the eligible tails gives the recurrence for that tail by induction, multiplied by $p(x)$ from the weight of the head. If the mask excludes the head, all paths with that head contribute zero. Summing these contributions proves the claim.

### From visits to an order statistic

For a downward-closed set $C\subseteq S_m$, membership of $K_j(w)$ in $C$ is equivalent to $N_C(w)\ge j+1$. Sorting permutes the observation indices, so the number of entries in $C$ is unchanged, including multiplicities. In the sorted list, membership in $C$ is downward-closed in the rank. If rank $j$ belongs to this set of ranks, ranks $0,\ldots,j$ all belong, giving at least $j+1$ entries. If rank $j$ is absent, any rank at least $j$ is absent, leaving at most $j$ entries. These counts use the sizes of the initial rank intervals up to and strictly below $j$.

The sets $C_{\le i}$ and $C_{<i}$ are downward-closed by transitivity of order. Thus the two terms in $D_{p,P}(B,j,i)$ sum the weights of paths satisfying $B$ with $K_j(w)\le i$ and $K_j(w)<i$, respectively. Subtract the contributions path by path. A path failing $B$ contributes zero to both sums. For a path satisfying $B$, its weight cancels if $K_j(w)<i$, survives once if $K_j(w)=i$, and is absent from both sums if $K_j(w)>i$. Hence
$$
D_{p,P}(B,j,i)=\Pr_{p,P}\bigl(w\text{ satisfies }B,\ K_j(w)=i\bigr),
$$
where the comma denotes intersection of the events.

### The two probabilities

Every path satisfies $B_{\mathrm{all}}$, so the preceding identity gives the order statistic mass at $i$. For $B_{t,i}$ the condition at $t$ is exactly $w(t)=i$, and every other time is unrestricted. In the sum over $i$, a fixed path can therefore contribute only at $i=w(t)$, where its weight is counted exactly when $K_j(w)=w(t)$. Interchanging the two finite sums gives the claimed match probability.

In both formulas, evaluating a threshold term starts with $r=j+1$. Each recursive step sums over permitted states, decreases the path length by one and keeps the remaining visit count between $0$ and $j+1$. The zero-length rule terminates the calculation, so the two probabilities are given by finite arithmetic in the entries of $p$ and $P$.

## Lean statements

- `OMA.S_mo_228385.main` states the nonnegativity and normalization of the path weights and the two probability identities. In the same namespace, `weight` gives the recursive path weight, `visits` counts observations in a state set, and `pathProb` sums weights over an event. The definitions `threshold`, `kth`, `rankMass` and `atState` are $T_{P,C}$, $K_j$, $D_{p,P}$ and $B_{t,i}$, respectively. [Lean statement](statement.lean)
- The private lemmas `sum_cons_paths`, `weight_nonnegative` and `sum_weight_eq_one` split the path sum by heads and tails and establish the two weight properties. The lemma `threshold_is_pathProb` identifies the recurrence with the masked visit event. [Lean proof](proof.lean)
- The private lemmas `rankCutoff` and `visits_rankCutoff` give the initial interval count and its application after sorting. The lemma `rankMass_is_pathProb` identifies the threshold difference with the masked order statistic event, and `atState_iff` identifies the mask with equality at the marked time. The declaration `OMA.solution` proves the type of `OMA.S_mo_228385.main` using these lemmas. [Lean proof](proof.lean)
