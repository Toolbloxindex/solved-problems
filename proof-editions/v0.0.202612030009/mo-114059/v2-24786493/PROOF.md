# An absolutely continuous invariant measure for expanding symmetric interval maps with convex branches

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/114059) (2012).

**Theorem.** Let $f:[0,1]\to[0,1]$ be continuous, symmetric under $x\mapsto1-x$, and strictly increasing from $0$ to $1$ on $[0,1/2]$. On each half-interval, suppose $f$ is convex and affine on some subinterval of positive length. Suppose also that the right derivative at zero exists and is $d>1$. Then $f$ preserves a probability measure absolutely continuous with respect to Lebesgue measure on $[0,1]$.

## Proof

### Inverse branches

Convexity and the derivative at zero give $f(v)-f(u)\ge d(v-u)$ for $0\le u\le v\le 1/2$. The inverse on that half is an increasing concave map $g:[0,1]\to[0,1/2]$. Both $g$ and the other inverse branch $h=1-g$ are Lipschitz with constant $q=1/d<1$.

For a nondecreasing function $F$ with $F(0)=0$ and $F(1)=1$, define

$$
TF(x)=F(g(x))-F(0)+F(1)-F(h(x)).
$$

This is again nondecreasing with the same endpoint values. If $B$ is a monotone branch, set $P_BF(x)=|F(B(x))-F(B(0))|$. Thus $TF=P_gF+P_hF$. Iteration gives a sum of $P_BF$ over the words of length $n$ in the two inverse branches. Their image intervals partition $[0,1]$ up to endpoints, since each step splits the image of its parent into two adjacent intervals.

### Controlling the slopes of the iterates

For $u<v$, write $s_F(u,v)=(F(v)-F(u))/(v-u)$. Say an increasing function $V$ controls the oscillation of those slopes if, for any two secants within $[a,b]\subseteq[0,1]$, the absolute difference of their slopes is at most $V(b)-V(a)$. For a concave function, its secant slopes on any subinterval lie between the one-sided slopes at its endpoints. A nondecreasing control is the negative of the right derivative on $[0,1)$, extended at one by the negative left derivative. Its total increment is at most $q$. The absolute slopes of $h$ are those of $g$ and have the same control.

For a composition $B$ of $n$ branches, the absolute secant slopes are at most $q^n$, and a control for their oscillation has total increment at most $nq^n$. In fact, for bounds $p,q$ and control increments $A,C$ for two maps, the absolute secant slopes of the composite are products of the slopes on the corresponding subintervals. The difference of two products is bounded by $q$ times the oscillation of the outer slopes plus $p$ times that of the inner slopes. Pulling back the first control by the monotone inner map and adding the second gives increment at most $qA+pC$. Induction from the one-branch bounds proves the claim.

Now suppose $V$ controls $F$. For a branch $B$ with image $[l,r]$, absolute slope bound $p$ and control increment $A$, a slope of $P_BF$ is the product of the absolute slope of $B$ and a slope of $F$ in $[l,r]$. The latter is at most $s_F(l,r)+V(r)-V(l)$. Applying the same product estimate shows that $P_BF$ has a control of total increment at most

$$
(p+A)(V(r)-V(l)) + \frac{A}{r-l}(F(r)-F(l)).
$$

For $T^nF$, add these controls over the finitely many branch words. The increments of $V$ and $F$ telescope over their partition. Since $F(1)-F(0)=1$, this gives a control of total increment at most

$$
(n+1)q^n(V(1)-V(0))+C_n,
$$

with $C_n$ depending only on the inverse branches and $n$.

Take $N$ with $a=(N+1)q^N<1$. Starting from $F_0(x)=x$, whose slope control has increment zero, each block of $N$ iterations increases the upper bound according to $M\mapsto aM+C_N$. The bound stays uniform if it is chosen to cover the first $N$ iterates and $C_N/(1-a)$. Since every iterate has full-interval slope $1$, uniform slope oscillation gives a common Lipschitz bound for $T^nF_0$.

### A fixed distribution function

The Cesàro averages $A_n=n^{-1}\sum_{j=0}^{n-1}T^jF_0$ share that Lipschitz bound and lie between zero and one. They have a uniformly convergent subsequence by compactness, with limit $F$. The identity $TA_n-A_n=(T^nF_0-F_0)/n$ gives $TF=F$ by passage to the limit. The limit still has endpoint values zero and one and is nondecreasing and Lipschitz.

Extend $F$ constantly outside $[0,1]$ and let $\mu$ be its Stieltjes measure. The Lipschitz bound gives $\mu((a,b])\le K(b-a)$, hence absolute continuity and the absence of atoms. For every $x\in[0,1]$, the preimage of $[0,x]$ is $[0,g(x)]\cup[h(x),1]$. At $x=1$ the two intervals meet only at an atomless point. The fixed-point identity gives $\mu(f^{-1}([0,x]))=F(x)=\mu([0,x])$. These intervals determine the probability measure, so $f$ preserves $\mu$.

## Lean statements

- `OMA.S_mo_114059.main` states the precise convexity, expansion and symmetry hypotheses and the invariant-measure conclusion. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-114059/statement.lean).
- `OMA.solution` constructs the probability measure by a fixed distribution function. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-114059/proof.lean).
