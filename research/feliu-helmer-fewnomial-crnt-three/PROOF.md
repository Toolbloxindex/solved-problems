# At most three positive steady states in fully open mass-action networks with one reversible reaction

A fully open network with one reversible mass-action reaction has at most three positive steady states in any dimension, and the bound is sharp.

## Result

For every pair of nonnegative integer stoichiometric vectors and every positive choice of reaction, inflow, and outflow rates, the network has at most three distinct positive steady states. The bound includes degenerate steady states. The network $2X\rightleftharpoons3X$ with the flow pair $0\rightleftharpoons X$ attains the bound.

## Source and scope

Elisenda Feliu and Martin Helmer posed this exact bound as Conjecture 4.1. They reduced the equations to one flux variable, proved a sharp bound of three for the coordinatewise ordered case, and gave a degree-dependent bound in the mixed-sign case. The proof covers both flux orientations and all nonnegative integer stoichiometries. [Original paper, Conjecture 4.1](https://arxiv.org/pdf/1807.02991v2#page=19)

## Proof

Write $d_i=b_i-a_i$, let $k_+,k_->0$ denote the forward and reverse rate constants, and let $p_i,q_i>0$ denote the inflow and outflow constants. With $x^a=\prod_i x_i^{a_i}$, the equations are

$$\dot x_i=d_i(k_+x^a-k_-x^b)+p_i-q_i x_i.$$

If $d=0$, the unique steady state is $x_i=p_i/q_i$. Otherwise put $r_i=p_i/q_i$, $s_i=d_i/q_i$, and $x_i(t)=r_i+s_i t$. Define $I=\{t\in\mathbb R:x_i(t)>0\text{ for every }i\}$, an open interval containing zero. At a positive steady state, $t=k_+x^a-k_-x^b$ and $x=x(t)$. Conversely, if $t\in I$ satisfies

$$t=A(t)(1-w(t)),\qquad A(t)=k_+x(t)^a,\qquad w(t)=\frac{k_-}{k_+}\prod_i x_i(t)^{d_i},$$

then $x(t)$ is a positive steady state with flux $t$. This correspondence is a bijection. In Feliu and Helmer’s notation, the variable in Eq. (38) is $t/k_+$ and their $\alpha$ is $k_-/k_+$. [Feliu and Helmer, Eq. (38)](https://arxiv.org/pdf/1807.02991v2#page=20) Species with $d_i=0$ contribute constant factors throughout.

Since $A,w>0$ on $I$ and

$$\frac{w'(t)}{w(t)}=\sum_i\frac{d_i^2}{q_i x_i(t)}>0,$$

$w$ is strictly increasing on $I$. If $w(0)=1$, the right side of the flux equation is positive for $t<0$ and negative for $t>0$, so $t=0$ is its unique root. If $w(0)>1$, exchange $a,b$ and $k_+,k_-$, which replaces $t$ by $-t$ and makes the new ratio at zero less than one. We may therefore assume $w(0)<1$. For $t\le0$ the right side is now positive. For $t>0$ with $w(t)\ge1$ it is nonpositive. All roots thus lie in the open interval $J=I\cap\{t>0:w(t)<1\}$. This set is an interval by monotonicity of $w$.

On $J$ the root equation is $H(t)=0$, where $H(t)=\log(A(t)(1-w(t))/t)$. Its scaled derivative is

$$tH'(t)=U(t)-1-V(t),\qquad U(t)=\sum_i\frac{a_i s_i t}{x_i(t)},\qquad V(t)=\frac{t w'(t)}{1-w(t)}.$$

Differentiating $t s_i/x_i(t)$ twice gives

$$U''(t)=-2\sum_i\frac{a_i r_i s_i^2}{x_i(t)^3}\le0.$$

Write $w$ as the product of its positive constant and the factors $x_i^{d_i}$. For $d_i>0$, $s_i>0$ and $x_i^{d_i}$ is a positive integer power of an increasing affine function. Its first three derivatives are nonnegative, with a derivative identically zero when its order exceeds the degree. For $d_i<0$, $s_i<0$ and $x_i^{d_i}$ is a reciprocal power of a decreasing positive affine function. Its first three derivatives are positive. Constant factors have zero derivatives. The product rule gives $w',w'',w'''\ge0$. If $h=w'/(1-w)$, then

$$h'=\frac{w''}{1-w}+\frac{(w')^2}{(1-w)^2}>0,\qquad h''=\frac{w'''}{1-w}+\frac{3w'w''}{(1-w)^2}+\frac{2(w')^3}{(1-w)^3}\ge0.$$

The strict inequality follows from $w'>0$. Thus $V''=2h'+t h''>0$ on $J$. We conclude that $(tH')''<0$ on $J$. A strictly concave function has at most two distinct zeros, since its value strictly between two zero endpoints is positive. As $t>0$, $H'$ also has at most two distinct zeros. Four distinct zeros of $H$ would give three distinct zeros of $H'$ by Rolle's theorem. This proves the upper bound without any nondegeneracy assumption.

To attain the bound, take $2X\rightleftharpoons3X$ with forward, reverse, inflow and outflow rates $6,1,6,11$, respectively. Then

$$\dot x=6x^2-x^3+6-11x=-(x-1)(x-2)(x-3).$$

The three steady states $1,2,3$ are positive and simple. This completes the proof.

## Verification

The bound follows from a written proof with independent AI mathematical review and exact rational example checks. Human specialist review and Lean kernel verification are pending. The theorem is proved by calculus. The supporting examples can be reproduced from the [exact arithmetic replay](REPLAY.md).

## References

- Elisenda Feliu and Martin Helmer, *Multistationarity and Bistability for Fewnomial Chemical Reaction Networks*, Bulletin of Mathematical Biology **81** (2019), 1089–1121, §4. [Conjecture 4.1](https://arxiv.org/pdf/1807.02991v2#page=19) · [Journal article](https://doi.org/10.1007/s11538-018-00555-z)
- Badal Joshi, *Complete characterization by multistationarity of fully open networks with one non-flow reaction*, Applied Mathematics and Computation **219** (2013), 6931–6945. [Theorem 4.1(2)](https://arxiv.org/pdf/1207.6018v3#page=11)

## Credits and license

Feliu and Helmer posed the conjecture and gave the flux reduction. OpenAI Codex (GPT-6, 9 December 2026) developed and drafted the proof and wrote the example checker. Gemini 4 Neon independently reviewed the argument and ran separate rational checks. OpenAI Codex (GPT-6) prepared the paper and website edition. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache-2.0](LICENSE-APACHE-2.0.txt).
