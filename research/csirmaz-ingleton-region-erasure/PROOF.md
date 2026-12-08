# Stabilization strictly enlarges the Ingleton region of a fair bit

## Introduction

László Csirmaz and Előd P. Csirmaz introduced the Ingleton region of a fixed pair of random variables and its stabilization under independent copies. Their Claim 8 determines the stabilized lower envelope for the symmetric erasure law at $p=1/2$. They ask in Conjecture 3 whether stabilization strictly enlarges the ordinary region for this law. Their Conjecture 2 asks for the exact ordinary lower envelope. [Claim 8 and Conjecture 2](https://arxiv.org/pdf/2612.04559v2#page=24) · [Conjecture 3](https://arxiv.org/pdf/2612.04559v2#page=25)

Write $A$ for a fair bit and $B=1-A$. The ordinary region $W_{1/2}$ is the closure in $\mathbb R^3$ of

$$
(x,y,z)=(I(A;B\mid C),I(A;B\mid D),I(C;D))
       =(H(A\mid C),H(A\mid D),I(C;D))
$$

over finite auxiliary variables $C,D$ jointly distributed with $A$. Its stabilization $W_{1/2}^*$ is the closure of the union over $n\ge1$ of the regions for $(A^n,B^n)$ scaled by $1/n$, where the $n$ copies are independent. Entropies and relative entropies use base two, and $\ln$ is the natural logarithm.

**Theorem 1.** Every $(x,y,z)\in W_{1/2}$ satisfies

$$
(1-x)^2(1-y)^2\le 4\ln(2)\,(x+y+2z-1).
$$

In particular, $z\ge 1/(128\ln 2)$ at $x=y=1/2$. The point $(1/2,1/2,0)$ belongs to $W_{1/2}^*$, and $W_{1/2}\subsetneq W_{1/2}^*$.

The qualitative binary case of the independence implication underlying the proof appears in Simpson’s analysis of pooled contingency tables. The quantitative bound below handles all finite auxiliary alphabets and remains valid in the closure. [Simpson, §11](https://doi.org/10.1111/j.2517-6161.1951.tb00088.x)

The proof compares the joint law of $C,D$, the product of their marginals, and the mixture of their conditionally independent laws given $A$. The distance between the last two laws factors into two distances between conditional marginals. Each factor controls how much information its auxiliary carries about $A$.

## Proof of Theorem 1

For distributions on a common finite set define $\operatorname{TV}(P,Q)=\tfrac12\sum_i|P_i-Q_i|$. Pinsker's inequality gives

$$
\operatorname{TV}(P,Q)\le \sqrt{\tfrac12\ln(2)\,D_2(P\Vert Q)}.
$$

For completeness, sum first over the event $E=\{i:P_i\ge Q_i\}$ and its complement. Convexity of $u\ln u$, applied on each of the two parts with weights proportional to $Q_i$, bounds $\ln(2)D_2(P\Vert Q)$ below by the natural-log binary relative entropy at $p=P(E)$ and $q=Q(E)$. For $0<q<1$, this function of $p$ has value and first derivative zero at $p=q$, and second derivative $1/p+1/(1-p)\ge 4$ for $0<p<1$. It is therefore at least $2(p-q)^2$. Continuity gives the inequality for $p=0,1$. For $q=0,1$, the binary relative entropy is either zero when $p=q$ or infinite. Now $p-q=\operatorname{TV}(P,Q)$, giving Pinsker's inequality.

Let $P=P_{CD}$ and $S=P_C\otimes P_D$. For $i=0,1$ put $P_i=P_{CD\mid A=i}$, $u_i=P_{C\mid A=i}$ and $v_i=P_{D\mid A=i}$. With $Q=\tfrac12(u_0\otimes v_0+u_1\otimes v_1)$, fairness gives

$$
Q-S=\tfrac14(u_0-u_1)\otimes(v_0-v_1).
$$

For $\delta_C=\operatorname{TV}(u_0,u_1)$ and $\delta_D=\operatorname{TV}(v_0,v_1)$, summing absolute values yields $\operatorname{TV}(Q,S)=\delta_C\delta_D/2$.

For a value $c$ of positive probability, put $s_c=\Pr(A=1\mid C=c)$. The binary entropy function $h$ is concave, with $h(0)=h(1)=0$ and $h(1/2)=1$. Its two chords give $1-h(s_c)\le |2s_c-1|$. Bayes’ rule then gives

$$
1-x=\sum_c P_C(c)(1-h(s_c))
    \le \sum_c P_C(c)|2s_c-1|=\delta_C.
$$

The same argument gives $1-y\le\delta_D$. Both left sides are nonnegative.

Set $t=I(C;D\mid A)=\tfrac12\sum_{i=0}^1 D_2(P_i\Vert u_i\otimes v_i)$. Convexity of the absolute value bounds $\operatorname{TV}(P,Q)$ by the average of $\operatorname{TV}(P_i,u_i\otimes v_i)$. By Pinsker's inequality and concavity of the square root this average is at most $\sqrt{\ln(2)t/2}$. Pinsker's inequality also gives $\operatorname{TV}(P,S)\le\sqrt{\ln(2)z/2}$ because $z=D_2(P\Vert S)$. The triangle inequality now yields

$$
(1-x)(1-y)\le \delta_C\delta_D
   \le \sqrt{2\ln 2}\,(\sqrt z+\sqrt t).
$$

The entropy chain rule gives $z-t=I(A;C)+I(A;D)-I(A;C,D)=1-x-y+H(A\mid C,D)$. Therefore $z+t\le x+y+2z-1$. Squaring and using $(\sqrt z+\sqrt t)^2\le 2(z+t)$ gives Theorem 1’s inequality for every finite joint law. Both sides are continuous functions of $(x,y,z)$, so it holds on the closure. At $x=y=1/2$, the left side is $1/16$ and the right side is $8\ln(2)z$.

For the stabilized point, take two independent copies and use $C=A_1$, $D=A_2$. Then $I(A^2;B^2\mid C)=H(A^2\mid C)=1$ bit, and the same holds for $D$. Also $I(C;D)=0$. Division by two gives $(1/2,1/2,0)$. The inclusion $W_{1/2}\subseteq W_{1/2}^*$ follows from the term $n=1$. The excluded midpoint makes the inclusion strict. $\square$

## Verification

The written proof was independently reviewed by Gemini 4 Neon via Antigravity. Supplementary Python checks cover rational tables and the exact two-copy witness. The entropy diagnostics use floating point. The proof uses no computational output. Human specialist review is pending. This edition contains the written proof and its replay supplement.

OpenAI Codex (GPT-6, serving variant unspecified, 8 December 2026) developed the proof, code and draft and prepared the publication. The author takes responsibility for the content as published.

[Replay instructions](REPLAY.md) · [Source rebuild](REBUILD.md)

## References

László Csirmaz and Előd P. Csirmaz, *On the Structure and Geometry of the Ingleton Region for Pairs of Random Variables*, arXiv:2612.04559v2, 5 December 2026. [Preprint](https://arxiv.org/abs/2612.04559v2)

Edward H. Simpson, *The Interpretation of Interaction in Contingency Tables*, J. Roy. Statist. Soc. Ser. B 13(2), 238–241, 1951. [Publisher and DOI](https://doi.org/10.1111/j.2517-6161.1951.tb00088.x)
