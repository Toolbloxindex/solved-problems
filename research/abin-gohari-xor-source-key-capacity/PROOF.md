# The constrained secret-key bound for binary XOR sources equals mutual information

Let $X,Y$ have any joint law on $\{0,1\}^2$, and let $Z=X\oplus Y$. Write $H$ for Shannon entropy in bits and $I$ for mutual information. The constrained converse $\Psi_\Delta(X;Y\|Z)$ of Abin and Gohari equals $I(X;Y)$ for every $0\leq \Delta\leq H(Z)$. For $n$ independent copies it equals $nI(X;Y)$ for every block threshold $0\leq \Delta_n\leq nH(Z)$, with arbitrary block comparison channels.

The bound is the infimum over auxiliary channels $P_{J|X,Y,Z}$ of

$$
I(X;Y\mid J)+\max\{I(U;J\mid V)-I(U;Z\mid V)\},
$$

where $(U,V)-(X,Y)-(J,Z)$ is a Markov chain and $I(V;Z)\le I(V;J)+H(Z)-\Delta$. The cardinality limits are $|\mathcal U|\leq |\mathcal X||\mathcal Y|$ and $|\mathcal V|\leq |\mathcal X||\mathcal Y|+1$. For constant $J$, every feasible pair has objective $I(X;Y)-I(U;Z\mid V)\leq I(X;Y)$. The pair constructed below gives equality and is feasible at every admissible threshold.

Write $w=P(Z=0)$. If $0<w<1$, put $a=P(00\mid Z=0)$ and $b=P(01\mid Z=1)$. The four conditional tables below are in the order $(00,01,10,11)$.

| Value of $T$ | Conditional table | Mixing weight |
| --- | --- | --- |
| 1 | $(w,1-w,0,0)$ | $ab$ |
| 2 | $(0,0,1-w,w)$ | $(1-a)(1-b)$ |
| 3 | $(w,0,1-w,0)$ | $a(1-b)$ |
| 4 | $(0,1-w,0,w)$ | $(1-a)b$ |

Their weights sum to one, and their mixture is the original law $(wa,(1-w)b,(1-w)(1-b),w(1-a))$. Each table gives the same parity law and makes one legitimate observation constant. Hence $T$ is independent of $Z$, $X$ and $Y$ are conditionally independent given $T$, and $(T,Z)$ determines $(X,Y)$. If $w\in\{0,1\}$, choose $T=(X,Y)$ on its support of at most two values. These properties also hold in that case.

Given any $J$, couple $T$ to $(X,Y)$ using this conditional law, independently of $(J,Z)$ given $(X,Y)$. The chain rule gives

$$
\begin{aligned}
I(X;Y)-I(X;Y\mid J)
&=I(X;J)+I(Y;J)-I(X,Y;J)\\
&=I(T;J)-I(X;Y\mid T,J)-I(T;J\mid X)-I(T;J\mid Y).
\end{aligned}
$$

For the second equality, expand $I(B;J)$ as $I(T;J)+I(B;J\mid T)-I(T;J\mid B)$ for $B=X,Y,(X,Y)$, and use $I(X;Y\mid T)=I(T;J\mid X,Y)=0$.

Take $V$ constant and $U=T$. The inequality on $V$ reduces to $0\le H(Z)-\Delta$. The objective is $I(X;Y\mid J)+I(T;J)$, which by the displayed identity is at least $I(X;Y)$. This holds for every $J$. The constant comparison and this lower bound prove the theorem.

The feasibility construction also obeys $H(X,Y\mid U,V,Z)=0$, the optional restriction in the deterministic case. The evaluation concerns the upper bound in Theorem 6. The two-way XOR capacity question in Conjecture 2 and the comparison in Conjecture 1 remain open.

### Product sources and a general sufficient condition

**Corollary 2.** For $n$ independent copies of any binary XOR law and any $0\leq \Delta_n\leq nH(Z)$, the constrained converse on the block source equals $nI(X;Y)$.

Use the product conditional law for $T^n$ in the proof. Then $T^n$ is independent of $Z^n$, $X^n$ and $Y^n$ are independent given $T^n$, and $(T^n,Z^n)$ determines $(X^n,Y^n)$. The cardinality bound is $4^n$. For each comparison channel, draw its $J$ and $T^n$ independently given $(X^n,Y^n)$. Thus the chain-rule argument applies to arbitrary block channels $P_{J|X^n,Y^n,Z^n}$.

More generally, the same proof of equality in equations (29)–(30) works for any finite source with an auxiliary $T$ satisfying $I(T;Z)=I(T;Z\mid X,Y)=I(X;Y\mid T)=0$. These are the hypotheses of Abin and Gohari’s Theorem 1 for the original unconstrained bound. If a smaller support is needed for $T$, the law of $(X,Y)$ lies in the convex hull of its product conditional laws given $T$. Each of those conditional laws yields the same $P_Z$ under the fixed channel $P_{Z|X,Y}$. Carathéodory’s theorem on the probability simplex gives a representation with at most $|\mathcal X||\mathcal Y|$ such laws. Draw the reduced auxiliary using its conditional law given $(X,Y)$, independently of $(J,Z)$. The same feasible pair and constant-channel upper bound apply for every $0\leq\Delta\leq H(Z)$. [Abin and Gohari, Theorem 1](https://arxiv.org/abs/2502.00294v3).

## Verification

Written proof with independent machine review. Human expert review and Lean kernel verification are pending. The exact rational and symbolic supplementary checks are described in [Replay the exact checks](REPLAY.md). OpenAI Codex (GPT-6 family) assisted the derivation, implementation and exposition. Gemini 4 Neon independently reviewed the proof and repeated checks. The author takes responsibility for the content as published.
