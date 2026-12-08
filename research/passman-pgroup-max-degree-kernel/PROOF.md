# Simultaneous separation by maximal-degree characters

Let $G$ be a finite $p$-group of class less than $p$ with largest irreducible complex character degree $p^e$, where $e<p$.

**Theorem 1.** For any set of at most $p-e$ nonidentity elements of $G$, there is an irreducible character of degree $p^e$ whose kernel avoids the entire set. In particular, the irreducible characters of degree $p^e$ have trivial common kernel.

**Theorem 2.** Let $C\le Z(G)$ and let $\lambda$ be a linear character of $C$. If some degree-$p^e$ irreducible character of $G$ is trivial on $C$, there is a degree-$p^e$ irreducible representation of $G$ acting on $C$ by the scalar character $\lambda$. Moreover, every nontrivial linear character of each central subgroup of order $p$ occurs as such a scalar character in largest degree.

Passman asks for the trivial common kernel throughout the range $e<p$. The class-less-than-$p$ proof extends the simultaneous separation theorem of Isaacs and Passman (1968, Theorem 1.5). Passman's 1966 Proposition 2.2 gives the common-kernel assertion at $e=2<p$ without the class hypothesis. The range of the common-kernel question with class at least $p$ and $3\le e<p$ remains open here. [Kourovka Notebook, Problem 18.77](https://arxiv.org/pdf/1401.0300v51#page=134) · [Isaacs and Passman (1968), §1](https://msp.org/pjm/1968/24-3/pjm-v24-n3-p08-p.pdf#page=5) · [Passman (1966), Proposition 2.2](https://msp.org/pjm/1966/17-3/pjm-v17-n3-p07-p.pdf#page=4)

### Alternating forms

The key estimate concerns two alternating biadditive forms $B,D$ on a finite abelian $p$-group $M$, with values in $\mathbb Q/\mathbb Z$. Suppose the radical of $B$ has index $p^{2e}$ and $e<p$. At most $e$ parameters $t\in\{0,\ldots,p-1\}$ give $D+tB$ a radical of greater size than that of $B$.

Write $p^m$ for the exponent of $M$. The quotient by the radical of $B$ splits into nondegenerate orthogonal pairs of orders $p^{a_i}$, with $\sum a_i=e$. Lift their generators to $M$. With pairing values represented modulo $p^m$, choose an integral block-diagonal lift $B_0$ of $B$ on these generators and an integral alternating lift $D_0$ of $D$. The Pfaffian of $D_0+tB_0$ has degree $r\le e$, the number of pairs, and leading coefficient $p^{mr-e}$. Divide it by the largest common power $p^h$ of its coefficients. The resulting polynomial has at most $r$ roots modulo $p$. At every nonroot the determinant has valuation $2h$, so the reduced pairing matrix has image of order at least $p^{2rm-2h}\ge p^{2e}$. Its image order is bounded by the radical index on $M$. The paper gives the orthogonal splitting and cokernel argument in full.

### Character degrees and prescribed elements

Under the class hypothesis, write $G=\exp L$ by the Lazard correspondence. The finite orbit method assigns to an additive functional $f$ the degree $|L:\operatorname{rad}B_f|^{1/2}$, where $B_f(x,y)=f([x,y])$. If $f(w)\ne0$, its orbit character excludes $\exp(w)$ from the kernel. A central $w$ acts by the scalar $\exp(2\pi i f(w))$. These facts follow from the orbit formula of O’Brien and Voll, Theorem 3.1(1)–(3).

Choose $f$ giving largest degree. If $f$ vanishes at any prescribed $w_i$, choose $g$ nonzero at all those $w_i$. Each annihilator in the additive dual has index at least $p$. Even $p$ such annihilators have proper union because they share zero. Along $g+tf$ the other $w_i$ each exclude at most one parameter, and there are at most $p-e-1$ of them. The alternating-form estimate excludes at most $e$ additional parameters. At least one of the $p$ parameters gives largest degree and avoids all the prescribed kernel elements. If $f$ already has all the required nonzero values, its character suffices.

For a prescribed central character on $C$, start with a largest-degree $f$ that vanishes on $\log C$. Extend the prescribed additive character of $\log C$ to a functional $g$ on $L$. Every $g+tf$ has the required restriction and at least one has largest degree. For a central subgroup of order $p$, if a largest-degree $f$ already gives a nontrivial scalar, scaling it by units realizes all the nontrivial scalars and preserves its degree. Otherwise the extension argument applies.

[Orbit-method formulas, O'Brien and Voll, Theorem 3.1(1)–(3)](https://arxiv.org/pdf/1203.3050v2#page=7)

The paper gives both complete proofs. They received independent AI review and supplementary exact finite checks. Human specialist review and Lean kernel verification remain outstanding. OpenAI Codex (GPT-6, December 2026) developed and reviewed the mathematical argument in separate sessions, wrote and ran the computational checks, and prepared the exposition. [Verification replay](REPLAY.md)
