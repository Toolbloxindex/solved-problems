# Free specializations force the Iwasawa μ-invariant to vanish

Let $p$ be odd and $M$ a finitely generated torsion module over $\Lambda=\mathbb Z_p[[T]]$. Use the coordinates in which $\gamma$ corresponds to $1+T$ and the cyclotomic character takes value $1+p$ at $\gamma$. Suppose that $M/(T+1-(1+p)^k)M$ is free over $\mathbb Z_p$ for every $k\equiv1\pmod{p-1}$.

Finite generation and torsion give a common nonzero annihilator $a(T)$ by taking a product of annihilators of a finite generating set. Write $a=T^d g(T)$ with $g(0)\ne0$. Choose $k=p^n$ so large that $c=(1+p)^{p^n}-1$ satisfies $0<|c|_p<|g(0)|_p$. Such $k$ lie in the prescribed congruence class, and the binomial theorem gives divisibility of $c$ by $p^{n+1}$.

In the free module $Q=M/(T-c)M$, multiplication by $T$ equals multiplication by $c$. Since $a$ annihilates $Q$ and multiplication by $c^d$ is injective on the free module, $g$ annihilates $Q$ as well. Write $g(T)=g(0)+Th(T)$. If $Q$ had a basis element $b$, its own coordinate in the relation $g(0)b=-c h(T)b$ would imply $c\mid g(0)$ in $\mathbb Z_p$. The strict inequality of absolute values rules this out. Hence $Q=0$.

The element $T-c$ belongs to the maximal ideal of $\Lambda$. Nakayama’s lemma now gives $M=0$, so its localization at $(p)$ has length zero. This proves the asserted vanishing of the μ-invariant for the indicated odd-prime cyclotomic coordinates. [Original MathOverflow problem](https://mathoverflow.net/questions/315736)
