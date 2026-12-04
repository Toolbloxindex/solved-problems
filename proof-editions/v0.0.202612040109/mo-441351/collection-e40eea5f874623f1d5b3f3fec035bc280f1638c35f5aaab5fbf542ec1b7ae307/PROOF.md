# Counterexample to disintegration of Lebesgue Haar measure in the real translation action with the Borel map $\gamma(x)=-x$ and $\theta=0$

## Source and exact scope

Tom LaGatta’s MathOverflow problem asks about disintegrating infinite Haar measure on a locally compact group. The problem starts with a measurable action of $G$ on a parameter space $\Theta$ and a measurable map $\gamma\colon\Theta\to G$. For a fixed $\theta\in\Theta$, the observation is $g\mapsto\gamma(g^{-1}\theta)^{-1}g$, and the measure on observations is the pushforward of Haar measure. [MathOverflow problem](https://mathoverflow.net/questions/441351)

The Lean declaration specializes the unweighted setting to $G=\Theta=\mathbb R$, with addition, the translation action $g\cdot\theta=g+\theta$, the Borel $\sigma$-algebra, and Lebesgue Haar measure $\lambda$. The observation is then $k_\gamma^\theta(g)=-\gamma(-g+\theta)+g$. Write $(k_\gamma^\theta)_*\lambda$ for the pushforward, which assigns to each Borel set the Lebesgue measure of its preimage.

In the real translation action, one can choose a Borel measurable map and a real parameter so that averaging measures over the observations cannot recover Lebesgue measure. The obstruction holds even if the measure assigned to each observation may be any Borel measure, subject only to measurable evaluations and the recovery identity. This gives a supporting result for the problem’s unweighted setting by ruling out an unconditional disintegration guarantee.

The Lean statement is based on the statement credited to @marcusbuffett in the upstream repository at commit `e4e9863cb11c7d92bd5dc51db23b154376b5e5a8`. The Lean proof is by Toolbloxindex and credits the constant-observation counterexample to Michael Greinecker.

**Counterexample.** There exist a Borel measurable map $\gamma\colon\mathbb R\to\mathbb R$ and a parameter $\theta\in\mathbb R$ for which there is no family $(K_t)_{t\in\mathbb R}$ of Borel measures on $\mathbb R$ such that, for every Borel set $B\subseteq\mathbb R$, the evaluation $t\mapsto K_t(B)$ is Borel measurable into $[0,\infty]$ and satisfies
$$
\lambda(B)=\int_{\mathbb R} K_t(B)\,d((k_\gamma^\theta)_*\lambda)(t).
$$

## Proof

Take $\gamma(x)=-x$ and $\theta=0$. Negation is continuous and hence Borel measurable. For every $g\in\mathbb R$,
$$
k_\gamma^0(g)=-\gamma(-g)+g=-g+g=0.
$$
The pushforward by this constant map is $\lambda(\mathbb R)\delta_0=\infty\,\delta_0$, where $\delta_0$ is the Dirac measure at zero. Indeed, the preimage of a Borel set containing zero is all of $\mathbb R$, which has infinite Lebesgue measure, and the preimage of any other Borel set is empty. The scalar multiple uses extended nonnegative arithmetic, with $\infty\cdot 0=0$.

Suppose an assignment $K$ satisfies the stated condition. The interval $I=[0,1]$ is closed, hence Borel, and its Lebesgue measure is its length $1-0=1$. The hypothesis at $I$ makes $f(t)=K_t(I)$ measurable and supplies the recovery identity for $I$. For this nonnegative measurable function, scaling the measure scales the nonnegative integral by the same extended nonnegative scalar, including $\infty$. Integration against $\delta_0$ evaluates $f$ at zero. Applying these integral identities gives
$$
1=\int_{\mathbb R} f(t)\,d(\infty\,\delta_0)(t)
 =\infty\cdot\int_{\mathbb R} f(t)\,d\delta_0(t)
 =\infty\cdot K_0(I).
$$
If $K_0(I)=0$, the right-hand side is zero. If $K_0(I)>0$, including the possibility $K_0(I)=\infty$, the right-hand side is infinite. Both values differ from $1$. Thus the proposed assignment cannot exist.

## Lean statements

- `OMA.S_mo_441351.observation` defines the real translation observation $k_\gamma^\theta$.
- `OMA.S_mo_441351.main` states the existence of a measurable $\gamma$ and a real $\theta$ that rule out every measure assignment satisfying the two conditions for all Borel sets. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement using negation, the parameter zero, and the recovery identity for $[0,1]$. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/441351>) — Tom LaGatta  
Formal statement — credited to @marcusbuffett
