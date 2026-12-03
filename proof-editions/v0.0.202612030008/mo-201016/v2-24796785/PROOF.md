# A counterexample to connected closed fibers with an irreducible generic fiber

## Source and exact scope

The [2015 MathOverflow problem](https://mathoverflow.net/questions/201016) asks whether a flat proper morphism between Noetherian schemes of finite type over a field, with integral target and irreducible one-dimensional generic fiber, has connected fibers over all closed points. The fibers are taken over residue fields. Irreducibility, dimension and connectedness refer to the topology over those fields. This answers the ordinary connectedness problem. The geometric version in the discussion is outside the checked scope.

**Counterexample.** There exists such a morphism with a disconnected fiber over a closed point. Over $\mathbb Q$ one can take
$$
\mathbb P^1_{\mathbb Q[t]}\xrightarrow{p}\operatorname{Spec}\mathbb Q[t]
  \xrightarrow{g}\operatorname{Spec}\mathbb Q[s],\qquad s\mapsto t^2
$$
and take the closed point defined by $s-1$.

## Proof

The first map is proper because it is projective, and it is flat because its two standard affine charts are polynomial rings in one variable over $\mathbb Q[t]$. The second is finite and flat since $\mathbb Q[t]$ is free over $\mathbb Q[s]$, with basis $1,t$ by splitting a polynomial into its even and odd powers. A finite morphism is proper, so the composite is proper and flat. The schemes are of finite type over $\mathbb Q$ by their finite affine covers, and those charts have Noetherian coordinate rings. The target is integral because $\mathbb Q[s]$ is a domain.

For the generic fiber, localize $\mathbb Q[t]$ by the nonzero elements of $\mathbb Q[s]$. This localization is $\mathbb Q(t)$. To see this, for any nonzero $h(t)$, the product $h(t)h(-t)$ is nonzero and belongs to $\mathbb Q[t^2]$, so $h(t)$ is invertible there. Therefore the homogeneous coordinate ring after localization is $\mathbb Q(t)[U,V]$, with its usual grading. Its zero homogeneous prime belongs to the projective spectrum and is a generic point, proving irreducibility. The dimension is one. Indeed every projective prime is strictly contained in $(U,V)$, because a homogeneous proper ideal has no nonzero constants and a projective prime omits some element of the irrelevant ideal. A chain of more than one strict inclusion among the projective primes could thus be extended to a chain of more than two in $\mathbb Q(t)[U,V]$, whose Krull dimension is two. The strict inclusion $(0)\subsetneq (V)$ occurs in the projective spectrum, giving the lower bound. This is the localization and prime-chain argument used in Lean.

At $s=1$, the intermediate affine fiber is given by $\mathbb Q[t]/(t^2-1)$. The two factors $t-1,t+1$ are coprime, so the Chinese remainder map identifies it with $\mathbb Q\times\mathbb Q$. The two idempotents in this product give a partition of the fiber into open and closed pieces, one over $t=1$ and one over $t=-1$. Both contain a point of the projective line, for example $[1:0]$ in the respective fiber. Thus the closed fiber is disconnected.

## Lean statements

OMA.S_mo_201016.main states the proposed connectedness of closed fibers under ordinary generic irreducibility. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-201016/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-201016/proof.lean)
