# A counterexample to rational homology for a closed normal subgroup of a free topological group

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/339252) (2019).

**Counterexample.** There is a pointed connected Hausdorff CW complex $X$ whose integral homology in all positive degrees admits rational scalar multiplication. Its reduced free topological group $F_*(X)$ has a connected closed normal subgroup $N$ such that a continuous group homomorphism embeds $F_*(X)$ into $N$ topologically. The group $H_1(N;\mathbb Z)$ admits no rational vector space structure.

## Proof

Take $X=[-1,1]^2$ with basepoint the origin. Its interior, four edges and four vertices give a CW structure, and it is contractible. View the square as a subset of $\mathbb C$. Use an abelian topological group of measurable circle-valued functions on $[0,1]$, modulo equality almost everywhere, with the $L^1$ distance. The constant functions form a closed copy of the circle. For $z\in X$, map it to the function that equals $z/|z|$ on an initial interval of length $\min(1,\max(0,2|z|-1))$ and equals $1$ afterwards, with the value at zero taken to be the constant one. This map is continuous: changing the interval length contributes at most twice its change to the distance, and away from zero the circle-valued factor is continuous. It is constant one on the disk of radius $1/2$ and on the positive real segment from $0$ to $1$, and sends the unit circle to its corresponding constant functions.

Extend the map to a continuous group homomorphism on $F_*(X)$ by the reduced free universal property. Take the preimage of the constants and then its identity component $N$. The preimage is closed and normal, and its identity component is also closed and normal. The generators coming from a sufficiently shrunk copy of the square, the radial segment and the unit circle lie in $N$, since their union is connected, contains the basepoint and maps into the constants.

Shrink $X$ by the factor $1/4$. This pointed map of the square into itself has a pointed continuous left inverse, given by multiplying coordinates by four and clipping them to $[-1,1]$. The induced endomorphism of $F_*(X)$ therefore has a continuous left inverse and is a topological group embedding. The map on the shrunken generators is continuous into the subspace $N$. The universal property extends it into $N$, and composing with the inclusion of $N$ gives the shrink endomorphism. Restrict the function-valued homomorphism to $N$ and identify the constants with the circle. The circle of generators is a continuous section of this map, so the circle is a retract as a space.

On the circle, the integer winding cochain is obtained by lifting each singular path through $\mathbb R\to S^1$ and comparing the endpoint lifts with chosen angles. On the three edges of a singular triangle the increments telescope, because the whole triangle has a lift. Hence winding defines an integer homomorphism on $H_1(S^1;\mathbb Z)$, taking value one on the once-around cycle. The retraction makes this class and homomorphism visible in $H_1(N;\mathbb Z)$. A rational vector space admits no nonzero additive homomorphism to $\mathbb Z$, since every element is divisible by every positive integer. This rules out the proposed conclusion.

## Lean statements

- `OMA.S_mo_339252.main` states the proposed inheritance of rational integral homology under the subgroup hypotheses. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-339252/statement.lean).
- `OMA.disproof` constructs the subgroup and gives its degree-one obstruction. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-339252/proof.lean).
