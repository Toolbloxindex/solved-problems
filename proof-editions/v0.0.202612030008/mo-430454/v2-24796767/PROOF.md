# A Cartier divisor not linearly equivalent to a difference of effective divisors

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/430454) (2022).

**Theorem.** There is a Noetherian integral scheme with a Cartier divisor that is not linearly equivalent to a difference of two effective Cartier divisors. The example is over $k=\mathbb Q$, and every effective Cartier divisor on it is zero.

## Proof

### Two affine charts joined along an overlap

In $A=k[t,x,y]$, the two branch maps to $k[z]$ are determined by

$$
(t,x,y)=(z,0,0),\qquad (t,x,y)=(z^2,z,z^2+1).
$$

Take the affine chart whose coordinate ring is the equalizer of these maps. The branches are disjoint, since $e=y-x^2$ restricts to $0$ and $1$. Thus the equalizer consists of polynomials whose restrictions to the two disjoint copies of the affine line agree under their common coordinate $z$. It is integral and Noetherian. More explicitly, $A$ is finite over the equalizer because modulo the common vanishing ideal the inclusion is the diagonal $k[z]\to k[z]\times k[z]$. The equalizer is a finitely generated $k$-algebra by the Artin–Tate lemma.

Glue two copies on the open chart where $t$ is invertible, using $(t,x,y)\mapsto(1/t,x/t,y/t)$. On both branches this induces $z\mapsto1/z$, so the gluing descends to the equalizers. The resulting scheme is integral and Noetherian.

Put $c=e(e-1)$ and $h=(1+e)(1-e/2)=1-c/2$ on each chart. Their branch values are $(0,0)$ and $(1,1)$, respectively, and $h+c/2=1$. Hence they lie in the equalizer and their basic open sets cover the chart. Define the Cartier divisor by the rational equation $1+e$ on the $h$-open set and $1$ on the $c$-open set, with the respective chart coordinates. Inverting $c$ removes both branches and makes the localized equalizer equal to the localized polynomial ring. On any overlap of a $c$-open with an $h$-open the latter equation is invertible, since $(1+e)(1-e/2)=h$. Between the two $h$-open sets we can transport the equations into the same polynomial chart and invert both $h$ factors. The ratio and its inverse are regular there. Its two branch values are both $1$ because each equation restricts to the pair $(1,2)$. After clearing the denominators with the $h$ factors and, across charts, powers of $t$, equality of the two branch restrictions puts the ratio and its inverse in the localized equalizer. Equivalently, localizing the equalizer commutes with the two restriction maps. This verifies the gluing of the divisor.

It is not principal. A global rational equation would pull back to a unit in the local rings of both polynomial charts, since the specified equations pull back to units. It would therefore be a polynomial on each chart. The intersection of the two polynomial chart rings inside the common fraction field is $k$: the transition sends a monomial $t^a x^b y^d$ to $t^{-a-b-d}x^b y^d$, so a term regular in both rings has $a=b=d=0$. A constant cannot serve as the local equation at the identified point $z=0$, where $1+e$ takes the two different values $1$ and $2$ and hence cannot be a unit of the equalizer local ring.

### Effective divisors are zero

Pull back an effective Cartier divisor to each polynomial chart. On an affine unique factorization domain an effective Cartier divisor has a single polynomial generator. This follows by assigning to each irreducible the valuation of the local equations at its height-one prime. Only finitely many valuations are nonzero, by a finite basic-open cover, and their corresponding product agrees with each local equation up to a local unit. Call the two resulting chart generators $a_0,a_1$.

On either chart compare its generator with the pullback of a local equation on the pinched chart. Their ratio is a local unit in the polynomial chart. Along the identified line, the ratio of its two branch values is a well-defined invertible function on $\operatorname{Spec}k[z]$: another choice of pinched local equation changes the two values by the same unit. This invertible function must be a nonzero constant on each chart. On the overlap, $a_0/a_1$ after transport is a Laurent unit $\lambda t^m$. Its two branch restrictions have ratio $z^{-m}$, which must be constant by the two preceding comparisons. Hence $m=0$. After rescaling, the generators agree on the overlap, and the same intersection calculation makes them nonzero constants. Every original local equation is therefore a unit at every polynomial-chart prime over its point. Finiteness and lying over imply that the equation is a unit in the original local ring as well. Thus all effective Cartier divisors vanish, and the nonprincipal divisor supplies the example.

## Lean statements

- `OMA.S_mo_430454.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-430454/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-430454/proof.lean).
