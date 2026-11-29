# Balanced shifts in asymptotic additive bases

Let $`h\ge 1`$ and let $`A\subseteq\mathbb N_0`$ be an asymptotic additive basis of order $`h`$. For the exact convention this means that every $`n\ge N`$, for some $`N`$, is a sum of exactly $`h`$ elements of $`A`$, allowing repetition. For $`d>0`$ put

```math
C_d=\{x\ge d:x-d,x,x+d\in A\}.
```

If $`C_d`$ is unbounded for some fixed $`d`$, there is an infinite deletion $`B\subseteq A`$ such that $`A\setminus B`$ is an asymptotic basis of order $`h+1`$. If $`A`$ has positive upper Banach density, $`B`$ can be chosen with positive upper Banach density. The same statement holds for upper asymptotic density and for the at-most convention. These are sufficient conditions for the conclusion of Erdős Problem 881, whose additional premise is that every infinite deletion destroys the order-$`h`$ basis property. [Original chapter citation](https://doi.org/10.1515/9783110809794.169) · [Problem 881](https://www.erdosproblems.com/881) · [Catalogue definition](https://www.erdosproblems.com/definitions)

## Fixed-gap construction

Pick $`a\in C_d`$. Give each center the color $`\lfloor x/d\rfloor\bmod 2`$ and take $`B`$ to be all the centers of one color above $`a+d`$. A center in $`B`$ has both its neighbors in $`A\setminus B`$ since the two neighboring quotients differ from its quotient by one. The cutoff protects $`a`$ and $`a+d`$. At least one color is unbounded.

For $`n\ge N+a+d`$, take an order-$`h`$ representation of $`n-(a+d)`$. Pair its occurrences in $`B`$, shifting the first of each pair by $`-d`$ and the second by $`+d`$. If one occurrence is left, shift it by $`+d`$. The new terms all survive. Append $`a+d`$ if all shifts cancel, or $`a`$ if they add up to $`d`$. This gives exactly $`h+1`$ surviving terms. Each occurrence is treated individually, so the proof allows repeated summands. The inequality $`x\ge d`$ rules out truncation at zero.

## Density from finite Roth

For upper Banach density write

```math
d^*(E)=\limsup_{M\to\infty}\sup_{t\ge0}\frac{|E\cap[t,t+M)|}{M}.
```

For upper asymptotic density fix $`t=0`$ instead of taking the supremum. Let $`0<\eta<d^*(A)`$, and choose an integer $`L\ge3`$ so large that any subset of $`[0,L)`$ without a nonconstant three-term progression has size at most $`\eta L/4`$. Such $`L`$ exist by Roth's theorem. There are arbitrarily long intervals of length $`M`$ containing at least $`\eta M`$ elements of $`A`$. Split each into full $`L`$-blocks and a remainder of length less than $`L`$. If $`H`$ full blocks contain a progression, the total count is at most $`\eta M/4+HL+L`$. Thus $`H\ge\eta M/(2L)`$ when $`M\ge4L/\eta`$. [Roth](https://doi.org/10.1112/jlms/s1-28.1.104)

Choose one progression per such block. Its center is distinct from the centers chosen in the other blocks, and its positive gap is at most $`L-1`$. In each interval at least $`\eta M/(2L(L-1))`$ chosen centers share a gap. Of these at least half share a color at that gap. There are finitely many gap and color choices, so one choice works on intervals with lengths tending to infinity. Take $`a`$ to be a center at that fixed gap and use the fixed-gap construction with the chosen color. The cutoff removes at most $`a+d+1`$ integers from the count in every interval, so $`d^*(B)\ge\eta/(4L(L-1))`$. When the dense intervals start at zero this same argument gives the bound for upper asymptotic density.

For the at-most convention, adjoin zero and pad the representations to length $`h`$. Apply the exact-sum proof. The deletion consists of positive centers already in $`A`$, since it is taken above $`a+d>0`$. Discard any zero summands from the repaired representation. This uses only the basis property of the enlarged set. The universal premise about infinite deletions in the catalogue can therefore be read directly on the original $`A`$.

## A positive-density example at every order

For $`h\ge2`$ let $`A=h\mathbb N_0\cup\{1\}`$. Cover $`hq+r`$ using $`r`$ copies of $`1`$, the term $`hq`$, and $`h-r-1`$ zeros for $`0\le r<h`$. Each positive target $`hq+h-1`$ with $`q\ge1`$ requires $`h-1`$ copies of $`1`$ and the multiple $`hq`$ at order $`h`$. Indeed the number of copies of $`1`$ lies in $`[0,h]`$ and is congruent to $`h-1\bmod h`$. Every infinite deletion therefore destroys order $`h`$.

With $`d=a=h`$, deleting the centers in the odd color above $`2h`$ removes $`3h,5h,7h,\ldots`$. The deletion has density $`1/(2h)`$. The survivors retain $`0,h,1`$ and every even multiple of $`h`$. After the $`r`$ copies of $`1`$, represent $`hq`$ as the sum of an even multiple of $`h`$ and either $`0`$ or $`h`$, then pad to $`h+1`$. This also checks the all-target claim directly for this example.
