# The p-adic completion of the integral closure of the p-adic integers is a filtered colimit of smooth algebras over that integral closure

The $p$-adic completion of the integral closure of the $p$-adic integers is a filtered colimit of smooth algebras over that integral closure.

## Proof

Write $A$ for the integral closure and $B$ for its completion. The valuation comparison makes divisibility in $A$ total, with powers of $p$ cofinal among nonzero elements, and the proof transfers the required divisibility estimates to $B$. Consider smooth $A$-algebras equipped with a map to $B$. Finite families of elements of $B$ are covered by polynomial stages. To compare stages, the proof handles a finite system of polynomial relations at a time: translate by an approximation from $A$, clear denominators and divide by a power of $p$ to normalize the leading data. A suitable localization makes the Jacobian data invertible and produces a smooth stage still mapping to $B$. This gives the common stages and the equalizations needed for filteredness. The maps of stages to $B$ induce the colimit map. Coverage of elements gives surjectivity, and the equalization of finite relations gives injectivity.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030004/results/mo-106928) at revision `ffb72abdd731d6916cafe00b496f141cddb50081`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/106928).
