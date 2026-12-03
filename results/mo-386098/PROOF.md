# Increasing a nowhere dense set in $\mathfrak E_{\mathrm{c}}$

Every closed nowhere dense subset of complete Erdős space lies in a closed nowhere dense copy of the space in which the original set is still nowhere dense.

## Proof

Let $X$ be closed and nowhere dense in complete Erdős space. The proof builds a refinement tree of coordinate boxes with room for new points at each stage. It covers $X$, leaves gaps in the ambient space and places points of the enlargement arbitrarily close to $X$ inside each relevant box. The gap estimates ensure that the resulting enlargement $Y$ is closed and nowhere dense and $X$ is nowhere dense relative to $Y$. Both $Y$ and the whole space admit the required band structure in these subdivisions. Matching the bands and taking limits of the compatible coordinate transports gives continuous inverse maps, so $Y$ is homeomorphic to complete Erdős space.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030005/results/mo-386098) at revision `f5765016fa2ae250e2bc8478d0816911813d85fe`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/386098).
