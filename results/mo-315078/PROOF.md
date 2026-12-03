# The Mandelbrot set fails the stated weak self-similarity by plane similarities

The Mandelbrot set fails the stated weak self-similarity condition for plane similarities.

## Proof

Work at the tip parameter $-2$ and choose a sequence of shrinking radii given by the repelling orbit. Rescale the corresponding parameter patches around $-2$. The quadratic-iteration estimates give locally uniform limits for the normalized orbit maps, whose limiting exit condition traps the normalized Mandelbrot patches in a real line. The proof also finds points at a fixed positive scaled separation in those patches. If the proposed self-similarity held, each shrinking patch would be a similarity image of a patch of radius uniformly bounded below. Compactness and the separation bound control the normalized similarities, giving a nondegenerate limiting similarity. A patch of positive radius contains interior points and hence a strict triangle. These three points would yield a strict triangle in the rescaled limit trapped in a line, a contradiction.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030003/results/mo-315078) at revision `96d85997473fa2ae2e862f8100f6430de826be5b`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/315078).
