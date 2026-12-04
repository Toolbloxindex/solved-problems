# Adjunctions of uniformly locally connected spaces: formal statement

[Source problem](https://mathoverflow.net/questions/216075) (2015)

Let $i: A \to X$ be a closed cofibration, $f: A \to Y$ a continuous map and $X, Y$ ULC perfectly normal Hausdorff spaces with perfectly normal squares. Then the adjunction space $Z=X \cup_f Y$ is ULC provided its square is perfectly normal.

## What the formal statement says

For any closed embedding $i\colon A\to X$ with the homotopy extension property and any continuous map $f\colon A\to Y$, suppose $X$ and $Y$ are uniformly locally connected, perfectly normal, and Hausdorff, and that both $X\times X$ and $Y\times Y$ are perfectly normal. If the pushout $Z=X\cup_A Y$ also has a perfectly normal square, then $Z$ is uniformly locally connected in the sense that the two projections to $Z$ are homotopic relative to the diagonal on some open neighborhood of that diagonal.

## Scope notes

Spaces have arbitrary topologies and share a universe. Squares have the product topology and the open neighborhood has the subspace topology. homotopic rel fixes the points of the diagonal and uses the real unit interval as the first factor of the cylinder. A closed cofibration is a closed embedding with the homotopy extension property for continuous maps into any topological type in the same universe. perfectly normal space means normality with every closed set a G-delta, and T2Space means Hausdorffness. The adjunction space is the pushout of the two continuous maps in the category of topological spaces.

The following material from the source is outside the formal statement. The contextual characterization of uniform local connectedness by a diagonal cofibration.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `ffa984966ff059918c7c98bfcf9dd19def965516`. The [Lean statement](statement.lean) has SHA-256 `ce56ed5bcae78dadf4cc6edd543047ca9acf671c6e31f2829269a2c085315d81`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-216075)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
