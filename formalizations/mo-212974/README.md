# Standard model structures on Top: formal statement

[Source problem](https://mathoverflow.net/questions/212974) (2015)

Is there a standard model structure on $Top$ with more cofibrations then the Mixed model structure?

## What the formal statement says

There is a model structure on the category of all topological spaces and continuous maps whose weak equivalences are exactly the weak homotopy equivalences and whose class of cofibrations strictly contains the mixed cofibrations. The mixed cofibrations are the maps with the left lifting property against every Hurewicz fibration that is a weak homotopy equivalence.

## Scope notes

$Top$ is the category of topological spaces of all topological spaces in an arbitrary universe, with continuous maps as morphisms. Standard means that the weak equivalence property of a model category equals the weak homotopy equivalence property. The latter tests bijectivity on path components via Joined and on based homotopy classes in each positive natural-number dimension at every source point, using gen loop on cubes and homotopy relative to the boundary. A Hurewicz fibration lifts against each inclusion at zero into the product with the real closed unit interval. The Mixed cofibrations are the maps with the left lifting property against the Hurewicz fibrations that are weak homotopy equivalences. More cofibrations means strict inclusion of morphism property classes.

The following material from the source is outside the formal statement. The comparison with the Quillen model structure, the descriptions of cofibrant spaces, the Warsaw circle obstruction, and the proposed approaches in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030009/mo-212974) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `2a050a76adfb7f950e3e7cccfb66ae1a597a2d4b`. The [Lean statement](statement.lean) has SHA-256 `7054e86283633c173104e32d46343f30eaa3ac0205fdd6ca690bac2c78adb830`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-212974)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
