# Pushout of schemes along submersions: formal statement

[Source problem](https://mathoverflow.net/questions/377400) (2020)

Let $X$ be a scheme of finite type over a field and $f : X \rightarrow B$ and $g : X \rightarrow C$ two smooth surjective morphisms with connected fibres. I am wondering if the pushout of the diagram $$ \newcommand{\da}[1]{\left\downarrow{\scriptstyle#1}\vphantom{\displaystyle\int_0^1}\right.} % \begin{array}{llllllllllll} X & \xrightarrow{f} & B \\ \downarrow{g} \\ C \\ \end{array} $$ exist.

## What the formal statement says

Let $X$ be a scheme of finite type over a field and $f : X \rightarrow B$ and $g : X \rightarrow C$ two smooth surjective morphisms with connected fibres. I am wondering if the pushout of the diagram $$ \newcommand{\da}[1]{\left\downarrow{\scriptstyle#1}\vphantom{\displaystyle\int_0^1}\right.} % \begin{array}{llllllllllll} X & \xrightarrow{f} & B \\ \downarrow{g} \\ C \\ \end{array} $$ exist.

## Scope notes

The field carrier and schemes range over an arbitrary common universe. A structure morphism to the spectrum of the field gives the finite-type condition via locally of finite type and quasi compact. The maps are morphisms in Scheme, with Smooth and Surjective as in . Each fibre is the scheme-theoretic fibre over the residue field of a point of the target, with connected space on its underlying topological space. has pushout expresses existence of the pushout in Scheme.

The following material from the source is outside the formal statement. The surrounding remarks on closed immersions and finite morphisms, and the comment referring to Kollár.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030007/mo-377400)

## Verification

Accepted by the official LeftToSolve checker at pin `6ca9cc378a4738392d94fd80020c0c2f87e321ca`. The [Lean statement](statement.lean) has SHA-256 `a8baa4c397695aa09b1c453008727edf632f74246fa400746f5188d1731b8d3e`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-377400)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
