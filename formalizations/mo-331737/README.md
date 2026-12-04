# Embed FPPF group scheme into smooth one: formal statement

[Source problem](https://mathoverflow.net/questions/331737) (2019)

The problem asks, “Can we embed $G$ into a smooth group scheme over $A$?” Here $A$ is an arbitrary ring and $G$ is an affine commutative FPPF group scheme over $A$. The claim is that there exists such a smooth group scheme over $A$ and an embedding of $G$ into it over $A$.

## What the formal statement says

Over every commutative ring $A$ with identity, each commutative group scheme $G$ whose structure morphism to $\operatorname{Spec}A$ is affine, flat, surjective, and locally of finite presentation admits a homomorphism to a smooth group scheme $H$ over the same base. The underlying morphism $G\to H$ is a closed immersion.

## Scope notes

Rings are commutative unital rings, including the zero ring, represented by comm ring cat. Group schemes over $A$ are group objects in Over (Spec A), with products given by fiber products over Spec A. The source is a comm grp and the target is a Grp. Affineness is affine hom for the source structure morphism. FPPF means flat, surjective and locally of finite presentation. Smoothness is Smooth for the target structure morphism. An embedding is a group-scheme homomorphism over the base whose underlying scheme morphism is an closed immersion.

The following material from the source is outside the formal statement. The problem comment's Zariski-local embedding result for finite flat group schemes over noetherian bases into projective abelian schemes.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175128)

## Verification

Accepted by the official LeftToSolve checker at pin `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. The [Lean statement](statement.lean) has SHA-256 `1e0b965641c3aebf6bab7679d8f10e62ab1cc90ef65b0c6e45e4d76c46e405af`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-331737)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
