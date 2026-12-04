# Nondegeneracy of the integral on the sum of two left coideal subalgebras: formal statement

[Source problem](https://mathoverflow.net/questions/511383) (2026)

The setup is a finite-dimensional semisimple Hopf algebra over the complex numbers, a nonzero integral in its linear dual, and any two left coideal subalgebras \(L\) and \(K\). Is the restriction $\lambda|_{L+K}$ necessarily nondegenerate?

## What the formal statement says

Let $H$ be a finite-dimensional semisimple complex Hopf algebra and let $\lambda\colon H\to\mathbb C$ be a nonzero linear functional with $(\mathrm{id}\otimes\lambda)\Delta(h)=\lambda(h)1$ for every $h\in H$. For any two unital subalgebras $L,K\subseteq H$ satisfying $\Delta(L)\subseteq H\otimes L$ and $\Delta(K)\subseteq H\otimes K$, the bilinear form $(x,y)\mapsto\lambda(xy)$ is nondegenerate on the vector-space sum $L+K$, with multiplication taken in $H$.

## Scope notes

The base field is \(\mathbb C\). The algebra uses hopf algebra, finite dimensional, and semisimple ring. The dual integral is a complex-linear functional satisfying \((\mathrm{id}\otimes\lambda)\Delta(h)=\lambda(h)1\), the left integral convention in the source answer. A left coideal subalgebra is a unital Subalgebra with \(\Delta(L)\subseteq H\otimes L\), where the tensor product is over \(\mathbb C\) and the inclusion is interpreted as the image of the tensor map induced by \(L\hookrightarrow H\). The sum is the supremum of the underlying submodules. Nondegeneracy means nondegenerate for the form \((x,y)\mapsto\lambda(xy)\) with both arguments restricted to that submodule and multiplication taken in \(H\).

The following material from the source is outside the formal statement. The cited facts about the form on \(H\), the trace and individual coideal subalgebras, the application to finiteness of left coideal subalgebras, the \(C^*\)-Hopf algebra problems and star-stable special case, and the answer's special case where one subalgebra is a Hopf subalgebra.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `265a623cd4aaaa17e6fb1dfbdce6b8438f0ad188`. The [Lean statement](statement.lean) has SHA-256 `d93bc7395105eb6d7c04592c859de496ce35fa23c3dde137dec50a4810d328ca`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-511383)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
