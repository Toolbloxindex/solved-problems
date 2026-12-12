# Sharp fixation asymptotics and optimal amplification speed

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Paper on Zenodo](https://doi.org/10.5281/zenodo.25120528) · [Lean 4.33.1 development at `d8e7320`](https://github.com/Toolbloxindex/solved-problems/tree/d8e7320da74011acaeb9870a9916ffd50808bf1c/research/evo-moran-sharp-asymptotics/verify/lean4)

How far can the structure of a graph suppress an advantageous mutant? How long does fixation take when a graph makes extinction unlikely? This Lean library proves a sharp minimum for fixation probability and matching bounds on the time needed for strong amplification.

## Model

The birth-death Moran process runs on a connected simple undirected graph on $n\ge 2$ labelled vertices. A single uniformly chosen vertex starts mutant. Each update samples a parent in proportion to fitness ($r$ for mutants, $1$ for residents) and copies its type to a uniformly chosen neighbor. Unchanged states count as steps.

Write $\rho(G,r)$ for the probability of reaching the all-mutant state and $\epsilon=1-\rho(G,r)$ for extinction probability. The minimum $p_{\min}(n,r)$ ranges over connected graphs of order $n$. The mean absorption time counts steps to either absorbing state. The conditional fixation time averages over runs ending in fixation, so the conditioning also changes the distribution of the initial site.

The library proves existence and uniqueness for the corresponding finite systems in [Model.lean](EvoMoranAsymptotics/Model.lean) and [Times.lean](EvoMoranAsymptotics/Times.lean).

## Compared theorems

For $r>1$, let $a_r(x)=\operatorname{arcosh}(r-(r-1/r)x/2)$. The constants in the suppression results are

$$
I(r)=a_r(0)+\frac12\int_0^1 a_r(x)\,dx,
\qquad
I_2(r,R)=a_R(0)+\frac12\int_0^1\min\{a_r(x),a_R(0)-\operatorname{arcosh}(R/r)\}\,dx .
$$

Write $L=n\log n/\epsilon^2$. The [Challenge](Challenge.lean) and [Solution](Solution.lean) share these six theorem names.

| Lean declaration | Result |
| --- | --- |
| `sharp_min_fixation_asymptotics` | For each $r>1$, $p_{\min}(n,r)=\Theta_r\big((\sqrt{\log n}/n)\exp(2\sqrt{I(r)\log n})\big)$. |
| `universal_suppression_exists` | A single sequence $G_n$, connected for $n\ge2$, gives $\log(n\rho(G_n,r))/\log n\to0$ and eventually $\log(n\rho(G_n,r))\le64\sqrt{\log n\log\log n}$ for each $r>1$. |
| `two_fitness_separation` | $I(r)<I_2(r,R)$ whenever $1<r<R$. |
| `two_fitness_rigidity` | For $1<r<R$, some $\delta>0$ works for every sufficiently large $n$ and every connected $G$. Either $n\rho(G,r)\ge\exp((2\sqrt{I(r)}+\delta)\sqrt{\log n})$ or $n\rho(G,R)\ge n^\delta$. The theorem also gives the polynomial conclusion for eventually connected sequences with $\log(n\rho(G_n,r))/\sqrt{\log n}\to2\sqrt{I(r)}$. |
| `strong_amplification_lower` | For $r>1$, $0<c\le\rho(G,r)$ and $nc^2\ge4$, extinction is positive. Conditional fixation time is at least $L/(256r^4)$ and absorption time is at least $cL/(256r^4)$. |
| `strong_amplification_matching` | A family $G(B,n)$ independent of fitness works for each $r>1$, all $B\ge B_0(r)$ and $n\ge B^2(B+3)$. The graphs are connected, $\epsilon=\Theta_r(1/B)$, both mean times are $\Theta_r(L)$ and the edge count lies between $nB/52224$ and $103nB$. |

## Scope and proof organization

The suppression proof relates fixation to a stationary ancestral process. An escape path estimate gives the lower bound. Layered graphs attain the same scale, including the square root prefactor. The universal sequence allows the tested fitness to grow with the order. The rigidity theorem gives a positive exponent without optimizing it.

The time lower bound uses vertices with small incoming replacement rates. The matching family uses cliques of gates and dyadic groups, a variant of the construction in the paper. Its expansion, extinction, times and edge counts are proved for the same graph. The full two-fitness variational optimization, computational certificates and finite-order case studies are outside this formalization.

## Verification

This port uses Lean 4.37.0-rc1 and [Mathlib at 31ce06e](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With elan installed and the dependencies available, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

The default build checks both modules with warnings treated as errors. Only the six theorem proofs in the Mathlib-only Challenge are placeholders. The Solution imports the proof library and prints the axioms used by each result. The [Comparator configuration](comparator-evo-moran-asymptotics.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [MIT license](LICENSE)
