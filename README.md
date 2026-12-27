# Exact topological inducibility of $E_6^3$ and disproof of the arity-dependence conjecture

For the six-leaf even ternary rooted topological tree $E_6^3 = (C_2, C_2, C_2)$ whose root has three cherry children, every finite rooted topological tree $T$ with $n = |T|$ leaves contains at most $(n^6 - n) / 5808$ leaf-induced copies of $E_6^3$ (strictly fewer for every $n \ge 2$). Complete ternary trees $T_h^{(3)}$ and explicit strictly $d$-ary augmentations achieve asymptotic density $15/121$, establishing
$$
i_d(E_6^3) = I_d(E_6^3) = J(E_6^3) = \frac{15}{121}
$$
for every integer $d \ge 3$. This refutes Conjecture 1 of Czabarka, Dossou-Olory, Székely, and Wagner (*Discrete Mathematics* 343(2), 2020) across every nontrivial arity $d \ge 3$ and answers Question 2 of Dossou-Olory and Wagner (*Quaestiones Mathematicae* 42(6), 2019) affirmatively.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25052232](https://doi.org/10.5281/zenodo.25052232) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/czabarka-dossou-olory-szekely-wagner-dary-tree-inducibility/verify/lean4) · [MIT license](LICENSE)

## Statements

Let `TopoTree` denote finite rooted topological (series-reduced) trees where every internal vertex has outdegree at least $2$, with unordered rooted isomorphism `TopoTree.Iso`, leaf-induced subtree `TopoTree.restrictOpt`, copy count `TopoTree.copyCount`, density `TopoTree.density`, and `Filter.limsup` inducibilities `strictInducibility` ($i_d$), `dAryInducibility` ($I_d$), and `topoInducibility` ($J$), as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `czabarka_univ_copyCount_bound` | For every finite rooted topological tree $T$, $5808 \, c(E_6^3, T) \le |T|^6 - |T|$, with strict inequality for every $|T| \ge 2$. |
| `czabarka_completeTernary_exact_and_asymp` | For complete ternary trees $T_h^{(3)}$ with $n = 3^h$ leaves, $c(E_6^3, T_h^{(3)}) = (n^6 - n)/5808 - (n^5 - n)/640 + (n^4 - n)/208 - (n^3 - n)/192$, $\gamma(E_6^3, T_h^{(3)}) = 15/121 + (711/968) \cdot 3^{-h} + O(3^{-2h})$, and $\gamma(E_6^3, T_h^{(3)}) \to 15/121$. |
| `czabarka_inducibility_E63_exact` | For every integer $d \ge 3$, $i_d(E_6^3) = I_d(E_6^3) = J(E_6^3) = 15/121$. |
| `czabarka_disproof_CDSW20_conj1` | For every $d \ge 3$, it is false that every $d$-ary tree $D$ with $i_k(D) = i_d(D)$ for all $k \ge d$ is binary. |
| `czabarka_affirmative_DW19_question2` | There exists a rooted topological tree $S$ that is neither a star nor binary with $J(S) = 15/121$. |

[TopoTree.lean](CzabarkaDaryTree/TopoTree.lean) formalizes rooted topological trees and leaf-induced subtrees. [Recursion.lean](CzabarkaDaryTree/Recursion.lean) proves the exact root-splitting recursion directly from `restrictOpt`. [Inequality.lean](CzabarkaDaryTree/Inequality.lean) proves the homogeneous degree-6 inequality via merging and an exact integer sum-of-squares identity. [UpperBound.lean](CzabarkaDaryTree/UpperBound.lean), [LowerBound.lean](CzabarkaDaryTree/LowerBound.lean), and [Inducibility.lean](CzabarkaDaryTree/Inducibility.lean) establish Theorem 1 and Corollaries 1 and 2, while [NonVacuity.lean](CzabarkaDaryTree/NonVacuity.lean) certifies concrete controls and sharpness at $d = 2$.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [CzabarkaDaryTree](CzabarkaDaryTree.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-czabarka-dary-tree-inducibility.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
