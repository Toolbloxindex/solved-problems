# Temperature Amplification, Worst Starting Sites, and Conditional Fixation Time in the Moran Birth-Death Process

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Release:** v1.0 (16 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25288343](https://doi.org/10.5281/zenodo.25288343) (Concept DOI: [10.5281/zenodo.25288342](https://doi.org/10.5281/zenodo.25288342))
- **Web Summary:** [tomdco.com/research/moran-bd-temperature-adversarial-time](https://www.tomdco.com/research/moran-bd-temperature-adversarial-time)

## Summary

This release resolves Open Problems 1, 2, and 3 of Josef Tkadlec's Ph.D. thesis (*Evolutionary dynamics on graphs*, IST Austria, 2020, Section 1.5) and the conditional fixation-time lower-bound question of Tkadlec, Pavlogiannis, Chatterjee, and Nowak (*Commun. Biol.* 2, 2019) for the Moran Birth-death process at beneficial fitness $r > 1$ on strongly connected weighted directed graphs:

1. **No adversarial every-node amplifiers (Open Problem 3, negative):** Via a reproductive-value product submartingale $M(S) = \prod_{i \in S} (1 + (r - 1) v_i)^{-1}$, every strongly connected weighted digraph (allowing self-loops) satisfies $\min_i p(\{i\}) \le q_N = \rho_r(K_N)$, with equality if and only if the graph is isothermal.
2. **Universal uniform dominance over temperature placement (Open Problem 1, negative):** Via coalescing-branching intersection duality $p(S) = \Pr_\pi(A \cap S \ne \varnothing)$ and a relative-entropy flux identity against $\nu(A) = (r - 1)^{|A|}$, every strongly connected weighted digraph (allowing self-loops) satisfies $\rho^\mathrm{temp} \le \rho^\mathrm{unif}$ for all $r > 1$, with equality if and only if the graph is isothermal.
3. **Loop-free temperature amplifiers, minimum order, and sharp supremum (Open Problem 2, positive):**
   - Two copies of $K_4$ joined by a single bridge form an unweighted, undirected, loop-free 8-vertex temperature amplifier precisely on a unique beneficial fitness interval $(r_-, r_+)$ with $r_- \in (6/5, 5/4)$ and $r_+ \in (9/5, 19/10)$ (explicitly at $r = 3/2$: $\rho^\mathrm{temp} \approx 0.347962 > 2187/6305 \approx 0.346868$), alongside a second 8-vertex unweighted witness.
   - Four is the minimum possible order even with arbitrary real directed weights: the symmetric 4-vertex path with conductances $(1 - t, t, 1 - t)$ and $t = (r - 1)/(3 r^2)$ strictly amplifies temperature initialization for every prescribed $r > 1$, while no fixed loop-free graph amplifies for all $r > 1$ simultaneously and no 3-vertex loop-free weighted digraph amplifies temperature (or is a faster uniform amplifier than $K_3$) for any $r > 1$.
   - Over all loop-free strongly connected weighted digraphs (even restricted to positive symmetric conductances), $\lim_{N \to \infty} M_N(r) = r/(r + 1)$ pointwise for every fixed $r > 1$.
4. **Universal conditional fixation-time lower bound (Problem C2, negative):** Across all strongly connected weighted digraphs (including arbitrarily strong suppressors and self-loops), $\liminf_{N \to \infty} \tau_r^\mathrm{unif}/(N \log N) \ge 2/r$ individual steps.
5. **Fixed-size faster amplifiers (Problem C1, partial):** The unweighted 4-vertex diamond strictly beats the uniformly self-looped complete graph $K_4^\circ$ in both probability and conditional time for all $r > 1$, while loop-free faster amplifiers against $K_N$ remain open in general and are excluded for all $r > 1$ across all real loop-free weights at $N = 3$, all 83 unweighted digraphs at $N = 4$, and all 21 unweighted undirected graphs at $N = 5$.

## Contents

- `paper.pdf` (8 pages, `amsart` [10pt,a4paper,reqno]; SHA-256 `a9fe6c17fca1d34bf7b45e8503665064542cf148001b4113e4fc19796275123e`)
- `paper.tex` (complete LaTeX source)
- `verify_moran_amplifiers.py` (standalone float-free Python 3 certificate, 517 lines; SHA-256 `66cb7adb2180f524bfa2125b9e842e202c33881bea758dda0a0ccd4b2d64c28d`)
- `REPLAY.md` (independent replay instructions and recorded SHA-256 / RSS logs)
