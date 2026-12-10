# Exact Maximum Nakamura Numbers by Player Types: Disproof of a Conjecture of Freixas and Kurz and Separation Across Simple Game Classes

**Author:** Tomás Correia (Independent Researcher, Delft, The Netherlands; ORCID `0009-0002-4052-0142`; `research@tomdco.com`)
**Target Conjecture:** Josep Freixas and Sascha Kurz, *Bounds for the Nakamura number*, *Social Choice and Welfare* **52**(4) (2019), 607-634 (`doi:10.1007/s00355-018-1164-y`, `arXiv:1711.06611v3`), **Conjecture 1** and Open Problem (Section 6).
**Outcome:** Complete Disproof of Conjecture 1 for every $t \ge 5$ and $n \ge t$, exact determination of $\operatorname{Nak}^{\mathcal{T}}(n, t) = \operatorname{Nak}^{\mathcal{C}}(n, t) = n - r(t)$ across all admissible $(n, t)$, exact determination of $\operatorname{Nak}^{\mathcal{S}}(n, t)$ for all $5 \le t \le 22$, exact first separation between complete and general simple games at $t = 7$, and proof of the double-logarithmic regime $\operatorname{Nak}^{\mathcal{S}}(n, t) = n - \Theta(\log_2 \log_2 t)$.

## Overview of Results

Let $\operatorname{Nak}^{\mathcal{T}}(n, t)$, $\operatorname{Nak}^{\mathcal{C}}(n, t)$, and $\operatorname{Nak}^{\mathcal{S}}(n, t)$ denote the maximum Nakamura number over all vetoer-free weighted voting games, complete simple games, and arbitrary simple games on $n$ players partitioned into $t$ desirability equivalence classes. Freixas and Kurz (2019) determined all three quantities for $t \le 4$, posed the determination for $t > 4$ as an open problem, and conjectured (Conjecture 1) that $n - t + 1 \le \operatorname{Nak}^{\mathcal{T}}(n, t) \le n - t + 2$ for sufficiently large $n$.

Define $r(t) := \min\{r \in \mathbb{Z}_{\ge 0} : 2^r + r \ge t\} = \log_2 t + O(1)$, and let $D(k)$ denote the $k$-th Dedekind number ($D(0)=2, D(1)=3, D(2)=6, D(3)=20, D(4)=168$).

1. **Exact Determination for Weighted and Complete Simple Games (Theorem 1.1):** For every $t \ge 5$ and every $n \ge t$ (and for $1 \le t \le 4$ with $n \ge t + 1$, where no vetoer-free complete simple games exist for $n \le t$),
   $$\operatorname{Nak}^{\mathcal{T}}(n, t) = \operatorname{Nak}^{\mathcal{C}}(n, t) = n - r(t).$$
   Conjecture 1 fails for every $t \ge 5$ and every $n \ge t$, with excess $\operatorname{Nak}^{\mathcal{T}}(n, t) - (n - t + 2) = t - r(t) - 2 \to \infty$. The lower bound is realized by an explicit vetoer-free, null-player-free binary-weight voting game $W(n, t)$ via exact bin-packing equivalence (e.g., $W(5, 5) = [21;\; 11, 10, 9, 2, 1]$ with $\nu = 3 = n - 2$ and $W(6, 6) = [33;\; 12, 11, 10, 9, 2, 1]$ with $\nu = 4 = n - 2$). The matching universal upper bound $t \le 2^r + r$ for all complete simple games is proved purely order-theoretically via a canonical threshold cut and an exponential heavy-matching lemma.
2. **Exact $\nu = n - 2$ Threshold and First Separation at $t = 7$ (Theorem 1.2):** Every vetoer-free simple game with $\nu = n - 2$ has at most $7$ player types (proved via Hall's Marriage Theorem when an omissible triple exists and the Tutte-Berge formula for matching number $2$ otherwise). Consequently:
   - $\operatorname{Nak}^{\mathcal{T}}(n, t) = \operatorname{Nak}^{\mathcal{C}}(n, t) = \operatorname{Nak}^{\mathcal{S}}(n, t) = n - 2$ for $t \in \{5, 6\}$ and $n \ge t$;
   - $\operatorname{Nak}^{\mathcal{T}}(n, 7) = \operatorname{Nak}^{\mathcal{C}}(n, 7) = n - 3 < n - 2 = \operatorname{Nak}^{\mathcal{S}}(n, 7)$ for all $n \ge 7$ (first strict separation between $\mathcal{C}$ and $\mathcal{S}$);
   - $\operatorname{Nak}^{\mathcal{S}}(n, t) = n - 3$ for all $8 \le t \le 22$ and $n \ge t$.
3. **Double-Exponential Dedekind Regime for General Simple Games (Theorem 1.3):** Letting $t_{\max}^{\mathcal{S}}(r)$ denote the maximum number of player types of a vetoer-free simple game with $\nu = n - r$, we prove
   $$D(r) - 1 + r \le t_{\max}^{\mathcal{S}}(r) \le D(2r) - 1 + 2r \le 2^{2^{2r}} + 2r$$
   for all $r \ge 2$ (upper bound for all $r \ge 0$), realized by an explicit vetoer-free, null-player-free Dedekind family $G_{\mathcal{S}}(n, t, r)$, yielding the asymptotic double-logarithmic deficit $\operatorname{Nak}^{\mathcal{S}}(n, t) = n - \Theta(\log_2 \log_2 t)$.

## Repository Contents

- `paper.tex` / `paper.pdf`: Publication-ready 15-page LaTeX manuscript and compiled PDF.
- `verify/verify_freixas_kurz_nakamura.py`: Self-contained exact-integer Python verification suite (Python 3 standard library only).
- `VERIFICATION.md`: Detailed log and summary of all exact computational certifications.
- `METADATA.json`: Release metadata, bibliographic anchors, verified author contacts, and Zenodo description.

## Reproducing the Verification and PDF

```bash
python3 verify/verify_freixas_kurz_nakamura.py
pdflatex paper.tex && pdflatex paper.tex && pdflatex paper.tex
```
