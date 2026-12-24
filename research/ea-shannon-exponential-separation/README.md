# Exponential Separations, Exact Duality, Sub-Banach Extension, and Noncommutative Generalization of the Schatten-Norm Bounds on Entanglement-Assisted Shannon Capacity

- **Author:** Tomás Correia (ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142))
- **Edition:** v1.0 (24 December 2026, 13 pp, AMS `amsart` house style)
- **Zenodo DOI:** [10.5281/zenodo.25603202](https://doi.org/10.5281/zenodo.25603202) (Concept DOI: [10.5281/zenodo.25603201](https://doi.org/10.5281/zenodo.25603201))
- **Canonical Page:** [tomdco.com/research/ea-shannon-exponential-separation](https://www.tomdco.com/research/ea-shannon-exponential-separation)

## Main Results

Building directly on Yinan Li's introduction of the Schatten $p$-norm graph parameters $O_p(G)$ (`arXiv:2612.15316`), this preprint proves six structural and quantitative advances:

1. **Generalized non-Hermitian fitting-matrix bound (Theorem 1):** Every complex (not necessarily Hermitian) fitting matrix $F$ of $G$ gives an explicit upper bound on $O_p(G)$ for all $p \in (0, \infty)$ via Hermitian dilation and optimal singular-value splitting ($\alpha = 1/(p+1)$), interpolating continuously from $\operatorname{rank}(F)$ ($p \to 0^+$) through Li's trace-norm bound ($p = 1$) to all $p > 1$.
2. **Exponential separation and all-$p$ separation (Theorem 2 & Corollary 2.1):** On the connected, co-connected, vertex-transitive graphs $G_m = H_{10m, 2m}$ ($|V(G_m)| = 2^{10m-1}$, complement of the distance-$2m$ graph on the even-weight hypercube), exact Krawtchouk spectral analysis, a Jacobi-matrix Gershgorin bound, and Karamata majorization prove
   $$\vartheta(G_m) \ge 1 + \frac{15}{16\sqrt{2m}} L^{(m-1)/2} = \Omega\!\left(\frac{|V(G_m)|^\alpha}{\sqrt{\log |V(G_m)|}}\right), \qquad \Theta_*(G_m) \le O_p(G_m) \le \frac{\left(10m + (6m)^{\frac{p}{p+1}}\right)^{p+1}}{(4m)^p} = O_p(\log |V(G_m)|)$$
   with $L = 5^{20}/(2^{16} \cdot 9^9) > 15/4$ and $\alpha = (\log_2 L)/20 > 0.09546$ (rate $R(\delta) > 0.10087$ near $\delta \approx 0.146$). This gives $\vartheta(G) \ge 2^{\Omega(\Theta_*(G))}$, the first strict separations $O_p(G) < \vartheta(G)$ for arbitrary $p \ge 2$ (witnessed explicitly at $H_{40,8}$ for $p = 2$ and $H_{50,10}$ for $p = 3$), an $\Omega(\log |V|)$ threshold barrier on reaching $O_p(G) \ge \vartheta(G)$, unbounded polynomial supermultiplicativity of $\Theta_*$, and unbounded two-sided incomparability between $O_p$ and $\vartheta$.
3. **109-vertex separating graph (Theorem 3):** Deleting any triangle $K_3$ from the 112-vertex point graph of $Q^-(5, 3)$ produces $G_{109}$ satisfying $\Theta_*(G_{109}) \le O(G_{109}) \le (95 + 3\sqrt{21})/4 < 2971/109 \le \vartheta(G_{109})$ (complementing an exhaustive exact Bose-Mesner SRG screen on all 154 integer-eigenvalue and 27 conference parameter sets with $|V| \le 111$).
4. **Exact sandwiched-Rényi duality and large-$p$ limit (Theorem 4):** For all $p \in [1, \infty)$ and $q = p/(p-1)$, $O_p^+(G) = \widetilde{\vartheta}_q(G)$ exactly (with $O_1^+(G) = \widetilde{\vartheta}_\infty(G) = \vartheta_2(G)$), proving monotonicity of $p \mapsto O_p^+(G)$, $\limsup_{p \to \infty} O_p(G) \le \vartheta_1(G) \le \overline{\chi}_f(G)$, and $\lim_{p \to \infty} O_p(G) = \vartheta(G)$ whenever $\vartheta(G) = \overline{\chi}_f(G)$ (including the McLaughlin graph and all $Q^-(5, q)$).
5. **Sub-Banach Schatten subadditivity and $(O_p)_{p \in (0, 1)}$ (Theorem 5 & Corollary 5.1):** A Moore-Penrose pseudoinverse isometry and scalar Jensen's inequality for $t \mapsto t^{-p}$ extend Schatten subadditivity to all $p \in (0, \infty)$, placing every $O_p$ ($0 < p < 1$) in Zuiddam's classical asymptotic spectrum of graphs with $\Theta(G) \le O_p(G)$ and $\limsup_{p \to 0^+} O_p(G) \le H_f^{\mathbb{C}}(G)$ (illustrated on $\overline{S_{27}}$ at $p = 1/3$: $O_{1/3}(\overline{S_{27}}) \le 8.2759\dots < 9$).
6. **Noncommutative operator-system extension $O(\mathcal{S})$ (Theorem 6):** Extends $O(G)$ to arbitrary operator systems $\mathcal{S} \subseteq M(n, \mathbb{C})$ with exact classical reduction $O(\mathcal{S}_G) = O(G)$, $\le_*$-monotonicity, tensor submultiplicativity, direct-sum additivity, $\Theta_*(\mathcal{S}) \le O(\mathcal{S})$, exact superdense-coding evaluation $O(\mathbb{C}I_k) = k^2$, and exponential noncommutative separation from the quantum Lovász theta function on $\mathcal{S}_{H_{10m,2m}} \otimes \mathbb{C}I_k$.

## Verification

Run the deterministic zero-float verification suite (`verify/verify_ea_shannon_op.py` + clean-room `verify/verify_ea_shannon_blind.py`):

```bash
bash verify/replay.sh
```

See [REPLAY.md](REPLAY.md) for SHA-256 checksums and detailed verification notes.
