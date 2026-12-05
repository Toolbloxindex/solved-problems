# Stage 1 research probe — Erdős’s 1949 largest-term problem

## 1. Literature map

See [LITERATURE.md](LITERATURE.md) for full references and verification. Erdős posed the problem in 1949. Best–te Riele (1976) settled part (i), found 33 examples for part (ii), and left infinitude open. Mehdi-Nezhad–Rahimi §5, Theorem 9 (2026), is the best exact same-domain baseline found: precisely 50 pairs for \(m<10^{399}\), with global minimum \((1121626023352385,777451915729368)\). Their Corollary 13 identifies an equivalent continued-fraction infinitude problem. Date-filtered 2024–2026 searches on arXiv and title search on zbMATH found no external pre-emption; the literature search is not exhaustive. The 2026 authors are active on this exact problem. The distinct Erdős–Moser equality and the \(n\)-bounded \(A_2\) census are not the comparison domain.

## 2. Precise rung and justification of coverage

The target is the complete census in [RESULT-1.md](RESULT-1.md): \(3\le m<10^{1000}\), \(n\ge1\) integers, both strict inequalities as stated there. Write \(\ell=\log 2\), \(q=2m-3\), \(\delta=m(q/2-n/\ell)\). For each \(m\), let \(\kappa_m\) solve \(\sum_{k<m}(k/m)^{\kappa_m}=1\); the left side is strictly decreasing from \(m-1\) to 0 on the nonnegative axis. Define \(\gamma_m=m(q/2-\kappa_m/\ell)\), so the second test is \(\delta>\gamma_m\). We import two results from [Mehdi-Nezhad–Rahimi, arXiv:2610.39315v2](https://arxiv.org/html/2610.39315v2): Theorem 6.6 gives \(\gamma_m>0\) for \(m\ge3\); Theorem 5.5 gives, for \(m\ge10^5\),
\[
 \gamma_0-87/m<\gamma_m<\gamma_0+116/m,\qquad \gamma_0=25/12-3\ell.
\]

**Completeness (Proposition 8 of the census paper; direct check with a tighter bound).** If both tests hold then \(r=2n/q<\ell\). The first test says \(n\log((m-1)/(m-2))>\ell\), equivalently \(r(1+R_q)>\ell\) with \(R_q=\sum_{i\ge1}q^{-2i}/(2i+1)\), by the atanh series. Thus
\[
 0 < q^2(\ell-r) < \ell q^2R_q \le \ell\left(\frac13+\frac1{5(q^2-1)}\right)
 \le \frac{43}{120}\ell < \frac14,
\]
using \(q\ge3\) and the certified \(\ell<25/36\). Reduce \(r=p_j/q_j\) with \(t=\gcd(2n,q)\); \(t\) is odd, so the numerator remains even and denominator odd. Legendre’s criterion applies since \(q_j\le q\); the convergent index is even (we start with \(p_0/q_0=0/1\)). For this convergent,
\[
 q^2(\ell-r)=\frac{t^2}{\alpha_{j+1}+q_{j-1}/q_j},\qquad \alpha_{j+1}+q_{j-1}/q_j<a_{j+1}+2.
\]
So \(4t^2<a_{j+1}+2\). For comparability with Theorem 9 the census tests the weaker **\(2t^2<a_{j+1}+2\)**; the tighter cap is a cross-check and a future optimization, not needed to get the counts. For \(m<10^e\) we have exactly \(q\le Q_e=2\cdot10^e-5\); every possible odd \(t\) is enumerated up to \(\min(\lfloor Q_e/q_j\rfloor,\lfloor\sqrt{\lfloor(a_{j+1}+1)/2\rfloor}\rfloor)\). Test every even \(j\) with positive even \(p_j\) and odd \(q_j\) through the first denominator strictly above \(Q_e\); that last partial quotient is needed to cap multipliers for the preceding convergent. Subsequent denominators strictly increase. Each candidate recovers \((m,n)=((tq_j+3)/2,tp_j/2)\); membership is then verified independently of the necessary filter.

**Exact arithmetic and sign checks.** The generator encloses \(\ell\) by rounding down the terms of \(2\operatorname{atanh}(1/3)\) in fixed-point integer arithmetic; it adds one unit per term and one for the geometric tail. Continued-fraction quotients common to both rational endpoints give a certified prefix. For the first test, the generator uses the §5 threshold \(\delta<h_m\). For \(x=1/(m-1)\) the Gregory expansion gives \(h_m=m\sum_{i\ge2}|G_i|x^{i-1}\). It follows from integrating \((1-x)^u\) over \(0\le u\le1\); \(|G_2|=1/12\) and \(|G_i|\le 1/i\) since \(G_i=\int_0^1 {u\choose i}\,du\). This makes \([mx/12,mx/12+mx^2/(3(1-x))]\) an enclosure for \(h_m\). Monotonicity gives rational enclosures for \(\delta\) and \(\gamma_0\), so all remaining comparisons use the two-sided \(\gamma_m\) bound above. Candidates with \(m<10^5\) use integer powers directly. The code aborts on any unresolved comparison; no fallback to floating point.

The replay implementation differs: it encloses \(\ell=2\operatorname{atanh}(1/5)+2\operatorname{atanh}(1/7)\) on a binary scale, proves the *entire* prefix by placing its interval strictly inside the last CF cylinder, re-enumerates every odd \(t\) by testing the two defining inequalities, and checks the first sign from the direct \(\operatorname{atanh}(1/q)\) expansion and its geometric tail. For the second sign it compares \(3\ell^2+A\ell\) with \(mn\), where \(A=mq/2-25/12-c/m\), with \(c=116\) for the sufficient pass test and \(c=-87\) for the sufficient fail test. Both polynomials are increasing over the positive enclosure for \(m\ge10^5\); endpoint comparisons therefore follow from the same analytic dependency, but without the generator's interval arithmetic path. With the strict analytic enclosures, accepting an inequality at an exact endpoint does not misclassify equality. The only small candidates in either official run are \((3,1),(140,96),(1147,794)\), all failing the first inequality, including the exact equality at \((3,1)\).

## 3. Prototype and reproduction

| Strict cutoff | First excluded convergent index (denominator digits) | Parity-compatible rows | Tested odd multipliers | First fails | Second fails after first passes | Pairs |
|---|---:|---:|---:|---:|---:|---:|
| \(10^{399}\) | 809 (401) | 135 | 149 | 98 | 1 | **50** |
| \(10^{1000}\) | 1974 (1001) | 306 | 374 | 237 | 7 | **130** |

Rows count all positive parity-compatible convergents before the stop, even if none of their odd multipliers pass the cap. The 50-pair census has been reconstructed independently of the preprint's decimal sign checks and matches the printed count, first pairs, 149 candidate count, the lone failure at \((658,1)\), and other published anchors (`data/controls.txt`). This is not an external 50-row file comparison: the run calculates the list from the paper's reduction and independently checks all its entries. The two exact runs at the 1000-digit cutoff agree on the whole table and every classification; filtering it at the old cutoff reproduces the old table exactly. The tighter quarter-cap would retain 59 and 157 candidates, respectively, including all the pairs. The first new pair in order of \(m\) is the row \((j,t)=(824,1)\), whose \(m\) has 409 digits; the last is \((1958,1)\), with 994-digit \(m\). Full exact integers, including each stopping denominator, are in `data/`.

## 4. Feasibility

Single-process CPython 3.14.4 under WSL2, Intel i5-10400, 12 logical CPUs visible rather than the 16 in the brief; measured available memory was about 20 GiB at the timing run. All computation used `nice -n 10`, one computation process at a time. See [`data/timing.txt`](data/timing.txt) for three generation trials per cutoff plus one replay:

| Cutoff exponent | Generation median wall | Replay wall | Replay CPU (user + system) |
|---:|---:|---:|---:|
| 100 | 0.07 s | 0.07 s | 0.07 s |
| 399 | 0.10 s | 0.12 s | 0.11 s |
| 1000 | 0.37 s | 0.54 s | 0.53 s |

From 399 to 1000 the number of tested multipliers rose 2.51×, median generation time 3.7× and replay time 4.5×. The main growth drivers are count and precision of CF/sign operations; these measurements are too small for a reliable asymptotic fit. The requested next rung (399 → 1000) took about **0.9 CPU-second** for one generation plus one replay, with peak RSS **18,656 KiB** (no parallelism necessary); the four primary data artifacts total 216,906 bytes. For planning only, scaling the 1000 cost quadratically to cubically in exponent would put a conditional \(e=10000\) run at roughly 1.5–15 CPU minutes; this is not a measurement or a bound, and unusually large partial quotients or ambiguous signs could change it.

## 5. Gate recommendation

**CONTINUE to independent red-team review now (`REQUEST_REDTEAM`).** The larger cutoff met all coverage and sign criteria, with 80 new pairs on exact comparison and a replay below one second. The result justifies tier B as a material range improvement of the exact 2026 census (§2 M1/M2, see `STAGE-1.md`); it is not a solution to the infinitude problem or evidence for a deterministic distribution theorem. The 130 count is close to the source's heuristic prediction (about 127 at this cutoff), but the heuristic assumes unproved CF statistics for \(\log 2\). After red-team, a better next rung than a bare larger count is a streaming certificate with exact diagnostics on the parity-filtered threshold and odd-multiplier contributions, or a self-contained/formalized analytic dependency. Do not spend the long-run budget on cutoffs alone without choosing a concrete question about those diagnostics.

## 6. Verifiability, provenance and limits

Run from the campaign root (`mkdir -p .scratch` before controls on a clean checkout):

```sh
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -B code/verify.py 399 1000
mkdir -p .scratch
nice -n 10 python3 -B code/check_controls.py
sh code/benchmark.sh  # optional; generates fresh files and diffs official outputs
```

The JSON records exact fixed-point log endpoints and scale, every quotient through the first denominator above \(Q_e\), and all eligible rows, caps and dispositions in implicit odd-multiplier order. The TSV enumerates successes sorted by \(m,n\); the verifier checks each line and completeness. The reproducers only use the Python standard library. The tampering controls reject a wrong final quotient, wrong stop denominator, missing parity row, altered disposition and missing output pair. SHA-256 binds the data/replay code, not the mathematical arguments. These are integer/rational certificates, not SAT/DRAT or ILP problems. A formalization could state on `ℕ` that for `3 ≤ m ∧ m < 10^1000 ∧ 1 ≤ n`, `2*(m-2)^n < (m-1)^n ∧ (∑ k ∈ Finset.Ico 1 m, k^n) > m^n` iff `(m,n)` occurs in a parsed finite table. Prove the CF/cylinder and rational endpoint implications in Lean, then use a reflected checker for the arithmetic; Theorems 5.5 and 6.6 still need proof or explicit treatment as dependencies, not axioms hidden behind the checker.

**Verification limit:** machine-reviewed only. Both executable paths rely on the same two analytic theorems and standard continued-fraction facts. The analytic proofs have not been independently formalized or fully audited here. The second implementation is algorithmically independent of the generator, not a separate human or agent review. No public contact, posting or publication.

AI use: OpenAI Responses API, `gpt-6.2-sol high` (task provenance), for literature triage, reduction, software, replay and report, 2026-12-05 UTC. Stage API spend: not exposed to this session; no dollar/token estimate recorded as actual. The PLAN header’s pre-stage `spent_points: 0` is not a measurement of stage spend.
