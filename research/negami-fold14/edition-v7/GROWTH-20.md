# Growth and limits of the Negami semi-cover search

5 December 2026 UTC · Stage 20 · Internal analysis of archived receipts

## Fold-by-fold growth

Write $n$ for ambient fold, $h$ for negative core fold, $t$ for positive triangle count and $s=h+t$. For the sum $L$ of long octahedral lift lengths, the bound is

$$6n+3\le L\le24(n-\min s),\qquad S_{\rm old}(n)=\left\lfloor\frac{6n-1}{8}\right\rfloor.$$

Stage 16 gives $S_{16}(n)=\lfloor3n/4\rfloor-1$ for even $n\ge10$. Stage 20 adds $h$ even and $h/2\le t<h$ in a genuine extraction. The table separates historical frontier measurements from today's arithmetic. Historical counts omit earlier certified scores. In the revised strata column, `s: h` lists the possible $h$ at each score $s$, with $t=s-h$. At 26 and 28 the revised column is a hypothetical length-only search. The earlier announced six-divisibility theorem makes those ambient folds impossible, with an independent certificate in Stage 17. [Length count](STRUCTURAL-11.md#long-lifts-and-the-finite-domain) · [Stage 16](STRUCTURAL-16.md) · [Six-divisibility certificate and priority](STAGE-17.md) · [Core parity](STRUCTURAL-20.md)

| $n$ | Old / Stage 16 cutoff | Historical new scores | Historical raw rows | Historical post-Hall cases | Revised frontier strata `s: h` | Post-Hall in revised strata |
|---:|:---:|:---|---:|---:|:---|:---|
| 14 | 10 / 9 | 8–10 | 1,696 | 14 | `9: 6` | 0, exact from prior receipt |
| 16 | 11 / 11 | 11 | 6,304 | 74 | `11: 6` | 74, exact |
| 18 | 13 / 12 | 12–13 | 176,192 | 858 | `12: 8` | 228, exact |
| 20 | 14 / 14 | 14 | 1,137,664 | 1,555 | `14: 8` | 1,555, exact |
| 22 | 16 / 15 | 15–16 | 27,989,696 | 24,632 | `15: 8,10` | 9,516, exact |
| 24 | 17 / 17 | 17 | 56,863,744 | 35,486 | `17: 10` | 35,486, exact |
| 26 | 19 / 18 | 18–19, raw census | 1,763,372,160 | Unmeasured in full | `18: 10,12` | Ambient fold excluded by six-divisibility |
| 28 | 20 / 20 | 18–20, raw coverage through 19 | ≥1,763,372,160 | Unmeasured in full | `18: 10,12`; `19: 10,12`; `20: 12` | Ambient fold excluded by six-divisibility |
| 30 | 22 / 21 | 18–21, raw coverage through 19 | ≥1,763,372,160 | 834 in the archived score-18 sample | `18: 10,12`; `19: 10,12`; `20: 12`; `21: 12,14` | 834 in the same sample, no complete Hall count |

The raw counts through score 19 for folds 26–30 are the **same intrinsic inventory**, and the repeated subtotal is never summed across folds. In that inventory the revised score-18 and score-19 strata have 198,451,136 and 306,587,328 raw rows, respectively, before applying the three color balances. The Stage 17 sample covers 103 maps and 813,504 raw rows in the revised score-18 strata, 0.410% of the 198,451,136. It kept 604 cases at $(10,8)$ and 230 at $(12,6)$. All 834 failed the inherited disk checks in that sample. For example, `[12,105,381,[1,1,1,2,1]]` is in the quota relaxation and fails the chart on face 4. The sample and the raw counts provide no complete Hall or disk result for any score from 18 through 21. [Fold 14](RESULT.md#results-and-controls) · [Fold 16](RESULT-v2.md) · [Fold 18](RESULT-v3.md#43-results-and-cost) · [Fold 20](STAGE-9.md) · [Fold 22](p1s10/hall.log) · [Fold 24](p1s11/hall.log) · [Scores 18–19 raw census](p1s16/workload-matching18-19.log) · [Score-18 sample](p1s17/pilot/quotas.json) · [Sample disk decisions](p1s17/pilot/disks.jsonl)

| $n$ | Map and Hall CPU seconds | Disk CPU seconds | Basis |
|---:|---:|---:|:---|
| 14 | Combined | 72.33 combined | Primary replay, map/Hall/disk split unavailable |
| 16 | 17.84 | 18.85 | Primary tree-first search, including earlier score-10 control |
| 18 | 56.12 | 214.63 | Primary inventory and disk/join pass |
| 20 | 63.58 | 22.59 | Primary inventory, conditioned disk pass |
| 22 | 432.01 | 381.35 | Primary Hall driver, conditioned disk pass |
| 24 | 1,006.07 | ≈236 | Primary Hall driver, chart and support traversal |
| 26 | 109.25 for raw score 18, 529.19 for alternate raw scores 18–19 | — | Reused raw census, without full Hall or disks |
| 28 | Same shared raw receipts through score 19 | — | Score-20 timing unavailable |
| 30 | 110.94 for the full old score-18 map inventory, then 27.69 Hall on 153 sampled maps | 9.32 on that sample | Stage 17 pilot, same shared raw receipts through score 19 |

The CPU values reflect different exact engines and include setup where the receipts do. The table reports archival measurements, without filling unmeasured cells by extrapolation. [Fold-14 run](p1s2/RUN.json) · [Fold-16 run](p1s5/RUN.json) · [Fold-18 run](p1s7/RUN.json) · [Fold-20 run](p1s9/RUN.json) · [Fold-22 run](STAGE-10.md) · [Fold-24 run](STAGE-15.md) · [Score-18 primary census](p1s16/workload-primary18.log) · [Score-18/19 alternate census](p1s16/workload-matching18-19.log) · [Stage 17 pilot timing](p1s17/pilot.log)

## Trend and the first unresolved frontier

Least-squares fits on base-two logs give $\log_2(\text{raw rows})\approx-12.43+1.632n$ over the six measured frontiers 14–24 ($R^2=0.979$), and $\log_2(\text{post-Hall cases})\approx-12.39+1.179n$ ($R^2=0.970$). Those slopes correspond to factors 9.60 and 5.13 per two folds. Map-plus-Hall CPU, fit from 16 through 24 where that phase is timed, gives $\log_2(\text{seconds})\approx-7.64+0.729n$ ($R^2=0.948$), a factor 2.75 per two folds. These short fits describe the historical workload under changing score windows and algorithms. The actual raw jump from score 17 to 18 is 8.90×, followed by 2.49× from score 18 to 19. The score-18 sampled retention fraction cannot substitute for a full Hall count because the maps were deliberately sampled by stratum and reduced size. [Fit replay](p1s20/growth.py) · [Fit receipt](p1s20/growth.log)

**What extends to all folds.** The Stage 16 score inequality and Stage 18 strict half-fold inequality already hold uniformly in their stated even-fold ranges. Stage 20 makes the half-fold conclusion and its coupling to the score cutoff follow from the original length bound alone. If $h=2k$, then $s\ge3k$, so a score-bounded extraction has

$$h\le 2\left\lfloor S_{\rm old}(n)/3\right\rfloor
 =\begin{cases}n/2-2,&n\equiv0\pmod4,\\ n/2-1,&n\equiv2\pmod4.\end{cases}$$

The Stage 16 cutoff gives the same core-fold bound and a possibly stricter score on that same extraction. The two bounds still scale linearly. At $n=30$, they admit seven new strata, and the archived quota witness above shows that the relaxation survives at the first open ambient fold. A full fixed-fold elimination still requires disk geometry, further necessary structure, or an ambient extension obstruction. [Stage 16](STRUCTURAL-16.md) · [Stage 18](STRUCTURAL-18.md) · [Joint bound](STRUCTURAL-20.md)

**Where the proofs stop.** Stage 16's annular contradiction uses the hypothesis $s_{\min}\ge 3j+1$ at $n=4j+2$, giving $L-6n\le12$. To remove the new top score $3j$, the same argument gives only $L-6n\le36$. At $n=4j$, the analogous attempt gives $L-6n\le24$. The selected-leaf incidence count no longer saturates those budgets. At 30, the scalar values $s_{\min}=21$, $L/3=64$ and family totals $16,16,16,16$ respect the length inequalities and allow eight bad leaf boundaries with total bad incidence 24. This is a witness to slack in the inequalities, without an ambient graph claim. Stage 18's saturation starts from every core using at least half the apices. Below that threshold, distinct minimal disks can leave unused apices and the spoke argument admits several curves in a family. Stage 20's parity gives a common low-core witness, but the quota relaxation still contains the Stage 11 weighted prisms. Their growth $2^{n/8-O(\log n)}$ and the singly exponential encoding upper bound give $2^{\Theta(n)}$ for the cumulative balance and quota relaxation. The prescribed prism fillings already fail Stage 12's geometry. This leaves the asymptotic size after the disk constraints open. [Stage 16 saturation](STRUCTURAL-16.md#4-the-equality-case) · [Stage 18 saturation](STRUCTURAL-18.md#1-saturation-under-the-high-core-assumption) · [Exponential family](STRUCTURAL-11.md#search-growth-and-next-test) · [Prism disk obstruction](STRUCTURAL-12.md)

The exact evidence supports a structural next stage around the case $t=h/2$. In that case the zero faces cover every contracted vertex and bounded zero faces are empty. This constrains two of the seven strata directly, with no new fold enumeration. Folds 26 and 28 follow from the Stage 17 theorem credited to the van Dobben de Bruyn–Roberson announcement. The stage record and computations remain internal. OpenAI Codex (GPT-6 family) assembled the data and fit, and verified the arithmetic from the receipts in the same session.
