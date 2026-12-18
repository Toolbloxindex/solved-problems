# Statement Fidelity Audit (`paper.tex` to Lean 4)

This document maps every numbered theorem, proposition, lemma, corollary, remark, equation, and certificate table in `paper.tex` (Version 2.0, 17 December 2026) to its exact Lean 4 formalization, confirming faithful mathematical definitions and hypotheses with zero weakenings or spurious assumptions.

## 1. Core Definitions

| Paper Object | Paper Reference | Lean 4 Definition | File |
| -- | -- | -- | -- |
| Partial transpose `Gamma = Theta_d ⊗ id_d` | Sec. 1, line 74 | `partialTranspose` | `Bipartite.lean` |
| Partial traces `Tr_1`, `Tr_2` | Sec. 1, line 74 | `partialTrace₁`, `partialTrace₂` | `Bipartite.lean` |
| `t_d = cot(pi/(2d))`, `k_d = t_d / d` | Sec. 1, line 76 | `tVal`, `kVal` | `Bipartite.lean` |
| Schatten norms `‖·‖_1, ‖·‖_2, ‖·‖_infty` | Sec. 1, line 78 | `traceNorm`, `hsNorm`, `opNorm` | `MatrixAnalysis.lean` |
| Diamond norm `‖Psi‖_◇ = sup_{n>=1} sup_{‖Z‖_1=1} ‖(Psi ⊗ id_n)(Z)‖_1` | Sec. 2, line 132 | `diamondNorm` | `Bipartite.lean` |
| Normalized transposition ratio `a(Phi)` | Sec. 1, line 80 | `transpositionRatio` | `Bipartite.lean` |
| `alpha_HPTA(d)`, `alpha_CPTP(d)`, `alpha_unitary(d)` | Sec. 1, line 82 | `alphaHPTA`, `alphaCPTP`, `alphaUnitary` | `Bipartite.lean` |
| Universal suprema `alpha_CPTP^*`, `alpha_HPTA^*` | Sec. 1, line 82 | `alphaCPTPStar`, `alphaHPTAStar` | `Bipartite.lean` |
| `beta(d)`, `beta_1(d)`, `beta_rank2(d)` | Sec. 1, lines 84-87; Sec. 3 | `beta`, `betaOne`, `betaRankTwo` | `Bipartite.lean` |
| Rotated regular `d`-gon spectrum | Thm. 1(i), Prop. 3.2 | `IsRotatedRegularPolygon` | `UnitaryClass.lean` |
| Maximally entangled bipartite vector | Thm. 1(i), Prop. 3.2 | `IsMaximallyEntangled` | `UnitaryClass.lean` |
| Negativity `N(rho)` and log-negativity `E_N(rho)` | Sec. 8, Cor. 1.2 | `negativity`, `logNegativity` | `Consequences.lean` |

## 2. Numbered Theorems, Propositions, Lemmas, Corollaries, and Remarks

| Paper Result | Label | Lean 4 Declaration(s) | Module | Fidelity Check |
| -- | -- | -- | -- | -- |
| Theorem 1 (full statement) | `thm:main` | `theorem_1` | `Main.lean` | Exact conjunction of Eq. (1.1), Part (i), Part (ii), Part (iii) |
| Theorem 1, Eq. (1.1) | `eq:chain` | `main_chain` | `Main.lean` | Exact chain `k_d = alpha_unitary(d) <= alpha_CPTP(d) = beta_1(d) <= alpha_HPTA(d) = beta(d) < 3289/5000` for all `d >= 2` |
| Theorem 1, Part (i) | `thm:main` | `main_part_i` | `Main.lean` | Exact `d >= 3` iff unitary maximizer classification, `beta_rank2(d) = k_d`, and rank-two extremizer classification |
| Theorem 1, Part (ii) | `thm:main`, `tab:summary` | `main_part_ii` | `Main.lean` | Exact `d = 2` equality to `1/2` (attained by every non-identity qubit unitary) plus sharp bounds for `d = 3, 4, 5, 6` with `beta 3 < 0.63275 < 2/pi` |
| Theorem 1, Part (iii) | `thm:main` | `main_part_iii` | `Main.lean` | Exact `2/pi <= alpha_CPTP^* <= alpha_HPTA^* <= 3289/5000 < 2/3 < 1/sqrt 2` |
| Abstract gap closure (`> 69.95%`) | Abstract | `gap_closed_gt_6995_percent` | `Main.lean` | Exact inequality `(1/sqrt 2 - 3289/5000) / (1/sqrt 2 - 2/pi) > 6995/10000` |
| Proposition 2.1 (operator reductions and qubit identity) | `prop:reduction` | `alphaCPTP_eq_betaOne`, `alphaHPTA_eq_beta`, `qubit_traceNorm_partialTranspose_eq`, `qubit_unitary_transpositionRatio_eq_half`, `qubit_constants_eq_half` | `Reduction.lean` | Covers arbitrary singular marginals `R` with zero rank assumptions; proves `‖Phi‖_◇ = 1` for CPTP and `‖Theta_d‖_◇ = d` |
| Proposition 3.1 (two-purification bound, rank-two value, Eq. 3.2) | `prop:two-pure` | `traceNorm_partialTranspose_pureState_sub_unitary`, `alphaUnitary_eq_kVal`, `betaRankTwo_eq_kVal`, `traceNorm_partialTranspose_pureState`, `opNorm_hermSignMat`, `kVal_lt_two_div_pi`, `kVal_strictMono`, `tendsto_kVal` | `Unitary.lean`, `Bipartite.lean` | Exact `2 t_d ‖a‖^2` bound, exact skew-Toeplitz top eigenvalue `t_d`, exact Schmidt-sum-squared formula Eq. (3.2), monotonicity and `2/pi` limit |
| Proposition 3.2 (individual unitary diamond norms and maximizer classification) | `prop:unitary-class` | `diamondNorm_transpose_id_sub_adUnitary`, `diamondNorm_id_sub_adUnitary`, `two_pure_equality_classification`, `rankTwo_extremizer_classification`, `unitary_maximizer_classification` | `UnitaryClass.lean` | Exact `2 lambda_max(Sigma_sin)` and `2 sqrt(1 - nu^2)` formulas; full `d >= 3` iff characterization of rotated regular `d`-gon maximizers and maximally entangled rank-two extremizers |
| Proposition 4.1 (Hahn-Banach optimality, minimax identity, marginal identity) | `prop:hb` | `exists_beta_optimizer`, `hahn_banach_optimality`, `beta_minimax_identity`, `marginal_identity_and_cauchy_schwarz` | `Optimality.lean` | Exact `H = K + I ⊗ Lambda`, `‖K‖_infty = c d`, `K P = c d P`, `K Q = -c d Q`, minimax formula Eq. (4.2), and marginal identity Eq. (4.3) |
| Remark 4.2 (fixed-witness Fourier dual certificate) | `rem:fourier-dual` | `fourier_fixed_witness_dual_certificate` | `Unitary.lean` | Exact dual certificate attaining `t_d` for the Fourier shift unitary |
| Lemma 5.1 (HS purity, operator bound, discrepancy estimates) | `lem:discrepancy` | `LeadingData.hs_purity_bounds`, `LeadingData.op_bound_and_h_le`, `LeadingData.discrepancy_estimates` | `Quadratic.lean` | Exact inequalities Eqs. (5.1)-(5.4) without assuming `R` invertible (handled via `suppProj R` and `pinvSqrt R`) |
| Proposition 5.2 (quadratic leading-vector discrepancy inequality) | `prop:quad` | `LeadingData.quadratic_discrepancy_raw`, `LeadingData.quadratic_discrepancy_inequality`, `exists_leadingData` | `Quadratic.lean` | Exact Eq. (5.5) for `4 c^2 > 3/2` |
| Proposition 6.1 and Table 2 (elementary scalar certificates) | `prop:scalar-cert`, `tab:scalar` | `beta_lt_of_scalar_cert`, `scalar_cert_d3`, `scalar_cert_d4`, `scalar_cert_d5`, `scalar_cert_d6`, `scalar_cert_uniform` | `ScalarBounds.lean` | All five Table 2 bounds (`0.63664`, `0.64642`, `0.65164`, `0.65465`, uniform `0.66196`) proved from exact rational quadratics |
| Proposition 6.2 and Table 3 (sharper finite-dimensional bounds) | `prop:finite-d`, `tab:finite` | `frac_ell_bound`, `zeta_strengthened_bounds`, `beta_lt_of_cert_list`, `finite_bound_d3`, `finite_bound_d4`, `finite_bound_d5`, `finite_bound_d6` | `ScalarBounds.lean` | All four Table 3 bounds (`0.63275 < 2/pi`, `0.64568`, `0.65122`, `0.65402`) certified by pure-kernel `decide` over all 188 dyadic intervals with zero `native_decide` |
| Lemma 7.1 (weighted residual bound) | `lem:weighted-res` | `SMData.weighted_res_bound` | `SecondMoment.lean` | Exact Eq. (7.2) (`s_res <= (gamma + M) Delta`) |
| Lemma 7.2 (lower bound on `tau(Y^2 T)`) | `lem:lower-T` | `SMData.lower_T_bound` | `SecondMoment.lean` | Exact Eq. (7.3) with `z_1(s)` and `z_2(s) w^2` |
| Eq. (7.4) (exact `tau(Y^2 T)` expansion) | `eq:Y2T-sum` | `SMData.Y2T_expansion` | `SecondMoment.lean` | Exact double sum `sum_{i,j} eps_i eps_j Re(conj(F_{ij}) G_{ij})` |
| Lemma 7.3 (five-group upper bounds, `G_{N_1} <= 0`, `G_{N_2} <= 0`) | `lem:upper-T` | `SMData.upper_T_GN_le_zero` | `SecondMoment.lean` | Exact Groups 1 to 5 and quadratic elimination of `w` yielding Eq. (7.6) |
| Section 7.3 (Eq. 7.7 coupled bound, slope reduction, Table 4 Bernstein exclusion, universal `0.6578` bound) | `subsec:bernstein`, `tab:bernstein` | `SMData.coupled_s_ell_h_bound`, `SMData.GN_at_hstar_le_zero`, `exists_s_GN_at_hstar_le_zero`, `PN2_pos_on_left`, `PN1_pos_on_right`, `table4_bernstein_floors`, `beta_lt_3289_div_5000` | `SecondMoment.lean`, `Bernstein.lean` | Exact rational power-basis and degree-8 Bernstein identities verified by `field_simp` and `ring`; all 18 Table 4 `floor(10^6 c_j)` values match digit-for-digit |
| Corollary 1.1 (triangle-inequality Holevo-Werner converse) | `cor:converse` | `holevo_werner_triangle_converse`, `holevo_werner_threshold_bracket` | `Consequences.lean` | Exact `d (1 - 2 C eps) <= g^n`, rate bound for `eps < 1 / (2 C)`, and threshold bracket `[2500/3289, pi/4]`; uses only `IsCPTP M`, `IsCPTP E`, `IsCPTP D` |
| Remark 8.1 (direct `eps < 1` swap-test converse) | `rem:hw` | `holevo_werner_direct_swap_converse` | `Consequences.lean` | Exact `d (1 - eps) <= g^n` for every `eps < 1` using only `IsCPTP M`, `IsCPTP E`, `IsCPTP D` |
| Corollary 1.2 (shared-marginal negativity continuity) | `cor:neg` | `shared_marginal_negativity_continuity` | `Consequences.lean` | Exact `min(C d, sqrt(r_Gamma / 2))` Lipschitz bounds for partial-transpose trace norm, negativity, and log-negativity when states share a marginal on EITHER subsystem (`Tr_1 rho_1 = Tr_1 rho_2 ∨ Tr_2 rho_1 = Tr_2 rho_2`) |
| Remark 8.2 (necessity of a shared marginal) | `rem:nomarginal` | `necessity_of_shared_marginal` | `Consequences.lean` | Explicit orthogonal pure states in every even dimension `d = 2m` (`m >= 1`) attaining `‖Z^Gamma‖_1 / ‖Z‖_1 = d / sqrt 2` |
