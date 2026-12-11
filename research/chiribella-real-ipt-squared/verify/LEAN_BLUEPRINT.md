# Lean 4 / Mathlib Formalization Blueprint: Dimension-14 Counterexample to the Real and Complex IPT-Squared Conjecture

This blueprint maps every definition, exact algebraic certificate, and theorem in `paper.tex` and `verify/verify_real_ipt2.py` to Lean 4 and Mathlib 4 declarations. Because all finite certificates use exact integer and rational arithmetic (`Int` and `Rat`, with zero floating-point operations and zero square-root factors in the lifts), the entire proof separates cleanly into decidable `native_decide` / `decide` algebraic certificates plus standard Mathlib 4 linear algebra, Galois theory, and compactness lemmas.

## 1. Proposed Module Layout

1. `RealIPT2/Defs.lean`:
   - `RealCPMap (n m : Nat)`: real completely positive maps defined via finite Kraus families `K : Fin R -> Matrix (Fin m) (Fin n) Real`.
   - `ChoiMatrix`: input-first Choi matrix `J (Phi) : Matrix (Fin n x Fin m) (Fin n x Fin m) Real`.
   - `IsRealIPT`: `(partialTranspose (ChoiMatrix Phi)) = ChoiMatrix Phi`, together with the equivalence `Phi (X.transpose) = Phi X` (Lemma 2.1 / Proposition 9.3 of Chiribella, Davidson, Paulsen, and Rahaman 2023).
   - `IsComplexSeparable` / `IsRealSeparable` / `IsComplexEB` / `IsRealEB`: convex cone of finite sums of rank-1 product projectors `a x b`, and `IsRealEB -> IsComplexEB` (with converse on IPT maps via `CSEP cap IPT = RSEP`).

2. `RealIPT2/BaseMap.lean`:
   - Explicit integer matrices `M0, M1, M2, M3 : Matrix (Fin 6) (Fin 4) Int` with entries in `{-2, -1, 0, 1, 2}` from Equation (3.1).
   - `lemma sym_gram_exact : forall i j : Fin 4, (M i).transpose * (M j) = (M j).transpose * (M i)` (by `decide`).
   - `lemma complex_L_real_psd`: Lemma 2.1(2), proving `M(x)^* M(x) = M(u)^T M(u) + M(v)^T M(v)` is real symmetric PSD with `ker M(x) <= ker (M(x)^* M(x))`.
   - Integer lifts `Utilde : Matrix (Fin 16) (Fin 10) Int`, `Vtilde : Matrix (Fin 16) (Fin 6) Int`, Hodge involution `K_hodge : Matrix (Fin 6) (Fin 6) Int`, and the 15 integer Kraus matrices `K_F : Fin 15 -> Matrix (Fin 6) (Fin 10) Int` and `K_G : Fin 15 -> Matrix (Fin 10) (Fin 6) Int`.
   - `lemma zero_overlap_block`: Lemma 3.1(1), proving `P_{C_mid} * K_F r * P_{C_in} = 0` for all `r : Fin 15` (by `decide`).
   - `lemma kerZ_contains_Cin_tensor` and `lemma kerZ_contains_singular`: Lemma 3.1(2) and Lemma 3.1(3), using the Hodge pairing `[w wedge u]_{0123} = 0` for `dim W <= 3`.

3. `RealIPT2/QuotientGalois.lean`:
   - Exact `5 x 3` polynomial matrix `Mtilde` over `MvPolynomial (Fin 3) Rat` (Equation (4.1)) and its 10 maximal `3 x 3` minors `p : Fin 10 -> MvPolynomial (Fin 3) Rat`.
   - Explicit rational reduction tables (`H` of size `18 x 15` with exact rank `15`, and `4 x 10` degree-3 reduction eliminating `t3^3, t2*t3^2, t2^2*t3, t2^3`) establishing `finrank Rat A <= 16`.
   - Explicit rational `16 x 16` multiplication matrices `N1, N2, N3 : Matrix (Fin 16) (Fin 16) Rat` satisfying:
     - `N_a * N_b = N_b * N_a` (`native_decide`),
     - `evalMonom N alpha e0 = e_alpha` for all 16 basis monomials `alpha in B` (`native_decide`),
     - `evalPoly N (p rho) = 0` for all 10 minors `p rho` (`native_decide`).
   - Exact characteristic polynomial `f : Polynomial Rat` with common denominator `D = 17794576 = 2^4 * 47 * 23663` (Table 1), verified by `aeval N1 f = 0`.
   - Exact modular distinct-degree factorization certificates over `ZMod 97` (`[16]`), `ZMod 19` (`[1, 15]`), and `ZMod 43` (`[1, 2, 13]`) (Table 2).
   - `theorem gal_f_eq_S16`: applies Mathlib's Dedekind Frobenius cycle-type theorem (`Polynomial.Gal.exists_cycleType_of_splits` / Frobenius element on unramified primes) plus the elementary group-theory lemma that a 2-transitive subgroup of `Equiv.Perm (Fin 16)` containing a transposition equals `top`.
   - `lemma disjoint_from_line`: exact `gcd = 1` in `Polynomial Rat` of `{1 - t^2, t - t^2, t - t^3, t + t^2}`, certifying `(t2, t3) != (0, 0)` at every root, hence `rank M(x_j) <= 3`.
   - `lemma simultaneous_general_position`: Lemma 4.2, deducing nonvanishing of all `C(16, 10) = 8008` 10-minors of `E_10` and all `C(16, 7) = 11440` 7-minors of `E_7` from `finrank` + transitivity of `S_16` on `k`-subsets.

4. `RealIPT2/GluingAndMain.lean`:
   - Exact rational `LDL^T` certificate for `F^*(I_6) : Matrix (Fin 10) (Fin 10) Int`, proving `Matrix.PosDef (F^*(I_6).map Int.cast)` and hence existence of the unique positive definite symmetric inverse square root `T := (F^*(I_6))^{-1/2}` via Mathlib's `Matrix.IsHermitian.spectral_theorem`.
   - Exact integer witnesses:
     - Non-TP (`T = 1`, `u3 = e_4`): `dot (e_4 x e_9) (Z * (e_4 x e_9)) = 45 > 0`.
     - TP (`T = F^*(I_6)^{-1/2}`, `u3 = e_0 + 3 e_4`): `F^*(I_6) * u3` orthogonal to `e_0, e_1`, and `dot (u3 x e_9) (Z * (u3 x e_9)) = 374 > 0`.
   - `lemma zero_overlap_cancellation`: Lemma 5.1, proving `Pi^T * K_Ft r * Pi^T = 0` and the exact expansion of `P1 * Phi_{T, eps}^2 (P1^T X P1) * P1^T`.
   - `proposition MT_not_complex_separable`: Proposition 5.2, formalizing the 4-line range-kernel obstruction (`9 + 6 = 15 < 16`) showing every complex product vector in `ran M_T` is orthogonal to `(T^{-1} u3) x (T^{-1} e_9)`.
   - `theorem main_dim14_ipt2_counterexample`: Theorem 1.1, combining the exact identity `c_eps^{-2} J(P1 Theta_eps^2(P1^T . P1) P1^T) = M_TP + eps^{-2} N_err` with compactness of trace-one complex separable states (`IsCompact` via Caratheodory's theorem on the compact product sphere `S^9 x S^9`), and direct-sum extension to every `n >= 14`.

## 2. Verification Audit Anchor

All finite exact certificates (`sym_gram_exact`, `zero_overlap_block`, `kerZ_contains_Cin_tensor`, `F^*(I_6)` `LDL^T` positivity, quadratic witnesses `45` and `374`, `gcd = 1` on `l`, rank `15` of `H`, commutativity/cyclicity/vanishing of `N1, N2, N3`, `f(N1) = 0`, Dedekind mod-`p` factorizations at `p in {19, 43, 97}`, and exact `14 x 14` integer IPT identity for `Phi_1`) are verified in zero-float arithmetic by `verify/verify_real_ipt2.py` with exit status 0 and 0 failures.
