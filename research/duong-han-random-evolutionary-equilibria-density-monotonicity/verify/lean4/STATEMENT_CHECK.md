# Statement Fidelity Check: duong-han-evolutionary-game-equilibria

## 1. Original Conjecture Reference
- **Source:** Conjecture 1 of Manh Hong Duong and The Anh Han, *Journal of Mathematical Biology* 73(6-7), 2016, 1727-1760 (`arXiv:1505.04676v3`, Sec. 3.2.3, p. 17).
- **Claim:** Strict monotonicity in player count $d$ of the expected density $f_d(t)$ of internal equilibria in random $d$-player, $2$-strategy evolutionary games.

## 2. Formalization Scope and Audit Boundary
- **Kernel-verified in Lean 4 (`leanprover/lean4:v4.33.1`):**
  - Strict quartic Legendre inequality $L_d(x) > 0$ for all $d \ge 1$ and $x > 1$, proved via the Legendre recurrence, hyperbolic ratio lower bound $B_d(x)$, and inductive preservation $r_d(x) > B_d(x)$ (`DuongHan/Quartic.lean`).
  - Strict monotonicity in $d$ of the closed-form expected density $f_d(t)$ for all $d \ge 2$ and all $t > 0$ (including $t = 1$ and $t > 1$), via normalized telescoping transfer (`DuongHan/Density.lean`).
- **Outside Lean scope (explicit boundary):** The Kac-Rice identification of the closed-form $f_d(t)$ with the expected root density of the Gaussian equilibrium polynomial is proved in the accompanying written manuscript and independently checked via 60-digit quadrature and Monte Carlo replays, not formalized in Lean.

## 3. Verbatim Exported Theorems to Inspect
All five audited theorems are checked by `scripts/Audit.lean` (run the command in Section 7 to display exact Lean signatures):
- `DuongHan.legendre_quartic` (`DuongHan/Quartic.lean`): strict quartic Legendre inequality $L_d(x) > 0$ for all $d \ge 1, x > 1$.
- `DuongHan.scaledDensitySq_eq35` (`DuongHan/Density.lean`): exact Eq. (35) identification of the scaled squared density.
- `DuongHan.density_at_one` (`DuongHan/Density.lean`): exact closed-form evaluation of $f_d(t)$ at $t = 1$.
- `DuongHan.density_reciprocal` (`DuongHan/Density.lean`): reciprocal symmetry of $f_d(t)$.
- `DuongHan.density_strictMono` (`DuongHan/Density.lean`): strict monotonicity of $f_d(t)$ in $d$ for every $t > 0$.
- Supporting positivity certificates (`DuongHan/Certificates.lean`): exact all-positive bivariate polynomial certificates `cert_quartic`, `cert_d1`, and `cert_d2`.

## 4. Non-Vacuity and Definition Audit (< 5 min)
Verify that no theorem holds vacuously or relies on a distorted definition of $f_d(t)$ or $L_d(x)$:
1. Check `DuongHan.scaledDensitySq_eq35` in `DuongHan/Density.lean` against Eq. (35) of Duong & Han (2016) to confirm the exact closed-form density expression.
2. Check `DuongHan.density_at_one` and `DuongHan.density_reciprocal` in `DuongHan/Density.lean` as concrete non-degeneracy checks on the density definition (exact value at $t = 1$ and reciprocal symmetry).
3. Check `DuongHan.legendre_quartic` in `DuongHan/Quartic.lean` to confirm the standard Legendre recurrence and non-empty domain hypotheses ($d \ge 1, x > 1$).
4. Check `DuongHan.density_strictMono` in `DuongHan/Density.lean` to confirm universal quantification over all $d \ge 2$ and all $t > 0$ with no hidden exclusions at $t = 1$ or $t > 1$.
5. Spot-check `cert_quartic`, `cert_d1`, and `cert_d2` in `DuongHan/Certificates.lean` as explicit polynomial positivity identities.

## 5. Axioms and Kernel Hygiene
- **Axioms (`#print axioms` in `scripts/Audit.lean`):** strictly `[propext, Classical.choice, Quot.sound]` for all five audited theorems.
- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, build flag `-DwarningAsError=true`.
- **Static hygiene scan:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option`.

## 6. File Inventory
- `DuongHan.lean`: root library export.
- `DuongHan/Certificates.lean`: `cert_quartic`, `cert_d1`, `cert_d2`.
- `DuongHan/Quartic.lean`: Legendre recurrence, $B_d(x)$, $r_d(x) > B_d(x)$, `legendre_quartic`.
- `DuongHan/Density.lean`: `scaledDensitySq_eq35`, `density_at_one`, `density_reciprocal`, `density_strictMono`.
- `scripts/Audit.lean`: independent `#check` and `#print axioms` verification script.

## 7. One-Command Local Verification
Run from the project root to fetch Mathlib cache, build `DuongHan`, and verify all `#check` types and `#print axioms` outputs:

```bash
lake exe cache get && lake build DuongHan && lake env lean -DwarningAsError=true scripts/Audit.lean
```

Expected output: zero warnings or errors, exact `#check` types for all five theorems under `DuongHan`, and `#print axioms` restricted strictly to `[propext, Classical.choice, Quot.sound]`.
