# Lean 4 Verification Report: Monotonicity of Expected Internal Equilibria Density in Random Evolutionary Games

This directory contains a standalone Lean 4 (`v4.33.1`) formalization verifying the strict quartic Legendre inequality and strict monotonicity in player count $d$ of the expected density $f_d(t)$ of internal equilibria in random $d$-player, $2$-strategy evolutionary games, resolving Conjecture 1 of Manh Hong Duong and The Anh Han (*Journal of Mathematical Biology* 73(6-7), 2016, 1727-1760; `arXiv:1505.04676v3`, Sec. 3.2.3, p. 17).

## Toolchain and Environment

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Build flags:** `-DwarningAsError=true`
- **Axioms:** strictly `[propext, Classical.choice, Quot.sound]`
- **Static hygiene scan:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option`.

## File Inventory

| File | Role |
|---|---|
| `DuongHan.lean` | Root library export |
| `DuongHan/Certificates.lean` | Exact all-positive bivariate polynomial positivity certificates (`cert_quartic`, `cert_d1`, `cert_d2`) |
| `DuongHan/Quartic.lean` | Legendre recurrence, hyperbolic ratio lower bound $B_d(x)$, inductive preservation $r_d(x) > B_d(x)$, and strict quartic inequality `legendre_quartic` ($L_d(x) > 0$ for all $d \ge 1, x > 1$) |
| `DuongHan/Density.lean` | Normalized telescoping transfer, exact Eq. (35) identification (`scaledDensitySq_eq35`), exact $t = 1$ formula (`density_at_one`), reciprocal symmetry (`density_reciprocal`), and strict monotonicity (`density_strictMono`) for every $t > 0$ |
| `scripts/Audit.lean` | Independent type and `#print axioms` verification |

## Scope Note

The Lean 4 formalization completely kernel-checks the Legendre quartic inequality $L_n(x) > 0$ ($n \ge 1, x > 1$) and strict monotonicity of the closed-form expected density $f_d(t)$ for all $d \ge 2$ and all $t > 0$ (including $t = 1$ and $t > 1$). The Kac-Rice identification of $f_d(t)$ with the expected root density of the Gaussian equilibrium polynomial is proved in the accompanying written manuscript and independently checked via 60-digit quadrature and Monte Carlo replays.

## Reproducing Locally

```bash
lake exe cache get
lake build DuongHan
lake env lean -DwarningAsError=true scripts/Audit.lean
```
