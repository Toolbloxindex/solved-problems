module

public import Kanakubo.Cartan
public import Kanakubo.Adapted
public import Kanakubo.MonomialCrystal
public import Kanakubo.MeshQuiver
public import Kanakubo.SymmetricOrbit
public import Kanakubo.Folding
public import Kanakubo.PolyhedralCone

/-!
# Kanakubo's Conjecture 4.1 for All Symmetrizable Kac–Moody Algebras

Root entry point re-exporting the complete formalization of `RESULT-3.md`:
- `Kanakubo.Cartan`: generalized Cartan matrices, Langlands dual `A^L = Aᵀ`, and existence of
  positive integral symmetrizers from positive symmetrizers over arbitrary ordered fields;
- `Kanakubo.Adapted`: adapted sequences, single/double index bijection, root factors `β_u^A`,
  linear independence, piecewise-linear unit actions, and NZ full operators `S_r = (S'_r)^{|φ_r|}`;
- `Kanakubo.MonomialCrystal`: Laurent monomial crystal `Y`, tropicalization `Trop`, Kanakubo
  Lemma 3.2(1)–(3), crystal reciprocity, and `RESULT-3.md` Lemma 3;
- `Kanakubo.MeshQuiver`: repetition quiver, finite path spaces, mesh ideal `meshSub`, and
  exactness of the three-term complex `P_p → M_P(v) → P_v`;
- `Kanakubo.SymmetricOrbit`: finite-dimensional linear algebra inequalities (5)–(7) and
  `RESULT-3.md` Proposition 4 over any field;
- `Kanakubo.Folding`: symmetric stub-matching unfolding, block-expanded adapted sequences,
  coefficient-sum folding (8), and Kanakubo's Criterion (21) for all symmetrizable GCMs;
- `Kanakubo.PolyhedralCone`: Nakashima–Zelevinsky crystal `ℤ^∞_ι`, Kashiwara embedding `Im(Ψ_ι)`,
  Kanakubo Theorem 2.5 / NZ Theorem 3.1, and **Theorem 1 (`kanakubo_conjecture_4_1`)**.
-/
