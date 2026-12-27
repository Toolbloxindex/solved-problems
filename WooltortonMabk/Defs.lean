module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Exact Maximum Joint Shannon Entropy at Every Nonlocal Even-Party MABK Score

Challenge interface for Theorem 1 (exact quantum parity-score boundary `-F(-γ) ≤ ⟨M_N⟩ ≤ F(γ)`
for all even `N ≥ 2` and all finite-dimensional tensor-product quantum strategies), Theorem 2
(resolution of Wooltorton-Brown-Colbeck Conjectures 1 and 2, Quantum 9, 2025, 1930,
`arXiv:2308.07030`), and exact concrete controls for `N = 2, 4, 6` from
[Zenodo DOI 10.5281/zenodo.25019050](https://doi.org/10.5281/zenodo.25019050).
-/

@[expose] public section

open scoped BigOperators Real ComplexConjugate Matrix ComplexOrder
open Matrix

namespace WooltortonMabk

/-- Hamming weight of a bitstring `x : Fin N → Bool`. -/
def hammingWeight {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun k => x k = true).card

/-- Output parity sign `(-1)^{|a|}` of a bitstring `a : Fin N → Bool`. -/
def paritySign {N : ℕ} (a : Fin N → Bool) : ℝ :=
  (-1 : ℝ) ^ (hammingWeight a)

/-- Quantum maximum `S = 2^{(N-1)/2}` of the normalized `N`-party MABK operator. -/
noncomputable def mabkS (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (((N : ℝ) - 1) / 2)

/-- Phase offset `β = (N - 1) π / 4`. -/
noncomputable def mabkBeta (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * Real.pi / 4

/-- Degree parameter `K = N + 1`. -/
def mabkK (N : ℕ) : ℕ := N + 1

/-- Sign `η = (-1)^{N/2 + 1} ∈ {-1, 1}`. -/
def mabkEta (N : ℕ) : ℝ := (-1 : ℝ) ^ (N / 2 + 1)

/-- Sign `δ = √2 cos β ∈ {-1, 1}` for even `N`. -/
noncomputable def mabkDelta (N : ℕ) : ℝ := Real.sqrt 2 * Real.cos (mabkBeta N)

/-- Envelope function `H(u) = cos^K u + η sin^K u`. -/
noncomputable def mabkH (N : ℕ) (u : ℝ) : ℝ :=
  (Real.cos u) ^ (N + 1) + mabkEta N * (Real.sin u) ^ (N + 1)

/-- Dual auxiliary function `D(u) = sin u cos^N u - η cos u sin^N u`. -/
noncomputable def mabkD (N : ℕ) (u : ℝ) : ℝ :=
  Real.sin u * (Real.cos u) ^ N - mabkEta N * Real.cos u * (Real.sin u) ^ N

/-- Inverse phase map `u(ψ) = (ψ - π / 4) / K`. -/
noncomputable def mabkU (N : ℕ) (ψ : ℝ) : ℝ :=
  (ψ - Real.pi / 4) / ((N + 1 : ℕ) : ℝ)

/-- Shift ratio `q(ψ) = D(u(ψ)) / sin ψ`. -/
noncomputable def mabkQ (N : ℕ) (ψ : ℝ) : ℝ :=
  mabkD N (mabkU N ψ) / Real.sin ψ

/-- Exact upper parity-score boundary function `F(γ)`. -/
noncomputable def mabkF (N : ℕ) (γ : ℝ) : ℝ :=
  mabkS N * mabkH N (mabkU N (Real.arccos (mabkDelta N * γ)))

/-- Symmetric MABK polynomial `P(w)` on `ℂ^N`. -/
noncomputable def mabkP (N : ℕ) (w : Fin N → ℂ) : ℂ :=
  (Complex.exp (Complex.I * (mabkBeta N : ℂ)) * (∏ k : Fin N, (1 - Complex.I * w k)) +
   Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * (∏ k : Fin N, (1 + Complex.I * w k))) /
    (2 * (mabkS N : ℂ))

/-- Diagonal torus angle `α_diag(u)`. -/
noncomputable def alphaDiag (N : ℕ) (u : ℝ) : ℝ :=
  if N % 8 = 2 then Real.pi / 2 + 2 * u
  else if N % 8 = 4 then Real.pi / 2 - 2 * u
  else if N % 8 = 6 then 3 * Real.pi / 2 - 2 * u
  else 3 * Real.pi / 2 + 2 * u

/-- Numerator `t_N` in Wooltorton-Brown-Colbeck Eq. (25)-(26). -/
noncomputable def wbcT (N : ℕ) : ℝ :=
  if N % 8 = 2 then (N : ℝ) / 4 + 1 / 2
  else if N % 8 = 4 then (N : ℝ) / 4
  else if N % 8 = 6 then 3 * (N : ℝ) / 4 + 1 / 2
  else 3 * (N : ℝ) / 4 + 1

/-- Threshold angle `θ_N^* = 2 π t_N / (N + 1)` of Wooltorton-Brown-Colbeck. -/
noncomputable def wbcThetaStar (N : ℕ) : ℝ :=
  2 * Real.pi * wbcT N / ((N + 1 : ℕ) : ℝ)

/-- Endpoint parameter `φ_N^* = -δ π / (4 N)` of Wooltorton-Brown-Colbeck. -/
noncomputable def wbcPhiStar (N : ℕ) : ℝ :=
  -mabkDelta N * Real.pi / (4 * (N : ℝ))

/-- Closed parameter segment `I_N` connecting `0` to `φ_N^*`. -/
noncomputable def wbcSegment (N : ℕ) : Set ℝ := Set.uIcc 0 (wbcPhiStar N)

/-- Second-setting angle `θ(φ) = θ_N^* + ((N - 1)/(N + 1)) φ` of WBC25 Eq. (31). -/
noncomputable def wbcTheta (N : ℕ) (φ : ℝ) : ℝ :=
  wbcThetaStar N + ((N : ℝ) - 1) / ((N : ℝ) + 1) * φ

/-- MABK score `s_N(φ)` of the Wooltorton-Brown-Colbeck Eq. (31) GHZ strategy. -/
noncomputable def wbcScore (N : ℕ) (φ : ℝ) : ℝ :=
  (Complex.exp (-(Complex.I * ((Real.pi / 2 + (N : ℝ) * φ : ℝ) : ℂ))) *
    mabkP N (fun _ => Complex.exp (Complex.I * ((wbcTheta N φ + φ : ℝ) : ℂ)))).re

/-- Uniform-output threshold `m_N^* = s_N(0)` of Conjecture 1. -/
noncomputable def mStar (N : ℕ) : ℝ := wbcScore N 0

/-- Binary Shannon entropy `H_bin(p)` in bits. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- Joint Shannon entropy `H(A)` in bits of a probability distribution on `{0, 1}^N`. -/
noncomputable def jointEntropy (N : ℕ) (p : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ a : Fin N → Bool, Real.negMulLog (p a)) / Real.log 2

/-- Basis index type of the finite-dimensional tensor-product Hilbert space `⨂_k ℂ^{d_k}`. -/
abbrev TensorIdx {N : ℕ} (d : Fin N → ℕ) := ∀ k : Fin N, Fin (d k)

/-- Kronecker / tensor product of `N` local matrices on `⨂_k ℂ^{d_k}`. -/
def tensorProd {N : ℕ} {d : Fin N → ℕ}
    (B : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    Matrix (TensorIdx d) (TensorIdx d) ℂ :=
  fun i j => ∏ k : Fin N, B k (i k) (j k)

/-- A binary-outcome quantum measurement (POVM) `{E₀, E₁}` on `ℂ^m`, where outcome `false`
(`0`, eigenvalue `+1`) has effect `E₀` and outcome `true` (`1`, eigenvalue `-1`) has effect `E₁`. -/
structure BinaryPOVM (m : ℕ) where
  E0 : Matrix (Fin m) (Fin m) ℂ
  E1 : Matrix (Fin m) (Fin m) ℂ
  pos0 : E0.PosSemidef
  pos1 : E1.PosSemidef
  sum_eq_one : E0 + E1 = 1

namespace BinaryPOVM

/-- POVM effect associated with Boolean outcome `b` (`false ↦ E₀`, `true ↦ E₁`). -/
def effect {m : ℕ} (P : BinaryPOVM m) (b : Bool) : Matrix (Fin m) (Fin m) ℂ :=
  if b then P.E1 else P.E0

/-- Hermitian observable `A = E₀ - E₁` with spectrum in `[-1, 1]`. -/
def obs {m : ℕ} (P : BinaryPOVM m) : Matrix (Fin m) (Fin m) ℂ := P.E0 - P.E1

end BinaryPOVM

/-- A finite-dimensional quantum state (density matrix `ρ ≥ 0`, `Tr ρ = 1`). -/
structure DensityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mat : Matrix ι ι ℂ
  pos : mat.PosSemidef
  trace_eq_one : mat.trace = 1

/-- Real MABK coefficient `c_x = S⁻¹ cos(β - π |x| / 2)` for input string `x ∈ {0, 1}^N`. -/
noncomputable def mabkCoeff (N : ℕ) (x : Fin N → Bool) : ℝ :=
  (mabkS N)⁻¹ * Real.cos (mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2)

/-- A general finite-dimensional `N`-party tensor-product quantum strategy with arbitrary
local Hilbert-space dimensions `d_k ≥ 1`, arbitrary local binary POVMs, and arbitrary
multipartite mixed state `ρ`. -/
structure QuantumStrategy (N : ℕ) where
  dim : Fin N → ℕ
  dim_pos : ∀ k : Fin N, 0 < dim k
  povm : ∀ k : Fin N, Bool → BinaryPOVM (dim k)
  state : DensityMatrix (TensorIdx dim)

namespace QuantumStrategy

/-- Local observable `A_{x}^{(k)} = E_{0|x}^{(k)} - E_{1|x}^{(k)}`. -/
def obsOp {N : ℕ} (S : QuantumStrategy N) (k : Fin N) (x : Bool) :
    Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ :=
  (S.povm k x).obs

/-- Full `N`-party correlator operator `⨂_k A_{x_k}^{(k)}`. -/
def correlatorOp {N : ℕ} (S : QuantumStrategy N) (x : Fin N → Bool) :
    Matrix (TensorIdx S.dim) (TensorIdx S.dim) ℂ :=
  tensorProd (fun k => S.obsOp k (x k))

/-- All-zero parity operator `A_0 = ⨂_k A_0^{(k)}`. -/
def parityOp {N : ℕ} (S : QuantumStrategy N) :
    Matrix (TensorIdx S.dim) (TensorIdx S.dim) ℂ :=
  S.correlatorOp (fun _ => false)

/-- Full `N`-party MABK Bell operator `M_N = ∑_x c_x ⨂_k A_{x_k}^{(k)}`. -/
noncomputable def mabkOp {N : ℕ} (S : QuantumStrategy N) :
    Matrix (TensorIdx S.dim) (TensorIdx S.dim) ℂ :=
  ∑ x : Fin N → Bool, (mabkCoeff N x : ℂ) • S.correlatorOp x

/-- Born-rule joint outcome probability `p(a | x) = Re Tr(ρ ⨂_k E_{a_k | x_k}^{(k)})`. -/
noncomputable def prob {N : ℕ} (S : QuantumStrategy N)
    (x a : Fin N → Bool) : ℝ :=
  (S.state.mat * tensorProd (fun k => (S.povm k (x k)).effect (a k))).trace.re

/-- Parity expectation value `γ = ⟨A_0⟩ = Re Tr(ρ A_0)`. -/
noncomputable def parityExp {N : ℕ} (S : QuantumStrategy N) : ℝ :=
  (S.state.mat * S.parityOp).trace.re

/-- MABK Bell score `s = ⟨M_N⟩ = Re Tr(ρ M_N)`. -/
noncomputable def mabkScore {N : ℕ} (S : QuantumStrategy N) : ℝ :=
  (S.state.mat * S.mabkOp).trace.re

/-- Predicate stating that all local observables are projective reflections (`A^2 = 1`). -/
def IsProjective {N : ℕ} (S : QuantumStrategy N) : Prop :=
  ∀ k : Fin N, ∀ x : Bool, S.obsOp k x * S.obsOp k x = 1

end QuantumStrategy

end WooltortonMabk
