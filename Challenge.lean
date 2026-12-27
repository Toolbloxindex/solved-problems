module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Strict Log-Concavity of the LIS Distribution of Skew-Merged Permutations

Challenge interface for Stankova's characterization, Theorem 1.1 (exact closed-form double sum
and one-step generating-polynomial recurrence), Theorem 1.2 (strict log-concavity settling
Conjecture 3.3 of Bona, Lackner, and Sagan, Ann. Comb. 21(4), 2017), and Theorem 1.3 (exact
real-rootedness threshold at `n = 29`) associated with
[Zenodo DOI 10.5281/zenodo.25018800](https://doi.org/10.5281/zenodo.25018800).
-/

@[expose] public section

namespace SkewMergedLIS

open Finset Polynomial

/-- A permutation avoids the pattern `2143` if there are no positions `i < j < k < l`
with `π j < π i < π l < π k`. -/
def Avoids2143 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (π j < π i ∧ π i < π l ∧ π l < π k)

/-- A permutation avoids the pattern `3412` if there are no positions `i < j < k < l`
with `π k < π l < π i < π j`. -/
def Avoids3412 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (π k < π l ∧ π l < π i ∧ π i < π j)

/-- A permutation is skew-merged if it avoids both `2143` and `3412`. -/
def IsSkewMerged {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  Avoids2143 π ∧ Avoids3412 π

instance instDecidableAvoids2143 {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (Avoids2143 π) := by
  unfold Avoids2143; infer_instance

instance instDecidableAvoids3412 {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (Avoids3412 π) := by
  unfold Avoids3412; infer_instance

instance instDecidableIsSkewMerged {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (IsSkewMerged π) := by
  unfold IsSkewMerged; infer_instance

/-- A subset `S` of positions forms a strictly increasing subsequence of `π`. -/
def IsIncSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j

/-- A subset `S` of positions forms a strictly decreasing subsequence of `π`. -/
def IsDecSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π j < π i

instance instDecidableIsIncSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsIncSubseq π S) := by
  unfold IsIncSubseq; infer_instance

instance instDecidableIsDecSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsDecSubseq π S) := by
  unfold IsDecSubseq; infer_instance

/-- A permutation has a monotone partition (two-coloring) if its indices can be partitioned into
an increasing subsequence `A` and a decreasing subsequence `Aᶜ`. -/
def HasMonotonePartition {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), IsIncSubseq π A ∧ IsDecSubseq π Aᶜ

/-- Length of a longest increasing subsequence of `π`. -/
def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsIncSubseq π)).sup Finset.card

/-- Exact number `s_{n,k}` of skew-merged permutations of `Fin n` with `lis π = k`. -/
def skewMergedLisCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsSkewMerged π ∧ lis π = k).card

/-- Generating polynomial `L_n(x) = ∑_{k=1}^n s_{n,k} x^k` over a semiring `R`. -/
noncomputable def lisPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C (skewMergedLisCount n k : R) * Polynomial.X ^ k

/-- Hook generating polynomial `H_m(x) = ∑_{j=0}^m C(m, j)^2 x^j` over a semiring `R`. -/
noncomputable def hookPoly (R : Type*) [Semiring R] (m : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (((m.choose j) ^ 2 : ℕ) : R) * Polynomial.X ^ j

end SkewMergedLIS

open SkewMergedLIS

set_option warn.sorry false

/-- Stankova's characterization (1994): a permutation avoids `2143` and `3412` if and only if
its domain partitions into one increasing subsequence and one decreasing subsequence. -/
theorem skew_merged_stankova_characterization {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSkewMerged π ↔ HasMonotonePartition π := by sorry

/-- Theorem 1.1 (closed-form double sum): for every `n ≥ 1` and `1 ≤ k ≤ n`,
`s_{n,k} + C(n - 1, k)^2 + 2 ∑_{i=0}^{k-1} ∑_{j=0}^{n-k-1} C(n - 2 - i - j, k - 1 - i) C(i + j, i)^2 = C(n, k)^2`. -/
theorem skew_merged_theorem_1_1_closed_form (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    skewMergedLisCount n k + ((n - 1).choose k) ^ 2 +
      2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
        ((n - 2 - i - j).choose (k - 1 - i)) * ((i + j).choose i) ^ 2 =
      (n.choose k) ^ 2 := by sorry

/-- Theorem 1.1 (generating-polynomial recurrence): for every `n ≥ 2` over any commutative ring `R`,
`L_n(x) - (1 + x) L_{n - 1}(x) = H_n(x) - (2 + x) H_{n - 1}(x) + (1 - x) H_{n - 2}(x)`. -/
theorem skew_merged_theorem_1_1_recurrence (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    lisPoly R n - (1 + Polynomial.X) * lisPoly R (n - 1) =
      hookPoly R n - (2 + Polynomial.X) * hookPoly R (n - 1) +
        (1 - Polynomial.X) * hookPoly R (n - 2) := by sorry

/-- Theorem 1.2 (Conjecture 3.3 of Bona, Lackner, and Sagan 2017, strict form):
for every integer `n ≥ 1` and every interior index `2 ≤ k ≤ n - 1`,
`skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) < skewMergedLisCount n k ^ 2`. -/
theorem skew_merged_theorem_1_2_strict_log_concavity (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) <
      skewMergedLisCount n k ^ 2 := by sorry

/-- Theorem 1.3 (exact real-rootedness threshold at `n = 29`):
for every `1 ≤ n ≤ 28`, `lisPoly ℝ n` splits completely over `ℝ`, is squarefree, and has exact
`n` distinct real roots; at `n = 29`, `lisPoly ℝ 29` does not split over `ℝ`, is squarefree,
has exact `27` distinct real roots, and has exact one non-real complex-conjugate root pair. -/
theorem skew_merged_theorem_1_3_real_rootedness_threshold :
    (∀ n : ℕ, 1 ≤ n → n ≤ 28 →
      (lisPoly ℝ n).Splits ∧
      Squarefree (lisPoly ℝ n) ∧
      (lisPoly ℝ n).roots.Nodup ∧
      (lisPoly ℝ n).roots.toFinset.card = n) ∧
    (¬ (lisPoly ℝ 29).Splits ∧
      Squarefree (lisPoly ℝ 29) ∧
      (lisPoly ℝ 29).roots.Nodup ∧
      (lisPoly ℝ 29).roots.card = 27 ∧
      (lisPoly ℝ 29).roots.toFinset.card = 27 ∧
      ∃ z : ℂ, Polynomial.aeval z (lisPoly ℝ 29) = 0 ∧ z.im ≠ 0 ∧
        ((lisPoly ℝ 29).map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ => w.im ≠ 0) =
          z ::ₘ {starRingEnd ℂ z}) := by sorry
