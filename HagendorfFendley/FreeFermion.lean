module

public import HagendorfFendley.TransferMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Free-Fermion Jordan-Wigner Diagonalization, Odd-Length Parity, and Injectivity

This module proves that for every odd length $N \ge 3$, there exists a free-fermion six-vertex
point $p^* = (1, t^*, \sqrt{1 + (t^*)^2}, 0) \in \mathbb{R}^4 \subset \mathbb{C}^4$ at which
the parity-odd eight-vertex transfer matrix $\mathcal{A}_N(p^*)$ acts injectively on $V_{N,s}^-$
for both spin-parity sectors $s = \pm 1$.

The proof follows the finite-dimensional Jordan-Wigner gauge factorization directly:
1. Canonical anticommuting Jordan-Wigner fermion operators $(f^\dagger, c_j^\dagger)$ on
   $\mathbb{C}^2_0 \otimes \mathcal{H}_N$ and gauged vertices $\widetilde{R}_{0,j} = D_j R_{0,j} D_{j+1}$.
2. Linear intertwining of $f^\dagger$, $c_j^\dagger$, and Fourier modes $c^\dagger(z)$ through
   the monodromy operator $W = \widetilde{R}_{0,0} \cdots \widetilde{R}_{0,N-1}$, yielding exact
   eigenvalues $\Lambda_L(t) = (1 + (-1)^M t^N) \prod_{z \in L} \frac{t + z}{1 - tz}$ on Slater
   states $\ket{L}$ for $z \in \Omega_{N,M} = \{z \in \mathbb{C} : z^N = -(-1)^M\}$.
3. Exact Slater determinant coordinate formula via Laplace expansion (`Matrix.det_succ_column_zero`),
   giving translation eigenvalues $\prod_{z \in L} z^{-1}$, orthogonality via scaled CAR,
   completeness of the $2^N$ Slater states, and reflection action $P_N \ket{S} = +\ket{S}$ on
   parity-symmetric zero-momentum states for odd $N$.
4. Diagonal action of $\mathcal{A}_N(1, t, \gamma, 0)$ in the Slater basis, odd-$N$ injectivity of
   $z \mapsto z^2$ on $\Omega_{N,M}$, nonzero eigenvalue-difference polynomials, and existence of
   $t^* \in (0, 1)$ separating $\Lambda_S(t^*) \neq \Lambda_{S^{-1}}(t^*)$ for all asymmetric
   zero-momentum subsets $S$.
-/

@[expose] public section

namespace HagendorfFendley

open Matrix BigOperators Complex

noncomputable section

private lemma lm_comp_sum {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (s : Finset ι) (f : ι → Module.End ℂ V) :
    A ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, A ∘ₗ f i := by
  apply LinearMap.ext; intro v
  simp [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

private lemma lm_sum_comp {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (f : ι → Module.End ℂ V) (B : Module.End ℂ V) :
    (∑ i ∈ s, f i) ∘ₗ B = ∑ i ∈ s, f i ∘ₗ B := by
  apply LinearMap.ext; intro v
  simp [LinearMap.comp_apply, LinearMap.sum_apply]

private lemma list_eraseIdx_map {α β : Type*} (f : α → β) (l : List α) (i : ℕ) :
    (l.map f).eraseIdx i = (l.eraseIdx i).map f := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => simp [ih]

/-! ### 1. Jordan-Wigner Fermion Operators and Canonical Anticommutation Relations -/

/-- Prefix $\sigma^z$-string sign $\prod_{l < k} \sigma_l^z(\sigma)$ on `Config N`. -/
def prefixSign {N : ℕ} (k : ℕ) (σ : Config N) : ℂ :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin N => l.val < k), paritySign ℂ (σ l)

@[simp] lemma prefixSign_zero {N : ℕ} (σ : Config N) : prefixSign 0 σ = 1 := by
  simp [prefixSign]

lemma prefixSign_sq {N : ℕ} (k : ℕ) (σ : Config N) :
    prefixSign k σ * prefixSign k σ = 1 := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro l _; exact paritySign_sq ℂ (σ l)

lemma prefixSign_star {N : ℕ} (k : ℕ) (σ : Config N) :
    star (prefixSign k σ) = prefixSign k σ := by
  unfold prefixSign
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro l _
  cases σ l <;> simp [paritySign]

lemma prefixSign_N {N : ℕ} (σ : Config N) :
    prefixSign N σ = paritySign ℂ (spinParityBool σ) := by
  rw [prefixSign, ← prod_paritySign_eq_spinParity]
  congr 1
  ext l
  simp

lemma prefixSign_succ {N : ℕ} (k : ℕ) (hk : k < N) (σ : Config N) :
    prefixSign (k + 1) σ = prefixSign k σ * paritySign ℂ (σ ⟨k, hk⟩) := by
  unfold prefixSign
  have hset : Finset.univ.filter (fun l : Fin N => l.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun l : Fin N => l.val < k)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hlk : l.val = k
      · left; exact Fin.ext hlk
      · right; omega
    · rintro (rfl | h)
      · simp
      · omega
  have hnotmem : (⟨k, hk⟩ : Fin N) ∉ Finset.univ.filter (fun l : Fin N => l.val < k) := by
    simp
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

lemma prefixSign_update_ge {N : ℕ} (k : ℕ) (σ : Config N) (j : Fin N) (b : Bool)
    (h : k ≤ j.val) :
    prefixSign k (Function.update σ j b) = prefixSign k σ := by
  unfold prefixSign
  apply Finset.prod_congr rfl
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  have hne : l ≠ j := fun heq => by subst heq; omega
  simp [Function.update_of_ne hne]

lemma prefixSign_update_lt_not {N : ℕ} (k : ℕ) (σ : Config N) (j : Fin N) (h : j.val < k) :
    prefixSign k (Function.update σ j (!σ j)) = -prefixSign k σ := by
  unfold prefixSign
  set s := Finset.univ.filter (fun l : Fin N => l.val < k)
  have hj : j ∈ s := by simp [s, h]
  rw [← Finset.mul_prod_erase s _ hj, ← Finset.mul_prod_erase s _ hj]
  have hrest : ∏ l ∈ s.erase j, paritySign ℂ (Function.update σ j (!σ j) l) =
      ∏ l ∈ s.erase j, paritySign ℂ (σ l) := by
    apply Finset.prod_congr rfl
    intro l hl
    have hne : l ≠ j := (Finset.mem_erase.mp hl).1
    simp [Function.update_of_ne hne]
  rw [hrest, Function.update_self, paritySign_not, neg_mul]

/-- Auxiliary-space fermion creation operator $f^\dagger = \sigma_0^- \otimes I$ on
`Bool × Config N → ℂ`. -/
def fDag (N : ℕ) : Module.End ℂ (Bool × Config N → ℂ) where
  toFun v p := if p.1 then v (false, p.2) else 0
  map_add' u v := by ext ⟨a, σ⟩; cases a <;> simp
  map_smul' c v := by ext ⟨a, σ⟩; cases a <;> simp

/-- Physical Jordan-Wigner creation operator $c_j^{(\mathrm{p})\dagger}$ on `Config N → ℂ`. -/
def cPhysDag {N : ℕ} (j : Fin N) : Module.End ℂ (Config N → ℂ) where
  toFun v σ := if σ j then prefixSign j.val σ * v (Function.update σ j false) else 0
  map_add' u v := by ext σ; by_cases h : σ j <;> simp [h, mul_add]
  map_smul' c v := by ext σ; by_cases h : σ j <;> simp [h]; ring

/-- Physical Jordan-Wigner annihilation operator $c_j^{(\mathrm{p})}$ on `Config N → ℂ`. -/
def cPhysAdj {N : ℕ} (j : Fin N) : Module.End ℂ (Config N → ℂ) where
  toFun v σ := if σ j then 0 else prefixSign j.val σ * v (Function.update σ j true)
  map_add' u v := by ext σ; by_cases h : σ j <;> simp [h, mul_add]
  map_smul' c v := by ext σ; by_cases h : σ j <;> simp [h]; ring

/-- Global Jordan-Wigner creation operator $c_j^\dagger = \sigma_0^z \otimes c_j^{(\mathrm{p})\dagger}$
on `Bool × Config N → ℂ`. -/
def cDag {N : ℕ} (j : Fin N) : Module.End ℂ (Bool × Config N → ℂ) where
  toFun v p := paritySign ℂ p.1 *
    (if p.2 j then prefixSign j.val p.2 * v (p.1, Function.update p.2 j false) else 0)
  map_add' u v := by ext ⟨a, σ⟩; by_cases h : σ j <;> simp [h, mul_add]
  map_smul' c v := by ext ⟨a, σ⟩; by_cases h : σ j <;> simp [h]; ring

lemma fDag_comp_fDag (N : ℕ) : fDag N ∘ₗ fDag N = 0 := by
  apply LinearMap.ext; intro v; ext ⟨a, σ⟩; cases a <;> simp [fDag]

lemma fDag_anticomm_cDag {N : ℕ} (j : Fin N) :
    fDag N ∘ₗ cDag j + cDag j ∘ₗ fDag N = 0 := by
  apply LinearMap.ext; intro v; ext ⟨a, σ⟩
  cases a <;> by_cases h : σ j <;> simp [fDag, cDag, h, paritySign]

lemma cPhysDag_anticomm {N : ℕ} (j k : Fin N) :
    cPhysDag j ∘ₗ cPhysDag k + cPhysDag k ∘ₗ cPhysDag j = 0 := by
  apply LinearMap.ext; intro v; ext σ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply, cPhysDag, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hjk : j = k
  · subst hjk
    by_cases h : σ j <;> simp
  · by_cases hj : σ j
    · by_cases hk : σ k
      · simp only [hj, hk, ↓reduceIte, Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk)]
        rw [Function.update_comm (Ne.symm hjk) false false σ]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hp1 : prefixSign j.val (Function.update σ k false) = prefixSign j.val σ :=
            prefixSign_update_ge j.val σ k false (le_of_lt hlt)
          have hp2 : prefixSign k.val (Function.update σ j false) = -prefixSign k.val σ := by
            have hnot : Function.update σ j (!σ j) = Function.update σ j false := by simp [hj]
            rw [← hnot]
            exact prefixSign_update_lt_not k.val σ j hlt
          rw [hp1, hp2]; ring
        · have hp1 : prefixSign k.val (Function.update σ j false) = prefixSign k.val σ :=
            prefixSign_update_ge k.val σ j false (le_of_lt hgt)
          have hp2 : prefixSign j.val (Function.update σ k false) = -prefixSign j.val σ := by
            have hnot : Function.update σ k (!σ k) = Function.update σ k false := by simp [hk]
            rw [← hnot]
            exact prefixSign_update_lt_not j.val σ k hgt
          rw [hp1, hp2]; ring
      · simp [hj, hk, Function.update_of_ne (Ne.symm hjk)]
    · by_cases hk : σ k
      · simp [hj, hk, Function.update_of_ne hjk]
      · simp [hj, hk]

lemma cDag_anticomm {N : ℕ} (j k : Fin N) :
    cDag j ∘ₗ cDag k + cDag k ∘ₗ cDag j = 0 := by
  apply LinearMap.ext; intro v; ext ⟨a, σ⟩
  have hphys := congr_fun (LinearMap.congr_fun (cPhysDag_anticomm j k) (fun τ => v (a, τ))) σ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply, cPhysDag, cDag, LinearMap.coe_mk, AddHom.coe_mk] at hphys ⊢
  calc paritySign ℂ a *
        (if σ j = true then
          prefixSign j.val σ * (paritySign ℂ a *
            if Function.update σ j false k = true then
              prefixSign k.val (Function.update σ j false) *
                v (a, Function.update (Function.update σ j false) k false)
            else 0)
        else 0) +
      paritySign ℂ a *
        (if σ k = true then
          prefixSign k.val σ * (paritySign ℂ a *
            if Function.update σ k false j = true then
              prefixSign j.val (Function.update σ k false) *
                v (a, Function.update (Function.update σ k false) j false)
            else 0)
        else 0)
      = (paritySign ℂ a * paritySign ℂ a) *
          ((if σ j = true then
              prefixSign j.val σ *
                if Function.update σ j false k = true then
                  prefixSign k.val (Function.update σ j false) *
                    v (a, Function.update (Function.update σ j false) k false)
                else 0
            else 0) +
           (if σ k = true then
              prefixSign k.val σ *
                if Function.update σ k false j = true then
                  prefixSign j.val (Function.update σ k false) *
                    v (a, Function.update (Function.update σ k false) j false)
                else 0
            else 0)) := by
        split_ifs <;> ring
    _ = 0 := by rw [hphys, mul_zero]

lemma cPhysAdj_anticomm_cPhysDag {N : ℕ} (j k : Fin N) :
    cPhysAdj j ∘ₗ cPhysDag k + cPhysDag k ∘ₗ cPhysAdj j =
      (if j = k then (1 : ℂ) else 0) • LinearMap.id := by
  apply LinearMap.ext; intro v; ext σ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, cPhysAdj, cPhysDag, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, one_mul]
    cases h : σ j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, add_zero]
      have hupd : Function.update (Function.update σ j true) j false = σ := by
        ext l; by_cases hl : l = j
        · subst hl; simp [h]
        · simp [Function.update_of_ne hl]
      rw [prefixSign_update_ge j.val σ j true (le_refl _), hupd, ← mul_assoc, prefixSign_sq, one_mul]
    | true =>
      simp only [↓reduceIte, Function.update_self, Bool.false_eq_true, zero_add]
      have hupd : Function.update (Function.update σ j false) j true = σ := by
        ext l; by_cases hl : l = j
        · subst hl; simp [h]
        · simp [Function.update_of_ne hl]
      rw [prefixSign_update_ge j.val σ j false (le_refl _), hupd, ← mul_assoc, prefixSign_sq, one_mul]
  · simp only [hjk, ↓reduceIte, zero_mul]
    by_cases hj : σ j
    · by_cases hk : σ k
      · simp [hj, hk, Function.update_of_ne hjk]
      · simp [hj, hk]
    · by_cases hk : σ k
      · simp only [hj, hk, Bool.false_eq_true, ↓reduceIte,
          Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk)]
        rw [Function.update_comm hjk true false σ]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hp1 : prefixSign j.val (Function.update σ k false) = prefixSign j.val σ :=
            prefixSign_update_ge j.val σ k false (le_of_lt hlt)
          have hp2 : prefixSign k.val (Function.update σ j true) = -prefixSign k.val σ := by
            have hnot : Function.update σ j (!σ j) = Function.update σ j true := by simp [hj]
            rw [← hnot]
            exact prefixSign_update_lt_not k.val σ j hlt
          rw [hp1, hp2]; ring
        · have hp1 : prefixSign k.val (Function.update σ j true) = prefixSign k.val σ :=
            prefixSign_update_ge k.val σ j true (le_of_lt hgt)
          have hp2 : prefixSign j.val (Function.update σ k false) = -prefixSign j.val σ := by
            have hnot : Function.update σ k (!σ k) = Function.update σ k false := by simp [hk]
            rw [← hnot]
            exact prefixSign_update_lt_not j.val σ k hgt
          rw [hp1, hp2]; ring
      · simp [hj, hk, Function.update_of_ne (Ne.symm hjk)]

/-- Standard Hermitian inner product on `Config N → ℂ`. -/
def spinInner {N : ℕ} (u v : Config N → ℂ) : ℂ :=
  ∑ σ : Config N, star (u σ) * v σ

lemma spinInner_add_right {N : ℕ} (u v w : Config N → ℂ) :
    spinInner u (v + w) = spinInner u v + spinInner u w := by
  simp [spinInner, mul_add, Finset.sum_add_distrib]

lemma spinInner_smul_right {N : ℕ} (c : ℂ) (u v : Config N → ℂ) :
    spinInner u (c • v) = c * spinInner u v := by
  simp only [spinInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _; ring

lemma spinInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι) (u : Config N → ℂ)
    (f : ι → Config N → ℂ) :
    spinInner u (∑ i ∈ s, f i) = ∑ i ∈ s, spinInner u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, spinInner_add_right, ih]

lemma spinInner_cPhysDag_left {N : ℕ} (j : Fin N) (u v : Config N → ℂ) :
    spinInner (cPhysDag j u) v = spinInner u (cPhysAdj j v) := by
  unfold spinInner
  simp only [cPhysDag, cPhysAdj, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ σ : Config N,
      star (if σ j = true then prefixSign j.val σ * u (Function.update σ j false) else 0) * v σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Config N => σ j = true),
        prefixSign j.val σ * star (u (Function.update σ j false)) * v σ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Config N => σ j = true)]
    have hz : ∑ σ ∈ Finset.univ.filter (fun σ : Config N => ¬ σ j = true),
        star (if σ j = true then prefixSign j.val σ * u (Function.update σ j false) else 0) * v σ = 0 := by
      apply Finset.sum_eq_zero; intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; simp [hσ]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp [hσ, prefixSign_star]
  have h2 : ∑ σ : Config N,
      star (u σ) * (if σ j = true then 0 else prefixSign j.val σ * v (Function.update σ j true)) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Config N => τ j = false),
        star (u τ) * (prefixSign j.val τ * v (Function.update τ j true)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Config N => τ j = false)]
    have hz : ∑ τ ∈ Finset.univ.filter (fun τ : Config N => ¬ τ j = false),
        star (u τ) * (if τ j = true then 0 else prefixSign j.val τ * v (Function.update τ j true)) = 0 := by
      apply Finset.sum_eq_zero; intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hτ; simp [hτ]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl; intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ; simp [hτ]
  rw [h1, h2]
  refine Finset.sum_bij (fun σ _ => Function.update σ j false) ?_ ?_ ?_ ?_
  · intro σ _; simp
  · intro σ₁ hσ₁ σ₂ hσ₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
    ext l
    by_cases hlj : l = j
    · subst hlj; rw [hσ₁, hσ₂]
    · have := congr_fun h l; simpa [Function.update_of_ne hlj] using this
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨Function.update τ j true, by simp, ?_⟩
    ext l; by_cases hlj : l = j
    · subst hlj; simp [hτ]
    · simp [Function.update_of_ne hlj]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hupd : Function.update (Function.update σ j false) j true = σ := by
      ext l; by_cases hlj : l = j
      · subst hlj; simp [hσ]
      · simp [Function.update_of_ne hlj]
    rw [hupd, prefixSign_update_ge j.val σ j false (le_refl _)]; ring

lemma spinInner_permMatrix_left {N : ℕ} (π : Equiv.Perm (Config N)) (u v : Config N → ℂ) :
    spinInner (permMatrix ℂ π *ᵥ u) v = spinInner u (permMatrix ℂ π.symm *ᵥ v) := by
  unfold spinInner
  simp_rw [permMatrix_mulVec]
  refine Fintype.sum_equiv π.symm _ _ (fun σ => by simp)

/-! ### 2. Gauged Free-Fermion Vertex $\widetilde{R}_{0,j}$ and Telescoping Monodromy -/

/-- Auxiliary-embedding maps `embed0` ($|0_0\rangle \otimes u$) and `embed1` ($|1_0\rangle \otimes u$). -/
def embed0 {N : ℕ} (u : Config N → ℂ) : Bool × Config N → ℂ :=
  fun p => if p.1 then 0 else u p.2

def embed1 {N : ℕ} (u : Config N → ℂ) : Bool × Config N → ℂ :=
  fun p => if p.1 then u p.2 else 0

def proj0 {N : ℕ} (v : Bool × Config N → ℂ) : Config N → ℂ :=
  fun σ => v (false, σ)

def proj1 {N : ℕ} (v : Bool × Config N → ℂ) : Config N → ℂ :=
  fun σ => v (true, σ)

@[simp] lemma proj0_embed0 {N : ℕ} (u : Config N → ℂ) : proj0 (embed0 u) = u := rfl
@[simp] lemma proj0_embed1 {N : ℕ} (u : Config N → ℂ) : proj0 (embed1 u) = 0 := rfl
@[simp] lemma proj1_embed0 {N : ℕ} (u : Config N → ℂ) : proj1 (embed0 u) = 0 := rfl
@[simp] lemma proj1_embed1 {N : ℕ} (u : Config N → ℂ) : proj1 (embed1 u) = u := rfl

lemma proj0_add {N : ℕ} (v w : Bool × Config N → ℂ) : proj0 (v + w) = proj0 v + proj0 w := rfl
lemma proj1_add {N : ℕ} (v w : Bool × Config N → ℂ) : proj1 (v + w) = proj1 v + proj1 w := rfl
lemma proj0_smul {N : ℕ} (c : ℂ) (v : Bool × Config N → ℂ) : proj0 (c • v) = c • proj0 v := rfl
lemma proj1_smul {N : ℕ} (c : ℂ) (v : Bool × Config N → ℂ) : proj1 (c • v) = c • proj1 v := rfl
lemma proj0_fDag {N : ℕ} (v : Bool × Config N → ℂ) : proj0 (fDag N v) = 0 := rfl
lemma proj1_fDag {N : ℕ} (v : Bool × Config N → ℂ) : proj1 (fDag N v) = proj0 v := rfl
lemma fDag_embed0 {N : ℕ} (u : Config N → ℂ) : fDag N (embed0 u) = embed1 u := by
  ext ⟨a, σ⟩; cases a <;> simp [fDag, embed0, embed1]
lemma cDag_embed0 {N : ℕ} (j : Fin N) (u : Config N → ℂ) :
    cDag j (embed0 u) = embed0 (cPhysDag j u) := by
  ext ⟨a, σ⟩; cases a <;> by_cases h : σ j <;> simp [cDag, cPhysDag, embed0, h]

/-- Diagonal Jordan-Wigner gauge map $D_k = \operatorname{diag}(I, \prod_{l < k} \sigma_l^z)$. -/
def gaugeMap {N : ℕ} (k : ℕ) : Module.End ℂ (Bool × Config N → ℂ) where
  toFun v p := (if p.1 then prefixSign k p.2 else 1) * v p
  map_add' u v := by ext ⟨a, σ⟩; simp [mul_add]
  map_smul' c v := by ext ⟨a, σ⟩; cases a <;> simp [mul_left_comm]

/-- Gauged free-fermion vertex operator $\widetilde{R}_{0,j}(1, t, \gamma, 0) =
D_j R_{0,j}(1, t, \gamma, 0) D_{j+1}$. -/
def rTilde {N : ℕ} (t γ : ℂ) (j : Fin N) : Module.End ℂ (Bool × Config N → ℂ) where
  toFun v p :=
    match p.1, p.2 j with
    | false, false => v (false, p.2)
    | false, true  => t * v (false, p.2) + γ * prefixSign j.val p.2 * v (true, Function.update p.2 j false)
    | true,  false => t * v (true, p.2) + γ * prefixSign j.val p.2 * v (false, Function.update p.2 j true)
    | true,  true  => -v (true, p.2)
  map_add' u v := by ext ⟨a, σ⟩; cases a <;> cases h : σ j <;> simp [h] <;> ring
  map_smul' c v := by ext ⟨a, σ⟩; cases a <;> cases h : σ j <;> simp [h] <;> ring

/-- Prefix product $W_k = \widetilde{R}_{0,0} \cdots \widetilde{R}_{0,k-1}$ for `k ≤ N`. -/
def wPrefix {N : ℕ} (t γ : ℂ) : (k : ℕ) → k ≤ N → Module.End ℂ (Bool × Config N → ℂ)
  | 0, _ => LinearMap.id
  | k + 1, hk => wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ rTilde t γ ⟨k, hk⟩

/-- Full gauged monodromy operator $W = \widetilde{R}_{0,0} \cdots \widetilde{R}_{0,N-1}$. -/
def wFull {N : ℕ} (t γ : ℂ) : Module.End ℂ (Bool × Config N → ℂ) :=
  wPrefix t γ N (le_refl N)

lemma gaugeMap_vertexMat_mulVec {N : ℕ} (t γ : ℂ) (k : ℕ) (hk : k < N)
    (v : Bool × Config N → ℂ) :
    gaugeMap k (vertexMat N (1 : ℂ) t γ 0 ⟨k, hk⟩ *ᵥ v) =
      rTilde t γ ⟨k, hk⟩ (gaugeMap (k + 1) v) := by
  ext ⟨a, σ⟩
  simp only [gaugeMap, rTilde, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, vertexMat, Matrix.of_apply]
  have hsum_τ : ∀ aIn : Bool,
      ∑ τ : Config N,
        (if ∀ l : Fin N, l ≠ ⟨k, hk⟩ → σ l = τ l then
          rEntry (1 : ℂ) t γ 0 a (σ ⟨k, hk⟩) aIn (τ ⟨k, hk⟩) else 0) * v (aIn, τ) =
      rEntry (1 : ℂ) t γ 0 a (σ ⟨k, hk⟩) aIn (σ ⟨k, hk⟩) * v (aIn, σ) +
      rEntry (1 : ℂ) t γ 0 a (σ ⟨k, hk⟩) aIn (!σ ⟨k, hk⟩) *
        v (aIn, Function.update σ ⟨k, hk⟩ (!σ ⟨k, hk⟩)) := by
    intro aIn
    let σ' := Function.update σ ⟨k, hk⟩ (!σ ⟨k, hk⟩)
    have hne : σ' ≠ σ := by
      intro h
      have := congr_fun h ⟨k, hk⟩
      simp [σ'] at this
    rw [Finset.sum_eq_add σ σ' hne.symm]
    · have h1 : ∀ l : Fin N, l ≠ ⟨k, hk⟩ → σ l = σ l := fun _ _ => rfl
      have h2 : ∀ l : Fin N, l ≠ ⟨k, hk⟩ → σ l = σ' l := fun l hl => by
        simp [σ', Function.update_of_ne hl]
      rw [ite_eq_left h1, ite_eq_left h2]
      simp [σ']
    · intro τ _ ⟨hτσ, hτσ'⟩
      have hnot : ¬ ∀ l : Fin N, l ≠ ⟨k, hk⟩ → σ l = τ l := by
        intro hall
        by_cases hval : τ ⟨k, hk⟩ = σ ⟨k, hk⟩
        · apply hτσ; ext l
          by_cases hlk : l = ⟨k, hk⟩
          · subst hlk; exact hval
          · exact (hall l hlk).symm
        · apply hτσ'; ext l
          by_cases hlk : l = ⟨k, hk⟩
          · subst hlk; simp only [σ', Function.update_self]
            cases h1 : τ ⟨k, hk⟩ <;> cases h2 : σ ⟨k, hk⟩ <;> simp_all
          · simp only [σ', Function.update_of_ne hlk]; exact (hall l hlk).symm
      rw [ite_eq_right hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum_τ]
  rw [Fintype.sum_bool]
  cases a with
  | false =>
    cases hσ : σ ⟨k, hk⟩ with
    | false =>
      simp [rEntry]
    | true =>
      simp only [rEntry, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        one_mul, zero_mul, add_zero, zero_add]
      rw [prefixSign_succ k hk (Function.update σ ⟨k, hk⟩ false),
        prefixSign_update_ge k σ ⟨k, hk⟩ false (le_refl k), Function.update_self, paritySign_false]
      have hsq := prefixSign_sq k σ
      linear_combination -γ * v (true, Function.update σ ⟨k, hk⟩ false) * hsq
  | true =>
    cases hσ : σ ⟨k, hk⟩ with
    | false =>
      simp only [rEntry, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        one_mul, zero_mul, add_zero, zero_add]
      rw [prefixSign_succ k hk σ, hσ, paritySign_false]
      ring
    | true =>
      simp only [rEntry, Bool.not_true, ↓reduceIte, one_mul, zero_mul, add_zero]
      rw [prefixSign_succ k hk σ, hσ, paritySign_true]
      ring

lemma monodromyPrefix_mulVec_eq_wPrefix {N : ℕ} (t γ : ℂ) (k : ℕ) (hk : k ≤ N)
    (v : Bool × Config N → ℂ) :
    monodromyPrefix N (1 : ℂ) t γ 0 k hk *ᵥ v = wPrefix t γ k hk (gaugeMap k v) := by
  induction k generalizing v with
  | zero =>
    ext ⟨a, σ⟩
    simp [monodromyPrefix, wPrefix, gaugeMap]
  | succ k ih =>
    simp only [monodromyPrefix, wPrefix, LinearMap.comp_apply, ← Matrix.mulVec_mulVec]
    rw [ih (Nat.le_of_succ_le hk), gaugeMap_vertexMat_mulVec t γ k hk v]

/-- Transfer matrix action in terms of the gauged monodromy operator $W$:
$\mathcal{T}_N(1, t, \gamma, 0) u = \mathrm{proj}_0(W(\mathrm{embed}_0 u)) +
\mathrm{proj}_1(W(\mathrm{embed}_1 (S_N u)))$. -/
theorem transferMatrix_mulVec_eq_wFull {N : ℕ} (t γ : ℂ) (u : Config N → ℂ) :
    transferMatrix N (1 : ℂ) t γ 0 *ᵥ u =
      proj0 (wFull t γ (embed0 u)) +
      proj1 (wFull t γ (embed1 (spinParityMatrix ℂ N *ᵥ u))) := by
  have hmon : ∀ v : Bool × Config N → ℂ,
      monodromyMatrix N (1 : ℂ) t γ 0 *ᵥ v = wFull t γ (gaugeMap N v) :=
    monodromyPrefix_mulVec_eq_wPrefix t γ N (le_refl N)
  have hg0 : gaugeMap N (embed0 u) = embed0 u := by
    ext ⟨a, σ⟩; cases a <;> simp [gaugeMap, embed0]
  have hg1 : gaugeMap N (embed1 u) = embed1 (spinParityMatrix ℂ N *ᵥ u) := by
    ext ⟨a, σ⟩; cases a <;> simp [gaugeMap, embed1, spinParityMatrix, Matrix.mulVec_diagonal, prefixSign_N]
  ext σ
  simp only [Pi.add_apply, proj0, proj1]
  rw [← hg0, ← hg1, ← hmon, ← hmon]
  simp only [Matrix.mulVec, dotProduct, transferMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, embed0, embed1]
  simp only [↓reduceIte, Bool.false_eq_true, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    add_mul]
  rw [Finset.sum_add_distrib, add_comm]

/-! ### 3. Intertwining Through $W$ and Exact Free-Fermion Eigenvalues -/

lemma rTilde_comp_fDag {N : ℕ} {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2) (j : Fin N) :
    rTilde t γ j ∘ₗ fDag N = (t • fDag N + γ • cDag j) ∘ₗ rTilde t γ j := by
  apply LinearMap.ext; intro v; ext ⟨a, σ⟩
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, rTilde, fDag, cDag, LinearMap.coe_mk, AddHom.coe_mk]
  cases a <;> cases hσ : σ j <;> simp only [↓reduceIte, Bool.false_eq_true,
    Function.update_self, paritySign_false, paritySign_true]
  · ring
  · ring
  · ring
  · have hupd : Function.update (Function.update σ j false) j true = σ := by
      ext l; by_cases hl : l = j
      · subst hl; simp [hσ]
      · simp [Function.update_of_ne hl]
    rw [prefixSign_update_ge j.val σ j false (le_refl _), hupd]
    have hsq := prefixSign_sq j.val σ
    linear_combination v (false, σ) * hff + γ ^ 2 * v (false, σ) * hsq

lemma rTilde_comp_cDag_self {N : ℕ} {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2) (j : Fin N) :
    rTilde t γ j ∘ₗ cDag j = (γ • fDag N + t • cDag j) ∘ₗ rTilde t γ j := by
  apply LinearMap.ext; intro v; ext ⟨a, σ⟩
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, rTilde, fDag, cDag, LinearMap.coe_mk, AddHom.coe_mk]
  cases a <;> cases hσ : σ j <;> simp only [↓reduceIte, Bool.false_eq_true,
    Function.update_self, paritySign_false, paritySign_true]
  · ring
  · ring
  · have hupd : Function.update (Function.update σ j true) j false = σ := by
      ext l; by_cases hl : l = j
      · subst hl; simp [hσ]
      · simp [Function.update_of_ne hl]
    rw [prefixSign_update_ge j.val σ j true (le_refl _), hupd]
    have hsq := prefixSign_sq j.val σ
    linear_combination γ * v (false, σ) * hsq
  · have hupd : Function.update (Function.update σ j false) j true = σ := by
      ext l; by_cases hl : l = j
      · subst hl; simp [hσ]
      · simp [Function.update_of_ne hl]
    rw [prefixSign_update_ge j.val σ j false (le_refl _), hupd]
    have hsq := prefixSign_sq j.val σ
    linear_combination t * γ * v (false, σ) * hsq - prefixSign j.val σ * v (true, Function.update σ j false) * hff

lemma rTilde_comp_cDag_ne {N : ℕ} (t γ : ℂ) {j l : Fin N} (hjl : l ≠ j) :
    rTilde t γ j ∘ₗ cDag l = cDag l ∘ₗ rTilde t γ j := by
  apply LinearMap.ext; intro v; ext ⟨a, σ⟩
  simp only [LinearMap.comp_apply, rTilde, cDag, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hl : σ l
  · have hupd_j : (Function.update σ l false) j = σ j := Function.update_of_ne (Ne.symm hjl) _ _
    have hupd_l : ∀ b : Bool, (Function.update σ j b) l = true := fun b => by
      rw [Function.update_of_ne hjl]; exact hl
    have hcomm : ∀ b : Bool,
        Function.update (Function.update σ j b) l false =
          Function.update (Function.update σ l false) j b := fun b =>
      Function.update_comm (Ne.symm hjl) b false σ
    cases a with
    | false =>
      cases hj : σ j with
      | false =>
        simp [hj, hl, hupd_j]
      | true =>
        simp only [hj, hl, hupd_j, hupd_l, hcomm, ↓reduceIte, paritySign_false, paritySign_true]
        rcases lt_or_gt_of_ne hjl with hlt | hgt
        · have hp1 : prefixSign j.val (Function.update σ l false) = -prefixSign j.val σ := by
            have hn : Function.update σ l (!σ l) = Function.update σ l false := by simp [hl]
            rw [← hn]; exact prefixSign_update_lt_not j.val σ l hlt
          have hp2 : prefixSign l.val (Function.update σ j false) = prefixSign l.val σ :=
            prefixSign_update_ge l.val σ j false (le_of_lt hlt)
          rw [hp1, hp2]; ring
        · have hp1 : prefixSign j.val (Function.update σ l false) = prefixSign j.val σ :=
            prefixSign_update_ge j.val σ l false (le_of_lt hgt)
          have hp2 : prefixSign l.val (Function.update σ j false) = -prefixSign l.val σ := by
            have hn : Function.update σ j (!σ j) = Function.update σ j false := by simp [hj]
            rw [← hn]; exact prefixSign_update_lt_not l.val σ j hgt
          rw [hp1, hp2]; ring
    | true =>
      cases hj : σ j with
      | false =>
        simp only [hj, hl, hupd_j, hupd_l, hcomm, ↓reduceIte, paritySign_false, paritySign_true]
        rcases lt_or_gt_of_ne hjl with hlt | hgt
        · have hp1 : prefixSign j.val (Function.update σ l false) = -prefixSign j.val σ := by
            have hn : Function.update σ l (!σ l) = Function.update σ l false := by simp [hl]
            rw [← hn]; exact prefixSign_update_lt_not j.val σ l hlt
          have hp2 : prefixSign l.val (Function.update σ j true) = prefixSign l.val σ :=
            prefixSign_update_ge l.val σ j true (le_of_lt hlt)
          rw [hp1, hp2]; ring
        · have hp1 : prefixSign j.val (Function.update σ l false) = prefixSign j.val σ :=
            prefixSign_update_ge j.val σ l false (le_of_lt hgt)
          have hp2 : prefixSign l.val (Function.update σ j true) = -prefixSign l.val σ := by
            have hn : Function.update σ j (!σ j) = Function.update σ j true := by simp [hj]
            rw [← hn]; exact prefixSign_update_lt_not l.val σ j hgt
          rw [hp1, hp2]; ring
      | true =>
        simp [hj, hl, hupd_j]
  · have hupd_l : ∀ b : Bool, ¬ (Function.update σ j b) l = true := fun b => by
      rw [Function.update_of_ne hjl]; exact hl
    cases a <;> cases hj : σ j <;> simp [hl, hupd_l]

lemma wPrefix_comp_cDag_ge {N : ℕ} (t γ : ℂ) (k : ℕ) (hk : k ≤ N) {l : Fin N} (hl : k ≤ l.val) :
    wPrefix t γ k hk ∘ₗ cDag l = cDag l ∘ₗ wPrefix t γ k hk := by
  induction k with
  | zero => simp [wPrefix]
  | succ k ih =>
    have hne : l ≠ ⟨k, hk⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
    calc wPrefix t γ (k + 1) hk ∘ₗ cDag l
        = wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ (rTilde t γ ⟨k, hk⟩ ∘ₗ cDag l) := rfl
      _ = (wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ cDag l) ∘ₗ rTilde t γ ⟨k, hk⟩ := by
          rw [rTilde_comp_cDag_ne t γ hne]; rfl
      _ = cDag l ∘ₗ wPrefix t γ (k + 1) hk := by
          rw [ih (Nat.le_of_succ_le hk) (by omega)]; rfl

lemma wPrefix_comp_fDag {N : ℕ} {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2) (k : ℕ) (hk : k ≤ N) :
    wPrefix t γ k hk ∘ₗ fDag N =
      (t ^ k • fDag N +
        γ • ∑ l : Fin k, t ^ (k - 1 - l.val) • cDag ⟨l.val, by omega⟩) ∘ₗ wPrefix t γ k hk := by
  induction k with
  | zero => simp [wPrefix]
  | succ k ih =>
    have hcomm_k : wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ cDag ⟨k, hk⟩ =
        cDag ⟨k, hk⟩ ∘ₗ wPrefix t γ k (Nat.le_of_succ_le hk) :=
      wPrefix_comp_cDag_ge t γ k (Nat.le_of_succ_le hk) (le_refl k)
    calc wPrefix t γ (k + 1) hk ∘ₗ fDag N
        = wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ (rTilde t γ ⟨k, hk⟩ ∘ₗ fDag N) := rfl
      _ = wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ
            ((t • fDag N + γ • cDag ⟨k, hk⟩) ∘ₗ rTilde t γ ⟨k, hk⟩) := by
          rw [rTilde_comp_fDag hff]
      _ = (t • (wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ fDag N) +
            γ • (wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ cDag ⟨k, hk⟩)) ∘ₗ
            rTilde t γ ⟨k, hk⟩ := by
          apply LinearMap.ext; intro v; ext p; simp [LinearMap.comp_apply, map_add, map_smul]
      _ = (t • (t ^ k • fDag N +
              γ • ∑ l : Fin k, t ^ (k - 1 - l.val) • cDag ⟨l.val, by omega⟩) +
            γ • cDag ⟨k, hk⟩) ∘ₗ wPrefix t γ (k + 1) hk := by
          rw [ih (Nat.le_of_succ_le hk), hcomm_k]
          apply LinearMap.ext; intro v; ext p; simp [wPrefix, LinearMap.comp_apply]
      _ = (t ^ (k + 1) • fDag N +
            γ • ∑ l : Fin (k + 1), t ^ (k + 1 - 1 - l.val) • cDag ⟨l.val, by omega⟩) ∘ₗ
            wPrefix t γ (k + 1) hk := by
          congr 1
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
            one_smul, smul_add, smul_smul, Finset.smul_sum, add_assoc]
          congr 1
          · rw [pow_succ']
          · congr 1
            apply Finset.sum_congr rfl
            intro l _
            congr 1
            have hexp : k - l.val = (k - 1 - l.val) + 1 := by omega
            rw [hexp, pow_succ']; ring

/-- Helper: tail operator $\widetilde{R}_{0,k} \cdots \widetilde{R}_{0,N-1}$ commutes with `cDag j`
for `j < k`. -/
lemma wPrefix_comp_cDag {N : ℕ} {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2) (k : ℕ) (hk : k ≤ N)
    (j : Fin N) (hj : j.val < k) :
    wPrefix t γ k hk ∘ₗ cDag j =
      (t • cDag j +
        γ ^ 2 • ∑ l : Fin j.val, t ^ (j.val - 1 - l.val) • cDag ⟨l.val, by omega⟩ +
        (γ * t ^ j.val) • fDag N) ∘ₗ wPrefix t γ k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hj_eq
      have hcomm_k : wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ cDag ⟨k, hk⟩ =
          cDag ⟨k, hk⟩ ∘ₗ wPrefix t γ k (Nat.le_of_succ_le hk) :=
        wPrefix_comp_cDag_ge t γ k (Nat.le_of_succ_le hk) (le_refl k)
      calc wPrefix t γ (k + 1) hk ∘ₗ cDag ⟨k, hk⟩
          = wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ (rTilde t γ ⟨k, hk⟩ ∘ₗ cDag ⟨k, hk⟩) := rfl
        _ = wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ
              ((γ • fDag N + t • cDag ⟨k, hk⟩) ∘ₗ rTilde t γ ⟨k, hk⟩) := by
            rw [rTilde_comp_cDag_self hff]
        _ = (γ • (wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ fDag N) +
              t • (wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ cDag ⟨k, hk⟩)) ∘ₗ
              rTilde t γ ⟨k, hk⟩ := by
            apply LinearMap.ext; intro v; ext p; simp [LinearMap.comp_apply, map_add, map_smul]
        _ = (γ • (t ^ k • fDag N +
                γ • ∑ l : Fin k, t ^ (k - 1 - l.val) • cDag ⟨l.val, by omega⟩) +
              t • cDag ⟨k, hk⟩) ∘ₗ wPrefix t γ (k + 1) hk := by
            rw [wPrefix_comp_fDag hff k (Nat.le_of_succ_le hk), hcomm_k]
            apply LinearMap.ext; intro v; ext p; simp [wPrefix, LinearMap.comp_apply]
        _ = (t • cDag ⟨k, hk⟩ +
              γ ^ 2 • ∑ l : Fin k, t ^ (k - 1 - l.val) • cDag ⟨l.val, by omega⟩ +
              (γ * t ^ k) • fDag N) ∘ₗ wPrefix t γ (k + 1) hk := by
            congr 1
            apply LinearMap.ext; intro v; ext p
            simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, sq]
            ring
    · have hlt : j.val < k := by omega
      have hne : j ≠ ⟨k, hk⟩ := fun h => hjk (congr_arg Fin.val h)
      calc wPrefix t γ (k + 1) hk ∘ₗ cDag j
          = wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ (rTilde t γ ⟨k, hk⟩ ∘ₗ cDag j) := rfl
        _ = (wPrefix t γ k (Nat.le_of_succ_le hk) ∘ₗ cDag j) ∘ₗ rTilde t γ ⟨k, hk⟩ := by
            rw [rTilde_comp_cDag_ne t γ hne]; rfl
        _ = (t • cDag j +
              γ ^ 2 • ∑ l : Fin j.val, t ^ (j.val - 1 - l.val) • cDag ⟨l.val, by omega⟩ +
              (γ * t ^ j.val) • fDag N) ∘ₗ wPrefix t γ (k + 1) hk := by
            rw [ih (Nat.le_of_succ_le hk) hlt]; rfl

/-- Auxiliary Fourier mode $c^\dagger(z) = \sum_{j=0}^{N-1} z^j c_j^\dagger$ (unnormalized). -/
def cMode {N : ℕ} (z : ℂ) : Module.End ℂ (Bool × Config N → ℂ) :=
  ∑ j : Fin N, z ^ j.val • cDag j

/-- Physical Fourier mode $c^{(\mathrm{p})\dagger}(z) = \sum_{j=0}^{N-1} z^j c_j^{(\mathrm{p})\dagger}$. -/
def cPhysMode {N : ℕ} (z : ℂ) : Module.End ℂ (Config N → ℂ) :=
  ∑ j : Fin N, z ^ j.val • cPhysDag j

/-- Physical Fourier annihilation mode $\sum_{j=0}^{N-1} z^{-j} c_j^{(\mathrm{p})}$. -/
def cPhysModeAdj {N : ℕ} (z : ℂ) : Module.End ℂ (Config N → ℂ) :=
  ∑ j : Fin N, (z⁻¹) ^ j.val • cPhysAdj j

/-- Tail operator $\eta^\dagger = \gamma \sum_{l=0}^{N-1} t^{N-1-l} c_l^\dagger$. -/
def etaDag {N : ℕ} (t γ : ℂ) : Module.End ℂ (Bool × Config N → ℂ) :=
  γ • ∑ l : Fin N, t ^ (N - 1 - l.val) • cDag l

/-- Physical tail operator $\eta^{(\mathrm{p})\dagger} = \gamma \sum_{l=0}^{N-1} t^{N-1-l}
c_l^{(\mathrm{p})\dagger}$. -/
def etaPhysDag {N : ℕ} (t γ : ℂ) : Module.End ℂ (Config N → ℂ) :=
  γ • ∑ l : Fin N, t ^ (N - 1 - l.val) • cPhysDag l

lemma fDag_anticomm_cMode {N : ℕ} (z : ℂ) :
    fDag N ∘ₗ cMode z + cMode z ∘ₗ fDag N = 0 := by
  unfold cMode
  rw [lm_comp_sum, lm_sum_comp, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_add, fDag_anticomm_cDag, smul_zero]

lemma cMode_anticomm {N : ℕ} (z w : ℂ) :
    cMode (N := N) z ∘ₗ cMode (N := N) w + cMode (N := N) w ∘ₗ cMode (N := N) z = 0 := by
  unfold cMode
  rw [lm_sum_comp, lm_sum_comp]
  simp_rw [lm_comp_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have hcomm : w ^ k.val * z ^ j.val = z ^ j.val * w ^ k.val := mul_comm _ _
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hcomm, ← smul_add,
    cDag_anticomm, smul_zero]

lemma cMode_embed0 {N : ℕ} (z : ℂ) (u : Config N → ℂ) :
    cMode z (embed0 u) = embed0 (cPhysMode z u) := by
  unfold cMode cPhysMode
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, cDag_embed0]
  ext ⟨a, σ⟩
  cases a <;> simp [embed0]

lemma etaDag_embed0 {N : ℕ} (t γ : ℂ) (u : Config N → ℂ) :
    etaDag t γ (embed0 u) = embed0 (etaPhysDag t γ u) := by
  unfold etaDag etaPhysDag
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, cDag_embed0]
  ext ⟨a, σ⟩
  cases a <;> simp [embed0]

lemma wFull_comp_fDag {N : ℕ} {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2) :
    wFull t γ ∘ₗ fDag N = (t ^ N • fDag N + etaDag t γ) ∘ₗ wFull t γ := by
  simpa [wFull, etaDag] using wPrefix_comp_fDag hff N (le_refl N)

lemma finite_geom_sum_mul (r : ℂ) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    ring

/-- Key Fourier-mode intertwining relation:
$W (c^\dagger(z) + z^N \alpha(z) f^\dagger) = (\lambda(z) c^\dagger(z) + \alpha(z) f^\dagger) W$,
where $\lambda(z) = (t + z)/(1 - tz)$ and $\alpha(z) = \gamma / (1 - tz)$. -/
theorem wFull_comp_cMode_shift {N : ℕ} {t γ z : ℂ} (hff : γ ^ 2 = 1 + t ^ 2)
    (hdenom : 1 - t * z ≠ 0) :
    let lam := (t + z) / (1 - t * z)
    let alp := γ / (1 - t * z)
    wFull t γ ∘ₗ (cMode z + (z ^ N * alp) • fDag N) =
      (lam • cMode z + alp • fDag N) ∘ₗ wFull t γ := by
  dsimp only
  set lam := (t + z) / (1 - t * z)
  set alp := γ / (1 - t * z)
  -- First compute `wFull ∘ cMode z`.
  have hWc : wFull t γ ∘ₗ cMode z =
      (∑ l : Fin N,
          (t * z ^ l.val +
            γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
              t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l +
        (γ * ∑ j : Fin N, (t * z) ^ j.val) • fDag N) ∘ₗ wFull t γ := by
    unfold cMode
    rw [lm_comp_sum]
    have hterm : ∀ j : Fin N,
        wFull t γ ∘ₗ (z ^ j.val • cDag j) =
        ((t * z ^ j.val) • cDag j +
          ∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < j.val),
            (γ ^ 2 * t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l +
          (γ * (t * z) ^ j.val) • fDag N) ∘ₗ wFull t γ := by
      intro j
      rw [LinearMap.comp_smul, wFull, wPrefix_comp_cDag hff N (le_refl N) j j.isLt,
        ← LinearMap.smul_comp]
      congr 1
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_pow, Finset.smul_sum]
      have hsum : ∑ l : Fin j.val,
            (z ^ j.val * γ ^ 2) • (t ^ (j.val - 1 - l.val) • cDag ⟨l.val, by omega⟩) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < j.val),
            (γ ^ 2 * t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l := by
        refine Finset.sum_bij (fun (l : Fin j.val) _ => (⟨l.val, Nat.lt_trans l.isLt j.isLt⟩ : Fin N)) ?_ ?_ ?_ ?_
        · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact l.isLt
        · intro l₁ _ l₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          exact ⟨⟨l.val, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro l _
          rw [smul_smul]; congr 1; ring
      rw [hsum, mul_comm (z ^ j.val) t]
      congr 1; congr 1; ring
    simp_rw [hterm, ← lm_sum_comp]
    congr 1
    simp only [Finset.sum_add_distrib]
    have hdouble :
        ∑ j : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < j.val),
          (γ ^ 2 * t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l =
        ∑ l : Fin N,
          (γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
            t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l := by
      -- Exchange order of summation via indicator `if l.val < j.val`.
      have hL : ∀ j : Fin N,
          ∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < j.val),
            (γ ^ 2 * t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l =
          ∑ l : Fin N, if l.val < j.val then
            (γ ^ 2 * t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l else 0 := fun j =>
        Finset.sum_filter _ _
      have hR : ∀ l : Fin N,
          (γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
            t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l =
          ∑ j : Fin N, if l.val < j.val then
            (γ ^ 2 * t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l else 0 := by
        intro l
        rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc]
      simp_rw [hL, hR]
      exact Finset.sum_comm
    rw [hdouble, ← Finset.sum_add_distrib]
    have hsum_add : ∑ l : Fin N, ((t * z ^ l.val) • cDag l +
          (γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
            t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l) =
        ∑ l : Fin N, (t * z ^ l.val +
          γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
            t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l := by
      apply Finset.sum_congr rfl; intro l _; rw [← add_smul]
    rw [hsum_add, ← Finset.sum_smul, Finset.mul_sum]
  -- Now add `(z^N * alp) • (wFull ∘ fDag)`.
  rw [LinearMap.comp_add, LinearMap.comp_smul, hWc, wFull_comp_fDag hff,
    ← LinearMap.smul_comp, ← LinearMap.add_comp]
  congr 1
  -- Evaluate the two geometric sums cleanly.
  have hgeom_f : ∑ j : Fin N, (t * z) ^ j.val = (1 - (t * z) ^ N) / (1 - t * z) := by
    rw [eq_div_iff hdenom, mul_comm]
    have hfin : ∑ j : Fin N, (t * z) ^ j.val = ∑ k ∈ Finset.range N, (t * z) ^ k :=
      Fin.sum_univ_eq_sum_range (fun k => (t * z) ^ k) N
    rw [hfin, finite_geom_sum_mul]
  have hgeom_c : ∀ l : Fin N,
      (t * z ^ l.val +
        γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
          t ^ (j.val - 1 - l.val) * z ^ j.val) +
      z ^ N * alp * (γ * t ^ (N - 1 - l.val)) = lam * z ^ l.val := by
    intro l
    have hsum_range :
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
          t ^ (j.val - 1 - l.val) * z ^ j.val =
        z ^ (l.val + 1) * ∑ r ∈ Finset.range (N - 1 - l.val), (t * z) ^ r := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun r hr => (⟨l.val + 1 + r, by
        simp only [Finset.mem_range] at hr; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro r₁ _ r₂ _ h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjlt := j.isLt
        refine ⟨j.val - 1 - l.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      · intro r _
        have hsub : l.val + 1 + r - 1 - l.val = r := by omega
        rw [hsub, mul_pow, pow_add]
        ring
    rw [hsum_range]
    have hmul := finite_geom_sum_mul (t * z) (N - 1 - l.val)
    have hpow_combine : z ^ (l.val + 1) * (t * z) ^ (N - 1 - l.val) =
        z ^ N * t ^ (N - 1 - l.val) := by
      rw [mul_pow, ← mul_assoc, mul_comm (z ^ (l.val + 1)) (t ^ (N - 1 - l.val)),
        mul_assoc, ← pow_add]
      have hexp : l.val + 1 + (N - 1 - l.val) = N := by have := l.isLt; omega
      rw [hexp, mul_comm]
    -- Clear the denominator `1 - t * z`.
    apply mul_left_cancel₀ hdenom
    have halp : (1 - t * z) * alp = γ := mul_div_cancel₀ γ hdenom
    have hlam : (1 - t * z) * lam = t + z := mul_div_cancel₀ (t + z) hdenom
    calc (1 - t * z) *
          (t * z ^ l.val +
            γ ^ 2 * (z ^ (l.val + 1) * ∑ r ∈ Finset.range (N - 1 - l.val), (t * z) ^ r) +
            z ^ N * alp * (γ * t ^ (N - 1 - l.val)))
        = (1 - t * z) * (t * z ^ l.val) +
          γ ^ 2 * z ^ (l.val + 1) * ((1 - t * z) * ∑ r ∈ Finset.range (N - 1 - l.val), (t * z) ^ r) +
          z ^ N * ((1 - t * z) * alp) * (γ * t ^ (N - 1 - l.val)) := by ring
      _ = (1 - t * z) * (t * z ^ l.val) +
          γ ^ 2 * z ^ (l.val + 1) * (1 - (t * z) ^ (N - 1 - l.val)) +
          z ^ N * γ * (γ * t ^ (N - 1 - l.val)) := by rw [hmul, halp]
      _ = (1 - t * z) * (t * z ^ l.val) + γ ^ 2 * z ^ (l.val + 1) -
          γ ^ 2 * (z ^ (l.val + 1) * (t * z) ^ (N - 1 - l.val)) +
          γ ^ 2 * (z ^ N * t ^ (N - 1 - l.val)) := by ring
      _ = (1 - t * z) * (t * z ^ l.val) + (1 + t ^ 2) * (z ^ l.val * z) := by
          rw [hpow_combine, hff, pow_succ]; ring
      _ = (t + z) * z ^ l.val := by ring
      _ = (1 - t * z) * (lam * z ^ l.val) := by rw [← mul_assoc, hlam]
  have hf_coeff : γ * ∑ j : Fin N, (t * z) ^ j.val + z ^ N * alp * t ^ N = alp := by
    rw [hgeom_f]
    apply mul_left_cancel₀ hdenom
    have halp : (1 - t * z) * alp = γ := mul_div_cancel₀ γ hdenom
    calc (1 - t * z) * (γ * ((1 - (t * z) ^ N) / (1 - t * z)) + z ^ N * alp * t ^ N)
        = γ * ((1 - t * z) * ((1 - (t * z) ^ N) / (1 - t * z))) +
          z ^ N * ((1 - t * z) * alp) * t ^ N := by ring
      _ = γ * (1 - (t * z) ^ N) + z ^ N * γ * t ^ N := by rw [mul_div_cancel₀ _ hdenom, halp]
      _ = γ := by rw [mul_pow]; ring
      _ = (1 - t * z) * alp := halp.symm
  -- Assemble the `cDag l` and `fDag` linear combinations.
  unfold etaDag cMode
  rw [smul_add, smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
  calc ∑ l : Fin N, (t * z ^ l.val +
          γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
            t ^ (j.val - 1 - l.val) * z ^ j.val) • cDag l +
        (γ * ∑ j : Fin N, (t * z) ^ j.val) • fDag N +
        ((z ^ N * alp * t ^ N) • fDag N +
          ∑ l : Fin N, (z ^ N * alp * γ) • (t ^ (N - 1 - l.val) • cDag l))
      = (∑ l : Fin N, ((t * z ^ l.val +
            γ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => l.val < j.val),
              t ^ (j.val - 1 - l.val) * z ^ j.val) +
            z ^ N * alp * (γ * t ^ (N - 1 - l.val))) • cDag l) +
        (γ * ∑ j : Fin N, (t * z) ^ j.val + z ^ N * alp * t ^ N) • fDag N := by
        simp_rw [smul_smul, add_smul, Finset.sum_add_distrib, mul_assoc]
        abel
    _ = ∑ l : Fin N, (lam * z ^ l.val) • cDag l + alp • fDag N := by
        simp_rw [hgeom_c, hf_coeff]
    _ = ∑ l : Fin N, lam • (z ^ l.val • cDag l) + alp • fDag N := by
        simp_rw [smul_smul]

/-- Composition of a list of endomorphisms in order `[A₀, A₁, ..., A_{m-1}] ↦ A₀ ∘ A₁ ∘ ... ∘ A_{m-1}`. -/
def compList {V : Type*} [AddCommGroup V] [Module ℂ V] :
    List (Module.End ℂ V) → Module.End ℂ V
  | [] => LinearMap.id
  | A :: As => A ∘ₗ compList As

@[simp] lemma compList_nil {V : Type*} [AddCommGroup V] [Module ℂ V] :
    compList ([] : List (Module.End ℂ V)) = LinearMap.id := rfl

@[simp] lemma compList_cons {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (As : List (Module.End ℂ V)) :
    compList (A :: As) = A ∘ₗ compList As := rfl

lemma compList_append {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L₁ L₂ : List (Module.End ℂ V)) :
    compList (L₁ ++ L₂) = compList L₁ ∘ₗ compList L₂ := by
  induction L₁ with
  | nil => simp
  | cons A As ih => simp [ih, LinearMap.comp_assoc]

/-- Pushing `fDag` left past a list of `cMode` operators introduces `(-1)^L.length`. -/
lemma compList_cMode_fDag {N : ℕ} (L : List ℂ) :
    compList (L.map cMode) ∘ₗ fDag N =
      ((-1 : ℂ) ^ L.length) • (fDag N ∘ₗ compList (L.map cMode)) := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    have hanti : cMode z ∘ₗ fDag N = -(fDag N ∘ₗ cMode z) := by
      have h := fDag_anticomm_cMode (N := N) z
      exact eq_neg_of_add_eq_zero_right h
    calc compList ((z :: zs).map cMode) ∘ₗ fDag N
        = cMode z ∘ₗ (compList (zs.map cMode) ∘ₗ fDag N) := rfl
      _ = cMode z ∘ₗ (((-1 : ℂ) ^ zs.length) • (fDag N ∘ₗ compList (zs.map cMode))) := by rw [ih]
      _ = ((-1 : ℂ) ^ zs.length) • ((cMode z ∘ₗ fDag N) ∘ₗ compList (zs.map cMode)) := by
          rw [LinearMap.comp_smul, LinearMap.comp_assoc]
      _ = ((-1 : ℂ) ^ (zs.length + 1)) • (fDag N ∘ₗ compList ((z :: zs).map cMode)) := by
          apply LinearMap.ext; intro v; ext p
          simp [hanti, LinearMap.comp_apply, pow_succ']

/-- Elementary linearization identity modulo `(fDag)^2 = 0` (Eq. (481) of the manuscript). -/
lemma compList_linear_fDag {N : ℕ} (L : List (ℂ × ℂ × ℂ)) :
    compList (L.map fun p => p.2.1 • cMode p.1 + p.2.2 • fDag N) =
      (L.map (fun p => p.2.1)).prod • compList (L.map fun p => cMode p.1) +
      fDag N ∘ₗ ∑ r : Fin L.length,
        ((-1 : ℂ) ^ r.val * (L.get r).2.2 * ((L.eraseIdx r.val).map (fun p => p.2.1)).prod) •
          compList ((L.eraseIdx r.val).map fun p => cMode p.1) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨z, μ, β⟩
    simp only [List.map_cons, compList_cons, List.prod_cons, List.length_cons]
    rw [ih, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp]
    -- Term (a): `μ • cMode z ∘ (∏ μ_q) compList cMode`
    -- Term (b): `μ • cMode z ∘ (fDag ∘ ∑_r ...)` = `- fDag ∘ (μ • cMode z ∘ ∑_r ...)`
    -- Term (c): `β • fDag ∘ (∏ μ_q) compList cMode` (the `r = 0` term!)
    -- Term (d): `β • fDag ∘ (fDag ∘ ...)` = `0`!
    have hanti : cMode z ∘ₗ fDag N = -(fDag N ∘ₗ cMode z) :=
      eq_neg_of_add_eq_zero_right (fDag_anticomm_cMode z)
    have htermD : (β • fDag N) ∘ₗ (fDag N ∘ₗ ∑ r : Fin ps.length,
        ((-1 : ℂ) ^ r.val * (ps.get r).2.2 * ((ps.eraseIdx r.val).map (fun p => p.2.1)).prod) •
          compList ((ps.eraseIdx r.val).map fun p => cMode p.1)) = 0 := by
      rw [LinearMap.smul_comp, ← LinearMap.comp_assoc, fDag_comp_fDag, LinearMap.zero_comp, smul_zero]
    rw [htermD, add_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, List.get_eq_getElem, List.getElem_cons_zero,
      List.eraseIdx_zero, List.tail_cons, Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ,
      List.map_cons, List.prod_cons, compList_cons]
    have hA : (μ • cMode (N := N) z) ∘ₗ ((ps.map fun p => p.2.1).prod • compList (ps.map fun p => cMode (N := N) p.1)) =
        (μ * (ps.map fun p => p.2.1).prod) • (cMode (N := N) z ∘ₗ compList (ps.map fun p => cMode (N := N) p.1)) := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    have hC : (β • fDag N) ∘ₗ ((ps.map fun p => p.2.1).prod • compList (ps.map fun p => cMode (N := N) p.1)) =
        fDag N ∘ₗ ((β * (ps.map fun p => p.2.1).prod) • compList (ps.map fun p => cMode (N := N) p.1)) := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul, smul_smul]
    have hB : (μ • cMode (N := N) z) ∘ₗ (fDag N ∘ₗ ∑ r : Fin ps.length,
          ((-1 : ℂ) ^ r.val * (ps[r.val]).2.2 *
            ((ps.eraseIdx r.val).map fun p => p.2.1).prod) •
            compList ((ps.eraseIdx r.val).map fun p => cMode (N := N) p.1)) =
        ∑ r : Fin ps.length,
          fDag N ∘ₗ (((-1 : ℂ) ^ (r.val + 1) * (ps[r.val]).2.2 *
            (μ * ((ps.eraseIdx r.val).map fun p => p.2.1).prod)) •
            (cMode (N := N) z ∘ₗ compList ((ps.eraseIdx r.val).map fun p => cMode (N := N) p.1))) := by
      rw [LinearMap.smul_comp, ← LinearMap.comp_assoc, hanti, LinearMap.neg_comp, smul_neg,
        LinearMap.comp_assoc, lm_comp_sum, lm_comp_sum, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _
      simp only [LinearMap.comp_smul, smul_smul, ← neg_smul, pow_succ']
      congr 1; ring
    rw [hA, hC, hB, LinearMap.comp_add, lm_comp_sum]
    abel

/-- Intertwining a product of shifted modes through $W$. -/
lemma wFull_comp_compList {N : ℕ} {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2)
    (L : List ℂ) (hdenom : ∀ z ∈ L, 1 - t * z ≠ 0) :
    wFull t γ ∘ₗ compList (L.map fun z => cMode z + (z ^ N * (γ / (1 - t * z))) • fDag N) =
      compList (L.map fun z => ((t + z) / (1 - t * z)) • cMode z + (γ / (1 - t * z)) • fDag N) ∘ₗ
        wFull t γ := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    have hz : 1 - t * z ≠ 0 := hdenom z List.mem_cons_self
    have hzs : ∀ w ∈ zs, 1 - t * w ≠ 0 := fun w hw => hdenom w (List.mem_cons_of_mem z hw)
    calc wFull t γ ∘ₗ compList ((z :: zs).map fun w => cMode w + (w ^ N * (γ / (1 - t * w))) • fDag N)
        = (wFull t γ ∘ₗ (cMode z + (z ^ N * (γ / (1 - t * z))) • fDag N)) ∘ₗ
            compList (zs.map fun w => cMode w + (w ^ N * (γ / (1 - t * w))) • fDag N) := rfl
      _ = (((t + z) / (1 - t * z)) • cMode z + (γ / (1 - t * z)) • fDag N) ∘ₗ
            (wFull t γ ∘ₗ compList (zs.map fun w => cMode w + (w ^ N * (γ / (1 - t * w))) • fDag N)) := by
          rw [wFull_comp_cMode_shift hff hz]; rfl
      _ = compList ((z :: zs).map fun w => ((t + w) / (1 - t * w)) • cMode w + (γ / (1 - t * w)) • fDag N) ∘ₗ
            wFull t γ := by
          rw [ih hzs]; rfl

/-- All-up vacuum state $\ket{\emptyset}$ (all spins `false`). -/
def vac (N : ℕ) : Config N → ℂ :=
  fun σ => if σ = fun _ => false then 1 else 0

/-- Unnormalized Slater state $\ket{L} = c^{(\mathrm{p})\dagger}(z_0) \cdots
c^{(\mathrm{p})\dagger}(z_{M-1}) \ket{\emptyset}$ for a list of complex spectral parameters `L`. -/
def slater {N : ℕ} (L : List ℂ) : Config N → ℂ :=
  compList (L.map cPhysMode) (vac N)

lemma slater_nil (N : ℕ) : slater ([] : List ℂ) = vac N := rfl

lemma slater_cons {N : ℕ} (z : ℂ) (L : List ℂ) :
    slater (N := N) (z :: L) = cPhysMode z (slater L) := rfl

lemma compList_cMode_embed0 {N : ℕ} (L : List ℂ) (u : Config N → ℂ) :
    compList (L.map cMode) (embed0 u) = embed0 (compList (L.map cPhysMode) u) := by
  induction L with
  | nil => rfl
  | cons z zs ih => simp [ih, cMode_embed0]

lemma rTilde_embed0_vac {N : ℕ} (t γ : ℂ) (j : Fin N) :
    rTilde t γ j (embed0 (vac N)) = embed0 (vac N) := by
  ext ⟨a, σ⟩
  simp only [rTilde, embed0, vac, LinearMap.coe_mk, AddHom.coe_mk]
  cases a with
  | false =>
    cases hσ : σ j with
    | false => rfl
    | true =>
      have hne : σ ≠ fun _ => false := fun h => by rw [h] at hσ; exact Bool.false_ne_true hσ
      simp [hne]
  | true =>
    cases hσ : σ j with
    | false =>
      have hne : Function.update σ j true ≠ fun _ => false := fun h => by
        have := congr_fun h j; simp at this
      simp [hne]
    | true => simp

lemma wPrefix_embed0_vac {N : ℕ} (t γ : ℂ) (k : ℕ) (hk : k ≤ N) :
    wPrefix t γ k hk (embed0 (vac N)) = embed0 (vac N) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wPrefix, LinearMap.comp_apply, rTilde_embed0_vac, ih]

lemma wFull_embed0_vac {N : ℕ} (t γ : ℂ) :
    wFull t γ (embed0 (vac N)) = embed0 (vac N) :=
  wPrefix_embed0_vac t γ N (le_refl N)

lemma spinParity_cPhysDag {N : ℕ} (j : Fin N) (u : Config N → ℂ) :
    spinParityMatrix ℂ N *ᵥ cPhysDag j u = -(cPhysDag j (spinParityMatrix ℂ N *ᵥ u)) := by
  ext σ
  simp only [spinParityMatrix, Matrix.mulVec_diagonal, Pi.neg_apply, cPhysDag,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : σ j
  · simp only [h, ↓reduceIte]
    have hnot : Function.update σ j (!σ j) = Function.update σ j false := by simp [h]
    rw [← hnot, spinParityBool_update_not, paritySign_not]
    ring
  · simp [h]

lemma spinParity_cPhysMode {N : ℕ} (z : ℂ) (u : Config N → ℂ) :
    spinParityMatrix ℂ N *ᵥ cPhysMode z u = -(cPhysMode z (spinParityMatrix ℂ N *ᵥ u)) := by
  unfold cPhysMode
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec_sum, Matrix.mulVec_smul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [spinParity_cPhysDag, smul_neg]

lemma spinParity_vac (N : ℕ) : spinParityMatrix ℂ N *ᵥ vac N = vac N := by
  ext σ
  simp only [spinParityMatrix, Matrix.mulVec_diagonal, vac]
  split_ifs with h
  · subst h
    have h0 : spinParityBool (fun _ : Fin N => false) = false := by
      simp [spinParityBool, downCount]
    simp [h0]
  · simp

lemma spinParity_slater {N : ℕ} (L : List ℂ) :
    spinParityMatrix ℂ N *ᵥ slater L = ((-1 : ℂ) ^ L.length) • slater L := by
  induction L with
  | nil => simpa [slater_nil] using spinParity_vac N
  | cons z zs ih =>
    rw [slater_cons, spinParity_cPhysMode, ih, map_smul, List.length_cons, pow_succ',
      neg_one_mul, neg_smul]

/-- Twisted boundary sign $\epsilon_M = -(-1)^M$ (equals $(-1)^{M-1}$ for $M \ge 1$). -/
def twistSign (M : ℕ) : ℂ :=
  if M % 2 = 0 then -1 else 1

lemma twistSign_sq (M : ℕ) : twistSign M * twistSign M = 1 := by
  unfold twistSign; split_ifs <;> ring

lemma neg_one_pow_eq_neg_twistSign (M : ℕ) : (-1 : ℂ) ^ M = -twistSign M := by
  unfold twistSign
  rcases Nat.mod_two_eq_zero_or_one M with h | h
  · rw [ite_eq_left h, (Nat.even_iff.mpr h).neg_one_pow]; ring
  · rw [ite_eq_right (by omega), (Nat.odd_iff.mpr h).neg_one_pow]

lemma neg_one_pow_pred_eq_twistSign {M : ℕ} (hM : 1 ≤ M) :
    (-1 : ℂ) ^ (M - 1) = twistSign M := by
  have h1 : (-1 : ℂ) ^ M = (-1 : ℂ) * (-1 : ℂ) ^ (M - 1) := by
    have : M = (M - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [neg_one_pow_eq_neg_twistSign] at h1
  exact neg_inj.mp (by simpa [neg_one_mul] using h1.symm)

/-- Free-fermion transfer eigenvalue $\Lambda_L(t) = (1 + (-1)^M t^N) \prod_{z \in L}
\frac{t + z}{1 - t z}$ for $a = 1, b = t, c = \gamma$ with $\gamma^2 = 1 + t^2$. -/
def ffEigenvalue (N : ℕ) (t : ℂ) (L : List ℂ) : ℂ :=
  (1 + (-1 : ℂ) ^ L.length * t ^ N) * (L.map fun z => (t + z) / (1 - t * z)).prod

/-- Exact free-fermion transfer eigenvalue theorem (Lemma 2(ii) of the manuscript):
if $\gamma^2 = 1 + t^2$, every $z \in L$ satisfies $z^N = \epsilon_{|L|}$ and $1 - t z \neq 0$,
then $\mathcal{T}_N(1, t, \gamma, 0) \ket{L} = \Lambda_L(t) \ket{L}$. -/
theorem transferMatrix_slater {N : ℕ} {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2)
    (L : List ℂ)
    (hroot : ∀ z ∈ L, z ^ N = twistSign L.length)
    (hdenom : ∀ z ∈ L, 1 - t * z ≠ 0) :
    transferMatrix N (1 : ℂ) t γ 0 *ᵥ slater L = ffEigenvalue N t L • slater L := by
  rw [transferMatrix_mulVec_eq_wFull, spinParity_slater]
  set M := L.length
  set ε := twistSign M
  have hε_sq : ε * ε = 1 := twistSign_sq M
  by_cases hM : M = 0
  · have hL : L = [] := List.eq_nil_of_length_eq_zero hM
    subst hL
    simp only [hM, slater_nil, List.length_nil, pow_zero, one_smul, ffEigenvalue, List.map_nil,
      List.prod_nil, mul_one, one_mul]
    rw [wFull_embed0_vac, ← fDag_embed0]
    have hWf : wFull t γ (fDag N (embed0 (vac N))) =
        (t ^ N • fDag N + etaDag (N := N) t γ) (embed0 (vac N)) := by
      have := LinearMap.congr_fun (wFull_comp_fDag (N := N) hff) (embed0 (vac N))
      simpa [LinearMap.comp_apply, wFull_embed0_vac] using this
    rw [hWf, LinearMap.add_apply, LinearMap.smul_apply, fDag_embed0, etaDag_embed0,
      proj0_embed0, proj1_add, proj1_smul, proj1_embed1, proj1_embed0, add_zero]
    rw [add_smul, one_smul]
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hneg1M : (-1 : ℂ) ^ M = -ε := neg_one_pow_eq_neg_twistSign M
    have hneg1M1 : (-1 : ℂ) ^ (M - 1) = ε := neg_one_pow_pred_eq_twistSign hM1
    let lam : ℂ → ℂ := fun z => (t + z) / (1 - t * z)
    let alp : ℂ → ℂ := fun z => γ / (1 - t * z)
    -- Step 1: Auxiliary equation (508) via `wFull_comp_compList` on `embed0 (vac N)`.
    have hEq1 :
        proj0 (wFull t γ (embed0 (slater (N := N) L))) +
          ε • ∑ r : Fin M,
            ((-1 : ℂ) ^ r.val * alp (L.get r)) •
              proj0 (wFull t γ (embed1 (slater (N := N) (L.eraseIdx r.val)))) =
        (L.map lam).prod • slater (N := N) L := by
      have hW := LinearMap.congr_fun (wFull_comp_compList hff L hdenom) (embed0 (vac N))
      simp only [LinearMap.comp_apply, wFull_embed0_vac] at hW
      have hLHS_lin :
          compList (L.map fun z => cMode z + (z ^ N * alp z) • fDag N) =
            compList (L.map cMode) +
            fDag N ∘ₗ ∑ r : Fin M,
              ((-1 : ℂ) ^ r.val * (ε * alp (L.get r))) •
                compList ((L.eraseIdx r.val).map cMode) := by
        have hlin := compList_linear_fDag (N := N) (L.map fun z => (z, (1 : ℂ), z ^ N * alp z))
        have hmap1 : (L.map fun z => (z, (1 : ℂ), z ^ N * alp z)).map
            (fun p => p.2.1 • cMode p.1 + p.2.2 • fDag N) =
            L.map (fun z => cMode z + (z ^ N * alp z) • fDag N) := by
          simp [List.map_map]
        have hmap2 : ((L.map fun z => (z, (1 : ℂ), z ^ N * alp z)).map fun p => p.2.1).prod = 1 := by
          rw [List.map_map]
          exact List.prod_eq_one (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl)
        have hmap3 : (L.map fun z => (z, (1 : ℂ), z ^ N * alp z)).map (fun p => cMode (N := N) p.1) =
            L.map (cMode (N := N)) := by rw [List.map_map]; rfl
        rw [hmap1, hmap2, one_smul, hmap3] at hlin
        rw [hlin]
        congr 2
        refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ (fun r => ?_)
        have hget : (L.map fun z => (z, (1 : ℂ), z ^ N * alp z)).get r =
            (L.get (finCongr (List.length_map _) r), (1 : ℂ),
              (L.get (finCongr (List.length_map _) r)) ^ N *
                alp (L.get (finCongr (List.length_map _) r))) := by
          simp [List.get_eq_getElem]
        have herase : ((L.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val) =
            (L.eraseIdx r.val).map (fun z => (z, (1 : ℂ), z ^ N * alp z)) :=
          list_eraseIdx_map _ _ _
        rw [hget, herase]
        have hprod1 : (((L.eraseIdx r.val).map fun z => (z, (1 : ℂ), z ^ N * alp z)).map
            fun p => p.2.1).prod = 1 := by
          rw [List.map_map]
          exact List.prod_eq_one (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl)
        have hcm : ((L.eraseIdx r.val).map fun z => (z, (1 : ℂ), z ^ N * alp z)).map
            (fun p => cMode (N := N) p.1) = (L.eraseIdx r.val).map (cMode (N := N)) := by
          rw [List.map_map]; rfl
        have hzr : (L.get (finCongr (List.length_map _) r)) ^ N = ε :=
          hroot _ (List.get_mem _ _)
        rw [hprod1, mul_one, hcm, hzr]
        rfl
      have hRHS_lin :
          compList (L.map fun z => lam z • cMode z + alp z • fDag N) =
            (L.map lam).prod • compList (L.map cMode) +
            fDag N ∘ₗ ∑ r : Fin M,
              ((-1 : ℂ) ^ r.val * alp (L.get r) * ((L.eraseIdx r.val).map lam).prod) •
                compList ((L.eraseIdx r.val).map cMode) := by
        have hlin := compList_linear_fDag (N := N) (L.map fun z => (z, lam z, alp z))
        have hmap1 : (L.map fun z => (z, lam z, alp z)).map
            (fun p => p.2.1 • cMode p.1 + p.2.2 • fDag N) =
            L.map (fun z => lam z • cMode z + alp z • fDag N) := by simp [List.map_map]
        have hmap2 : ((L.map fun z => (z, lam z, alp z)).map fun p => p.2.1).prod =
            (L.map lam).prod := by rw [List.map_map]; rfl
        have hmap3 : (L.map fun z => (z, lam z, alp z)).map (fun p => cMode (N := N) p.1) =
            L.map (cMode (N := N)) := by rw [List.map_map]; rfl
        rw [hmap1, hmap2, hmap3] at hlin
        rw [hlin]
        congr 2
        refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ (fun r => ?_)
        have hget : (L.map fun z => (z, lam z, alp z)).get r =
            (L.get (finCongr (List.length_map _) r),
              lam (L.get (finCongr (List.length_map _) r)),
              alp (L.get (finCongr (List.length_map _) r))) := by
          simp [List.get_eq_getElem]
        have herase : ((L.map fun z => (z, lam z, alp z)).eraseIdx r.val) =
            (L.eraseIdx r.val).map (fun z => (z, lam z, alp z)) :=
          list_eraseIdx_map _ _ _
        rw [hget, herase]
        have hpm : (((L.eraseIdx r.val).map fun z => (z, lam z, alp z)).map fun p => p.2.1).prod =
            ((L.eraseIdx r.val).map lam).prod := by rw [List.map_map]; rfl
        have hcm : ((L.eraseIdx r.val).map fun z => (z, lam z, alp z)).map (fun p => cMode (N := N) p.1) =
            (L.eraseIdx r.val).map (cMode (N := N)) := by rw [List.map_map]; rfl
        rw [hpm, hcm]
        rfl
      rw [hLHS_lin, hRHS_lin] at hW
      have hp0 := congr_arg proj0 hW
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, map_add, map_sum, map_smul, compList_cMode_embed0,
        fDag_embed0, proj0_add, proj0_smul, proj0_embed0] at hp0
      have hproj_sum :
          proj0 (∑ r : Fin M,
            ((-1 : ℂ) ^ r.val * (ε * alp (L.get r))) •
              wFull t γ (embed1 (slater (N := N) (L.eraseIdx r.val)))) =
          ε • ∑ r : Fin M,
            ((-1 : ℂ) ^ r.val * alp (L.get r)) •
              proj0 (wFull t γ (embed1 (slater (N := N) (L.eraseIdx r.val)))) := by
        ext σ
        simp only [proj0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      have hproj_rhs :
          proj0 (∑ x : Fin M,
            ((-1 : ℂ) ^ x.val * alp (L.get x) * ((L.eraseIdx x.val).map lam).prod) •
              embed1 (slater (N := N) (L.eraseIdx x.val))) = 0 := by
        ext σ; simp [proj0, embed1]
      change proj0 (wFull t γ (embed0 (slater (N := N) L))) +
          proj0 (∑ r : Fin M,
            ((-1 : ℂ) ^ r.val * (ε * alp (L.get r))) •
              wFull t γ (embed1 (slater (N := N) (L.eraseIdx r.val)))) =
        (L.map lam).prod • slater (N := N) L +
          proj0 (∑ x : Fin M,
            ((-1 : ℂ) ^ x.val * alp (L.get x) * ((L.eraseIdx x.val).map lam).prod) •
              embed1 (slater (N := N) (L.eraseIdx x.val))) at hp0
      rw [hproj_sum, hproj_rhs, add_zero] at hp0
      exact hp0
    -- Helper: pushing `wFull` through `∏_{w ∈ K} (cMode w + w^N alp w fDag) (fDag v0)` for any
    -- sublist `K` of `L`.
    have hWf_sub : ∀ (K : List ℂ), (∀ z ∈ K, 1 - t * z ≠ 0) →
        wFull t γ (embed1 (slater K)) =
          ((-1 : ℂ) ^ K.length) •
            (compList (K.map fun z => lam z • cMode z + alp z • fDag N)
              ((t ^ N • fDag N + etaDag (N := N) t γ) (embed0 (vac N)))) := by
      intro K hKd
      have hprep :
          compList (K.map fun z => cMode z + (z ^ N * alp z) • fDag N) (fDag N (embed0 (vac N))) =
          ((-1 : ℂ) ^ K.length) • embed1 (slater K) := by
        have hlin := compList_linear_fDag (N := N) (K.map fun z => (z, (1 : ℂ), z ^ N * alp z))
        have hmap1 : (K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).map
            (fun p => p.2.1 • cMode p.1 + p.2.2 • fDag N) =
            K.map (fun z => cMode z + (z ^ N * alp z) • fDag N) := by simp [List.map_map]
        have hmap2 : ((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).map fun p => p.2.1).prod = 1 := by
          rw [List.map_map]
          exact List.prod_eq_one (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl)
        have hmap3 : (K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).map (fun p => cMode (N := N) p.1) =
            K.map (cMode (N := N)) := by rw [List.map_map]; rfl
        rw [hmap1, hmap2, one_smul, hmap3] at hlin
        have happ := LinearMap.congr_fun hlin (fDag N (embed0 (vac N)))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
          LinearMap.smul_apply] at happ
        have hzero : fDag N (∑ r : Fin (K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).length,
            ((-1 : ℂ) ^ r.val * ((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).get r).2.2 *
              (((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val).map fun p => p.2.1).prod) •
              compList (((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val).map fun p => cMode p.1)
                (fDag N (embed0 (vac N)))) = 0 := by
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro r _
          rw [map_smul]
          have hcm : compList (((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val).map
                fun p => cMode p.1) (fDag N (embed0 (vac N))) =
              ((-1 : ℂ) ^ ((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val).length) •
                fDag N (compList (((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val).map
                  fun p => cMode p.1) (embed0 (vac N))) := by
            have := LinearMap.congr_fun (compList_cMode_fDag (N := N)
              (((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val).map fun p => p.1))
              (embed0 (vac N))
            simpa [List.map_map, Function.comp_def] using this
          rw [hcm, map_smul]
          have hf2 := LinearMap.congr_fun (fDag_comp_fDag N)
            (compList (((K.map fun z => (z, (1 : ℂ), z ^ N * alp z)).eraseIdx r.val).map
              fun p => cMode p.1) (embed0 (vac N)))
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hf2
          rw [hf2, smul_zero, smul_zero]
        rw [hzero, add_zero] at happ
        rw [happ]
        have hpush := LinearMap.congr_fun (compList_cMode_fDag (N := N) K) (embed0 (vac N))
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, compList_cMode_embed0,
          fDag_embed0] at hpush
        exact hpush
      have hsq : (-1 : ℂ) ^ K.length * (-1 : ℂ) ^ K.length = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : embed1 (slater K) =
          ((-1 : ℂ) ^ K.length) •
            compList (K.map fun z => cMode z + (z ^ N * alp z) • fDag N) (fDag N (embed0 (vac N))) := by
        rw [hprep, smul_smul, hsq, one_smul]
      rw [h1, map_smul]
      congr 1
      have hW1 := LinearMap.congr_fun (wFull_comp_compList hff K hKd) (fDag N (embed0 (vac N)))
      have hW2 := LinearMap.congr_fun (wFull_comp_fDag (N := N) hff) (embed0 (vac N))
      simp only [LinearMap.comp_apply, wFull_embed0_vac] at hW1 hW2
      rw [hW1, hW2]
    -- Step 2: Equation (524) for `proj0 (wFull (embed1 (slater (L.eraseIdx r))))`.
    have hEq2 : ∀ r : Fin M,
        proj0 (wFull t γ (embed1 (slater (L.eraseIdx r.val)))) =
          ε • ((L.eraseIdx r.val).map lam).prod •
            compList ((L.eraseIdx r.val).map cPhysMode) (etaPhysDag t γ (vac N)) := by
      intro r
      set K := L.eraseIdx r.val
      have hKd : ∀ z ∈ K, 1 - t * z ≠ 0 := fun z hz => hdenom z (List.mem_of_mem_eraseIdx hz)
      have hKlen : K.length = M - 1 := by
        simp [K, M, List.length_eraseIdx, r.isLt]
      rw [hWf_sub K hKd, hKlen, hneg1M1]
      have hlin := compList_linear_fDag (N := N) (K.map fun z => (z, lam z, alp z))
      have hmap1 : (K.map fun z => (z, lam z, alp z)).map
          (fun p => p.2.1 • cMode p.1 + p.2.2 • fDag N) =
          K.map (fun z => lam z • cMode z + alp z • fDag N) := by simp [List.map_map]
      have hmap2 : ((K.map fun z => (z, lam z, alp z)).map fun p => p.2.1).prod =
          (K.map lam).prod := by rw [List.map_map]; rfl
      have hmap3 : (K.map fun z => (z, lam z, alp z)).map (fun p => cMode (N := N) p.1) =
          K.map (cMode (N := N)) := by rw [List.map_map]; rfl
      rw [hmap1, hmap2, hmap3] at hlin
      rw [hlin, proj0_smul]
      congr 1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        proj0_add, proj0_smul, proj0_fDag, add_zero, map_add, map_smul, etaDag_embed0,
        compList_cMode_embed0]
      have hf_proj0 : proj0 (compList (K.map cMode) (fDag N (embed0 (vac N)))) = 0 := by
        have hpush := LinearMap.congr_fun (compList_cMode_fDag (N := N) K) (embed0 (vac N))
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hpush
        rw [hpush, proj0_smul, proj0_fDag, smul_zero]
      rw [hf_proj0, smul_zero, smul_zero, zero_add, proj0_embed0]
    -- Step 3: Equation (541) for `proj1 (wFull (embed1 (slater L)))`.
    have hEq3 :
        proj1 (wFull t γ (embed1 (slater L))) =
          (t ^ N * (L.map lam).prod) • slater L +
          (-ε) • ∑ r : Fin M,
            ((-1 : ℂ) ^ r.val * alp (L.get r) * ((L.eraseIdx r.val).map lam).prod) •
              compList ((L.eraseIdx r.val).map cPhysMode) (etaPhysDag t γ (vac N)) := by
      rw [hWf_sub L hdenom, hneg1M]
      have hlin := compList_linear_fDag (N := N) (L.map fun z => (z, lam z, alp z))
      have hmap1 : (L.map fun z => (z, lam z, alp z)).map
          (fun p => p.2.1 • cMode p.1 + p.2.2 • fDag N) =
          L.map (fun z => lam z • cMode z + alp z • fDag N) := by simp [List.map_map]
      have hmap2 : ((L.map fun z => (z, lam z, alp z)).map fun p => p.2.1).prod =
          (L.map lam).prod := by rw [List.map_map]; rfl
      have hmap3 : (L.map fun z => (z, lam z, alp z)).map (fun p => cMode (N := N) p.1) =
          L.map (cMode (N := N)) := by rw [List.map_map]; rfl
      rw [hmap1, hmap2, hmap3] at hlin
      rw [hlin, proj1_smul]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, proj1_add, proj1_smul, proj1_fDag, etaDag_embed0]
      have hfirst : proj1 ((compList (L.map cMode))
            (t ^ N • fDag N (embed0 (vac N)) + embed0 (etaPhysDag t γ (vac N)))) =
          (t ^ N * (-ε)) • slater L := by
        rw [map_add, map_smul, proj1_add, proj1_smul, compList_cMode_embed0, proj1_embed0,
          add_zero]
        have hpush := LinearMap.congr_fun (compList_cMode_fDag (N := N) L) (embed0 (vac N))
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, compList_cMode_embed0] at hpush
        rw [hpush, hneg1M, proj1_smul, proj1_fDag, proj0_embed0, smul_smul]
        rfl
      have hsum_term :
          proj0 (∑ r : Fin (L.map fun z => (z, lam z, alp z)).length,
            ((-1 : ℂ) ^ r.val * ((L.map fun z => (z, lam z, alp z)).get r).2.2 *
              (((L.map fun z => (z, lam z, alp z)).eraseIdx r.val).map fun p => p.2.1).prod) •
              compList (((L.map fun z => (z, lam z, alp z)).eraseIdx r.val).map fun p => cMode p.1)
                (t ^ N • fDag N (embed0 (vac N)) + embed0 (etaPhysDag t γ (vac N)))) =
          ∑ r : Fin M,
            ((-1 : ℂ) ^ r.val * alp (L.get r) * ((L.eraseIdx r.val).map lam).prod) •
              compList ((L.eraseIdx r.val).map cPhysMode) (etaPhysDag t γ (vac N)) := by
        have hproj_sum :
            proj0 (∑ r : Fin (L.map fun z => (z, lam z, alp z)).length,
              ((-1 : ℂ) ^ r.val * ((L.map fun z => (z, lam z, alp z)).get r).2.2 *
                (((L.map fun z => (z, lam z, alp z)).eraseIdx r.val).map fun p => p.2.1).prod) •
                compList (((L.map fun z => (z, lam z, alp z)).eraseIdx r.val).map fun p => cMode p.1)
                  (t ^ N • fDag N (embed0 (vac N)) + embed0 (etaPhysDag t γ (vac N)))) =
            ∑ r : Fin (L.map fun z => (z, lam z, alp z)).length,
              proj0 (((-1 : ℂ) ^ r.val * ((L.map fun z => (z, lam z, alp z)).get r).2.2 *
                (((L.map fun z => (z, lam z, alp z)).eraseIdx r.val).map fun p => p.2.1).prod) •
                compList (((L.map fun z => (z, lam z, alp z)).eraseIdx r.val).map fun p => cMode p.1)
                  (t ^ N • fDag N (embed0 (vac N)) + embed0 (etaPhysDag t γ (vac N)))) := by
          ext σ; simp [proj0]
        rw [hproj_sum]
        refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ (fun r => ?_)
        have hget : (L.map fun z => (z, lam z, alp z)).get r =
            (L.get (finCongr (List.length_map _) r),
              lam (L.get (finCongr (List.length_map _) r)),
              alp (L.get (finCongr (List.length_map _) r))) := by
          simp [List.get_eq_getElem]
        have herase : ((L.map fun z => (z, lam z, alp z)).eraseIdx r.val) =
            (L.eraseIdx r.val).map (fun z => (z, lam z, alp z)) :=
          list_eraseIdx_map _ _ _
        rw [hget, herase]
        have hpm : (((L.eraseIdx r.val).map fun z => (z, lam z, alp z)).map fun p => p.2.1).prod =
            ((L.eraseIdx r.val).map lam).prod := by rw [List.map_map]; rfl
        have hcm : ((L.eraseIdx r.val).map fun z => (z, lam z, alp z)).map (fun p => cMode (N := N) p.1) =
            (L.eraseIdx r.val).map (cMode (N := N)) := by rw [List.map_map]; rfl
        rw [hpm, hcm, proj0_smul, map_add, map_smul, proj0_add, proj0_smul, compList_cMode_embed0,
          proj0_embed0]
        have hf0 : proj0 (compList ((L.eraseIdx r.val).map cMode) (fDag N (embed0 (vac N)))) = 0 := by
          have hpush := LinearMap.congr_fun (compList_cMode_fDag (N := N) (L.eraseIdx r.val)) (embed0 (vac N))
          simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hpush
          rw [hpush, proj0_smul, proj0_fDag, smul_zero]
        rw [hf0, smul_zero, zero_add]
        rfl
      rw [hfirst, hsum_term, smul_add]
      congr 1
      rw [smul_smul, smul_smul]
      congr 1
      linear_combination (t ^ N * (L.map lam).prod) * hε_sq
    -- Step 4: Combine Equations (1), (2), (3) and watch the `etaPhysDag` sums cancel identically!
    have hW00 :
        proj0 (wFull t γ (embed0 (slater L))) =
          (L.map lam).prod • slater L -
          ∑ r : Fin M,
            ((-1 : ℂ) ^ r.val * alp (L.get r) * ((L.eraseIdx r.val).map lam).prod) •
              compList ((L.eraseIdx r.val).map cPhysMode) (etaPhysDag t γ (vac N)) := by
      have hsub := eq_sub_of_add_eq hEq1
      rw [hsub]
      congr 1
      simp_rw [hEq2, smul_smul, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      calc ε * ((-1 : ℂ) ^ r.val * alp (L.get r) * (ε * ((L.eraseIdx r.val).map lam).prod))
          = (ε * ε) * ((-1 : ℂ) ^ r.val * alp (L.get r) * ((L.eraseIdx r.val).map lam).prod) := by ring
        _ = (-1 : ℂ) ^ r.val * alp (L.get r) * ((L.eraseIdx r.val).map lam).prod := by
            rw [hε_sq, one_mul]
    have hembed_smul : embed1 (((-1 : ℂ) ^ M) • slater (N := N) L) = (-ε) • embed1 (slater (N := N) L) := by
      rw [hneg1M]; ext ⟨a, σ⟩; cases a <;> simp [embed1]
    rw [hembed_smul, map_smul, proj1_smul, hW00, hEq3, smul_add, smul_smul, smul_smul]
    have hε2 : (-ε) * (-ε) = 1 := by linear_combination hε_sq
    rw [hε2, one_smul, sub_add_add_cancel, ← add_smul]
    congr 1
    unfold ffEigenvalue
    rw [hneg1M]
    ring

/-! ### 4. Twisted Roots of Unity, Slater Determinant Formula, Symmetries, and Completeness -/

/-- Explicit $k$-th root of unity in $\Omega_{N,M} = \{z \in \mathbb{C} : z^N = \epsilon_M\}$. -/
def twistRoot (N M : ℕ) (k : Fin N) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((2 * (k.val : ℂ) + if M % 2 = 0 then 1 else 0) / (N : ℂ)))

lemma twistRoot_pow_N {N : ℕ} [NeZero N] (M : ℕ) (k : Fin N) :
    (twistRoot N M k) ^ N = twistSign M := by
  unfold twistRoot twistSign
  rw [← Complex.exp_natCast_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : (N : ℂ) * (Real.pi * Complex.I * ((2 * (k.val : ℂ) + if M % 2 = 0 then 1 else 0) / (N : ℂ))) =
      (2 * (k.val : ℂ) + if M % 2 = 0 then 1 else 0) * (Real.pi * Complex.I) := by
    field_simp [hN]
  rw [harg]
  split_ifs with hM
  · rw [add_mul, Complex.exp_add, one_mul, Complex.exp_pi_mul_I]
    have h2k : (2 * (k.val : ℂ)) * (Real.pi * Complex.I) = (k.val : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [h2k, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  · rw [add_zero]
    have h2k : (2 * (k.val : ℂ)) * (Real.pi * Complex.I) = (k.val : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [h2k, Complex.exp_nat_mul_two_pi_mul_I]

lemma twistRoot_norm {N : ℕ} (M : ℕ) (k : Fin N) : ‖twistRoot N M k‖ = 1 := by
  unfold twistRoot
  have harg : Real.pi * Complex.I * ((2 * (k.val : ℂ) + if M % 2 = 0 then 1 else 0) / (N : ℂ)) =
      (((Real.pi * ((2 * (k.val : ℝ) + if M % 2 = 0 then 1 else 0) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    split_ifs <;> push_cast <;> ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma twistRoot_ne_zero {N : ℕ} (M : ℕ) (k : Fin N) : twistRoot N M k ≠ 0 :=
  Complex.exp_ne_zero _

lemma twistRoot_star {N : ℕ} (M : ℕ) (k : Fin N) :
    star (twistRoot N M k) = (twistRoot N M k)⁻¹ := by
  have hnorm : ‖twistRoot N M k‖ = 1 := twistRoot_norm M k
  have hmul : star (twistRoot N M k) * twistRoot N M k = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_left hmul

lemma twistRoot_injective {N : ℕ} [NeZero N] (M : ℕ) :
    Function.Injective (twistRoot N M) := by
  intro k₁ k₂ h
  unfold twistRoot at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨n, hn⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hre : ((2 * (k₁.val : ℝ) + if M % 2 = 0 then 1 else 0) / (N : ℝ)) =
      ((2 * (k₂.val : ℝ) + if M % 2 = 0 then 1 else 0) / (N : ℝ)) + 2 * (n : ℝ) := by
    have him := congr_arg Complex.im hn
    have h1 : Complex.im (Real.pi * Complex.I *
        ((2 * (k₁.val : ℂ) + if M % 2 = 0 then 1 else 0) / (N : ℂ))) =
        Real.pi * ((2 * (k₁.val : ℝ) + if M % 2 = 0 then 1 else 0) / (N : ℝ)) := by
      split_ifs
      · have : Real.pi * Complex.I * ((2 * (k₁.val : ℂ) + 1) / (N : ℂ)) =
            ((Real.pi * ((2 * (k₁.val : ℝ) + 1) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      · have : Real.pi * Complex.I * ((2 * (k₁.val : ℂ) + 0) / (N : ℂ)) =
            ((Real.pi * ((2 * (k₁.val : ℝ) + 0) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
    have h2 : Complex.im (Real.pi * Complex.I *
        ((2 * (k₂.val : ℂ) + if M % 2 = 0 then 1 else 0) / (N : ℂ)) +
        (n : ℂ) * (2 * Real.pi * Complex.I)) =
        Real.pi * ((2 * (k₂.val : ℝ) + if M % 2 = 0 then 1 else 0) / (N : ℝ)) +
        2 * Real.pi * (n : ℝ) := by
      rw [Complex.add_im]
      congr 1
      · split_ifs
        · have : Real.pi * Complex.I * ((2 * (k₂.val : ℂ) + 1) / (N : ℂ)) =
              ((Real.pi * ((2 * (k₂.val : ℝ) + 1) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        · have : Real.pi * Complex.I * ((2 * (k₂.val : ℂ) + 0) / (N : ℂ)) =
              ((Real.pi * ((2 * (k₂.val : ℝ) + 0) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
      · have : (n : ℂ) * (2 * Real.pi * Complex.I) = (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
    rw [h1, h2] at him
    have hmul : Real.pi * ((2 * (k₁.val : ℝ) + if M % 2 = 0 then 1 else 0) / (N : ℝ)) =
        Real.pi * (((2 * (k₂.val : ℝ) + if M % 2 = 0 then 1 else 0) / (N : ℝ)) + 2 * (n : ℝ)) := by
      linarith
    exact mul_left_cancel₀ hpi hmul
  have hdiff : ((k₁.val : ℝ) - (k₂.val : ℝ)) = (n : ℝ) * (N : ℝ) := by
    have hmul := congr_arg (· * (N : ℝ)) hre
    field_simp [hNpos.ne'] at hmul
    split_ifs at hmul <;> linarith
  have hk1 : (k₁.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k₁.isLt
  have hk2 : (k₂.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k₂.isLt
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : (n : ℝ) * (N : ℝ) ≤ -(N : ℝ) := by nlinarith
      linarith
    · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      have : (N : ℝ) ≤ (n : ℝ) * (N : ℝ) := by nlinarith
      linarith
  rw [hn0] at hdiff
  simp only [Int.cast_zero, zero_mul] at hdiff
  have heq : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast heq)

/-- Inversion map on `Fin N` corresponding to $z \mapsto z^{-1}$ on $\Omega_{N,M}$. -/
def invIdx {N : ℕ} [NeZero N] (M : ℕ) (k : Fin N) : Fin N :=
  if M % 2 = 0 then k.rev else -k

lemma invIdx_involutive {N : ℕ} [NeZero N] (M : ℕ) (k : Fin N) :
    invIdx M (invIdx M k) = k := by
  unfold invIdx
  split_ifs <;> simp

lemma invIdx_injective {N : ℕ} [NeZero N] (M : ℕ) :
    Function.Injective (invIdx (N := N) M) :=
  Function.LeftInverse.injective (invIdx_involutive M)

lemma twistRoot_invIdx {N : ℕ} [NeZero N] (M : ℕ) (k : Fin N) :
    twistRoot N M (invIdx M k) = (twistRoot N M k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  unfold twistRoot invIdx
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hM
  · have hrev : (k.rev.val : ℂ) = (N : ℂ) - 1 - (k.val : ℂ) := by
      have hk := k.isLt
      have hv : k.rev.val + k.val + 1 = N := by rw [Fin.val_rev]; omega
      have hvC : (k.rev.val : ℂ) + (k.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hv
      linear_combination hvC
    have harg : Real.pi * Complex.I * ((2 * (k.rev.val : ℂ) + 1) / (N : ℂ)) +
        Real.pi * Complex.I * ((2 * (k.val : ℂ) + 1) / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      rw [hrev]; field_simp [hN]; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hneg : ((-k).val : ℂ) = (N : ℂ) - (k.val : ℂ) := by
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
        have hklt := k.isLt
        have hv : (-k).val + k.val = N := by
          rw [Fin.val_neg, ite_eq_right hk0]; omega
        have hvC : ((-k).val : ℂ) + (k.val : ℂ) = (N : ℂ) := by exact_mod_cast hv
        linear_combination hvC
      have harg : Real.pi * Complex.I * ((2 * ((-k).val : ℂ) + 0) / (N : ℂ)) +
          Real.pi * Complex.I * ((2 * (k.val : ℂ) + 0) / (N : ℂ)) = 2 * Real.pi * Complex.I := by
        rw [hneg]; field_simp [hN]; ring
      rw [harg, Complex.exp_two_pi_mul_I]

/-- For odd `N`, `invIdx M` has at most one fixed point on `Fin N`. -/
lemma invIdx_fixed_subsingleton {N : ℕ} [NeZero N] (hN : Odd N) (M : ℕ)
    {k₁ k₂ : Fin N} (h₁ : invIdx M k₁ = k₁) (h₂ : invIdx M k₂ = k₂) :
    k₁ = k₂ := by
  unfold invIdx at h₁ h₂
  rcases hN with ⟨n, rfl⟩
  split_ifs at h₁ h₂
  · have hv1 := congr_arg Fin.val h₁
    have hv2 := congr_arg Fin.val h₂
    simp only [Fin.val_rev] at hv1 hv2
    ext; have := k₁.isLt; have := k₂.isLt; omega
  · have h1' : k₁ + k₁ = 0 := by
      calc k₁ + k₁ = -k₁ + k₁ := by rw [h₁]
        _ = 0 := neg_add_cancel k₁
    have h2' : k₂ + k₂ = 0 := by
      calc k₂ + k₂ = -k₂ + k₂ := by rw [h₂]
        _ = 0 := neg_add_cancel k₂
    exact fin_two_mul_injective ⟨n, rfl⟩ (h1'.trans h2'.symm)

/-! #### Scaled CAR Orthogonality and Completeness of the Slater Basis -/

lemma cPhysModeAdj_vac {N : ℕ} (z : ℂ) : cPhysModeAdj z (vac N) = 0 := by
  unfold cPhysModeAdj
  ext σ
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, cPhysAdj, LinearMap.coe_mk, AddHom.coe_mk, vac]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : σ j
  · simp [h]
  · have hne : Function.update σ j true ≠ fun _ => false := fun heq => by
      have := congr_fun heq j; simp at this
    simp [h, hne]

lemma spinInner_cPhysMode_left {N : ℕ} (M : ℕ) (k : Fin N) (u v : Config N → ℂ) :
    spinInner (cPhysMode (twistRoot N M k) u) v =
      spinInner u (cPhysModeAdj (twistRoot N M k) v) := by
  unfold cPhysMode cPhysModeAdj
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have hL : spinInner (∑ j : Fin N, twistRoot N M k ^ j.val • cPhysDag j u) v =
      ∑ j : Fin N, star (twistRoot N M k ^ j.val) * spinInner (cPhysDag j u) v := by
    unfold spinInner
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro σ _; ring
  rw [hL, spinInner_sum_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [spinInner_smul_right, spinInner_cPhysDag_left, star_pow, twistRoot_star]

lemma cPhysModeAdj_anticomm_cPhysMode {N : ℕ} [NeZero N] (M : ℕ) (k l : Fin N) :
    cPhysModeAdj (N := N) (twistRoot N M k) ∘ₗ cPhysMode (N := N) (twistRoot N M l) +
      cPhysMode (N := N) (twistRoot N M l) ∘ₗ cPhysModeAdj (N := N) (twistRoot N M k) =
    (if k = l then (N : ℂ) else 0) • LinearMap.id := by
  set z := twistRoot N M k
  set w := twistRoot N M l
  unfold cPhysModeAdj cPhysMode
  rw [lm_sum_comp, lm_sum_comp]
  simp_rw [lm_comp_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ j₁ : Fin N,
      (∑ j₂ : Fin N, (z⁻¹ ^ j₁.val • cPhysAdj j₁) ∘ₗ (w ^ j₂.val • cPhysDag j₂) +
       ∑ j₂ : Fin N, (w ^ j₂.val • cPhysDag j₂) ∘ₗ (z⁻¹ ^ j₁.val • cPhysAdj j₁)) =
      (z⁻¹ * w) ^ j₁.val • LinearMap.id := by
    intro j₁
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ j₂ : Fin N,
        (z⁻¹ ^ j₁.val • cPhysAdj j₁) ∘ₗ (w ^ j₂.val • cPhysDag j₂) +
        (w ^ j₂.val • cPhysDag j₂) ∘ₗ (z⁻¹ ^ j₁.val • cPhysAdj j₁) =
        (if j₁ = j₂ then (z⁻¹ * w) ^ j₁.val else 0) • LinearMap.id := by
      intro j₂
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      rw [mul_comm (w ^ j₂.val) (z⁻¹ ^ j₁.val), ← smul_add, cPhysAdj_anticomm_cPhysDag, smul_smul]
      by_cases h : j₁ = j₂
      · subst h; simp [mul_pow]
      · simp [h]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j₂ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  by_cases hkl : k = l
  · subst hkl
    have hz : z⁻¹ * w = 1 := inv_mul_cancel₀ (twistRoot_ne_zero M k)
    simp [hz]
  · simp only [hkl, ↓reduceIte]
    have hne1 : z⁻¹ * w ≠ 1 := by
      intro h
      have hzw : w = z := by
        have hz0 : z ≠ 0 := twistRoot_ne_zero M k
        have := congr_arg (z * ·) h
        simpa [← mul_assoc, mul_inv_cancel₀ hz0] using this
      exact hkl (twistRoot_injective M hzw.symm)
    have hpow : (z⁻¹ * w) ^ N = 1 := by
      rw [mul_pow, inv_pow, twistRoot_pow_N, twistRoot_pow_N]
      exact inv_mul_cancel₀ (by unfold twistSign; split_ifs <;> norm_num)
    have hsum := finite_geom_sum_mul (z⁻¹ * w) N
    have hfin : ∑ j : Fin N, (z⁻¹ * w) ^ j.val = ∑ r ∈ Finset.range N, (z⁻¹ * w) ^ r :=
      Fin.sum_univ_eq_sum_range (fun r => (z⁻¹ * w) ^ r) N
    rw [hfin]
    have h1 : (1 - z⁻¹ * w) * ∑ r ∈ Finset.range N, (z⁻¹ * w) ^ r = 0 := by
      rw [hsum, hpow, sub_self]
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne1.symm)

lemma cPhysModeAdj_slater_notMem {N : ℕ} [NeZero N] (M : ℕ) (k : Fin N) (L : List (Fin N))
    (hk : k ∉ L) :
    cPhysModeAdj (N := N) (twistRoot N M k) (slater (N := N) (L.map (twistRoot N M))) = 0 := by
  induction L with
  | nil => exact cPhysModeAdj_vac _
  | cons l ls ih =>
    have hne : k ≠ l := fun h => hk (h ▸ List.mem_cons_self)
    have hnot : k ∉ ls := fun h => hk (List.mem_cons_of_mem l h)
    have hanti := LinearMap.congr_fun (cPhysModeAdj_anticomm_cPhysMode M k l)
      (slater (N := N) (ls.map (twistRoot N M)))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hne, ↓reduceIte, zero_smul,
      LinearMap.zero_apply] at hanti
    have h1 : cPhysModeAdj (N := N) (twistRoot N M k)
          (cPhysMode (N := N) (twistRoot N M l) (slater (N := N) (ls.map (twistRoot N M)))) =
        -(cPhysMode (N := N) (twistRoot N M l)
          (cPhysModeAdj (N := N) (twistRoot N M k) (slater (N := N) (ls.map (twistRoot N M))))) :=
      eq_neg_of_add_eq_zero_left hanti
    rw [List.map_cons, slater_cons, h1, ih hnot, map_zero, neg_zero]

lemma cPhysModeAdj_slater_cons {N : ℕ} [NeZero N] (M : ℕ) (k : Fin N) (ls : List (Fin N))
    (hk : k ∉ ls) :
    cPhysModeAdj (N := N) (twistRoot N M k) (slater (N := N) ((k :: ls).map (twistRoot N M))) =
      (N : ℂ) • slater (N := N) (ls.map (twistRoot N M)) := by
  have hanti := LinearMap.congr_fun (cPhysModeAdj_anticomm_cPhysMode M k k)
    (slater (N := N) (ls.map (twistRoot N M)))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ↓reduceIte, LinearMap.smul_apply,
    LinearMap.id_apply] at hanti
  rw [cPhysModeAdj_slater_notMem M k ls hk, map_zero, add_zero] at hanti
  simpa [List.map_cons, slater_cons] using hanti

/-- Exact down-spin support of `slater L`: `(slater L) σ = 0` unless `downCount σ = L.length`. -/
lemma slater_eq_zero_of_downCount_ne {N : ℕ} (L : List ℂ) (σ : Config N)
    (h : downCount σ ≠ L.length) : slater L σ = 0 := by
  induction L generalizing σ with
  | nil =>
    simp only [slater_nil, vac, List.length_nil] at h ⊢
    by_cases h0 : σ = fun _ => false
    · subst h0; exfalso; apply h; simp [downCount]
    · simp [h0]
  | cons z zs ih =>
    simp only [slater_cons, cPhysMode, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cPhysDag, LinearMap.coe_mk, AddHom.coe_mk,
      List.length_cons] at h ⊢
    apply Finset.sum_eq_zero
    intro j _
    by_cases hσ : σ j
    · simp only [hσ, ↓reduceIte]
      have hdc := downCount_update_not σ j
      simp only [hσ, ↓reduceIte, Bool.not_true] at hdc
      have hne : downCount (Function.update σ j false) ≠ zs.length := by omega
      rw [ih _ hne, mul_zero, mul_zero]
    · simp [hσ]

private lemma fin_orderEmb_eq_of_range_eq {m n : ℕ} (e₁ e₂ : Fin m ↪o Fin n)
    (h : Set.range e₁ = Set.range e₂) : e₁ = e₂ := by
  have hperm : (List.ofFn e₁).Perm (List.ofFn e₂) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr e₁.injective)
      (List.nodup_ofFn.mpr e₂.injective)]
    intro x
    rw [List.mem_ofFn, List.mem_ofFn]
    exact Set.ext_iff.mp h x
  have hlist : List.ofFn e₁ = List.ofFn e₂ :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_ofFn.mpr fun _ _ hij => le_of_lt (e₁.strictMono hij))
      (List.pairwise_ofFn.mpr fun _ _ hij => le_of_lt (e₂.strictMono hij))
  refine RelEmbedding.ext fun i => ?_
  have hget := congr_arg (fun L => L[i.val]?) hlist
  simpa [List.getElem?_ofFn, i.isLt] using hget

/-- Exact Slater determinant coordinate formula via Laplace expansion (`Matrix.det_succ_column_zero`). -/
theorem slater_apply_det {N : ℕ} (L : List ℂ) (σ : Config N) (h : downCount σ = L.length) :
    let downSet := Finset.univ.filter (fun j : Fin N => σ j = true)
    let xs : Fin L.length ↪o Fin N := downSet.orderEmbOfFin h
    slater L σ = Matrix.det (fun r q : Fin L.length => (L.get q) ^ (xs r).val) := by
  induction L generalizing σ with
  | nil =>
    have h0 : σ = fun _ => false := by
      ext j
      by_contra hne
      have htrue : σ j = true := by cases h1 : σ j <;> simp_all
      have hpos : 0 < downCount σ := Finset.card_pos.mpr ⟨j, by simp [htrue]⟩
      simp at h; omega
    subst h0
    simp only [slater_nil, vac, ↓reduceIte, List.length_nil]
    exact (Matrix.det_isEmpty (A := _)).symm
  | cons z zs ih =>
    dsimp only
    set M := zs.length
    set downSet := Finset.univ.filter (fun j : Fin N => σ j = true)
    have hcard_down : downSet.card = M + 1 := h
    set xs : Fin (M + 1) ↪o Fin N := downSet.orderEmbOfFin hcard_down
    -- Evaluate `(cPhysMode z (slater zs)) σ` as a sum over `r : Fin (M + 1)` via `xs`.
    simp only [slater_cons, cPhysMode, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cPhysDag, LinearMap.coe_mk, AddHom.coe_mk]
    have hfilter :
        ∑ j : Fin N, z ^ j.val * (if σ j = true then prefixSign j.val σ * slater zs (Function.update σ j false) else 0) =
        ∑ j ∈ downSet, z ^ j.val * (prefixSign j.val σ * slater zs (Function.update σ j false)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => σ j = true)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ σ j = true),
          z ^ j.val * (if σ j = true then prefixSign j.val σ * slater zs (Function.update σ j false) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
    rw [hfilter]
    have hbij :
        ∑ j ∈ downSet, z ^ j.val * (prefixSign j.val σ * slater zs (Function.update σ j false)) =
        ∑ r : Fin (M + 1),
          z ^ (xs r).val * (prefixSign (xs r).val σ * slater zs (Function.update σ (xs r) false)) := by
      symm
      refine Finset.sum_bij (fun (r : Fin (M + 1)) _ => xs r) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.orderEmbOfFin_mem downSet hcard_down r
      · intro r₁ _ r₂ _ heq; exact xs.injective heq
      · intro j hj
        have hmem : j ∈ Set.range xs := by
          dsimp only [xs]; rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨r, rfl⟩
        exact ⟨r, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hdet_lap := Matrix.det_succ_column_zero
      (Matrix.of fun r q : Fin (M + 1) => ((z :: zs).get q) ^ (xs r).val)
    change _ = (Matrix.of fun r q : Fin (M + 1) => ((z :: zs).get q) ^ (xs r).val).det
    rw [hdet_lap]
    apply Finset.sum_congr rfl
    intro r _
    -- Compute `prefixSign (xs r).val σ = (-1)^r.val` and apply IH to `update σ (xs r) false`.
    have hpref : prefixSign (xs r).val σ = (-1 : ℂ) ^ r.val := by
      unfold prefixSign
      have hsplit := Finset.prod_filter_mul_prod_filter_not
        (s := Finset.univ.filter (fun l : Fin N => l.val < (xs r).val))
        (p := fun l : Fin N => σ l = true) (f := fun l : Fin N => paritySign ℂ (σ l))
      rw [← hsplit]
      have h2 : ∏ l ∈ (Finset.univ.filter (fun l : Fin N => l.val < (xs r).val)).filter
            (fun l : Fin N => ¬ σ l = true), paritySign ℂ (σ l) = 1 := by
        apply Finset.prod_eq_one; intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hl
        simp [hl.2]
      have h1 : ∏ l ∈ (Finset.univ.filter (fun l : Fin N => l.val < (xs r).val)).filter
            (fun l : Fin N => σ l = true), paritySign ℂ (σ l) =
          (-1 : ℂ) ^ ((Finset.univ.filter (fun l : Fin N => l.val < (xs r).val)).filter
            (fun l : Fin N => σ l = true)).card := by
        calc _ = ∏ _l ∈ (Finset.univ.filter (fun l : Fin N => l.val < (xs r).val)).filter
              (fun l : Fin N => σ l = true), (-1 : ℂ) := by
              apply Finset.prod_congr rfl; intro l hl
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              simp [hl.2]
          _ = _ := Finset.prod_const _
      have hcard : ((Finset.univ.filter (fun l : Fin N => l.val < (xs r).val)).filter
            (fun l : Fin N => σ l = true)).card = r.val := by
        have hbij_lt : ((Finset.univ.filter (fun l : Fin N => l.val < (xs r).val)).filter
            (fun l : Fin N => σ l = true)).card = (Finset.univ.filter (fun i : Fin (M + 1) => i < r)).card := by
          symm
          refine Finset.card_bij (fun i _ => xs i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have hmem : xs i ∈ downSet := Finset.orderEmbOfFin_mem downSet h i
            simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact ⟨xs.strictMono hi, hmem⟩
          · intro i₁ _ i₂ _ heq; exact xs.injective heq
          · intro l hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hmem : l ∈ Set.range xs := by
              rw [Finset.range_orderEmbOfFin]; simp [downSet, hl.2]
            rcases hmem with ⟨i, rfl⟩
            refine ⟨i, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact xs.lt_iff_lt.mp hl.1
        rw [hbij_lt]
        have hfin_lt : (Finset.univ.filter (fun i : Fin (M + 1) => i < r)) =
            (Finset.range r.val).attach.image
              (fun k => ⟨k.1, by have hk := Finset.mem_range.mp k.2; have hr := r.isLt; omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact hk
        rw [hfin_lt, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
      rw [h1, h2, mul_one, hcard]
    have hxs_true : σ (xs r) = true :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem downSet hcard_down r)).2
    have hdc_sub : downCount (Function.update σ (xs r) false) = zs.length := by
      have hdc := downCount_update_not σ (xs r)
      simp only [hxs_true, ↓reduceIte, Bool.not_true] at hdc
      simp only [List.length_cons] at h
      omega
    have hcard_sub : (Finset.univ.filter (fun j : Fin N => Function.update σ (xs r) false j = true)).card =
        zs.length := hdc_sub
    have hset_sub : Finset.univ.filter (fun j : Fin N => Function.update σ (xs r) false j = true) =
        downSet.erase (xs r) := by
      ext j
      simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hj : j = xs r
      · subst hj; simp
      · simp [hj]
    have hemb_sub : ∀ i : Fin M,
        (Finset.univ.filter (fun j : Fin N => Function.update σ (xs r) false j = true)).orderEmbOfFin hcard_sub i =
        xs (r.succAbove i) := by
      let e1 : Fin M ↪o Fin N :=
        (Finset.univ.filter (fun j : Fin N => Function.update σ (xs r) false j = true)).orderEmbOfFin hcard_sub
      let e2 : Fin M ↪o Fin N := (Fin.succAboveOrderEmb r).trans xs
      have hrange : Set.range e1 = Set.range e2 := by
        dsimp only [e1]
        rw [Finset.range_orderEmbOfFin, hset_sub]
        ext j
        simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_range, e2, RelEmbedding.trans_apply]
        constructor
        · rintro ⟨hne, hj⟩
          have hmem : j ∈ Set.range xs := by
            dsimp only [xs]; rw [Finset.range_orderEmbOfFin]; exact hj
          rcases hmem with ⟨q, rfl⟩
          have hqr : q ≠ r := fun heq => hne (heq ▸ rfl)
          rcases Fin.exists_succAbove_eq hqr with ⟨i, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          refine ⟨fun heq => Fin.succAbove_ne r i (xs.injective heq),
            Finset.orderEmbOfFin_mem downSet hcard_down _⟩
      have heq := fin_orderEmb_eq_of_range_eq e1 e2 hrange
      intro i
      exact congr_fun (congr_arg DFunLike.coe heq) i
    rw [ih (Function.update σ (xs r) false) hdc_sub, hpref]
    have hdet_eq :
        Matrix.det (fun i q : Fin M => (zs.get q) ^
          ((Finset.univ.filter (fun j : Fin N => Function.update σ (xs r) false j = true)).orderEmbOfFin hcard_sub i).val) =
        ((Matrix.of fun r' q' : Fin (M + 1) => ((z :: zs).get q') ^ (xs r').val).submatrix
          r.succAbove Fin.succ).det := by
      congr 1; ext i q
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hemb_sub i, List.get_eq_getElem,
        Fin.val_succ, List.getElem_cons_succ]
    change z ^ (xs r).val * ((-1 : ℂ) ^ r.val *
      Matrix.det (fun i q : Fin M => (zs.get q) ^
        ((Finset.univ.filter (fun j : Fin N => Function.update σ (xs r) false j = true)).orderEmbOfFin hcard_sub i).val)) = _
    rw [hdet_eq]
    simp only [Matrix.of_apply, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
    ring

/-- Permuting a list of spectral parameters multiplies `slater` by `π.sign`. -/
lemma slater_permute {N M : ℕ} (f : Fin M → ℂ) (π : Equiv.Perm (Fin M)) :
    slater (N := N) (List.ofFn (f ∘ π)) = (π.sign : ℂ) • slater (N := N) (List.ofFn f) := by
  ext σ
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : downCount σ = M
  · have h1 : downCount σ = (List.ofFn (f ∘ π)).length := by simpa using h
    have h2 : downCount σ = (List.ofFn f).length := by simpa using h
    rw [slater_apply_det _ σ h1, slater_apply_det _ σ h2]
    set downSet := Finset.univ.filter (fun j : Fin N => σ j = true)
    let e : Fin (List.ofFn (f ∘ π)).length ≃ Fin M := finCongr (List.length_ofFn)
    let e2 : Fin (List.ofFn f).length ≃ Fin M := finCongr (List.length_ofFn)
    have hd1 : Matrix.det (fun r q : Fin (List.ofFn (f ∘ π)).length =>
          ((List.ofFn (f ∘ π)).get q) ^ (downSet.orderEmbOfFin h1 r).val) =
        Matrix.det (Matrix.of fun r q : Fin M => (f (π q)) ^ (downSet.orderEmbOfFin h r).val) := by
      have hre := Matrix.det_reindex_self e (fun r q : Fin (List.ofFn (f ∘ π)).length =>
          ((List.ofFn (f ∘ π)).get q) ^ (downSet.orderEmbOfFin h1 r).val)
      rw [← hre]
      congr 1; ext r q
      simp only [e, List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
      rfl
    have hd2 : Matrix.det (fun r q : Fin (List.ofFn f).length =>
          ((List.ofFn f).get q) ^ (downSet.orderEmbOfFin h2 r).val) =
        Matrix.det (Matrix.of fun r q : Fin M => (f q) ^ (downSet.orderEmbOfFin h r).val) := by
      have hre := Matrix.det_reindex_self e2 (fun r q : Fin (List.ofFn f).length =>
          ((List.ofFn f).get q) ^ (downSet.orderEmbOfFin h2 r).val)
      rw [← hre]
      congr 1; ext r q
      simp only [e2, List.get_eq_getElem, List.getElem_ofFn]
      rfl
    rw [hd1, hd2]
    exact Matrix.det_permute' π (Matrix.of fun r q : Fin M => (f q) ^ (downSet.orderEmbOfFin h r).val)
  · rw [slater_eq_zero_of_downCount_ne _ σ (by simpa using h),
        slater_eq_zero_of_downCount_ne _ σ (by simpa using h), mul_zero]

/-- Orthogonality of Slater states indexed by `S : Finset (Fin N)`. -/
def slaterFinset {N : ℕ} (S : Finset (Fin N)) : Config N → ℂ :=
  slater ((S.sort (· ≤ ·)).map (twistRoot N S.card))

lemma spinInner_slater_eq {N : ℕ} [NeZero N] {M : ℕ} (S₁ S₂ : Finset (Fin N))
    (h₁ : S₁.card = M) (h₂ : S₂.card = M) :
    spinInner (slater (N := N) ((S₁.sort (· ≤ ·)).map (twistRoot N M)))
              (slater (N := N) ((S₂.sort (· ≤ ·)).map (twistRoot N M))) =
      if S₁ = S₂ then (N : ℂ) ^ M else 0 := by
  -- Prove the general statement for any two `Nodup` lists `L₁, L₂` of length `M` sorted or unsorted!
  have hgen : ∀ (K : ℕ) (L₁ L₂ : List (Fin N)),
      L₁.Nodup → L₂.Nodup → L₁.length = K → L₂.length = K →
      (∀ k ∈ L₁, ∀ l ∈ L₂, k = l → True) →
      (L₁.toFinset = L₂.toFinset → L₁ = L₂) →
      spinInner (slater (N := N) (L₁.map (twistRoot N M))) (slater (N := N) (L₂.map (twistRoot N M))) =
        if L₁ = L₂ then (N : ℂ) ^ K else 0 := by
    intro K
    induction K with
    | zero =>
      intro L₁ L₂ _ _ hlen1 hlen2 _ _
      have h1 : L₁ = [] := List.eq_nil_of_length_eq_zero hlen1
      have h2 : L₂ = [] := List.eq_nil_of_length_eq_zero hlen2
      subst h1; subst h2
      simp only [List.map_nil, slater_nil, ↓reduceIte, pow_zero]
      unfold spinInner vac
      rw [Finset.sum_eq_single (fun _ : Fin N => false)]
      · simp
      · intro σ _ hσ; simp [hσ]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ K ih =>
      intro L₁ L₂ hnd1 hnd2 hlen1 hlen2 _ heq_finset
      rcases L₁ with _ | ⟨a, as⟩
      · simp at hlen1
      rcases List.nodup_cons.mp hnd1 with ⟨ha_not, hnd_as⟩
      simp only [List.map_cons, slater_cons]
      rw [spinInner_cPhysMode_left M a]
      by_cases hmem : a ∈ L₂
      · -- Move `a` to the head of `L₂` via `List.Perm` or direct split!
        by_cases heq : (a :: as) = L₂
        · subst heq
          rw [ite_eq_left rfl, cPhysModeAdj_slater_cons M a as ha_not, spinInner_smul_right,
            ih as as hnd_as hnd_as (by simpa using hlen1) (by simpa using hlen1) (fun _ _ _ _ _ => trivial)
              (fun _ => rfl), ite_eq_left rfl, pow_succ']
        · -- Since `(a :: as) ≠ L₂`, by `heq_finset` their finsets differ, so either some element of `as`
          -- is not in `L₂` or some element of `L₂` is not in `a :: as`!
          have hfin_ne : (a :: as).toFinset ≠ L₂.toFinset := fun hf => heq (heq_finset hf)
          have hex : ∃ x ∈ L₂, x ∉ (a :: as) := by
            by_contra hall
            push Not at hall
            have hsub : L₂.toFinset ⊆ (a :: as).toFinset := by
              intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hall x hx
            have hcard : L₂.toFinset.card = (a :: as).toFinset.card := by
              rw [List.toFinset_card_of_nodup hnd2, List.toFinset_card_of_nodup hnd1, hlen1, hlen2]
            exact hfin_ne (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
          -- Wait: if we have `x ∈ (a :: as)` with `x ∉ L₂`, moving `x` to the front of `a :: as` gives 0!
          have hex2 : ∃ x ∈ (a :: as), x ∉ L₂ := by
            by_contra hall
            push Not at hall
            have hsub : (a :: as).toFinset ⊆ L₂.toFinset := by
              intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hall x hx
            have hcard : (a :: as).toFinset.card = L₂.toFinset.card := by
              rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2, hlen1, hlen2]
            exact hfin_ne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
          -- Rewind: use `slater_permute` to move `x` to the front of `a :: as`!
          rw [ite_eq_right heq, ← spinInner_cPhysMode_left M a]
          rcases hex2 with ⟨x, hx_in, hx_not⟩
          -- Find index `i : Fin (K + 1)` where `(a :: as)[i] = x`
          rcases List.get_of_mem hx_in with ⟨i, hi⟩
          let π : Equiv.Perm (Fin (a :: as).length) := Equiv.swap 0 i
          have hperm_slater : slater (N := N) ((a :: as).map (twistRoot N M)) =
              (π.sign : ℂ) • slater (N := N) ((List.ofFn (fun q => (a :: as).get (π q))).map (twistRoot N M)) := by
            have h1 : (a :: as).map (twistRoot N M) =
                List.ofFn (fun q : Fin (a :: as).length => twistRoot N M ((a :: as).get q)) := by
              apply List.ext_getElem
              · simp
              · intro n h1 h2; simp
            have h2 : (List.ofFn (fun q => (a :: as).get (π q))).map (twistRoot N M) =
                List.ofFn ((fun q : Fin (a :: as).length => twistRoot N M ((a :: as).get q)) ∘ π) := by
              rw [List.map_ofFn]; rfl
            rw [h1, h2, slater_permute, smul_smul]
            have hsq : (π.sign : ℂ) * (π.sign : ℂ) = 1 := by
              rcases Int.units_eq_one_or π.sign with hs | hs <;> simp [hs]
            rw [hsq, one_smul]
          -- And the head of `List.ofFn (fun q => (a :: as).get (π q))` is `x`!
          have hhead : List.ofFn (fun q => (a :: as).get (π q)) =
              x :: List.ofFn (fun q : Fin as.length => (a :: as).get (π q.succ)) := by
            rw [List.ofFn_succ, show (a :: as).get (π 0) = x by simpa [π] using hi]
          rw [← slater_cons, ← List.map_cons, hperm_slater, hhead]
          simp only [List.map_cons, slater_cons]
          have hsmul_l : ∀ (c : ℂ) (u v : Config N → ℂ), spinInner (c • u) v = star c * spinInner u v := by
            intro c u v; unfold spinInner; simp only [Pi.smul_apply, smul_eq_mul, star_mul',
              Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
          rw [hsmul_l, spinInner_cPhysMode_left M x, cPhysModeAdj_slater_notMem M x L₂ hx_not]
          simp [spinInner]
      · rw [ite_eq_right (fun (h : a :: as = L₂) => hmem (h ▸ List.mem_cons_self)),
          cPhysModeAdj_slater_notMem M a L₂ hmem]
        simp [spinInner]
  have h1 := hgen M (S₁.sort (· ≤ ·)) (S₂.sort (· ≤ ·)) (S₁.sort_nodup _) (S₂.sort_nodup _)
    (by rw [Finset.length_sort, h₁]) (by rw [Finset.length_sort, h₂]) (fun _ _ _ _ _ => trivial)
    (fun hfin => by
      have hS : S₁ = S₂ := by
        ext x; have := Finset.ext_iff.mp hfin x
        simpa [List.mem_toFinset, Finset.mem_sort] using this
      subst hS; rfl)
  rw [h1]
  have hiff : S₁.sort (· ≤ ·) = S₂.sort (· ≤ ·) ↔ S₁ = S₂ := by
    constructor
    · intro heq; ext x
      rw [← Finset.mem_sort (· ≤ ·), heq, Finset.mem_sort]
    · intro heq; subst heq; rfl
  simp [hiff]

lemma spinInner_slaterFinset {N : ℕ} [NeZero N] (S₁ S₂ : Finset (Fin N)) :
    spinInner (slaterFinset S₁) (slaterFinset S₂) =
      if S₁ = S₂ then (N : ℂ) ^ S₁.card else 0 := by
  by_cases hc : S₁.card = S₂.card
  · unfold slaterFinset
    rw [← hc]
    exact spinInner_slater_eq S₁ S₂ rfl hc.symm
  · rw [ite_eq_right (fun h => hc (congr_arg Finset.card h))]
    unfold spinInner slaterFinset
    apply Finset.sum_eq_zero
    intro σ _
    by_cases h1 : downCount σ = S₁.card
    · have h2 : downCount σ ≠ ((S₂.sort (· ≤ ·)).map (twistRoot N S₂.card)).length := by
        simp [Finset.length_sort]; omega
      rw [slater_eq_zero_of_downCount_ne _ σ h2, mul_zero]
    · have h1' : downCount σ ≠ ((S₁.sort (· ≤ ·)).map (twistRoot N S₁.card)).length := by
        simp [Finset.length_sort, h1]
      rw [slater_eq_zero_of_downCount_ne _ σ h1', star_zero, zero_mul]

/-- Completeness: every vector `v : Config N → ℂ` expands uniquely in the orthogonal Slater basis
`{slaterFinset S : S : Finset (Fin N)}`. -/
theorem expand_in_slaterFinset {N : ℕ} [NeZero N] (v : Config N → ℂ) :
    v = ∑ S : Finset (Fin N),
      (((N : ℂ) ^ S.card)⁻¹ * spinInner (slaterFinset S) v) • slaterFinset S := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hli : LinearIndependent ℂ (slaterFinset (N := N)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc S
    have h0 : spinInner (slaterFinset S) (∑ T : Finset (Fin N), c T • slaterFinset T) = 0 := by
      rw [hc]; simp [spinInner]
    rw [spinInner_sum_right] at h0
    have hsingle : ∑ T : Finset (Fin N), spinInner (slaterFinset S) (c T • slaterFinset T) =
        c S * (N : ℂ) ^ S.card := by
      rw [Finset.sum_eq_single S]
      · rw [spinInner_smul_right, spinInner_slaterFinset, ite_eq_left rfl]
      · intro T _ hTS
        rw [spinInner_smul_right, spinInner_slaterFinset, ite_eq_right hTS.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hN0)
  have hcard : Fintype.card (Finset (Fin N)) = Module.finrank ℂ (Config N → ℂ) := by
    rw [Fintype.card_finset, Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let b : Module.Basis (Finset (Fin N)) ℂ (Config N → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hexp : v = ∑ S : Finset (Fin N), b.repr v S • slaterFinset S := by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using (b.sum_repr v).symm
  conv_lhs => rw [hexp]
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  have hinner : spinInner (slaterFinset S) v = b.repr v S * (N : ℂ) ^ S.card := by
    conv_lhs => rw [hexp]
    rw [spinInner_sum_right, Finset.sum_eq_single S]
    · rw [spinInner_smul_right, spinInner_slaterFinset, ite_eq_left rfl]
    · intro T _ hTS
      rw [spinInner_smul_right, spinInner_slaterFinset, ite_eq_right hTS.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner]
  have hpow : (N : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ hN0
  field_simp [hpow]

/-! #### Translation and Spatial Reflection on Slater States -/

private lemma addRight_one_sign : ∀ (m : ℕ),
    (Equiv.addRight (1 : Fin (m + 1))).sign = (-1 : ℤˣ) ^ m := by
  intro m
  induction m with
  | zero =>
    have h1 : Equiv.addRight (1 : Fin 1) = 1 := by
      apply Equiv.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [h1, map_one, pow_zero]
  | succ m ihm =>
    have hdecomp : Equiv.addRight (1 : Fin (m + 2)) =
        Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1)) *
          Equiv.Perm.extendDomain (Equiv.addRight (1 : Fin (m + 1)))
            (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective (m + 1))) := by
      apply Equiv.ext; intro i
      refine Fin.lastCases ?_ ?_ i
      · have hnot : Fin.last (m + 1) ∉ Set.range (Fin.castSucc : Fin (m + 1) → Fin (m + 2)) := by
          rintro ⟨j, hj⟩
          have hv := congr_arg Fin.val hj
          have hjlt := j.isLt
          simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
        rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot,
          Equiv.swap_apply_right]
        ext; simp
      · intro j
        rw [Equiv.Perm.mul_apply]
        have hsub : Equiv.Perm.extendDomain (Equiv.addRight (1 : Fin (m + 1)))
            (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective (m + 1))) j.castSucc =
            (j + 1).castSucc := by
          have h := Equiv.Perm.extendDomain_apply_image (Equiv.addRight (1 : Fin (m + 1)))
            (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective (m + 1))) j
          simpa using h
        rw [hsub]
        by_cases hj : j.val + 1 = m + 1
        · have hj1 : j + 1 = 0 := by ext; simp [Fin.val_add, hj]
          rw [hj1, Fin.castSucc_zero, Equiv.swap_apply_left]
          ext; simp [hj]
        · have hlt : j.val + 1 < m + 1 := by have := j.isLt; omega
          have hj1 : (j + 1).val = j.val + 1 := by
            have h1 : 1 < m + 1 ∨ m = 0 := by omega
            rcases h1 with h1 | rfl
            · simp [Fin.val_add, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlt]
            · omega
          have hne0 : (j + 1).castSucc ≠ 0 := by
            intro heq; have := congr_arg Fin.val heq; simp [hj1] at this
          have hnel : (j + 1).castSucc ≠ Fin.last (m + 1) := by
            intro heq; have := congr_arg Fin.val heq; simp [hj1] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hnel]
          ext
          simp only [Equiv.coe_addRight, Fin.val_castSucc, hj1, Fin.val_add]
          have h1 : 1 < m + 2 := by omega
          have h2 : j.val + 1 < m + 2 := by omega
          simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    rw [hdecomp, map_mul, Equiv.Perm.sign_swap (by intro h; have := congr_arg Fin.val h; simp at this),
      Equiv.Perm.sign_extendDomain, ihm, pow_succ']

private lemma addRight_one_sign_complex (M : ℕ) [NeZero M] :
    ((Equiv.addRight (1 : Fin M)).sign : ℂ) = (-1 : ℂ) ^ (M - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.sub_add_cancel (NeZero.pos M)).symm⟩
  simpa using congr_arg (fun u : ℤˣ => (u : ℂ)) (addRight_one_sign m)

/-- Exact cyclic translation eigenvalue on Slater states (Lemma 2(i) of the manuscript). -/
theorem translation_slater {N : ℕ} [NeZero N] (L : List ℂ)
    (hroot : ∀ z ∈ L, z ^ N = twistSign L.length)
    (hne : ∀ z ∈ L, z ≠ 0) :
    translationMatrix ℂ N *ᵥ slater L = (L.map (·⁻¹)).prod • slater L := by
  ext σ
  rw [translationMatrix, permMatrix_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  set σ' : Config N := (shiftPerm 1).symm σ
  have hσ'_def : ∀ j : Fin N, σ' j = σ (j + 1) := fun j => by
    simp [σ', shiftPerm, shiftConfig, sub_neg_eq_add]
  have hdc_eq : downCount σ' = downCount σ := downCount_shiftConfig (-1) σ
  by_cases h : downCount σ = L.length
  · have h' : downCount σ' = L.length := hdc_eq.trans h
    rw [slater_apply_det L σ' h', slater_apply_det L σ h]
    by_cases hM : L.length = 0
    · have hL : L = [] := List.eq_nil_of_length_eq_zero hM
      subst hL
      simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil]
      exact (Matrix.det_isEmpty (A := _)).trans (Matrix.det_isEmpty (A := _)).symm
    · set M := L.length
      have : NeZero M := ⟨hM⟩
      have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
      have hneg1M1 : (-1 : ℂ) ^ (M - 1) = twistSign M := neg_one_pow_pred_eq_twistSign hM1
      set S := Finset.univ.filter (fun j : Fin N => σ j = true)
      set S' := Finset.univ.filter (fun j : Fin N => σ' j = true)
      have hS_card : S.card = M := h
      have hS'_card : S'.card = M := h'
      set xs : Fin M ↪o Fin N := S.orderEmbOfFin hS_card
      set xs' : Fin M ↪o Fin N := S'.orderEmbOfFin hS'_card
      have hcol_prod : ∀ (A : Matrix (Fin M) (Fin M) ℂ),
          (L.map (·⁻¹)).prod * A.det =
            (Matrix.of fun r q : Fin M => (L.get q)⁻¹ * A r q).det := by
        intro A
        have hp : (L.map (·⁻¹)).prod = ∏ q : Fin M, (L.get q)⁻¹ := by
          rw [← List.prod_ofFn]
          congr 1
          apply List.ext_getElem
          · simp [M]
          · intro n h1 h2; simp
        rw [hp]
        exact (Matrix.det_mul_row (fun q => (L.get q)⁻¹) A).symm
      change (Matrix.of fun r q : Fin M => (L.get q) ^ (xs' r).val).det =
        (L.map (·⁻¹)).prod * (Matrix.of fun r q : Fin M => (L.get q) ^ (xs r).val).det
      rw [hcol_prod]
      by_cases h0 : σ 0 = true
      · -- Case `σ 0 = true`: `xs 0 = 0`, and `xs'` is the cyclic shift of `xs` with `N - 1` at the end!
        have hneg1_val : (-1 : Fin N).val = N - 1 := by
          have hN := NeZero.pos N
          by_cases hN1 : N = 1
          · subst hN1; simp
          · have h1 : 1 < N := by omega
            have h1val : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt h1]
            have h1ne : (1 : Fin N) ≠ 0 := by
              intro heq; have := congr_arg Fin.val heq; rw [h1val, Fin.val_zero] at this; omega
            rw [Fin.val_neg, ite_eq_right h1ne, h1val]
        have hxs0 : xs 0 = 0 := by
          have hmem : (0 : Fin N) ∈ Set.range xs := by
            dsimp only [xs]; rw [Finset.range_orderEmbOfFin]; simp [S, h0]
          rcases hmem with ⟨r, hr⟩
          have hr0 : r = 0 := by
            by_contra hne0
            have hlt : (0 : Fin M) < r := Nat.pos_of_ne_zero (fun hv => hne0 (Fin.ext hv))
            have := xs.strictMono hlt
            rw [hr] at this
            exact Fin.not_lt_zero _ this
          rwa [← hr0]
        have hS'_eq : S' = S.image (· - 1) := by
          ext j
          simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hσ'_def]
          constructor
          · intro hj; exact ⟨j + 1, hj, add_sub_cancel_right j 1⟩
          · rintro ⟨l, hl, rfl⟩; simpa using hl
        have hxs'_lt : ∀ (r : Fin M) (hr : r.val + 1 < M),
            (xs' r).val = (xs ⟨r.val + 1, hr⟩).val - 1 ∧ 1 ≤ (xs ⟨r.val + 1, hr⟩).val := by
          have hxs_pos : ∀ (i : Fin M), 0 < i.val → 0 < (xs i).val := by
            intro i hi
            have hlt := xs.strictMono (show (0 : Fin M) < i from hi)
            rw [hxs0] at hlt; exact hlt
          let eFun : Fin M → Fin N := fun i =>
            if hi : i.val + 1 < M then ⟨(xs ⟨i.val + 1, hi⟩).val - 1, by
              have := (xs ⟨i.val + 1, hi⟩).isLt; omega⟩
            else ⟨N - 1, by have := NeZero.pos N; omega⟩
          have he_mono : StrictMono eFun := by
            intro a b hab
            simp only [eFun]
            by_cases hb : b.val + 1 < M
            · have ha : a.val + 1 < M := by omega
              simp only [ha, hb, ↓reduceDIte]
              have hlt := xs.strictMono (show (⟨a.val + 1, ha⟩ : Fin M) < ⟨b.val + 1, hb⟩ from by
                exact Nat.add_lt_add_right hab 1)
              have hpos := hxs_pos ⟨a.val + 1, ha⟩ (Nat.succ_pos _)
              show (xs ⟨a.val + 1, ha⟩).val - 1 < (xs ⟨b.val + 1, hb⟩).val - 1
              omega
            · have ha : a.val + 1 < M := by have := b.isLt; omega
              simp only [ha, hb, ↓reduceDIte]
              have hlt := (xs ⟨a.val + 1, ha⟩).isLt
              have hpos := hxs_pos ⟨a.val + 1, ha⟩ (Nat.succ_pos _)
              show (xs ⟨a.val + 1, ha⟩).val - 1 < N - 1
              omega
          let e : Fin M ↪o Fin N := OrderEmbedding.ofStrictMono eFun he_mono
          have hrange : Set.range xs' = Set.range e := by
            dsimp only [xs']
            rw [Finset.range_orderEmbOfFin, hS'_eq]
            ext j
            simp only [Finset.mem_coe, Finset.mem_image, Set.mem_range]
            constructor
            · rintro ⟨l, hl, rfl⟩
              have hl_mem : l ∈ Set.range xs := by
                dsimp only [xs]; rw [Finset.range_orderEmbOfFin]; exact hl
              rcases hl_mem with ⟨i, rfl⟩
              by_cases hi0 : i.val = 0
              · have hi_eq : i = 0 := Fin.ext hi0
                rw [hi_eq, hxs0]
                refine ⟨⟨M - 1, by omega⟩, ?_⟩
                simp only [e, OrderEmbedding.coe_ofStrictMono, eFun, show ¬ (M - 1 + 1 < M) by omega,
                  ↓reduceDIte, zero_sub]
                exact Fin.ext hneg1_val.symm
              · have hpos := hxs_pos i (Nat.pos_of_ne_zero hi0)
                refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
                have hlt : i.val - 1 + 1 < M := by have := i.isLt; omega
                ext
                simp only [e, OrderEmbedding.coe_ofStrictMono, eFun, hlt, ↓reduceDIte]
                have hi_eq : (⟨i.val - 1 + 1, hlt⟩ : Fin M) = i := Fin.ext (by dsimp; omega)
                rw [hi_eq]
                have hN := NeZero.pos N
                have hltN := (xs i).isLt
                have h1 : 1 < N := by omega
                have h1val : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt h1]
                simp only [Fin.val_sub, h1val]
                have heq : N - 1 + (xs i).val = ((xs i).val - 1) + N := by omega
                rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · rintro ⟨i, rfl⟩
              simp only [e, OrderEmbedding.coe_ofStrictMono, eFun]
              by_cases hi : i.val + 1 < M
              · simp only [hi, ↓reduceDIte]
                refine ⟨xs ⟨i.val + 1, hi⟩, Finset.orderEmbOfFin_mem S hS_card _, ?_⟩
                have hpos := hxs_pos ⟨i.val + 1, hi⟩ (Nat.succ_pos _)
                have hltN := (xs ⟨i.val + 1, hi⟩).isLt
                have h1 : 1 < N := by omega
                have h1val : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt h1]
                ext
                simp only [Fin.val_sub, h1val]
                have heq : N - 1 + (xs ⟨i.val + 1, hi⟩).val =
                    ((xs ⟨i.val + 1, hi⟩).val - 1) + N := by omega
                rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp only [hi, ↓reduceDIte]
                refine ⟨0, by simp [S, h0], ?_⟩
                rw [zero_sub]
                exact Fin.ext hneg1_val
          have heq_emb : xs' = e := fin_orderEmb_eq_of_range_eq xs' e hrange
          intro r hr
          rw [heq_emb]
          refine ⟨by simp [e, eFun, hr], hxs_pos ⟨r.val + 1, hr⟩ (Nat.succ_pos _)⟩
        have hxs'_last : (xs' ⟨M - 1, by omega⟩).val = N - 1 := by
          have hmem : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N) ∈ Set.range xs' := by
            dsimp only [xs']
            rw [Finset.range_orderEmbOfFin]
            simp only [S', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hσ'_def]
            have hadd : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N) + 1 = 0 := by
              ext
              have hN := NeZero.pos N
              by_cases hN1 : N = 1
              · subst hN1; simp
              · simp [Fin.val_add, Nat.sub_add_cancel hN]
            rw [hadd]; exact h0
          rcases hmem with ⟨r, hr⟩
          have hr_last : r = ⟨M - 1, by omega⟩ := by
            by_contra hne_last
            have hlt : r < ⟨M - 1, by omega⟩ := by
              have hrlt := r.isLt
              apply lt_of_le_of_ne _ hne_last
              show r.val ≤ M - 1; omega
            have hlt2 := xs'.strictMono hlt
            rw [hr] at hlt2
            have hltN := (xs' ⟨M - 1, by omega⟩).isLt
            exact absurd hlt2 (not_lt_of_ge (show (xs' ⟨M - 1, by omega⟩).val ≤ N - 1 by omega))
          rw [← hr_last, hr]
        -- Cyclic permutation `cyc : Equiv.Perm (Fin M)` sending `r ↦ r + 1` (mod `M`).
        let cyc : Equiv.Perm (Fin M) := Equiv.addRight (1 : Fin M)
        have hcyc_sign : (cyc.sign : ℂ) = (-1 : ℂ) ^ (M - 1) := addRight_one_sign_complex M
        -- Now relate the matrix rows via `cyc` and multiply row `M - 1` by `(-1)^(M-1)`!
        have hmat : ∀ (r q : Fin M),
            (L.get q) ^ (xs' r).val =
              (if r.val + 1 = M then twistSign M else 1) *
                ((L.get q)⁻¹ * (L.get q) ^ (xs (cyc r)).val) := by
          intro r q
          have hz0 : L.get q ≠ 0 := hne _ (List.get_mem _ _)
          have hzN : (L.get q) ^ N = twistSign M := hroot _ (List.get_mem _ _)
          by_cases hlast : r.val + 1 = M
          · have hr : r = ⟨M - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hcycr : cyc r = 0 := by
              ext; simp only [cyc, Equiv.coe_addRight, Fin.val_add, Fin.val_zero]
              by_cases hM1' : M = 1
              · have hr0 : r.val = 0 := by omega
                simp [hr0, hM1']
              · simp [hlast]
            rw [ite_eq_left hlast, hcycr, hr, hxs'_last, hxs0, Fin.val_zero, pow_zero, mul_one]
            have hN1 : N = (N - 1) + 1 := by have := NeZero.pos N; omega
            calc (L.get q) ^ (N - 1)
                = (L.get q) ^ (N - 1) * (L.get q * (L.get q)⁻¹) := by
                  rw [mul_inv_cancel₀ hz0, mul_one]
              _ = (L.get q) ^ N * (L.get q)⁻¹ := by
                  rw [← mul_assoc, ← pow_succ, ← hN1]
              _ = twistSign M * (L.get q)⁻¹ := by rw [hzN]
          · have hlt : r.val + 1 < M := by have := r.isLt; omega
            have hcycr : cyc r = ⟨r.val + 1, hlt⟩ := by
              ext; simp only [cyc, Equiv.coe_addRight, Fin.val_add]
              simp [Nat.mod_eq_of_lt hlt]
            obtain ⟨hval, hpos⟩ := hxs'_lt r hlt
            rw [ite_eq_right hlast, one_mul, hval, hcycr]
            have hpow : (xs ⟨r.val + 1, hlt⟩).val = ((xs ⟨r.val + 1, hlt⟩).val - 1) + 1 := by omega
            conv_rhs => rw [hpow, pow_succ']
            rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
        calc (Matrix.of fun r q : Fin M => (L.get q) ^ (xs' r).val).det
            = (Matrix.of fun r q : Fin M =>
                (if r.val + 1 = M then twistSign M else 1) *
                  ((L.get q)⁻¹ * (L.get q) ^ (xs (cyc r)).val)).det := by
              congr 1; ext r q; exact hmat r q
          _ = (∏ r : Fin M, if r.val + 1 = M then twistSign M else 1) *
                (Matrix.of fun r q : Fin M => (L.get q)⁻¹ * (L.get q) ^ (xs (cyc r)).val).det :=
              Matrix.det_mul_column _ (Matrix.of fun r q : Fin M => (L.get q)⁻¹ * (L.get q) ^ (xs (cyc r)).val)
          _ = twistSign M * ((cyc.sign : ℂ) *
                (Matrix.of fun r q : Fin M => (L.get q)⁻¹ * (L.get q) ^ (xs r).val).det) := by
              congr 1
              · rw [Finset.prod_eq_single (⟨M - 1, by omega⟩ : Fin M)]
                · simp [show M - 1 + 1 = M by omega]
                · intro r _ hr
                  have hne' : r.val + 1 ≠ M := fun heq => hr (Fin.ext (by dsimp; omega))
                  simp [hne']
                · intro h; exact absurd (Finset.mem_univ _) h
              · exact Matrix.det_permute cyc
                  (Matrix.of fun r q : Fin M => (L.get q)⁻¹ * (L.get q) ^ (xs r).val)
          _ = (Matrix.of fun r q : Fin M => (L.get q)⁻¹ * (L.get q) ^ (xs r).val).det := by
              rw [hcyc_sign, hneg1M1, ← mul_assoc, twistSign_sq, one_mul]
      · -- Case `σ 0 = false`: every `xs r` is `≥ 1`, so `xs' r = xs r - 1` directly!
        have hxs_pos : ∀ r : Fin M, 0 < (xs r).val := by
          intro r
          have hmem := Finset.orderEmbOfFin_mem S hS_card r
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hne0 : xs r ≠ 0 := fun heq => h0 (heq ▸ hmem)
          exact Nat.pos_of_ne_zero (fun hv => hne0 (Fin.ext hv))
        let eFun : Fin M → Fin N := fun r => ⟨(xs r).val - 1, by have := (xs r).isLt; omega⟩
        have he_mono : StrictMono eFun := by
          intro a b hab
          have hlt := xs.strictMono hab
          have ha := hxs_pos a
          show (xs a).val - 1 < (xs b).val - 1; omega
        let e : Fin M ↪o Fin N := OrderEmbedding.ofStrictMono eFun he_mono
        have hrange : Set.range xs' = Set.range e := by
          dsimp only [xs']
          rw [Finset.range_orderEmbOfFin]
          ext j
          simp only [Finset.mem_coe, S', Finset.mem_filter, Finset.mem_univ, true_and, hσ'_def,
            Set.mem_range]
          constructor
          · intro hj
            have hmem : j + 1 ∈ Set.range xs := by
              dsimp only [xs]; rw [Finset.range_orderEmbOfFin]; simp [S, hj]
            rcases hmem with ⟨r, hr⟩
            refine ⟨r, ?_⟩
            have hpos := hxs_pos r
            have hlt : j.val + 1 < N := by
              by_contra hge
              have hjN : j.val + 1 = N := by have := j.isLt; omega
              have hj1 : j + 1 = 0 := by
                ext; have hN := NeZero.pos N
                by_cases hN1 : N = 1
                · subst hN1; simp
                · simp [Fin.val_add, hjN]
              exact h0 (hj1 ▸ hj)
            have hval : (j + 1).val = j.val + 1 := by
              simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
            ext; simp only [e, OrderEmbedding.coe_ofStrictMono, eFun]
            rw [hr, hval]; omega
          · rintro ⟨r, rfl⟩
            have hpos := hxs_pos r
            have hlt := (xs r).isLt
            have h1 : 1 < N := by omega
            have h1val : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt h1]
            have hadd : e r + 1 = xs r := by
              ext
              simp only [e, OrderEmbedding.coe_ofStrictMono, eFun, Fin.val_add, h1val]
              rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hlt]
            rw [hadd]
            exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS_card r)).2
        have heq_emb : xs' = e := fin_orderEmb_eq_of_range_eq xs' e hrange
        congr 1; ext r q
        simp only [Matrix.of_apply]
        have hz0 : L.get q ≠ 0 := hne _ (List.get_mem _ _)
        have hpos := hxs_pos r
        have hval : (xs' r).val = (xs r).val - 1 := by rw [heq_emb]; rfl
        rw [hval]
        have hpow : (xs r).val = ((xs r).val - 1) + 1 := by omega
        conv_rhs => rw [hpow, pow_succ']
        rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
  · rw [slater_eq_zero_of_downCount_ne L σ' (by omega),
        slater_eq_zero_of_downCount_ne L σ h, mul_zero]

/-- Spatial reflection conjugation of physical creation operators:
$P_N c_j^{(\mathrm{p})\dagger} P_N = c_{\mathrm{rev}\, j}^{(\mathrm{p})\dagger} S_N$. -/
lemma reflection_cPhysDag {N : ℕ} (j : Fin N) (u : Config N → ℂ) :
    reflectionMatrix ℂ N *ᵥ cPhysDag j (reflectionMatrix ℂ N *ᵥ u) =
      cPhysDag j.rev (spinParityMatrix ℂ N *ᵥ u) := by
  ext σ
  simp only [reflectionMatrix, permMatrix_mulVec, reflectPerm, Equiv.coe_fn_symm_mk,
    cPhysDag, LinearMap.coe_mk, AddHom.coe_mk, spinParityMatrix, Matrix.mulVec_diagonal,
    reflectConfig]
  by_cases h : σ j.rev
  · simp only [h, ↓reduceIte]
    have hupd : Function.update (reflectConfig σ) j false =
        reflectConfig (Function.update σ j.rev false) := by
      ext l
      by_cases hlj : l = j
      · subst hlj; simp [reflectConfig]
      · have hrev_ne : l.rev ≠ j.rev := fun heq => hlj (Fin.rev_injective heq)
        simp [reflectConfig, Function.update_of_ne hlj, Function.update_of_ne hrev_ne]
    rw [hupd, reflectConfig_involutive]
    -- Compare `prefixSign j (reflectConfig σ)` with `prefixSign j.rev σ * paritySign (spinParityBool (update σ j.rev false))`.
    have hpref_refl : prefixSign j.val (reflectConfig σ) =
        ∏ l ∈ Finset.univ.filter (fun l : Fin N => j.rev.val < l.val), paritySign ℂ (σ l) := by
      unfold prefixSign
      refine Finset.prod_bij (fun l _ => l.rev) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        simp only [Fin.val_rev]; have := l.isLt; have := j.isLt; omega
      · intro l₁ _ l₂ _ heq; exact Fin.rev_injective heq
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        refine ⟨l.rev, ?_, Fin.rev_rev l⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hl ⊢
        have := l.isLt; have := j.isLt; omega
      · intro l _; rfl
    have hfull : ∏ l : Fin N, paritySign ℂ (Function.update σ j.rev false l) =
        prefixSign j.rev.val σ *
          ∏ l ∈ Finset.univ.filter (fun l : Fin N => j.rev.val < l.val), paritySign ℂ (σ l) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j.rev)]
      rw [Function.update_self, paritySign_false, one_mul]
      have hsplit : (Finset.univ : Finset (Fin N)).erase j.rev =
          Finset.univ.filter (fun l : Fin N => l.val < j.rev.val) ∪
          Finset.univ.filter (fun l : Fin N => j.rev.val < l.val) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hne
          have hv : l.val ≠ j.rev.val := fun heq => hne (Fin.ext heq)
          exact lt_or_gt_of_ne hv
        · rintro (hlt | hgt) <;> intro heq <;> subst heq <;> exact lt_irrefl _ (by assumption)
      have hdisj : Disjoint (Finset.univ.filter (fun l : Fin N => l.val < j.rev.val))
          (Finset.univ.filter (fun l : Fin N => j.rev.val < l.val)) := by
        rw [Finset.disjoint_left]
        intro l h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hsplit, Finset.prod_union hdisj]
      congr 1
      · apply Finset.prod_congr rfl; intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hne : l ≠ j.rev := fun heq => by subst heq; omega
        simp [Function.update_of_ne hne]
      · apply Finset.prod_congr rfl; intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hne : l ≠ j.rev := fun heq => by subst heq; omega
        simp [Function.update_of_ne hne]
    rw [← prod_paritySign_eq_spinParity, hfull, hpref_refl]
    have hsq := prefixSign_sq j.rev.val σ
    linear_combination
      -(∏ l ∈ Finset.univ.filter (fun l : Fin N => j.rev.val < l.val), paritySign ℂ (σ l)) *
        u (Function.update σ j.rev false) * hsq
  · simp [h]

lemma reflection_cPhysMode {N : ℕ} (z : ℂ) (hz : z ≠ 0) (u : Config N → ℂ) :
    reflectionMatrix ℂ N *ᵥ cPhysMode z (reflectionMatrix ℂ N *ᵥ u) =
      z ^ (N - 1) • cPhysMode z⁻¹ (spinParityMatrix ℂ N *ᵥ u) := by
  unfold cPhysMode
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Finset.smul_sum]
  simp_rw [reflection_cPhysDag]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
  simp only [Fin.revPerm_apply, smul_smul]
  congr 1
  have hrev : j.val + j.rev.val = N - 1 := by
    have := j.isLt; rw [Fin.val_rev]; omega
  rw [inv_pow, ← hrev, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]

lemma reflection_vac (N : ℕ) : reflectionMatrix ℂ N *ᵥ vac N = vac N := by
  ext σ
  simp only [reflectionMatrix, permMatrix_mulVec, reflectPerm, Equiv.coe_fn_symm_mk, vac]
  have hiff : reflectConfig σ = (fun _ => false) ↔ σ = (fun _ => false) := by
    constructor
    · intro h; rw [← reflectConfig_involutive σ, h]; rfl
    · intro h; rw [h]; rfl
  simp [hiff]

/-- Exact spatial reflection action on any Slater state $\ket{L}$ (Lemma 3 of the manuscript):
$P_N \ket{L} = (-1)^{\binom{M}{2}} (\prod_{z \in L} z^{N-1}) \ket{L^{-1}}$. -/
theorem reflection_slater {N : ℕ} (L : List ℂ) (hne : ∀ z ∈ L, z ≠ 0) :
    reflectionMatrix ℂ N *ᵥ slater L =
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2) * (L.map (· ^ (N - 1))).prod) •
        slater (L.map (·⁻¹)) := by
  induction L with
  | nil =>
    simpa [slater_nil] using reflection_vac N
  | cons z zs ih =>
    have hz : z ≠ 0 := hne z List.mem_cons_self
    have hzs : ∀ w ∈ zs, w ≠ 0 := fun w hw => hne w (List.mem_cons_of_mem z hw)
    have hP2 : ∀ u : Config N → ℂ, reflectionMatrix ℂ N *ᵥ (reflectionMatrix ℂ N *ᵥ u) = u := fun u => by
      rw [Matrix.mulVec_mulVec, reflectionMatrix_sq, Matrix.one_mulVec]
    calc reflectionMatrix ℂ N *ᵥ slater (z :: zs)
        = reflectionMatrix ℂ N *ᵥ cPhysMode z (reflectionMatrix ℂ N *ᵥ (reflectionMatrix ℂ N *ᵥ slater zs)) := by
          rw [slater_cons, hP2]
      _ = z ^ (N - 1) • cPhysMode z⁻¹ (spinParityMatrix ℂ N *ᵥ (reflectionMatrix ℂ N *ᵥ slater zs)) :=
          reflection_cPhysMode z hz _
      _ = z ^ (N - 1) • cPhysMode z⁻¹ (spinParityMatrix ℂ N *ᵥ
            (((-1 : ℂ) ^ (zs.length * (zs.length - 1) / 2) * (zs.map (· ^ (N - 1))).prod) •
              slater (zs.map (·⁻¹)))) := by rw [ih hzs]
      _ = ((-1 : ℂ) ^ ((zs.length + 1) * zs.length / 2) *
            (z ^ (N - 1) * (zs.map (· ^ (N - 1))).prod)) • slater ((z :: zs).map (·⁻¹)) := by
          rw [Matrix.mulVec_smul, spinParity_slater, List.length_map, map_smul, map_smul,
            smul_smul, smul_smul]
          congr 1
          have hchoose : (zs.length + 1) * zs.length / 2 =
              zs.length * (zs.length - 1) / 2 + zs.length := by
            induction zs.length with
            | zero => rfl
            | succ n _ =>
              have h1 : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
              rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]; simp
          rw [hchoose, pow_add]
          ring

/-- On a zero-momentum Slater state ($\prod_{z \in L} z = 1$ with $z^N = \epsilon_M$),
$P_N \ket{L} = (-1)^{\binom{M}{2}} \ket{L^{-1}}$. -/
lemma reflection_slater_zero_mom {N : ℕ} [NeZero N] (L : List ℂ)
    (hroot : ∀ z ∈ L, z ^ N = twistSign L.length)
    (hne : ∀ z ∈ L, z ≠ 0)
    (hmom : L.prod = 1) :
    reflectionMatrix ℂ N *ᵥ slater L =
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • slater (L.map (·⁻¹)) := by
  rw [reflection_slater L hne]
  congr 1
  have hprod : (L.map (· ^ (N - 1))).prod = 1 := by
    have hmul : (L.map (· ^ (N - 1))).prod * L.prod = (L.map (· ^ N)).prod := by
      clear hroot hne hmom
      induction L with
      | nil => simp
      | cons z zs ih =>
        have hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
        simp only [List.map_cons, List.prod_cons]
        calc (z ^ (N - 1) * (zs.map (· ^ (N - 1))).prod) * (z * zs.prod)
            = (z ^ (N - 1) * z) * ((zs.map (· ^ (N - 1))).prod * zs.prod) := by ring
          _ = z ^ N * (zs.map (· ^ N)).prod := by rw [← pow_succ, hN, ih]
    have hmapN : (L.map (· ^ N)).prod = (twistSign L.length) ^ L.length := by
      have hconst : L.map (· ^ N) = List.replicate L.length (twistSign L.length) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_replicate]
          exact hroot _ (List.getElem_mem _)
      rw [hconst, List.prod_replicate]
    rw [hmom, mul_one] at hmul
    rw [hmul, hmapN]
    unfold twistSign
    split_ifs with hM
    · exact (Nat.even_iff.mpr hM).neg_one_pow
    · simp
  rw [hprod, mul_one]

/-- Sign of an involution on a finite type: `ι.sign = (-1)^((card α - fixed) / 2)` and the number
of non-fixed points is even. -/
lemma involutive_perm_sign_and_even {α : Type*} [Fintype α] [DecidableEq α]
    (ι : Equiv.Perm α) (hι : ι * ι = 1) :
    Even (Finset.univ.filter fun x => ι x ≠ x).card ∧
    ι.sign = (-1 : ℤˣ) ^ ((Finset.univ.filter fun x => ι x ≠ x).card / 2) := by
  classical
  -- Strong induction on the cardinality `m` of the moved set.
  suffices ∀ (m : ℕ) (ι : Equiv.Perm α), ι * ι = 1 →
      (Finset.univ.filter fun x => ι x ≠ x).card = m →
      Even m ∧ ι.sign = (-1 : ℤˣ) ^ (m / 2) from this _ ι hι rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ι hι hcard
    set S := Finset.univ.filter fun x : α => ι x ≠ x
    by_cases hS : S = ∅
    · have hm0 : m = 0 := by rw [← hcard, hS]; simp
      have hι1 : ι = 1 := by
        ext x
        by_contra hne
        have hne' : ι x ≠ x := by simpa using hne
        have hx : x ∈ S := by simp [S, hne']
        rw [hS] at hx; exact Finset.notMem_empty _ hx
      subst hm0; rw [hι1]; simp
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have hxne : ι x ≠ x := by simpa [S] using hx
      set y := ι x
      have hιy : ι y = x := by
        have := Equiv.Perm.congr_fun hι x
        simpa [y] using this
      have hyS : y ∈ S := by simp [S, hιy, hxne.symm]
      let ι' : Equiv.Perm α := Equiv.swap x y * ι
      have hι'_fix_x : ι' x = x := by simp [ι', y]
      have hι'_fix_y : ι' y = y := by simp [ι', hιy]
      have hι'_other : ∀ z, z ≠ x → z ≠ y → ι' z = ι z := by
        intro z hzx hzy
        have h1 : ι z ≠ x := fun h => hzy (ι.injective (h.trans hιy.symm))
        have h2 : ι z ≠ y := fun h => hzx (ι.injective (by simpa [y] using h))
        simp [ι', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hι'_sq : ι' * ι' = 1 := by
        ext z
        by_cases hzx : z = x
        · subst hzx; simp [hι'_fix_x]
        · by_cases hzy : z = y
          · subst hzy; simp [hι'_fix_y]
          · have h1 : ι z ≠ x := fun h => hzy (ι.injective (h.trans hιy.symm))
            have h2 : ι z ≠ y := fun h => hzx (ι.injective (by simpa [y] using h))
            rw [Equiv.Perm.mul_apply, hι'_other z hzx hzy, hι'_other (ι z) h1 h2]
            exact Equiv.Perm.congr_fun hι z
      have hS' : Finset.univ.filter (fun z : α => ι' z ≠ z) = (S.erase x).erase y := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
        by_cases hzx : z = x
        · subst hzx; simp [hι'_fix_x]
        · by_cases hzy : z = y
          · subst hzy; simp [hι'_fix_y]
          · simp [hzx, hzy, hι'_other z hzx hzy]
      have hcard' : (Finset.univ.filter (fun z : α => ι' z ≠ z)).card = m - 2 := by
        rw [hS', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxne, hyS⟩),
          Finset.card_erase_of_mem hx, hcard]
        omega
      have hm2 : 2 ≤ m := by
        have hsub : ({x, y} : Finset α) ⊆ S := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hxne.symm, hcard] at h2
        exact h2
      obtain ⟨hev', hsign'⟩ := ih (m - 2) (by omega) ι' hι'_sq hcard'
      have hι_eq : ι = Equiv.swap x y * ι' := by
        simp [ι', ← mul_assoc]
      refine ⟨?_, ?_⟩
      · rcases hev' with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [hι_eq, map_mul, Equiv.Perm.sign_swap hxne.symm, hsign']
        have hdiv : m / 2 = (m - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ']

/-- Lemma 3(i): Every parity-symmetric zero-momentum Slater state at odd $N$ is reflection-even:
$P_N \ket{S} = +\ket{S}$. -/
theorem reflection_slaterFinset_symmetric {N : ℕ} [NeZero N] (hN : Odd N)
    (S : Finset (Fin N))
    (hsym : S.image (invIdx S.card) = S)
    (hmom : ((S.sort (· ≤ ·)).map (twistRoot N S.card)).prod = 1) :
    reflectionMatrix ℂ N *ᵥ slaterFinset S = slaterFinset S := by
  set M := S.card
  set L := (S.sort (· ≤ ·)).map (twistRoot N M)
  have hLlen : L.length = M := by simp [L, M, Finset.length_sort]
  have hroot : ∀ z ∈ L, z ^ N = twistSign L.length := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨k, _, rfl⟩
    rw [hLlen]; exact twistRoot_pow_N M k
  have hne : ∀ z ∈ L, z ≠ 0 := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨k, _, rfl⟩
    exact twistRoot_ne_zero M k
  unfold slaterFinset
  rw [reflection_slater_zero_mom L hroot hne hmom, hLlen]
  -- Express `L.map (·⁻¹)` as a permutation of `L` via the involution `ι` on `Fin M`.
  let emb : Fin M ↪o Fin N := S.orderEmbOfFin rfl
  have hsort_eq : S.sort (· ≤ ·) = List.ofFn emb := by
    have hperm : (S.sort (· ≤ ·)).Perm (List.ofFn emb) := by
      rw [List.perm_ext_iff_of_nodup (S.sort_nodup _) (List.nodup_ofFn.mpr emb.injective)]
      intro x
      rw [Finset.mem_sort, List.mem_ofFn]
      change x ∈ (S : Set (Fin N)) ↔ x ∈ Set.range emb
      dsimp only [emb]
      rw [Finset.range_orderEmbOfFin]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (S.pairwise_sort (· ≤ ·))
      (List.pairwise_ofFn.mpr fun _ _ hij => le_of_lt (emb.strictMono hij))
  have hinv_mem : ∀ i : Fin M, invIdx M (emb i) ∈ Set.range emb := by
    intro i
    rw [Finset.range_orderEmbOfFin, ← hsym]
    exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S rfl i)
  let ιFun : Fin M → Fin M := fun i => Classical.choose (hinv_mem i)
  have hι_spec : ∀ i : Fin M, emb (ιFun i) = invIdx M (emb i) :=
    fun i => Classical.choose_spec (hinv_mem i)
  have hι_invol : Function.Involutive ιFun := by
    intro i
    apply emb.injective
    rw [hι_spec, hι_spec, invIdx_involutive]
  let ι : Equiv.Perm (Fin M) := hι_invol.toPerm ιFun
  have hι_sq : ι * ι = 1 := by
    ext i; simp [ι, hι_invol i]
  have hL_inv : L.map (·⁻¹) = List.ofFn ((fun i : Fin M => twistRoot N M (emb i)) ∘ ι) := by
    simp only [L, hsort_eq, List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, Function.comp_apply, ι, Function.Involutive.coe_toPerm]
      rw [hι_spec, twistRoot_invIdx]
  have hL_ofFn : L = List.ofFn (fun i : Fin M => twistRoot N M (emb i)) := by
    rw [show L = (S.sort (· ≤ ·)).map (twistRoot N M) from rfl, hsort_eq, List.map_ofFn]
    rfl
  rw [hL_inv, slater_permute, ← hL_ofFn, smul_smul]
  -- Compute the total sign: `(-1)^(M*(M-1)/2) * ι.sign = +1`!
  obtain ⟨hev_moved, hsign⟩ := involutive_perm_sign_and_even ι hι_sq
  have hfixed_le : (Finset.univ.filter fun i : Fin M => ι i = i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    apply emb.injective
    have hi' : invIdx M (emb i) = emb i := by
      rw [← hι_spec]; exact congr_arg emb hi
    have hj' : invIdx M (emb j) = emb j := by
      rw [← hι_spec]; exact congr_arg emb hj
    exact invIdx_fixed_subsingleton hN M hi' hj'
  have hsum_card :
      (Finset.univ.filter fun i : Fin M => ι i ≠ i).card +
      (Finset.univ.filter fun i : Fin M => ι i = i).card = M := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun i : Fin M => ι i = i)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    simpa [ne_eq, add_comm] using h1
  have hdiv_eq : (Finset.univ.filter fun i : Fin M => ι i ≠ i).card / 2 = M / 2 := by
    rcases hev_moved with ⟨k, hk⟩
    omega
  rw [hsign, hdiv_eq]
  have hsign_cast : (((-1 : ℤˣ) ^ (M / 2) : ℤˣ) : ℂ) = (-1 : ℂ) ^ (M / 2) := by
    push_cast; rfl
  rw [hsign_cast, ← pow_add]
  have hev_total : Even (M * (M - 1) / 2 + M / 2) := by
    rcases Nat.even_or_odd M with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * k, ?_⟩
      rw [hk]
      cases k with
      | zero => simp
      | succ k =>
        have h1 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
          have hs : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
          rw [hs]; ring
        have h2 : (k + 1 + (k + 1)) / 2 = k + 1 := by omega
        rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        ring
    · refine ⟨k * (k + 1), ?_⟩
      rw [hk]
      have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        simp only [Nat.add_sub_cancel]; ring
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      ring
  rw [hev_total.neg_one_pow, one_smul]

/-! ### 5. Diagonal Action of $\mathcal{A}_N$, Odd-$N$ Root Separation, and Free-Fermion Injectivity -/

/-- Diagonal action of $\mathcal{A}_N(1, t, \gamma, 0)$ on any zero-momentum Slater state! -/
lemma parityOddTransfer_slaterFinset {N : ℕ} [NeZero N] {t γ : ℂ} (hff : γ ^ 2 = 1 + t ^ 2)
    (S : Finset (Fin N))
    (hmom : ((S.sort (· ≤ ·)).map (twistRoot N S.card)).prod = 1)
    (hdenom : ∀ k : Fin N, 1 - t * twistRoot N S.card k ≠ 0) :
    let L := (S.sort (· ≤ ·)).map (twistRoot N S.card)
    parityOddTransfer N (1 : ℂ) t γ 0 *ᵥ slaterFinset S =
      (ffEigenvalue N t L - ffEigenvalue N t (L.map (·⁻¹))) • slaterFinset S := by
  dsimp only
  set M := S.card
  set L := (S.sort (· ≤ ·)).map (twistRoot N M)
  have hLlen : L.length = M := by simp [L, M, Finset.length_sort]
  have hroot : ∀ z ∈ L, z ^ N = twistSign L.length := by
    intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
    rw [hLlen]; exact twistRoot_pow_N M k
  have hne : ∀ z ∈ L, z ≠ 0 := by
    intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
    exact twistRoot_ne_zero M k
  have hd1 : ∀ z ∈ L, 1 - t * z ≠ 0 := by
    intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
    exact hdenom k
  have hroot_inv : ∀ w ∈ L.map (·⁻¹), w ^ N = twistSign (L.map (·⁻¹)).length := by
    intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨z, hz, rfl⟩
    rw [List.length_map, inv_pow, hroot z hz]
    unfold twistSign; split_ifs <;> norm_num
  have hd_inv : ∀ w ∈ L.map (·⁻¹), 1 - t * w ≠ 0 := by
    intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨z, hz, rfl⟩
    rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
    rw [← twistRoot_invIdx M k]; exact hdenom (invIdx M k)
  unfold parityOddTransfer slaterFinset
  rw [Matrix.sub_mulVec, transferMatrix_slater hff L hroot hd1]
  have hP2 : ∀ u : Config N → ℂ, reflectionMatrix ℂ N *ᵥ (reflectionMatrix ℂ N *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, reflectionMatrix_sq, Matrix.one_mulVec]
  have hconj : (reflectionMatrix ℂ N * transferMatrix N (1 : ℂ) t γ 0 * reflectionMatrix ℂ N) *ᵥ
        slater L = ffEigenvalue N t (L.map (·⁻¹)) • slater L := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      reflection_slater_zero_mom L hroot hne hmom, Matrix.mulVec_smul,
      transferMatrix_slater hff (L.map (·⁻¹)) hroot_inv hd_inv,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    -- Use `P_N (slater (L.map (·⁻¹))) = (-1)^C(M,2) • slater L`!
    have hP_inv : reflectionMatrix ℂ N *ᵥ slater (L.map (·⁻¹)) =
        ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • slater L := by
      have h1 := congr_arg (reflectionMatrix ℂ N *ᵥ ·) (reflection_slater_zero_mom L hroot hne hmom)
      rw [hP2, Matrix.mulVec_smul] at h1
      have h2 := congr_arg (((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • ·) h1
      rw [smul_smul, ← mul_pow] at h2
      have hsq : ((-1 : ℂ) * (-1 : ℂ)) ^ (L.length * (L.length - 1) / 2) = 1 := by norm_num
      rw [hsq, one_smul] at h2
      exact h2.symm
    rw [hP_inv, smul_smul, smul_smul]
    congr 1
    have hsq : (-1 : ℂ) ^ (L.length * (L.length - 1) / 2) *
        (-1 : ℂ) ^ (L.length * (L.length - 1) / 2) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ffEigenvalue N t (L.map (·⁻¹)) * hsq
  rw [hconj, sub_smul]

/-- For odd `N`, the squaring map `z ↦ z^2` is injective on $\Omega_{N,M}$. -/
lemma twistRoot_sq_injective {N : ℕ} [NeZero N] (hN : Odd N) (M : ℕ) :
    Function.Injective (fun k : Fin N => (twistRoot N M k) ^ 2) := by
  intro k₁ k₂ hsq
  set z₁ := twistRoot N M k₁
  set z₂ := twistRoot N M k₂
  have hz₂ : z₂ ≠ 0 := twistRoot_ne_zero M k₂
  have hr2 : (z₁ / z₂) ^ 2 = 1 := by
    dsimp only at hsq
    rw [div_pow]
    change (twistRoot N M k₁) ^ 2 / z₂ ^ 2 = 1
    rw [hsq]; exact div_self (pow_ne_zero 2 hz₂)
  have hrN : (z₁ / z₂) ^ N = 1 := by
    rw [div_pow, twistRoot_pow_N, twistRoot_pow_N,
      div_self (by unfold twistSign; split_ifs <;> norm_num)]
  rcases hN with ⟨n, hN_eq⟩
  rw [hN_eq, pow_succ, pow_mul, hr2, one_pow, one_mul] at hrN
  have heq : z₁ = z₂ := by
    have := congr_arg (· * z₂) hrN
    simpa [div_mul_cancel₀ _ hz₂] using this
  exact twistRoot_injective M heq

/-- For odd `N` and any asymmetric subset `S ⊆ Fin N` (`S.image (invIdx S.card) ≠ S`),
the monic difference polynomial $\prod_{k \in S}(X - z_k^2) - \prod_{k \in S}(X - z_k^{-2})$
is nonzero in $\mathbb{C}[X]$. -/
lemma asymmetric_root_poly_ne_zero {N : ℕ} [NeZero N] (hN : Odd N)
    (S : Finset (Fin N)) (hasym : S.image (invIdx S.card) ≠ S) :
    (∏ k ∈ S, (Polynomial.X - Polynomial.C ((twistRoot N S.card k) ^ 2))) -
    (∏ k ∈ S, (Polynomial.X - Polynomial.C (((twistRoot N S.card k)⁻¹) ^ 2))) ≠ 0 := by
  intro hzero
  have heq : (∏ k ∈ S, (Polynomial.X - Polynomial.C ((twistRoot N S.card k) ^ 2))) =
      (∏ k ∈ S, (Polynomial.X - Polynomial.C (((twistRoot N S.card k)⁻¹) ^ 2))) :=
    sub_eq_zero.mp hzero
  -- Compare roots multisets of both monic linear-factor products.
  have hne0_1 : (∏ k ∈ S, (Polynomial.X - Polynomial.C ((twistRoot N S.card k) ^ 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => Polynomial.X_sub_C_ne_zero _)
  have hne0_2 : (∏ k ∈ S, (Polynomial.X - Polynomial.C (((twistRoot N S.card k)⁻¹) ^ 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => Polynomial.X_sub_C_ne_zero _)
  have hroots := congr_arg Polynomial.roots heq
  rw [Polynomial.roots_prod _ _ hne0_1, Polynomial.roots_prod _ _ hne0_2] at hroots
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
  -- Every `k ∈ S` must satisfy `k ∈ S.image (invIdx S.card)`.
  have hsub : S ⊆ S.image (invIdx S.card) := by
    intro k hk
    have hmem : (twistRoot N S.card k) ^ 2 ∈
        S.val.map (fun l => (twistRoot N S.card l) ^ 2) :=
      Multiset.mem_map.mpr ⟨k, hk, rfl⟩
    rw [hroots] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨l, hl, hl_eq⟩
    rw [← twistRoot_invIdx S.card l] at hl_eq
    have hkl : invIdx S.card l = k := twistRoot_sq_injective hN S.card hl_eq
    exact Finset.mem_image.mpr ⟨l, hl, hkl⟩
  have hcard : (S.image (invIdx S.card)).card = S.card :=
    Finset.card_image_of_injective S (invIdx_injective S.card)
  exact hasym (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

/-- Lemma 4 (Full column rank at a free-fermion point):
For every odd $N \ge 1$, there exists $t^* \in (0, 1)$ such that at
$p^* = (1, t^*, \sqrt{1 + (t^*)^2}, 0)$, the parity-odd transfer matrix $\mathcal{A}_N(p^*)$
is injective on $V_{N,s}^-(\mathbb{C})$ for both spin parities $s$. -/
theorem exists_freeFermion_point_injective (N : ℕ) [NeZero N] (hN : Odd N) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ (s : Bool) (v : SpinSpace ℂ N), v ∈ VMinus ℂ N s →
        parityOddTransfer N (1 : ℂ) (t : ℂ) (Real.sqrt (1 + t ^ 2) : ℂ) 0 *ᵥ v = 0 →
        v = 0 := by
  classical
  -- Collect all asymmetric zero-momentum subsets `S : Finset (Fin N)`.
  let asymSet : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun S =>
      ((S.sort (· ≤ ·)).map (twistRoot N S.card)).prod = 1 ∧
      S.image (invIdx S.card) ≠ S
  let polyDiff : Finset (Fin N) → Polynomial ℂ := fun S =>
    (∏ k ∈ S, (Polynomial.X - Polynomial.C ((twistRoot N S.card k) ^ 2))) -
    (∏ k ∈ S, (Polynomial.X - Polynomial.C (((twistRoot N S.card k)⁻¹) ^ 2)))
  -- Collect the finite set of real numbers `r` whose complexification is a root of `polyDiff S`
  -- for some `S ∈ asymSet`.
  let badVals : Finset ℂ := asymSet.biUnion fun S => (polyDiff S).roots.toFinset
  have hbad_fin : Set.Finite { t : ℝ | 0 < t ∧ t < 1 ∧ ((t ^ 2 : ℝ) : ℂ) ∈ badVals } := by
    refine Set.Finite.of_finite_image (f := fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) ?_ ?_
    · refine badVals.finite_toSet.subset ?_
      rintro _ ⟨t, ht, rfl⟩; exact ht.2.2
    · intro x hx y hy hxy
      have hr : x ^ 2 = y ^ 2 := Complex.ofReal_injective hxy
      have hmul : (x - y) * (x + y) = 0 := by linear_combination hr
      rcases mul_eq_zero.mp hmul with hsub | hadd
      · linarith
      · linarith [hx.1, hy.1]
  have hIoo_inf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t, ht_Ioo, ht_good⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
  have ht0 : 0 < t := ht_Ioo.1
  have ht1 : t < 1 := ht_Ioo.2
  have ht_not_bad : ((t ^ 2 : ℝ) : ℂ) ∉ badVals := fun h => ht_good ⟨ht0, ht1, h⟩
  set γ : ℂ := (Real.sqrt (1 + t ^ 2) : ℂ)
  have hff : γ ^ 2 = 1 + (t : ℂ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ 1 + t ^ 2 := by positivity
    have hreal : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hnn
    rw [show γ ^ 2 = (((Real.sqrt (1 + t ^ 2)) ^ 2 : ℝ) : ℂ) by push_cast; rfl, hreal]
    push_cast; rfl
  have hdenom : ∀ (M : ℕ) (k : Fin N), 1 - (t : ℂ) * twistRoot N M k ≠ 0 := by
    intro M k h
    have heq : (t : ℂ) * twistRoot N M k = 1 := (sub_eq_zero.mp h).symm
    have hnorm := congr_arg norm heq
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      twistRoot_norm, mul_one, norm_one] at hnorm
    linarith
  have hpre_ne : ∀ M : ℕ, 1 + (-1 : ℂ) ^ M * (t : ℂ) ^ N ≠ 0 := by
    intro M h
    have heq : (-1 : ℂ) ^ M * (t : ℂ) ^ N = -1 := by linear_combination h
    have hnorm := congr_arg norm heq
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hnorm
    have hlt1 : t ^ N < 1 := pow_lt_one₀ ht0.le ht1 (NeZero.ne N)
    linarith
  -- Show `ffEigenvalue N t L ≠ ffEigenvalue N t (L.map (·⁻¹))` for every `S ∈ asymSet`.
  have heig_ne : ∀ S ∈ asymSet,
      let L := (S.sort (· ≤ ·)).map (twistRoot N S.card)
      ffEigenvalue N (t : ℂ) L ≠ ffEigenvalue N (t : ℂ) (L.map (·⁻¹)) := by
    intro S hS
    dsimp only
    set M := S.card
    set L := (S.sort (· ≤ ·)).map (twistRoot N M)
    have hS_mom : L.prod = 1 := (Finset.mem_filter.mp hS).2.1
    have hS_asym : S.image (invIdx M) ≠ S := (Finset.mem_filter.mp hS).2.2
    intro heq
    unfold ffEigenvalue at heq
    have hlen_inv : (L.map (·⁻¹)).length = L.length := List.length_map _
    change (1 + (-1 : ℂ) ^ L.length * (t : ℂ) ^ N) * (L.map fun z => ((t : ℂ) + z) / (1 - (t : ℂ) * z)).prod =
      (1 + (-1 : ℂ) ^ (L.map (·⁻¹)).length * (t : ℂ) ^ N) *
        ((L.map (·⁻¹)).map fun z => ((t : ℂ) + z) / (1 - (t : ℂ) * z)).prod at heq
    rw [hlen_inv] at heq
    have hprod_eq : (L.map fun z => ((t : ℂ) + z) / (1 - (t : ℂ) * z)).prod =
        ((L.map (·⁻¹)).map fun z => ((t : ℂ) + z) / (1 - (t : ℂ) * z)).prod :=
      mul_left_cancel₀ (hpre_ne L.length) heq
    -- Convert list products over `L` to `Finset` products over `S`!
    have hlist_finset : ∀ (f : ℂ → ℂ),
        (L.map f).prod = ∏ k ∈ S, f (twistRoot N M k) := by
      intro f
      simp only [L, List.map_map]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
      rfl
    rw [hlist_finset, List.map_map, hlist_finset] at hprod_eq
    have hmom_prod : ∏ k ∈ S, twistRoot N M k = 1 := by
      have hid := hlist_finset id
      rw [List.map_id] at hid
      exact hid.symm.trans hS_mom
    have hmom_inv : ∏ k ∈ S, (twistRoot N M k)⁻¹ = 1 := by
      rw [Finset.prod_inv_distrib, hmom_prod, inv_one]
    -- Clear denominators using `1 - t * z ≠ 0` and `1 - t * z⁻¹ ≠ 0`.
    have hd1 : (∏ k ∈ S, (1 - (t : ℂ) * twistRoot N M k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k _ => hdenom M k)
    have hd2 : (∏ k ∈ S, (1 - (t : ℂ) * (twistRoot N M k)⁻¹)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k _ => by
        rw [← twistRoot_invIdx M k]; exact hdenom M (invIdx M k))
    simp only [Function.comp_apply, Finset.prod_div_distrib] at hprod_eq
    have hcross :
        (∏ k ∈ S, ((t : ℂ) + twistRoot N M k)) * (∏ k ∈ S, (1 - (t : ℂ) * (twistRoot N M k)⁻¹)) =
        (∏ k ∈ S, ((t : ℂ) + (twistRoot N M k)⁻¹)) * (∏ k ∈ S, (1 - (t : ℂ) * twistRoot N M k)) :=
      (div_eq_div_iff hd1 hd2).mp hprod_eq
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hcross
    have hfac1 : ∀ k ∈ S, ((t : ℂ) + twistRoot N M k) * (1 - (t : ℂ) * (twistRoot N M k)⁻¹) =
        -(twistRoot N M k)⁻¹ * ((t : ℂ) ^ 2 - (twistRoot N M k) ^ 2) := by
      intro k _; have hz := twistRoot_ne_zero M k; field_simp [hz]; ring
    have hfac2 : ∀ k ∈ S, ((t : ℂ) + (twistRoot N M k)⁻¹) * (1 - (t : ℂ) * twistRoot N M k) =
        -(twistRoot N M k) * ((t : ℂ) ^ 2 - ((twistRoot N M k)⁻¹) ^ 2) := by
      intro k _; have hz := twistRoot_ne_zero M k; field_simp [hz]; ring
    have hL1 : ∏ k ∈ S, (((t : ℂ) + twistRoot N M k) * (1 - (t : ℂ) * (twistRoot N M k)⁻¹)) =
        (-1 : ℂ) ^ S.card * (∏ k ∈ S, (twistRoot N M k)⁻¹) *
          ∏ k ∈ S, ((t : ℂ) ^ 2 - (twistRoot N M k) ^ 2) := by
      rw [Finset.prod_congr rfl hfac1]
      simp_rw [neg_mul]
      rw [Finset.prod_neg, Finset.prod_mul_distrib]
      ring
    have hR1 : ∏ k ∈ S, (((t : ℂ) + (twistRoot N M k)⁻¹) * (1 - (t : ℂ) * twistRoot N M k)) =
        (-1 : ℂ) ^ S.card * (∏ k ∈ S, twistRoot N M k) *
          ∏ k ∈ S, ((t : ℂ) ^ 2 - ((twistRoot N M k)⁻¹) ^ 2) := by
      rw [Finset.prod_congr rfl hfac2]
      simp_rw [neg_mul]
      rw [Finset.prod_neg, Finset.prod_mul_distrib]
      ring
    rw [hL1, hR1, hmom_inv, hmom_prod, mul_one] at hcross
    have hpoly_eq : ∏ k ∈ S, ((t : ℂ) ^ 2 - (twistRoot N M k) ^ 2) =
        ∏ k ∈ S, ((t : ℂ) ^ 2 - ((twistRoot N M k)⁻¹) ^ 2) :=
      mul_left_cancel₀ (pow_ne_zero S.card (by norm_num : (-1 : ℂ) ≠ 0)) hcross
    have heval0 : (polyDiff S).eval ((t ^ 2 : ℝ) : ℂ) = 0 := by
      simp only [polyDiff, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X,
        Polynomial.eval_C, Complex.ofReal_pow]
      exact sub_eq_zero.mpr hpoly_eq
    have hmem_root : ((t ^ 2 : ℝ) : ℂ) ∈ (polyDiff S).roots :=
      (Polynomial.mem_roots (asymmetric_root_poly_ne_zero hN S hS_asym)).mpr heval0
    exact ht_not_bad (Finset.mem_biUnion.mpr ⟨S, hS, Multiset.mem_toFinset.mpr hmem_root⟩)
  -- Finally prove injectivity on `VMinus ℂ N s` via expansion in the orthogonal Slater basis!
  refine ⟨t, ht0, ht1, fun s v hv hAv => ?_⟩
  rcases hv with ⟨hvT, hvS, hvP⟩
  rw [expand_in_slaterFinset v]
  apply Finset.sum_eq_zero
  intro S _
  set M := S.card
  set L := (S.sort (· ≤ ·)).map (twistRoot N M)
  have hLlen : L.length = M := by simp [L, M, Finset.length_sort]
  have hroot : ∀ z ∈ L, z ^ N = twistSign L.length := by
    intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
    rw [hLlen]; exact twistRoot_pow_N M k
  have hne : ∀ z ∈ L, z ≠ 0 := by
    intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
    exact twistRoot_ne_zero M k
  -- Helper: show `spinInner (slaterFinset S) v = 0` in all cases!
  suffices hcoef : spinInner (slaterFinset S) v = 0 by
    rw [hcoef, mul_zero, zero_smul]
  -- Case 1: nonzero momentum `L.prod ≠ 1`.
  by_cases hmom : L.prod = 1
  · -- Case 2: symmetric subset `S.image (invIdx M) = S`.
    by_cases hsym : S.image (invIdx M) = S
    · have hPs : reflectionMatrix ℂ N *ᵥ slaterFinset S = slaterFinset S :=
        reflection_slaterFinset_symmetric hN S hsym hmom
      have hneg : spinInner (slaterFinset S) v = -spinInner (slaterFinset S) v := by
        calc spinInner (slaterFinset S) v
            = spinInner (reflectionMatrix ℂ N *ᵥ slaterFinset S) v := by rw [hPs]
          _ = spinInner (slaterFinset S) (reflectionMatrix ℂ N *ᵥ v) := by
              rw [reflectionMatrix, spinInner_permMatrix_left]
              congr 1
          _ = spinInner (slaterFinset S) (-v) := by rw [hvP]
          _ = -spinInner (slaterFinset S) v := by
              simpa using spinInner_smul_right (-1 : ℂ) (slaterFinset S) v
      have h2 : (2 : ℂ) * spinInner (slaterFinset S) v = 0 := by linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · -- Case 3: asymmetric zero-momentum subset (`S ∈ asymSet`)!
      -- Apply `A_N` to `v = ∑ c_T • slaterFinset T`, or test `spinInner (slaterFinset S) (A_N v) = 0`!
      -- Even simpler: every `T` in the expansion of `v` with nonzero coefficient has zero momentum!
      have hzero_nonmom : ∀ T : Finset (Fin N),
          ((T.sort (· ≤ ·)).map (twistRoot N T.card)).prod ≠ 1 →
          spinInner (slaterFinset T) v = 0 := by
        intro T hTmom
        set LT := (T.sort (· ≤ ·)).map (twistRoot N T.card)
        have hTlen : LT.length = T.card := by simp [LT, Finset.length_sort]
        have hTroot : ∀ z ∈ LT, z ^ N = twistSign LT.length := by
          intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
          rw [hTlen]; exact twistRoot_pow_N T.card k
        have hTne : ∀ z ∈ LT, z ≠ 0 := by
          intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
          exact twistRoot_ne_zero T.card k
        have hT_slater : translationMatrix ℂ N *ᵥ slaterFinset T =
            (LT.map (·⁻¹)).prod • slaterFinset T :=
          translation_slater LT hTroot hTne
        have hTv_inv : (permMatrix ℂ (shiftPerm 1).symm) *ᵥ v = v := by
          have h1 := congr_arg (permMatrix ℂ (shiftPerm 1).symm *ᵥ ·) hvT
          rw [translationMatrix, Matrix.mulVec_mulVec, permMatrix_mul] at h1
          have hinv : (shiftPerm 1).symm * shiftPerm 1 = (1 : Equiv.Perm (Config N)) :=
            inv_mul_cancel (shiftPerm 1)
          rw [hinv, permMatrix_one, Matrix.one_mulVec] at h1
          exact h1.symm
        have hinner_eq : star (LT.map (·⁻¹)).prod * spinInner (slaterFinset T) v =
            spinInner (slaterFinset T) v := by
          have hsmul_l : ∀ (c : ℂ) (u w : Config N → ℂ),
              spinInner (c • u) w = star c * spinInner u w := by
            intro c u w; unfold spinInner; simp only [Pi.smul_apply, smul_eq_mul, star_mul',
              Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
          calc star (LT.map (·⁻¹)).prod * spinInner (slaterFinset T) v
              = spinInner ((LT.map (·⁻¹)).prod • slaterFinset T) v := (hsmul_l _ _ _).symm
            _ = spinInner (translationMatrix ℂ N *ᵥ slaterFinset T) v := by rw [hT_slater]
            _ = spinInner (slaterFinset T) ((permMatrix ℂ (shiftPerm 1).symm) *ᵥ v) :=
                spinInner_permMatrix_left (shiftPerm 1) _ _
            _ = spinInner (slaterFinset T) v := by rw [hTv_inv]
        have hstar : star (LT.map (·⁻¹)).prod = LT.prod := by
          have hgen_star : ∀ (K : List (Fin N)),
              star ((K.map (twistRoot N T.card)).map (·⁻¹)).prod = (K.map (twistRoot N T.card)).prod := by
            intro K
            induction K with
            | nil => simp
            | cons k ks ih =>
              simp only [List.map_cons, List.prod_cons, star_mul', ih, ← twistRoot_star, star_star]
          exact hgen_star (T.sort (· ≤ ·))
        rw [hstar] at hinner_eq
        have hsub : (LT.prod - 1) * spinInner (slaterFinset T) v = 0 := by linear_combination hinner_eq
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hTmom)
      -- Now apply `A_N` to the zero-momentum expansion of `v`!
      have hv_exp : v = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) =>
            ((T.sort (· ≤ ·)).map (twistRoot N T.card)).prod = 1),
          (((N : ℂ) ^ T.card)⁻¹ * spinInner (slaterFinset T) v) • slaterFinset T := by
        conv_lhs => rw [expand_in_slaterFinset v]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun T : Finset (Fin N) => ((T.sort (· ≤ ·)).map (twistRoot N T.card)).prod = 1)]
        have hz : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) =>
              ¬ ((T.sort (· ≤ ·)).map (twistRoot N T.card)).prod = 1),
            (((N : ℂ) ^ T.card)⁻¹ * spinInner (slaterFinset T) v) • slaterFinset T = 0 := by
          apply Finset.sum_eq_zero; intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rw [hzero_nonmom T hT, mul_zero, zero_smul]
        rw [hz, add_zero]
      have hAv_exp :
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) =>
              ((T.sort (· ≤ ·)).map (twistRoot N T.card)).prod = 1),
            ((((N : ℂ) ^ T.card)⁻¹ * spinInner (slaterFinset T) v) *
              (ffEigenvalue N (t : ℂ) ((T.sort (· ≤ ·)).map (twistRoot N T.card)) -
               ffEigenvalue N (t : ℂ) (((T.sort (· ≤ ·)).map (twistRoot N T.card)).map (·⁻¹)))) •
              slaterFinset T = 0 := by
        rw [← hAv]
        conv_rhs => rw [hv_exp]
        rw [Matrix.mulVec_sum]
        apply Finset.sum_congr rfl
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rw [Matrix.mulVec_smul, parityOddTransfer_slaterFinset hff T hT (hdenom T.card), smul_smul]
      have h0 : spinInner (slaterFinset S)
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) =>
              ((T.sort (· ≤ ·)).map (twistRoot N T.card)).prod = 1),
            ((((N : ℂ) ^ T.card)⁻¹ * spinInner (slaterFinset T) v) *
              (ffEigenvalue N (t : ℂ) ((T.sort (· ≤ ·)).map (twistRoot N T.card)) -
               ffEigenvalue N (t : ℂ) (((T.sort (· ≤ ·)).map (twistRoot N T.card)).map (·⁻¹)))) •
              slaterFinset T) = 0 := by
        rw [hAv_exp]; simp [spinInner]
      rw [spinInner_sum_right] at h0
      have hS_mem : S ∈ Finset.univ.filter (fun T : Finset (Fin N) =>
          ((T.sort (· ≤ ·)).map (twistRoot N T.card)).prod = 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmom
      rw [Finset.sum_eq_single S] at h0
      · rw [spinInner_smul_right, spinInner_slaterFinset, ite_eq_left rfl] at h0
        have hN0 : (N : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
        have hS_asym_mem : S ∈ asymSet := by
          simp only [asymSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hmom, hsym⟩
        have hdiff_ne : ffEigenvalue N (t : ℂ) L - ffEigenvalue N (t : ℂ) (L.map (·⁻¹)) ≠ 0 :=
          sub_ne_zero.mpr (heig_ne S hS_asym_mem)
        have hsimp : (((N : ℂ) ^ S.card)⁻¹ * spinInner (slaterFinset S) v *
            (ffEigenvalue N (t : ℂ) L - ffEigenvalue N (t : ℂ) (L.map (·⁻¹)))) *
            (N : ℂ) ^ S.card =
            spinInner (slaterFinset S) v *
              (ffEigenvalue N (t : ℂ) L - ffEigenvalue N (t : ℂ) (L.map (·⁻¹))) := by
          field_simp [hN0]
        rw [hsimp] at h0
        exact (mul_eq_zero.mp h0).resolve_right hdiff_ne
      · intro T _ hTS
        rw [spinInner_smul_right, spinInner_slaterFinset, ite_eq_right hTS.symm, mul_zero]
      · intro h; exact absurd hS_mem h
  · -- Case 1: nonzero momentum `L.prod ≠ 1`.
    have hT_slater : translationMatrix ℂ N *ᵥ slaterFinset S =
        (L.map (·⁻¹)).prod • slaterFinset S :=
      translation_slater L hroot hne
    have hTv_inv : (permMatrix ℂ (shiftPerm 1).symm) *ᵥ v = v := by
      have h1 := congr_arg (permMatrix ℂ (shiftPerm 1).symm *ᵥ ·) hvT
      rw [translationMatrix, Matrix.mulVec_mulVec, permMatrix_mul] at h1
      have hinv : (shiftPerm 1).symm * shiftPerm 1 = (1 : Equiv.Perm (Config N)) :=
        inv_mul_cancel (shiftPerm 1)
      rw [hinv, permMatrix_one, Matrix.one_mulVec] at h1
      exact h1.symm
    have hinner_eq : star (L.map (·⁻¹)).prod * spinInner (slaterFinset S) v =
        spinInner (slaterFinset S) v := by
      have hsmul_l : ∀ (c : ℂ) (u w : Config N → ℂ),
          spinInner (c • u) w = star c * spinInner u w := by
        intro c u w; unfold spinInner; simp only [Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
      calc star (L.map (·⁻¹)).prod * spinInner (slaterFinset S) v
          = spinInner ((L.map (·⁻¹)).prod • slaterFinset S) v := (hsmul_l _ _ _).symm
        _ = spinInner (translationMatrix ℂ N *ᵥ slaterFinset S) v := by rw [hT_slater]
        _ = spinInner (slaterFinset S) ((permMatrix ℂ (shiftPerm 1).symm) *ᵥ v) :=
            spinInner_permMatrix_left (shiftPerm 1) _ _
        _ = spinInner (slaterFinset S) v := by rw [hTv_inv]
    have hstar : star (L.map (·⁻¹)).prod = L.prod := by
      have hgen_star : ∀ (K : List (Fin N)),
          star ((K.map (twistRoot N M)).map (·⁻¹)).prod = (K.map (twistRoot N M)).prod := by
        intro K
        induction K with
        | nil => simp
        | cons k ks ih =>
          simp only [List.map_cons, List.prod_cons, star_mul', ih, ← twistRoot_star, star_star]
      exact hgen_star (S.sort (· ≤ ·))
    rw [hstar] at hinner_eq
    have hsub : (L.prod - 1) * spinInner (slaterFinset S) v = 0 := by linear_combination hinner_eq
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hmom)

/-- Matrix form of Lemma 4: for every odd $N \ge 1$ and both $s$, there exists $t^* \in (0, 1)$
such that the restricted intertwiner matrix $X(1, t^*, \sqrt{1 + (t^*)^2}, 0) \in
\mathbb{C}^{m \times r}$ has injective `mulVecLin`. -/
theorem exists_freeFermion_restrict_injective (N : ℕ) [NeZero N] (hN : Odd N) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ s : Bool,
        Function.Injective
          (restrictMinusToPlusMat s
            (parityOddTransfer N (1 : ℂ) (t : ℂ) (Real.sqrt (1 + t ^ 2) : ℂ) 0)).mulVecLin := by
  obtain ⟨t, ht0, ht1, hinj⟩ := exists_freeFermion_point_injective N hN
  refine ⟨t, ht0, ht1, fun s => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro c hc
  set A := parityOddTransfer N (1 : ℂ) (t : ℂ) (Real.sqrt (1 + t ^ 2) : ℂ) 0
  have hv_mem : basisMinusMat ℂ N s *ᵥ c ∈ VMinus ℂ N s := basisMinus_mulVec_mem ℂ N s c
  have hAv : A *ᵥ (basisMinusMat ℂ N s *ᵥ c) = 0 := by
    rw [Matrix.mulVec_mulVec, ← basisPlus_mul_restrictMinusToPlus (parityOddTransfer_mapsTo_VPlus N s _ _ _ _),
      ← Matrix.mulVec_mulVec]
    change basisPlusMat ℂ N s *ᵥ ((restrictMinusToPlusMat s A).mulVecLin c) = 0
    rw [hc, Matrix.mulVec_zero]
  have hv0 : basisMinusMat ℂ N s *ᵥ c = 0 := hinj s _ hv_mem hAv
  have h1 := congr_arg (projMinusMat ℂ N s *ᵥ ·) hv0
  rw [Matrix.mulVec_mulVec, projMinus_mul_basisMinus, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

end

end HagendorfFendley
