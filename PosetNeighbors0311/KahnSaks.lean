module

public import Mathlib.MeasureTheory.Measure.Continuity
public import PosetNeighbors0311.Defs
public import PosetNeighbors0311.AlexandrovFenchel
public import PosetNeighbors0311.AlexandrovFenchelMain

@[expose] public section

/-!
# Kahn-Saks Positive-Distance Log-Concavity and Support Connectivity

Proves the two geometric inputs used in Section 3:
1. `lem_kahn_saks_logconcave`: for any finite poset `P`, distinct `x, y : P`, and `j ≥ 2`,
   `b_j^2 ≥ b_{j-1} * b_{j+1}` where `b_k = Pr(rank f y = rank f x + k)`.
2. `lem_kahn_saks_no_internal_zeros`: the support `{j ≥ 1 | b_j > 0}` has no internal zeros.

Derived completely from scratch from `AlexandrovFenchelMain` via general-position H-polytope
perturbation, normal-fan refinement for `K_0, K_1`, threshold decomposition of order-polytope
slices `K_t = (1 - t) K_0 + t K_1`, shear/permutation cell volume computation, and adjacent-swap
walks preserving `rank f x < rank f y`.
-/

namespace PosetNeighbors0311
namespace KahnSaks

open scoped BigOperators Pointwise ENNReal Matrix
open MeasureTheory Filter Topology AlexandrovFenchel

/-! ## Section 1: Polynomial Coefficient Identification and Simplex Volumes -/

private lemma vdot_neg_right {d : ℕ} (x y : Fin d → ℝ) : vdot x (-y) = -vdot x y := by
  simp [vdot, Finset.sum_neg_distrib]

private lemma vdot_neg_left {d : ℕ} (x y : Fin d → ℝ) : vdot (-x) y = -vdot x y := by
  rw [vdot_comm, vdot_neg_right, vdot_comm]

private lemma continuous_finset_sum_aux {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_ks {ι α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma strictMono_fin_id {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    ∀ i : Fin k, g i = i := by
  have hge : ∀ m : ℕ, ∀ i : Fin k, i.val = m → m ≤ (g i).val := by
    intro m
    induction m with
    | zero => intro _ _; exact Nat.zero_le _
    | succ m ih =>
      intro i hi
      let i' : Fin k := ⟨m, by omega⟩
      have h1 : m ≤ (g i').val := ih i' rfl
      have hlt : g i' < g i := hg (by rw [Fin.lt_def]; dsimp [i']; omega)
      rw [Fin.lt_def] at hlt
      omega
  have hle : ∀ i : Fin k, i.val ≤ (g i).val := fun i => hge i.val i rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg.injective, rfl⟩
  have hsum : ∑ i : Fin k, (g i).val = ∑ i : Fin k, i.val :=
    Fintype.sum_equiv (Equiv.ofBijective g hbij) _ _ (fun _ => rfl)
  have hdiff : ∑ i : Fin k, ((g i).val - i.val) = 0 := by
    have := Finset.sum_tsub_distrib (Finset.univ : Finset (Fin k))
      (f := fun i => (g i).val) (g := fun i => i.val) (fun i _ => hle i)
    omega
  intro i
  have hi0 := (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
  exact Fin.ext (by have := hle i; omega)

/-- If two polynomials of degree `< n` agree on all strictly positive reals,
then all their coefficients are equal. -/
lemma poly_coeff_eq_of_eq_on_pos :
    ∀ {n : ℕ} {a b : Fin n → ℝ},
      (∀ u : ℝ, 0 < u → ∑ i : Fin n, a i * u ^ i.val = ∑ i : Fin n, b i * u ^ i.val) →
      ∀ i : Fin n, a i = b i := by
  intro n
  induction n with
  | zero => intro _ _ _ i; exact i.elim0
  | succ k ih =>
    intro a b heq
    have hlim : ∀ c : Fin (k + 1) → ℝ,
        Tendsto (fun u : ℝ => ∑ i : Fin (k + 1), c i * u ^ i.val) (𝓝[>] 0) (𝓝 (c 0)) := by
      intro c
      have hcont : Continuous (fun u : ℝ => ∑ i : Fin (k + 1), c i * u ^ i.val) :=
        continuous_finset_sum_aux _ _ fun i _ => continuous_const.mul (continuous_pow i.val)
      have hval : (∑ i : Fin (k + 1), c i * (0 : ℝ) ^ i.val) = c 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, zero_pow (Nat.succ_ne_zero _),
          mul_zero, Finset.sum_const_zero, add_zero]
      rw [← hval]
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : a 0 = b 0 := by
      have ha := hlim a
      have hb := (hlim b).congr' (eventually_nhdsWithin_of_forall fun u hu => (heq u hu).symm)
      exact tendsto_nhds_unique ha hb
    have htail : ∀ u : ℝ, 0 < u →
        ∑ i : Fin k, a i.succ * u ^ i.val = ∑ i : Fin k, b i.succ * u ^ i.val := by
      intro u hu
      have h1 := heq u hu
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
      simp only [Fin.val_zero, pow_zero, mul_one, h0] at h1
      have h2 : ∑ i : Fin k, a i.succ * u ^ (i.succ).val =
          ∑ i : Fin k, b i.succ * u ^ (i.succ).val := by linarith
      have hmul : ∀ c : Fin (k + 1) → ℝ,
          ∑ i : Fin k, c i.succ * u ^ (i.succ).val =
            u * ∑ i : Fin k, c i.succ * u ^ i.val := fun c => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, pow_succ]
        ring
      rw [hmul a, hmul b] at h2
      exact mul_left_cancel₀ hu.ne' h2
    intro i
    refine Fin.cases h0 (fun j => ih htail j) i

/-- A proper affine hyperplane `{z | vdot w z = c}` with `w ≠ 0` has Lebesgue measure zero. -/
lemma volume_hyperplane_eq_zero {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) (c : ℝ) :
    volume {z : Fin d → ℝ | vdot w z = c} = 0 := by
  -- Pick a coordinate `r₀` where `w r₀ ≠ 0`.
  have hex : ∃ r₀ : Fin d, w r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  obtain ⟨r₀, hr₀⟩ := hex
  -- Rewrite the hyperplane as a graph over the other coordinates.
  cases d with
  | zero => exact r₀.elim0
  | succ m =>
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 r₀
    let S : Set (Fin (m + 1) → ℝ) := {z | vdot w z = c}
    let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) e
    have hvol : volume S = volume (ePi ⁻¹' S) :=
      ((volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) e).measure_preimage_equiv S).symm
    rw [hvol]
    -- Split `Fin (m + 1) → ℝ` into `ℝ × (Fin m → ℝ)` via `MeasurableEquiv.piFinSuccAbove 0`.
    let sp := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hsp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hvol2 : volume (ePi ⁻¹' S) = volume (sp.symm ⁻¹' (ePi ⁻¹' S)) :=
      (hsp.symm.measure_preimage_equiv (ePi ⁻¹' S)).symm
    rw [hvol2]
    have hePi_app : ∀ (z : Fin (m + 1) → ℝ) (j : Fin (m + 1)), ePi z (e j) = z j := fun z j => by
      simp [ePi, MeasurableEquiv.coe_piCongrLeft]
    have hsub : sp.symm ⁻¹' (ePi ⁻¹' S) ⊆
        {p : ℝ × (Fin m → ℝ) |
          p.1 = (c - ∑ k : Fin m, w (e k.succ) * p.2 k) / w r₀} := by
      intro p hp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, vdot] at hp ⊢
      have hsum : ∑ i : Fin (m + 1), w i * (ePi (sp.symm p)) i =
          ∑ j : Fin (m + 1), w (e j) * (sp.symm p) j := by
        refine (Fintype.sum_equiv e (fun j => w (e j) * (sp.symm p) j)
          (fun i => w i * (ePi (sp.symm p)) i) (fun j => ?_)).symm
        rw [hePi_app]
      rw [hsum, Fin.sum_univ_succ] at hp
      have he0 : e 0 = r₀ := Equiv.swap_apply_left 0 r₀
      have hsp0 : (sp.symm p) 0 = p.1 := by simp [sp]
      have hsps : ∀ k : Fin m, (sp.symm p) k.succ = p.2 k := fun k => by simp [sp]
      simp only [he0, hsp0, hsps] at hp
      have : w r₀ * p.1 = c - ∑ k : Fin m, w (e k.succ) * p.2 k := by linarith
      rw [← this, mul_div_cancel_left₀ _ hr₀]
    refine measure_mono_null hsub ?_
    -- Measurability of the graph and Fubini: each fiber over `p.2` is a singleton `{g p.2}`.
    let g : (Fin m → ℝ) → ℝ := fun y => (c - ∑ k : Fin m, w (e k.succ) * y k) / w r₀
    have hset_meas : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = g p.2} :=
      isClosed_eq continuous_fst
        (((continuous_const.sub (continuous_finset_sum_aux _ _ fun k _ =>
          continuous_const.mul (continuous_apply k))).div_const _).comp continuous_snd)
        |>.measurableSet
    change (volume.prod volume) {p : ℝ × (Fin m → ℝ) | p.1 = g p.2} = 0
    rw [Measure.prod_apply_symm hset_meas]
    have hfiber : ∀ y : Fin m → ℝ,
        volume ((fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = g p.2}) = 0 := fun y => by
      have heq : ((fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = g p.2}) = {g y} := by
        ext x; simp
      rw [heq, Real.volume_singleton]
    simp only [hfiber, lintegral_zero]

/-- The open standard simplex `{x : Fin k → ℝ | (∀ i, 0 < x i ∧ x i < L) ∧ StrictMono x}`. -/
def openSimplex (k : ℕ) (L : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 < x i ∧ x i < L) ∧ StrictMono x}

lemma measurableSet_openSimplex (k : ℕ) (L : ℝ) : MeasurableSet (openSimplex k L) := by
  have heq : openSimplex k L =
      (⋂ i : Fin k, {x : Fin k → ℝ | 0 < x i} ∩ {x | x i < L}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, if i < j then {x : Fin k → ℝ | x i < x j} else Set.univ) := by
    ext x
    simp only [openSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, StrictMono]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j => ?_⟩
      split_ifs with h
      · exact h2 h
      · trivial
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j hij => ?_⟩
      have := h2 i j
      simpa [hij] using this
  rw [heq]
  refine (MeasurableSet.iInter fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).measurableSet.inter
    (isOpen_lt (continuous_apply i) continuous_const).measurableSet).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  split_ifs
  · exact (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  · exact MeasurableSet.univ

/-- The Lebesgue measure of the open simplex of side `L > 0` in `ℝ^k` is `L^k / k!`. -/
lemma volume_openSimplex (k : ℕ) {L : ℝ} (hL : 0 < L) :
    volume (openSimplex k L) = ENNReal.ofReal (L ^ k / (Nat.factorial k : ℝ)) := by
  let cube : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Ioo 0 L
  have hcube_vol : volume cube = ENNReal.ofReal (L ^ k) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hL.le]
  let permSet (σ : Equiv.Perm (Fin k)) : Set (Fin k → ℝ) :=
    {x | x ∈ cube ∧ StrictMono (x ∘ σ)}
  have hperm_pre : ∀ σ : Equiv.Perm (Fin k),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ.symm) ⁻¹' openSimplex k L = permSet σ := by
    intro σ
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ.symm
    have he_app : ∀ x : Fin k → ℝ, e x = x ∘ σ := fun x => by
      funext i
      change Equiv.piCongrLeft (fun _ : Fin k => ℝ) σ.symm x i = x (σ i)
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin k => ℝ) σ.symm x (σ i)
      simpa using h
    ext x
    change e x ∈ openSimplex k L ↔ x ∈ permSet σ
    rw [he_app x]
    simp only [openSimplex, permSet, cube, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo,
      Function.comp_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by simpa using h1 (σ.symm i), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => h1 (σ i), h2⟩
  have hperm_vol : ∀ σ : Equiv.Perm (Fin k), volume (permSet σ) = volume (openSimplex k L) := by
    intro σ
    rw [← hperm_pre σ]
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) σ.symm).measure_preimage_equiv
      (openSimplex k L)
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin k))) permSet := by
    intro σ₁ _ σ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : ∀ i j : Fin k, x (σ₁ i) < x (σ₁ j) ↔ i < j := fun i j => hx₁.2.lt_iff_lt
    have h2 : ∀ i j : Fin k, x (σ₂ i) < x (σ₂ j) ↔ i < j := fun i j => hx₂.2.lt_iff_lt
    have hmono : StrictMono (σ₂.symm ∘ σ₁) := fun i j hij => by
      have hlt : x (σ₁ i) < x (σ₁ j) := (h1 i j).mpr hij
      have hlt' : x (σ₂ (σ₂.symm (σ₁ i))) < x (σ₂ (σ₂.symm (σ₁ j))) := by simpa using hlt
      exact (h2 _ _).mp hlt'
    have hid := strictMono_fin_id hmono
    apply hne
    ext i
    have hEq := congr_arg σ₂ (hid i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hEq
    exact congr_arg Fin.val hEq
  have hmeas : ∀ σ : Equiv.Perm (Fin k), MeasurableSet (permSet σ) := by
    intro σ
    rw [← hperm_pre σ]
    exact (measurableSet_openSimplex k L).preimage
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ.symm).measurable
  -- The union of all `permSet σ` equals `cube` minus the finite union of diagonals `x i = x j`.
  let diag : Set (Fin k → ℝ) :=
    ⋃ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2),
      {x : Fin k → ℝ | x p.1 = x p.2}
  have hdiag_null : volume diag = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let w : Fin k → ℝ := Pi.single p.1 1 - Pi.single p.2 1
    have hw : w ≠ 0 := by
      intro h0
      have := congr_fun h0 p.1
      simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    have heq : {x : Fin k → ℝ | x p.1 = x p.2} = {x : Fin k → ℝ | vdot w x = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, vdot, w, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin k, (Pi.single p.1 (1 : ℝ) : Fin k → ℝ) i * x i = x p.1 := by
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ i : Fin k, (Pi.single p.2 (1 : ℝ) : Fin k → ℝ) i * x i = x p.2 := by
        rw [Finset.sum_eq_single p.2]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2, sub_eq_zero]
    rw [heq]
    exact volume_hyperplane_eq_zero hw 0
  have hunion_sub : (⋃ σ : Equiv.Perm (Fin k), permSet σ) ⊆ cube :=
    Set.iUnion_subset fun _ _ hx => hx.1
  have hcube_sub : cube ⊆ (⋃ σ : Equiv.Perm (Fin k), permSet σ) ∪ diag := by
    intro x hx
    by_cases hinj : Function.Injective x
    · left
      rw [Set.mem_iUnion]
      -- Sort `Fin k` by `x`.
      let σ : Equiv.Perm (Fin k) := Tuple.sort x
      refine ⟨σ, hx, ?_⟩
      have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
      intro i j hij
      exact lt_of_le_of_ne (hmono hij.le) fun heq =>
        hij.ne (σ.injective (hinj heq))
    · right
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩) hij
  have hvol_union : volume (⋃ σ : Equiv.Perm (Fin k), permSet σ) = volume cube := by
    apply le_antisymm (measure_mono hunion_sub)
    calc volume cube
        ≤ volume ((⋃ σ : Equiv.Perm (Fin k), permSet σ) ∪ diag) := measure_mono hcube_sub
      _ ≤ volume (⋃ σ : Equiv.Perm (Fin k), permSet σ) + volume diag := measure_union_le _ _
      _ = volume (⋃ σ : Equiv.Perm (Fin k), permSet σ) := by rw [hdiag_null, add_zero]
  have hvol_sum : volume (⋃ σ : Equiv.Perm (Fin k), permSet σ) =
      (Nat.factorial k : ℝ≥0∞) * volume (openSimplex k L) := by
    rw [measure_iUnion (fun σ₁ σ₂ hne => hdisj (Set.mem_univ σ₁) (Set.mem_univ σ₂) hne) hmeas]
    simp only [hperm_vol, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hvol_sum, hcube_vol] at hvol_union
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac_ne0 : (Nat.factorial k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_top : (Nat.factorial k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have heq_mul : (Nat.factorial k : ℝ≥0∞) * volume (openSimplex k L) =
      (Nat.factorial k : ℝ≥0∞) * ENNReal.ofReal (L ^ k / (Nat.factorial k : ℝ)) := by
    rw [hvol_union, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hfac_pos.le,
      mul_div_cancel₀ _ hfac_pos.ne']
  exact (ENNReal.mul_right_inj hfac_ne0 hfac_top).mp heq_mul

/-! ## Section 2: General-Position Perturbation and Normal-Fan Refinement -/

/-- A vector not in the linear span of a finite family admits a nonzero orthogonal direction. -/
lemma exists_orth_of_ne_top {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : Submodule.span ℝ S ≠ ⊤) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ ∀ w ∈ S, vdot w v = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((WithLp.equiv 2 (Fin d → ℝ)).symm '' S)
  have hWne : W ≠ ⊤ := by
    intro htop
    apply hS
    rw [eq_top_iff]
    intro x _
    have hx : (WithLp.equiv 2 (Fin d → ℝ)).symm x ∈ W := by rw [htop]; trivial
    have himg : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap W =
        Submodule.span ℝ S := by
      rw [Submodule.map_span, Set.image_image]
      congr 1; ext y; simp
    have hmem : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ((WithLp.equiv 2 (Fin d → ℝ)).symm x) ∈
        Submodule.span ℝ S := by
      rw [← himg]
      exact Submodule.mem_map_of_mem hx
    simpa using hmem
  have horth_ne : Wᗮ ≠ ⊥ := by
    intro hbot
    have h1 := Submodule.orthogonal_orthogonal W
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h1
    exact hWne h1.symm
  obtain ⟨vE, hvE_mem, hvE_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  refine ⟨WithLp.equiv 2 (Fin d → ℝ) vE, ?_, ?_⟩
  · intro h0
    apply hvE_ne
    exact (WithLp.equiv 2 (Fin d → ℝ)).injective (by simpa using h0)
  · intro w hw
    have hwW : (WithLp.equiv 2 (Fin d → ℝ)).symm w ∈ W :=
      Submodule.subset_span ⟨w, hw, rfl⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal hwW hvE_mem
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Any finite spanning set of `ℝ^d` contains a `d`-element linearly independent subset. -/
lemma exists_basis_subset {d M : ℕ} (u : Fin M → (Fin d → ℝ)) (I : Finset (Fin M))
    (hspan : Submodule.span ℝ ((u : Fin M → (Fin d → ℝ)) '' (I : Set (Fin M))) = ⊤) :
    ∃ v : Finset (Fin M), v ⊆ I ∧ v.card = d ∧ LinearIndependent ℝ (fun i : v => u i.1) := by
  classical
  have hspan_range : Submodule.span ℝ (Set.range (fun i : I => u i.1)) = ⊤ := by
    convert hspan using 2
    ext x; simp
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range (fun i : I => u i.1))
  -- Map each vector in `s` back to an index in `I`.
  have hpick : ∀ x : s, ∃ i : I, u i.1 = x.1 := fun x => hs_sub x.2
  let pick : s → I := fun x => Classical.choose (hpick x)
  have hpick_eq : ∀ x : s, u (pick x).1 = x.1 := fun x => Classical.choose_spec (hpick x)
  have hpick_inj : Function.Injective pick := fun x y hxy => Subtype.ext <| by
    rw [← hpick_eq x, ← hpick_eq y, hxy]
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let v : Finset (Fin M) := Finset.univ.image (fun x : s => (pick x).1)
  have hv_sub : v ⊆ I := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact (pick x).2
  have hv_li : LinearIndependent ℝ (fun i : v => u i.1) := by
    have hmap : ∀ i : v, ∃ x : s, (pick x).1 = i.1 := fun i => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp i.2
      exact ⟨x, hx⟩
    let inv : v → s := fun i => Classical.choose (hmap i)
    have hinv_eq : ∀ i : v, (pick (inv i)).1 = i.1 := fun i => Classical.choose_spec (hmap i)
    have hinv_inj : Function.Injective inv := fun i j hij => Subtype.ext <| by
      rw [← hinv_eq i, ← hinv_eq j, hij]
    have hu_eq : (fun i : v => u i.1) = (fun x : s => x.1) ∘ inv := by
      funext i; dsimp only [Function.comp]; rw [← hinv_eq i, hpick_eq]
    rw [hu_eq]
    exact hs_li.comp inv hinv_inj
  have hv_span : Submodule.span ℝ (Set.range (fun i : v => u i.1)) = ⊤ := by
    rw [← hspan_range]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨i.1, hv_sub i.2⟩, rfl⟩
    · rw [← hs_span, Submodule.span_le]
      intro y hy
      have hmem : (pick ⟨y, hy⟩).1 ∈ v :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
      exact Submodule.subset_span ⟨⟨(pick ⟨y, hy⟩).1, hmem⟩, hpick_eq ⟨y, hy⟩⟩
  let b := Module.Basis.mk hv_li (le_of_eq hv_span.symm)
  have hcard : v.card = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
    exact h1.symm
  exact ⟨v, hv_sub, hcard, hv_li⟩

/-- Picking a real number in an open interval avoiding a finite forbidden set. -/
lemma exists_mem_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (bad : Finset ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ bad := by
  let f : Fin (bad.card + 1) → ℝ := fun r =>
    a + ((r.val + 1 : ℝ) / (bad.card + 2 : ℝ)) * (b - a)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hden : (0 : ℝ) < (bad.card + 2 : ℝ) := by positivity
    dsimp only [f] at heq
    have h1 : ((r₁.val + 1 : ℝ) / (bad.card + 2 : ℝ)) * (b - a) =
        ((r₂.val + 1 : ℝ) / (bad.card + 2 : ℝ)) * (b - a) := by linarith
    have h2 : (r₁.val + 1 : ℝ) / (bad.card + 2 : ℝ) = (r₂.val + 1 : ℝ) / (bad.card + 2 : ℝ) :=
      mul_right_cancel₀ hpos.ne' h1
    have h3 : (r₁.val + 1 : ℝ) = (r₂.val + 1 : ℝ) := by
      have := congr_arg (· * (bad.card + 2 : ℝ)) h2
      simpa [div_mul_cancel₀ _ hden.ne'] using this
    have h4 : (r₁.val : ℝ) = (r₂.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h4)
  let S : Finset ℝ := Finset.univ.image f
  have hScard : S.card = bad.card + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hne : (S \ bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : S ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_sdiff] at hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx.1
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hden : (0 : ℝ) < (bad.card + 2 : ℝ) := by positivity
  have hnum_pos : (0 : ℝ) < (r.val + 1 : ℝ) := by positivity
  have hnum_lt : (r.val + 1 : ℝ) < (bad.card + 2 : ℝ) := by
    have : r.val + 1 < bad.card + 2 := by omega
    exact_mod_cast this
  refine ⟨f r, ?_, ?_, hx.2⟩
  · dsimp only [f]
    have : 0 < ((r.val + 1 : ℝ) / (bad.card + 2 : ℝ)) * (b - a) :=
      mul_pos (div_pos hnum_pos hden) hpos
    linarith
  · dsimp only [f]
    have hfrac : (r.val + 1 : ℝ) / (bad.card + 2 : ℝ) < 1 := (div_lt_one hden).mpr hnum_lt
    nlinarith

/-- Given unit normals `u : Fin M → (Fin (m + 2) → ℝ)` and constants `c : Fin M → ℝ` defining a
bounded full-dimensional H-polytope `Q` equal to `(1/2) • convexHull A + (1/2) • convexHull B`,
there exists a `SimpleSpec (m + 1) N` refining the normal fans of both `convexHull A` and
`convexHull B` (with `0` in the interior of its polytope `S.polytope S.h₀`). -/
theorem exists_simple_refinement {m M : ℕ}
    (u : Fin M → (Fin (m + 2) → ℝ)) (hu : ∀ i, vdot (u i) (u i) = 1)
    (c : Fin M → ℝ)
    (hbound : ∃ R : ℝ, ∀ z : Fin (m + 2) → ℝ,
      (∀ i, vdot (u i) z ≤ c i) → ∀ r, |z r| ≤ R)
    (z₀ : Fin (m + 2) → ℝ) (hz₀ : ∀ i, vdot (u i) z₀ < c i)
    (A B : Finset (Fin (m + 2) → ℝ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hQ_eq : {z : Fin (m + 2) → ℝ | ∀ i, vdot (u i) z ≤ c i} =
      ((1 / 2 : ℝ) • convexHull ℝ (A : Set (Fin (m + 2) → ℝ))) +
      ((1 / 2 : ℝ) • convexHull ℝ (B : Set (Fin (m + 2) → ℝ)))) :
    ∃ (N : ℕ) (S : SimpleSpec (m + 1) N) (s : Fin N → ℝ),
      S.InCone s ∧ (0 : Fin (m + 2) → ℝ) ∈ S.polytope s ∧
      (∀ v ∈ S.V, ∃ a ∈ A, ∀ i ∈ v, ∀ a' ∈ A, vdot (S.u i) a' ≤ vdot (S.u i) a) ∧
      (∀ v ∈ S.V, ∃ b ∈ B, ∀ i ∈ v, ∀ b' ∈ B, vdot (S.u i) b' ≤ vdot (S.u i) b) := by
  classical
  let d := m + 2
  let Q : Set (Fin d → ℝ) := {z | ∀ i : Fin M, vdot (u i) z ≤ c i}
  -- Candidate vertex bases: `d`-element linearly independent subsets of `Fin M`.
  let Bases : Finset (Finset (Fin M)) :=
    Finset.univ.filter fun v => v.card = d ∧ LinearIndependent ℝ (fun i : v => u i.1)
  -- Step 1: Pick `η > 0` preserving strict interior `z₀` and infeasibility of every infeasible `(v, j)`.
  let BadPairs : Finset (Finset (Fin M) × Fin M) :=
    (Bases ×ˢ Finset.univ).filter fun p =>
      ∃ hcard : p.1.card = d, c p.2 < vdot (u p.2) (vertOf u p.1 hcard c)
  have hη_exists : ∃ η : ℝ, 0 < η ∧
      (∀ c' : Fin M → ℝ, (∀ i, |c' i - c i| < η) → ∀ i, vdot (u i) z₀ < c' i) ∧
      (∀ c' : Fin M → ℝ, (∀ i, |c' i - c i| < η) →
        ∀ v ∈ Bases, ∀ (hv : v.card = d), ∀ j : Fin M,
          c j < vdot (u j) (vertOf u v hv c) → c' j < vdot (u j) (vertOf u v hv c')) := by
    let U : Set (Fin M → ℝ) :=
      (⋂ i : Fin M, {c' : Fin M → ℝ | vdot (u i) z₀ < c' i}) ∩
      (⋂ p ∈ BadPairs, {c' : Fin M → ℝ |
        ∃ hcard : p.1.card = d, c' p.2 < vdot (u p.2) (vertOf u p.1 hcard c')})
    have hU_open : IsOpen U := by
      refine (isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_apply i)).inter ?_
      refine isOpen_biInter_finset fun p hp => ?_
      have hcard : p.1.card = d := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1).2.1
      have heq : {c' : Fin M → ℝ |
          ∃ hcard : p.1.card = d, c' p.2 < vdot (u p.2) (vertOf u p.1 hcard c')} =
          {c' : Fin M → ℝ | c' p.2 < vdot (u p.2) (vertOf u p.1 hcard c')} := by
        ext c'; simp [hcard]
      rw [heq]
      exact isOpen_lt (continuous_apply p.2)
        ((continuous_vdot_right (u p.2)).comp (continuous_vertOf u p.1 hcard))
    have hc_mem : c ∈ U := by
      refine ⟨Set.mem_iInter.mpr hz₀, Set.mem_biInter fun p hp => (Finset.mem_filter.mp hp).2⟩
    rw [Metric.isOpen_iff] at hU_open
    obtain ⟨η, hη_pos, hball⟩ := hU_open c hc_mem
    refine ⟨η, hη_pos, ?_, ?_⟩
    · intro c' hc' i
      have hmem : c' ∈ U := hball (by
        rw [Metric.mem_ball, dist_pi_lt_iff hη_pos]
        intro j; simpa [Real.dist_eq] using hc' j)
      exact Set.mem_iInter.mp hmem.1 i
    · intro c' hc' v hv hcard j hlt
      have hp : (v, j) ∈ BadPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ j⟩, ⟨hcard, hlt⟩⟩
      have hmem : c' ∈ U := hball (by
        rw [Metric.mem_ball, dist_pi_lt_iff hη_pos]
        intro k; simpa [Real.dist_eq] using hc' k)
      obtain ⟨_, hlt'⟩ := Set.mem_iInter₂.mp hmem.2 (v, j) hp
      exact hlt'
  obtain ⟨η, hη_pos, hη_int, hη_infeas⟩ := hη_exists
  -- Step 2: General-position linear equations for pairs `(v, j)` with `v ∈ Bases`, `j ∉ v`.
  -- For each `v ∈ Bases` and `j ∉ v`, `vdot (u j) (vertOf u v hv c') - c' j = ∑ k, coeff v j k * c' k`
  -- with `coeff v j j = -1 ≠ 0`.
  let coeff (v : Finset (Fin M)) (hv : v.card = d) (j : Fin M) : Fin M → ℝ :=
    fun k => vdot (u j) (vertOf u v hv (Pi.single k 1)) - (if k = j then 1 else 0)
  have hlin_eval : ∀ (v : Finset (Fin M)) (hv : v.card = d) (j : Fin M) (h : Fin M → ℝ),
      vdot (u j) (vertOf u v hv h) - h j = ∑ k : Fin M, coeff v hv j k * h k := by
    intro v hv j h
    have hh_sum : h = ∑ k : Fin M, h k • (Pi.single k (1 : ℝ) : Fin M → ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hvert_sum : vertOf u v hv h =
        ∑ k : Fin M, h k • vertOf u v hv (Pi.single k 1) := by
      conv_lhs => rw [hh_sum]
      clear hh_sum
      induction (Finset.univ : Finset (Fin M)) using Finset.cons_induction with
      | empty =>
        have h0 : vertOf u v hv 0 = 0 := by
          have := vertOf_smul u v hv 0 (0 : Fin M → ℝ)
          simpa using this
        simpa using h0
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, vertOf_add, vertOf_smul, ih]
    rw [hvert_sum, vdot_sum_right]
    simp only [coeff, sub_mul, Finset.sum_sub_distrib, vdot_smul_right]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    · simp
  have hcoeff_j : ∀ (v : Finset (Fin M)) (hv : v.card = d) (j : Fin M),
      j ∉ v → coeff v hv j j = -1 := by
    intro v hv j hj
    have hvert0 : vertOf u v hv (Pi.single j 1) = 0 := by
      dsimp only [vertOf]
      let ev : Fin d ≃ v := (Fintype.equivFinOfCardEq (by simp [hv])).symm
      have harg : (fun r : Fin d => (Pi.single j (1 : ℝ) : Fin M → ℝ) (ev r).1) = 0 := by
        ext r
        have hne : (ev r).1 ≠ j := fun heq => hj (heq ▸ (ev r).2)
        simp [Pi.single_eq_of_ne hne]
      change (vertexMatrix u v hv)⁻¹ *ᵥ (fun r : Fin d => (Pi.single j (1 : ℝ) : Fin M → ℝ) (ev r).1) = 0
      rw [harg, Matrix.mulVec_zero]
    simp [coeff, hvert0, vdot_zero_right]
  -- Inductively pick `c' : Fin M → ℝ` avoiding every `∑ k, coeff v hv j k * c' k = 0`.
  let AllPairs : Finset (Finset (Fin M) × Fin M) :=
    (Bases ×ˢ Finset.univ).filter fun p => p.2 ∉ p.1
  have hstep : ∀ k : ℕ, k ≤ M →
      ∃ f : Fin M → ℝ, (∀ i : Fin M, i.val < k → |f i - c i| < η) ∧
        (∀ p ∈ AllPairs, ∀ (hv : p.1.card = d),
          (∀ r : Fin M, coeff p.1 hv p.2 r ≠ 0 → r.val < k) →
          ∑ r : Fin M, coeff p.1 hv p.2 r * f r ≠ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨c, fun i hi => absurd hi (Nat.not_lt_zero _), fun p hp hv hlt => ?_⟩
      have hj_not : p.2 ∉ p.1 := (Finset.mem_filter.mp hp).2
      have hcne : coeff p.1 hv p.2 p.2 ≠ 0 := by
        rw [hcoeff_j p.1 hv p.2 hj_not]; norm_num
      exact absurd (hlt p.2 hcne) (Nat.not_lt_zero _)
    | succ k ih =>
      intro hkM
      obtain ⟨f, hf_near, hf_avoid⟩ := ih (Nat.le_of_succ_le hkM)
      let idx : Fin M := ⟨k, hkM⟩
      -- Pairs whose highest nonzero coefficient is at `idx`.
      let activePairs := AllPairs.filter fun p =>
        ∃ hv : p.1.card = d, coeff p.1 hv p.2 idx ≠ 0 ∧
          ∀ r : Fin M, coeff p.1 hv p.2 r ≠ 0 → r.val ≤ k
      let badVal (p : Finset (Fin M) × Fin M) : ℝ :=
        if hp : p.1.card = d then
          -(∑ r ∈ Finset.univ.erase idx, coeff p.1 hp p.2 r * f r) / coeff p.1 hp p.2 idx
        else 0
      let badSet : Finset ℝ := activePairs.image badVal
      obtain ⟨xk, hxk_gt, hxk_lt, hxk_not⟩ :=
        exists_mem_Ioo_notMem_finset (by linarith : c idx - η < c idx + η) badSet
      let f' : Fin M → ℝ := Function.update f idx xk
      refine ⟨f', ?_, ?_⟩
      · intro i hi
        by_cases hik : i = idx
        · subst hik
          simp only [f', Function.update_self, abs_lt]
          constructor <;> linarith
        · have hilt : i.val < k := by
            have : i.val ≠ k := fun h => hik (Fin.ext h)
            omega
          simp only [f', Function.update_of_ne hik]
          exact hf_near i hilt
      · intro p hp hv hlt
        by_cases hck : coeff p.1 hv p.2 idx = 0
        · -- `idx` has coefficient 0, so every nonzero coeff has `r.val < k`.
          have hlt' : ∀ r : Fin M, coeff p.1 hv p.2 r ≠ 0 → r.val < k := fun r hr => by
            have h1 := hlt r hr
            have hne : r ≠ idx := fun heq => hr (heq ▸ hck)
            have hne_val : r.val ≠ k := fun h => hne (Fin.ext h)
            omega
          have hsum_eq : ∑ r : Fin M, coeff p.1 hv p.2 r * f' r =
              ∑ r : Fin M, coeff p.1 hv p.2 r * f r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r = idx
            · subst hr; simp [hck]
            · simp [f', Function.update_of_ne hr]
          rw [hsum_eq]
          exact hf_avoid p hp hv hlt'
        · -- `idx` has nonzero coefficient: `p ∈ activePairs`, so `xk ≠ badVal p`.
          have hp_act : p ∈ activePairs := by
            rw [Finset.mem_filter]
            exact ⟨hp, hv, hck, fun r hr => Nat.lt_succ_iff.mp (hlt r hr)⟩
          have hne_bad : xk ≠ badVal p := fun heq =>
            hxk_not (Finset.mem_image.mpr ⟨p, hp_act, heq.symm⟩)
          intro hzero
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)] at hzero
          have hrest : ∑ r ∈ Finset.univ.erase idx, coeff p.1 hv p.2 r * f' r =
              ∑ r ∈ Finset.univ.erase idx, coeff p.1 hv p.2 r * f r :=
            Finset.sum_congr rfl fun r hr => by
              simp [f', Function.update_of_ne (Finset.ne_of_mem_erase hr)]
          rw [hrest] at hzero
          simp only [f', Function.update_self] at hzero
          apply hne_bad
          simp only [badVal, hv, ↓reduceDIte]
          have hmul : coeff p.1 hv p.2 idx * xk =
              -(∑ r ∈ Finset.univ.erase idx, coeff p.1 hv p.2 r * f r) := by linarith
          rw [← hmul, mul_div_cancel_left₀ _ hck]
  obtain ⟨c', hc'_near, hc'_gp⟩ := hstep M le_rfl
  have hc'_near_all : ∀ i : Fin M, |c' i - c i| < η := fun i => hc'_near i i.isLt
  have hc'_gp_all : ∀ v ∈ Bases, ∀ (hv : v.card = d), ∀ j : Fin M, j ∉ v →
      vdot (u j) (vertOf u v hv c') ≠ c' j := by
    intro v hv hcard j hj heq
    have hp : (v, j) ∈ AllPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ j⟩, hj⟩
    have h0 : ∑ r : Fin M, coeff v hcard j r * c' r = 0 := by
      rw [← hlin_eval v hcard j c', heq, sub_self]
    exact hc'_gp (v, j) hp hcard (fun r _ => r.isLt) h0
  -- Step 3: Analyze the perturbed polytope `Q' = {z | ∀ i, vdot (u i) z ≤ c' i}`.
  let Q' : Set (Fin d → ℝ) := {z | ∀ i : Fin M, vdot (u i) z ≤ c' i}
  have hz₀_Q' : ∀ i : Fin M, vdot (u i) z₀ < c' i := hη_int c' hc'_near_all
  have hQ'_closed : IsClosed Q' := by
    have : Q' = ⋂ i : Fin M, {z | vdot (u i) z ≤ c' i} := by
      ext z
      change (∀ i : Fin M, vdot (u i) z ≤ c' i) ↔ _
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (continuous_vdot_right (u i)) continuous_const
  -- Boundedness of `Q'` follows from boundedness of `Q` by scaling toward `z₀`!
  have hQ'_bdd : ∃ R' : ℝ, ∀ z ∈ Q', ∀ r : Fin d, |z r| ≤ R' := by
    obtain ⟨R, hR⟩ := hbound
    -- Choose `λ ∈ (0, 1]` such that `z ∈ Q' → z₀ + λ • (z - z₀) ∈ Q`.
    -- For every `i`, `c i - vdot (u i) z₀ > 0` and `c' i - vdot (u i) z₀ > 0`.
    let α_min : ℝ := if hM : 0 < M then
      (Finset.univ : Finset (Fin M)).inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        (fun i => (c i - vdot (u i) z₀) / (c' i - vdot (u i) z₀))
      else 1
    have hα_pos : 0 < α_min := by
      dsimp only [α_min]
      split_ifs with hM
      · rw [Finset.lt_inf'_iff]
        intro i _
        exact div_pos (sub_pos.mpr (hz₀ i)) (sub_pos.mpr (hz₀_Q' i))
      · exact zero_lt_one
    let lam : ℝ := min 1 α_min
    have hlam_pos : 0 < lam := lt_min zero_lt_one hα_pos
    have hlam_le1 : lam ≤ 1 := min_le_left _ _
    have hscale : ∀ z ∈ Q', z₀ + lam • (z - z₀) ∈ Q := by
      intro z hz i
      have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by subst h0; exact i.elim0
      have hlam_le : lam ≤ (c i - vdot (u i) z₀) / (c' i - vdot (u i) z₀) := by
        calc lam ≤ α_min := min_le_right _ _
          _ ≤ (c i - vdot (u i) z₀) / (c' i - vdot (u i) z₀) := by
            simp only [α_min, hM, ↓reduceDIte]
            exact Finset.inf'_le _ (Finset.mem_univ i)
      have hden_pos : 0 < c' i - vdot (u i) z₀ := sub_pos.mpr (hz₀_Q' i)
      have hmul : lam * (c' i - vdot (u i) z₀) ≤ c i - vdot (u i) z₀ :=
        (le_div_iff₀ hden_pos).mp hlam_le
      have hdiff : vdot (u i) (z - z₀) ≤ c' i - vdot (u i) z₀ := by
        rw [vdot_sub_right]; linarith [hz i]
      rw [vdot_add_right, vdot_smul_right]
      have := mul_le_mul_of_nonneg_left hdiff hlam_pos.le
      linarith
    let R0 : ℝ := ∑ r : Fin d, |z₀ r|
    refine ⟨(R + R0) / lam + R0, fun z hz r => ?_⟩
    have hzr : |(z₀ + lam • (z - z₀)) r| ≤ R := hR _ (hscale z hz) r
    have hz0r : |z₀ r| ≤ R0 :=
      Finset.single_le_sum (fun k _ => abs_nonneg (z₀ k)) (Finset.mem_univ r)
    have h1 : lam * |z r - z₀ r| ≤ R + R0 := by
      have htri : |lam * (z r - z₀ r)| ≤ |(z₀ + lam • (z - z₀)) r| + |z₀ r| := by
        have heq : lam * (z r - z₀ r) = (z₀ + lam • (z - z₀)) r - z₀ r := by
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [heq]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos hlam_pos] at htri
      linarith
    have h2 : |z r - z₀ r| ≤ (R + R0) / lam := (le_div_iff₀' hlam_pos).mpr h1
    have h3 : |z r| ≤ |z r - z₀ r| + |z₀ r| := by
      have heq : z r = (z r - z₀ r) + z₀ r := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    linarith
  have hQ'_compact : IsCompact Q' := by
    obtain ⟨R', hR'⟩ := hQ'_bdd
    have hsub : Q' ⊆ Set.univ.pi fun _ : Fin d => Set.Icc (-R') R' := fun z hz r _ =>
      abs_le.mp (hR' z hz r)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hQ'_closed hsub
  -- Step 4: Vertex set `V_all` and extreme-point normal-cone covering of `Q'`.
  let V_all : Finset (Finset (Fin M)) :=
    Bases.filter fun v => ∃ hcard : v.card = d, vertOf u v hcard c' ∈ Q'
  have hcover_all : ∀ w : Fin d → ℝ, ∃ v ∈ V_all, ∃ α : Fin M → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∀ i, i ∉ v → α i = 0) ∧ w = ∑ i ∈ v, α i • u i := by
    intro w
    have hQ'_ne : Q'.Nonempty := ⟨z₀, fun i => le_of_lt (hz₀_Q' i)⟩
    obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
      hQ'_compact.exists_isMaxOn hQ'_ne (continuous_vdot_right w).continuousOn
    let MaxSet : Set (Fin d → ℝ) := {z ∈ Q' | vdot w z = vdot w z_max}
    let act (z : Fin d → ℝ) : Finset (Fin M) :=
      Finset.univ.filter fun i => vdot (u i) z = c' i
    -- Maximize `(act z).card` over `z ∈ MaxSet`.
    let cardSet : Finset ℕ := (Finset.univ : Finset (Finset (Fin M))).filter
      (fun I => ∃ z ∈ MaxSet, act z = I) |>.image Finset.card
    have hcardSet_ne : cardSet.Nonempty := by
      refine Finset.Nonempty.image ?_ _
      exact ⟨act z_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z_max, ⟨hz_max_mem, rfl⟩, rfl⟩⟩
    let k_max := cardSet.max' hcardSet_ne
    have hk_mem : k_max ∈ cardSet := Finset.max'_mem cardSet hcardSet_ne
    obtain ⟨I0, hI0_filt, hI0_card⟩ := Finset.mem_image.mp hk_mem
    obtain ⟨z1, hz1_max, hz1_act⟩ := (Finset.mem_filter.mp hI0_filt).2
    have hmax_act : ∀ z ∈ MaxSet, (act z).card ≤ (act z1).card := fun z hz => by
      rw [hz1_act, hI0_card]
      refine Finset.le_max' cardSet _ ?_
      exact Finset.mem_image.mpr ⟨act z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, rfl⟩, rfl⟩
    -- Claim: `span {u i | i ∈ act z1} = ⊤`.
    have hspan_top : Submodule.span ℝ ((u : Fin M → (Fin d → ℝ)) '' (act z1 : Set (Fin M))) = ⊤ := by
      by_contra hne_top
      obtain ⟨dir0, hdir0_ne, hdir0_orth⟩ := exists_orth_of_ne_top hne_top
      let dir : Fin d → ℝ := if 0 ≤ vdot w dir0 then dir0 else -dir0
      have hdir_ne : dir ≠ 0 := by
        dsimp only [dir]; split_ifs
        · exact hdir0_ne
        · exact neg_ne_zero.mpr hdir0_ne
      have hdir_w : 0 ≤ vdot w dir := by
        dsimp only [dir]; split_ifs with h
        · exact h
        · rw [vdot_neg_right]; linarith
      have hdir_orth : ∀ i ∈ act z1, vdot (u i) dir = 0 := fun i hi => by
        have h0 := hdir0_orth (u i) ⟨i, hi, rfl⟩
        dsimp only [dir]; split_ifs
        · exact h0
        · rw [vdot_neg_right, h0, neg_zero]
      -- Some `j ∉ act z1` must satisfy `vdot (u j) dir > 0`, otherwise `z1 + t • dir ∈ Q'` for all `t ≥ 0`.
      let posIdx : Finset (Fin M) := Finset.univ.filter fun j => 0 < vdot (u j) dir
      have hpos_ne : posIdx.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall_le : ∀ j : Fin M, vdot (u j) dir ≤ 0 := fun j => by
          by_contra hgt
          push Not at hgt
          have : j ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
          rw [hemp] at this; exact Finset.notMem_empty j this
        obtain ⟨R', hR'⟩ := hQ'_bdd
        have hex_r : ∃ r : Fin d, dir r ≠ 0 := by
          by_contra hall; push Not at hall; exact hdir_ne (funext hall)
        obtain ⟨r, hr⟩ := hex_r
        let t : ℝ := (|z1 r| + R' + 1) / |dir r|
        have ht_pos : 0 < t := div_pos (by linarith [abs_nonneg (z1 r), hR' z1 hz1_max.1 r])
          (abs_pos.mpr hr)
        have hmem_t : z1 + t • dir ∈ Q' := fun j => by
          rw [vdot_add_right, vdot_smul_right]
          have h1 : t * vdot (u j) dir ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hall_le j)
          linarith [hz1_max.1 j]
        have hle_R' := hR' _ hmem_t r
        have hbig : |z1 r + t * dir r| ≥ t * |dir r| - |z1 r| := by
          have := abs_sub_abs_le_abs_sub (t * dir r) (-z1 r)
          rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos ht_pos, add_comm (t * dir r) (z1 r)] at this
          linarith
        have htd : t * |dir r| = |z1 r| + R' + 1 := div_mul_cancel₀ _ (abs_pos.mpr hr).ne'
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle_R'
        linarith
      -- Take minimum positive step `t0 = min_{j ∈ posIdx} (c' j - vdot (u j) z1) / vdot (u j) dir`.
      let ratio (j : Fin M) : ℝ := (c' j - vdot (u j) z1) / vdot (u j) dir
      obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image posIdx ratio hpos_ne
      have hj0_pos : 0 < vdot (u j0) dir := (Finset.mem_filter.mp hj0_mem).2
      have hj0_not_act : j0 ∉ act z1 := fun hact => by
        linarith [hdir_orth j0 hact]
      have hj0_strict : vdot (u j0) z1 < c' j0 :=
        lt_of_le_of_ne (hz1_max.1 j0) fun heq =>
          hj0_not_act (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, heq⟩)
      let t0 : ℝ := ratio j0
      have ht0_pos : 0 < t0 := div_pos (sub_pos.mpr hj0_strict) hj0_pos
      let z2 : Fin d → ℝ := z1 + t0 • dir
      have hz2_Q' : z2 ∈ Q' := fun j => by
        rw [vdot_add_right, vdot_smul_right]
        by_cases hj : 0 < vdot (u j) dir
        · have hj_mem : j ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hle : t0 ≤ ratio j := hj0_min j hj_mem
          have hmul : t0 * vdot (u j) dir ≤ c' j - vdot (u j) z1 :=
            (le_div_iff₀ hj).mp hle
          linarith
        · push Not at hj
          have hmul : t0 * vdot (u j) dir ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0_pos.le hj
          linarith [hz1_max.1 j]
      have hz2_max : z2 ∈ MaxSet := by
        refine ⟨hz2_Q', le_antisymm (hz_max hz2_Q') ?_⟩
        rw [vdot_add_right, vdot_smul_right, hz1_max.2]
        linarith [mul_nonneg ht0_pos.le hdir_w]
      have hact_sub : insert j0 (act z1) ⊆ act z2 := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi_act
        · rw [vdot_add_right, vdot_smul_right]
          dsimp only [t0, ratio]
          rw [div_mul_cancel₀ _ hj0_pos.ne']
          ring
        · rw [vdot_add_right, vdot_smul_right, hdir_orth i hi_act, mul_zero, add_zero]
          exact (Finset.mem_filter.mp hi_act).2
      have hcard_gt : (act z1).card < (act z2).card := by
        have h1 := Finset.card_le_card hact_sub
        rw [Finset.card_insert_of_notMem hj0_not_act] at h1
        omega
      linarith [hmax_act z2 hz2_max]
    -- Extract a `d`-element linearly independent subset `v ⊆ act z1`.
    obtain ⟨v, hv_sub, hv_card, hv_li⟩ := exists_basis_subset u (act z1) hspan_top
    have hv_bases : v ∈ Bases := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_card, hv_li⟩
    have hz1_eq : z1 = vertOf u v hv_card c' :=
      vertOf_unique u v hv_card hv_li c' z1 fun i hi => (Finset.mem_filter.mp (hv_sub hi)).2
    have hv_Vall : v ∈ V_all := Finset.mem_filter.mpr ⟨hv_bases, hv_card, hz1_eq ▸ hz1_max.1⟩
    -- Express `w` in the basis `{u i | i ∈ v}` using `(vertexMatrix u v hv_card)ᵀ`.
    let e : Fin d ≃ v := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hv_card])).symm
    have hdet_ne : (vertexMatrix u v hv_card).det ≠ 0 :=
      vertexMatrix_det_ne_zero u v hv_card hv_li
    have hunit : IsUnit (vertexMatrix u v hv_card).det := isUnit_iff_ne_zero.mpr hdet_ne
    have hunitT : IsUnit (vertexMatrix u v hv_card)ᵀ.det := by
      rwa [Matrix.det_transpose]
    let α_vec : Fin d → ℝ := ((vertexMatrix u v hv_card)ᵀ)⁻¹ *ᵥ w
    let α : Fin M → ℝ := fun i => if hi : i ∈ v then α_vec (e.symm ⟨i, hi⟩) else 0
    have hw_eq : w = ∑ i ∈ v, α i • u i := by
      have hmul : (vertexMatrix u v hv_card)ᵀ *ᵥ α_vec = w := by
        dsimp only [α_vec]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitT, Matrix.one_mulVec]
      ext col
      have hcol := congr_fun hmul col
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hcol
      rw [← hcol, Finset.sum_apply]
      rw [← Finset.sum_coe_sort v (fun i : Fin M => (α i • u i) col)]
      refine Fintype.sum_equiv e (fun r => vertexMatrix u v hv_card r col * α_vec r)
        (fun i : v => (α i.1 • u i.1) col) fun r => ?_
      simp only [Pi.smul_apply, smul_eq_mul, α, (e r).2, ↓reduceDIte, Subtype.coe_eta,
        Equiv.symm_apply_apply]
      change u (e r).1 col * α_vec r = α_vec r * u (e r).1 col
      ring
    -- Show `∀ i, 0 ≤ α i` by moving along feasible edge directions `-((vertexMatrix)⁻¹ *ᵥ e_r)`.
    have hα_nn : ∀ i : Fin M, 0 ≤ α i := by
      intro i
      dsimp only [α]
      split_ifs with hi
      · let r₀ : Fin d := e.symm ⟨i, hi⟩
        let d_vec : Fin d → ℝ := -((vertexMatrix u v hv_card)⁻¹ *ᵥ Pi.single r₀ 1)
        have hAd : vertexMatrix u v hv_card *ᵥ d_vec = -(Pi.single r₀ 1) := by
          dsimp only [d_vec]
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
            Matrix.one_mulVec]
        have hd_mem : ∀ k ∈ v, vdot (u k) d_vec = if k = i then -1 else 0 := fun k hk => by
          let rk : Fin d := e.symm ⟨k, hk⟩
          have h1 := congr_fun hAd rk
          have hek : (e rk).1 = k := by simp [rk]
          have hdot : (vertexMatrix u v hv_card *ᵥ d_vec) rk = vdot (u k) d_vec := by
            simp only [Matrix.mulVec, dotProduct, vdot, vertexMatrix]
            rw [hek]
          rw [hdot] at h1
          rw [h1]
          by_cases hki : k = i
          · have hrk : rk = r₀ := by simp [rk, r₀, hki]
            simp [hki, hrk]
          · have hrk : rk ≠ r₀ := fun heq => hki <| by
              have := congr_arg (fun r => (e r).1) heq
              simpa [rk, r₀] using this
            simp [hki, Pi.single_eq_of_ne hrk]
        -- For every `j ∉ v`, `vdot (u j) z1 < c' j` by general position!
        have hstrict : ∀ j : Fin M, j ∉ v → vdot (u j) z1 < c' j := fun j hj =>
          lt_of_le_of_ne (hz1_max.1 j) (hz1_eq ▸ hc'_gp_all v hv_bases hv_card j hj)
        -- Pick small `ε > 0` so `z1 + ε • d_vec ∈ Q'`.
        have hε_ex : ∃ ε : ℝ, 0 < ε ∧ z1 + ε • d_vec ∈ Q' := by
          let U' : Set ℝ := ⋂ j ∈ (Finset.univ \ v),
            {t : ℝ | vdot (u j) (z1 + t • d_vec) < c' j}
          have hU'_open : IsOpen U' := isOpen_biInter_finset fun j _ =>
            isOpen_lt ((continuous_vdot_right (u j)).comp
              (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
          have h0_mem : (0 : ℝ) ∈ U' := Set.mem_biInter fun j hj => by
            simpa using hstrict j (Finset.mem_sdiff.mp hj).2
          rw [Metric.isOpen_iff] at hU'_open
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := hU'_open 0 h0_mem
          refine ⟨δ / 2, half_pos hδ_pos, fun j => ?_⟩
          by_cases hj : j ∈ v
          · rw [vdot_add_right, vdot_smul_right, hd_mem j hj,
              hz1_eq, vertOf_vdot_mem u v hv_card hv_li c' hj]
            split_ifs
            · linarith [half_pos hδ_pos]
            · linarith
          · have hj' : j ∈ Finset.univ \ v := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
            have hball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
              linarith
            exact le_of_lt (Set.mem_iInter₂.mp (hδ_sub hball) j hj')
        obtain ⟨ε, hε_pos, hε_mem⟩ := hε_ex
        have hle : vdot w (z1 + ε • d_vec) ≤ vdot w z1 := by
          rw [hz1_max.2]; exact hz_max hε_mem
        rw [vdot_add_right, vdot_smul_right] at hle
        have hwd_le : vdot w d_vec ≤ 0 := by nlinarith
        have hwd_eq : vdot w d_vec = -α_vec r₀ := by
          rw [hw_eq, vdot_sum_left]
          have hsum : ∑ k ∈ v, vdot (α k • u k) d_vec =
              ∑ k ∈ v, if k = i then -α i else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [vdot_smul_left, hd_mem k hk]
            split_ifs with hki
            · subst hki; ring
            · ring
          rw [hsum, Finset.sum_ite_eq' v i]
          simp [hi, α, r₀]
        linarith
      · exact le_refl 0
    refine ⟨v, hv_Vall, α, hα_nn, fun i hi => by simp [α, hi], hw_eq⟩
  -- Step 5: Restrict to the used facets `Used` and package into `SimpleSpec (m + 1) N`.
  let Used : Finset (Fin M) := Finset.univ.filter fun i => ∃ v ∈ V_all, i ∈ v
  let N := Used.card
  let eU : Fin N ≃ Used := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let uS : Fin N → (Fin d → ℝ) := fun i => u (eU i).1
  let hS : Fin N → ℝ := fun i => c' (eU i).1
  let liftV (v : Finset (Fin M)) : Finset (Fin N) :=
    Finset.univ.filter fun i => (eU i).1 ∈ v
  have hliftV_card : ∀ v ∈ V_all, (liftV v).card = d := fun v hv => by
    have hbij : (liftV v).card = v.card := by
      refine Finset.card_bij (fun i _ => (eU i).1) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq; exact eU.injective (Subtype.ext heq)
      · intro j hj
        have hjU : j ∈ Used := Finset.mem_filter.mpr ⟨Finset.mem_univ j, v, hv, hj⟩
        refine ⟨eU.symm ⟨j, hjU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [hj]
        · simp
    rw [hbij]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
  have hliftV_li : ∀ v ∈ V_all, LinearIndependent ℝ (fun i : liftV v => uS i.1) := fun v hv => by
    have hv_li : LinearIndependent ℝ (fun j : v => u j.1) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
    let emb : liftV v → v := fun i => ⟨(eU i.1).1, (Finset.mem_filter.mp i.2).2⟩
    have hemb_inj : Function.Injective emb := fun i₁ i₂ heq => by
      have h1 : (emb i₁).1 = (emb i₂).1 := congr_arg Subtype.val heq
      exact Subtype.ext (eU.injective (Subtype.ext h1))
    exact hv_li.comp emb hemb_inj
  have hliftV_vert : ∀ v (hv : v ∈ V_all) (hcard : v.card = d),
      vertOf uS (liftV v) (hliftV_card v hv) hS = vertOf u v hcard c' := by
    intro v hv hcard
    have hv_li := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
    refine (vertOf_unique uS (liftV v) (hliftV_card v hv) (hliftV_li v hv) hS
      (vertOf u v hcard c') fun i hi => ?_).symm
    exact vertOf_vdot_mem u v hcard hv_li c' (Finset.mem_filter.mp hi).2
  let VS : Finset (Finset (Fin N)) := V_all.image liftV
  have hVS_nonempty : VS.Nonempty := by
    obtain ⟨v, hv, _⟩ := hcover_all 0
    exact ⟨liftV v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  have hliftV_inj : ∀ v₁ ∈ V_all, ∀ v₂ ∈ V_all, liftV v₁ = liftV v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    ext j
    constructor
    · intro hj
      have hjU : j ∈ Used := Finset.mem_filter.mpr ⟨Finset.mem_univ j, v₁, hv₁, hj⟩
      have hmem : eU.symm ⟨j, hjU⟩ ∈ liftV v₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩
      rw [heq] at hmem
      simpa using (Finset.mem_filter.mp hmem).2
    · intro hj
      have hjU : j ∈ Used := Finset.mem_filter.mpr ⟨Finset.mem_univ j, v₂, hv₂, hj⟩
      have hmem : eU.symm ⟨j, hjU⟩ ∈ liftV v₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩
      rw [← heq] at hmem
      simpa using (Finset.mem_filter.mp hmem).2
  let S : SimpleSpec (m + 1) N :=
    { u := uS
      u_unit := fun i => hu (eU i).1
      V := VS
      V_nonempty := hVS_nonempty
      V_card := fun vS hvS => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hvS
        exact hliftV_card v hv
      V_indep := fun vS hvS => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hvS
        exact hliftV_li v hv
      V_cover := fun w => by
        obtain ⟨v, hv, α, hα_nn, hα_out, hw⟩ := hcover_all w
        refine ⟨liftV v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, fun i => α (eU i).1,
          fun i => hα_nn (eU i).1, fun i hi => hα_out (eU i).1 fun hmem =>
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩), ?_⟩
        rw [hw]
        symm
        refine Finset.sum_bij (fun i _ => (eU i).1) ?_ ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq; exact eU.injective (Subtype.ext heq)
        · intro j hj
          have hjU : j ∈ Used := Finset.mem_filter.mpr ⟨Finset.mem_univ j, v, hv, hj⟩
          refine ⟨eU.symm ⟨j, hjU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩,
            by simp⟩
        · intro i _; rfl
      facet_used := fun i => by
        obtain ⟨v, hv, hiv⟩ := (Finset.mem_filter.mp (eU i).2).2
        exact ⟨liftV v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiv⟩⟩
      h₀ := hS
      h₀_cone := fun vS hvS j hj => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hvS
        have hv_bases : v ∈ Bases := (Finset.mem_filter.mp hv).1
        have hcard : v.card = d := (Finset.mem_filter.mp hv_bases).2.1
        have hv_Q' : vertOf u v hcard c' ∈ Q' := (Finset.mem_filter.mp hv).2.2
        have hj_not : (eU j).1 ∉ v := fun hmem =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
        rw [hliftV_vert v hv hcard]
        exact lt_of_le_of_ne (hv_Q' (eU j).1) (hc'_gp_all v hv_bases hcard (eU j).1 hj_not) }
  -- Step 6: Translate `S.h₀` by `-z₀` so `0 ∈ S.polytope s` and `S.InCone s`.
  let s : Fin N → ℝ := S.h₀ + S.transVec (-z₀)
  have hs_cone : S.InCone s := by
    intro v hv j hj
    have hv_vert : vertOf S.u v (S.V_card v hv) s = vertOf S.u v (S.V_card v hv) S.h₀ + (-z₀) := by
      refine (vertOf_unique S.u v (S.V_card v hv) (S.V_indep v hv) s _ fun i hi => ?_).symm
      rw [vdot_add_right, vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) S.h₀ hi]
      rfl
    rw [hv_vert, vdot_add_right]
    change vdot (S.u j) (vertOf S.u v (S.V_card v hv) S.h₀) + vdot (S.u j) (-z₀) <
      S.h₀ j + vdot (S.u j) (-z₀)
    linarith [S.h₀_cone v hv j hj]
  have h0_mem : (0 : Fin d → ℝ) ∈ S.polytope s := by
    intro i
    change vdot (S.u i) 0 ≤ S.h₀ i + vdot (S.u i) (-z₀)
    rw [vdot_zero_right, vdot_neg_right]
    linarith [hz₀_Q' (eU i).1]
  -- Step 7: Normal-fan refinement for `A` and `B`.
  have hrefine : ∀ vS ∈ S.V,
      (∃ a ∈ A, ∀ i ∈ vS, ∀ a' ∈ A, vdot (S.u i) a' ≤ vdot (S.u i) a) ∧
      (∃ b ∈ B, ∀ i ∈ vS, ∀ b' ∈ B, vdot (S.u i) b' ≤ vdot (S.u i) b) := by
    intro vS hvS
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hvS
    have hv_bases : v ∈ Bases := (Finset.mem_filter.mp hv).1
    have hcard : v.card = d := (Finset.mem_filter.mp hv_bases).2.1
    have hv_li : LinearIndependent ℝ (fun i : v => u i.1) := (Finset.mem_filter.mp hv_bases).2.2
    have hv_Q' : vertOf u v hcard c' ∈ Q' := (Finset.mem_filter.mp hv).2.2
    -- By `hη_infeas` (contrapositive), `z_v := vertOf u v hcard c ∈ Q`!
    let z_v : Fin d → ℝ := vertOf u v hcard c
    have hz_v_Q : z_v ∈ Q := by
      intro j
      by_contra hgt
      push Not at hgt
      have hgt' := hη_infeas c' hc'_near_all v hv_bases hcard j hgt
      linarith [hv_Q' j]
    -- Write `z_v = (1/2) • p_0 + (1/2) • p_1` with `p_0 ∈ convexHull A`, `p_1 ∈ convexHull B`.
    have hz_v_sum : z_v ∈ ((1 / 2 : ℝ) • convexHull ℝ (A : Set (Fin d → ℝ))) +
        ((1 / 2 : ℝ) • convexHull ℝ (B : Set (Fin d → ℝ))) := by
      rwa [← hQ_eq]
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy_eq⟩ := Set.mem_add.mp hz_v_sum
    obtain ⟨p₀, hp₀, rfl⟩ := Set.mem_smul_set.mp hx₀
    obtain ⟨p₁, hp₁, rfl⟩ := Set.mem_smul_set.mp hy₀
    -- Maximize `w_v := ∑ j ∈ v, u j` over `A` and `B`.
    let w_v : Fin d → ℝ := ∑ j ∈ v, u j
    obtain ⟨a_v, ha_v_mem, ha_v_max⟩ := Finset.exists_max_image A (fun a => vdot w_v a) hA
    obtain ⟨b_v, hb_v_mem, hb_v_max⟩ := Finset.exists_max_image B (fun b => vdot w_v b) hB
    have hp₀_le : vdot w_v p₀ ≤ vdot w_v a_v := by
      have hconv : Convex ℝ {x : Fin d → ℝ | vdot w_v x ≤ vdot w_v a_v} := by
        intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ hsum
        simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
        rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
        calc t₁ * vdot w_v x₁ + t₂ * vdot w_v x₂
            ≤ t₁ * vdot w_v a_v + t₂ * vdot w_v a_v :=
              add_le_add (mul_le_mul_of_nonneg_left hx₁ ht₁) (mul_le_mul_of_nonneg_left hx₂ ht₂)
          _ = (t₁ + t₂) * vdot w_v a_v := by ring
          _ = vdot w_v a_v := by rw [hsum, one_mul]
      have hsub : (A : Set (Fin d → ℝ)) ⊆ {x | vdot w_v x ≤ vdot w_v a_v} := fun a ha =>
        ha_v_max a (Finset.mem_coe.mp ha)
      exact convexHull_min hsub hconv hp₀
    have hp₁_le : vdot w_v p₁ ≤ vdot w_v b_v := by
      have hconv : Convex ℝ {x : Fin d → ℝ | vdot w_v x ≤ vdot w_v b_v} := by
        intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ hsum
        simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
        rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
        calc t₁ * vdot w_v x₁ + t₂ * vdot w_v x₂
            ≤ t₁ * vdot w_v b_v + t₂ * vdot w_v b_v :=
              add_le_add (mul_le_mul_of_nonneg_left hx₁ ht₁) (mul_le_mul_of_nonneg_left hx₂ ht₂)
          _ = (t₁ + t₂) * vdot w_v b_v := by ring
          _ = vdot w_v b_v := by rw [hsum, one_mul]
      have hsub : (B : Set (Fin d → ℝ)) ⊆ {x | vdot w_v x ≤ vdot w_v b_v} := fun b hb =>
        hb_v_max b (Finset.mem_coe.mp hb)
      exact convexHull_min hsub hconv hp₁
    have hmem_Q_pair : ∀ a ∈ A, ∀ b ∈ B, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ Q := fun a ha b hb => by
      change (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ {z : Fin d → ℝ | ∀ i, vdot (u i) z ≤ c i}
      rw [hQ_eq]
      exact Set.add_mem_add
        (Set.smul_mem_smul_set (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha)))
        (Set.smul_mem_smul_set (subset_convexHull ℝ _ (Finset.mem_coe.mpr hb)))
    let z' : Fin d → ℝ := (1 / 2 : ℝ) • a_v + (1 / 2 : ℝ) • b_v
    have hz'_Q : z' ∈ Q := hmem_Q_pair a_v ha_v_mem b_v hb_v_mem
    have hsum_eq : ∑ j ∈ v, (c j - vdot (u j) z') = 0 := by
      have h1 : vdot w_v z_v = ∑ j ∈ v, c j := by
        rw [vdot_sum_left]
        exact Finset.sum_congr rfl fun j hj => vertOf_vdot_mem u v hcard hv_li c hj
      have h2 : vdot w_v z' = ∑ j ∈ v, vdot (u j) z' := vdot_sum_left _ _ _
      have h3 : vdot w_v z_v ≤ vdot w_v z' := by
        rw [← hxy_eq, vdot_add_right, vdot_smul_right, vdot_smul_right]
        change (1 / 2 : ℝ) * vdot w_v p₀ + (1 / 2 : ℝ) * vdot w_v p₁ ≤
          vdot w_v ((1 / 2 : ℝ) • a_v + (1 / 2 : ℝ) • b_v)
        rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
        linarith
      have h4 : ∑ j ∈ v, vdot (u j) z' ≤ ∑ j ∈ v, c j :=
        Finset.sum_le_sum fun j _ => hz'_Q j
      rw [Finset.sum_sub_distrib]
      linarith
    have hz'_eq : ∀ j ∈ v, vdot (u j) z' = c j := fun j hj => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hz'_Q k))).mp
        hsum_eq j hj
      linarith
    refine ⟨⟨a_v, ha_v_mem, fun i hi a' ha' => ?_⟩, ⟨b_v, hb_v_mem, fun i hi b' hb' => ?_⟩⟩
    · have hjv : (eU i).1 ∈ v := (Finset.mem_filter.mp hi).2
      have hle := hmem_Q_pair a' ha' b_v hb_v_mem (eU i).1
      have heq := hz'_eq (eU i).1 hjv
      rw [vdot_add_right, vdot_smul_right, vdot_smul_right] at hle heq
      change vdot (u (eU i).1) a' ≤ vdot (u (eU i).1) a_v
      linarith
    · have hjv : (eU i).1 ∈ v := (Finset.mem_filter.mp hi).2
      have hle := hmem_Q_pair a_v ha_v_mem b' hb' (eU i).1
      have heq := hz'_eq (eU i).1 hjv
      rw [vdot_add_right, vdot_smul_right, vdot_smul_right] at hle heq
      change vdot (u (eU i).1) b' ≤ vdot (u (eU i).1) b_v
      linarith
  exact ⟨N, S, s, hs_cone, h0_mem, fun v hv => (hrefine v hv).1, fun v hv => (hrefine v hv).2⟩

/-- General Minkowski volume polynomial and log-concavity for two V-polytopes whose midpoint
is a full-dimensional bounded H-polytope. -/
theorem minkowski_logConcave_of_midpoint_HPolytope {m M : ℕ}
    (u : Fin M → (Fin (m + 2) → ℝ)) (hu : ∀ i, vdot (u i) (u i) = 1)
    (c : Fin M → ℝ)
    (hbound : ∃ R : ℝ, ∀ z : Fin (m + 2) → ℝ,
      (∀ i, vdot (u i) z ≤ c i) → ∀ r, |z r| ≤ R)
    (z₀ : Fin (m + 2) → ℝ) (hz₀ : ∀ i, vdot (u i) z₀ < c i)
    (A B : Finset (Fin (m + 2) → ℝ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hQ_eq : {z : Fin (m + 2) → ℝ | ∀ i, vdot (u i) z ≤ c i} =
      ((1 / 2 : ℝ) • convexHull ℝ (A : Set (Fin (m + 2) → ℝ))) +
      ((1 / 2 : ℝ) • convexHull ℝ (B : Set (Fin (m + 2) → ℝ)))) :
    ∃ coeff : Fin (m + 3) → ℝ,
      (∀ t : ℝ, 0 < t → t < 1 →
        (volume (((1 - t) • convexHull ℝ (A : Set (Fin (m + 2) → ℝ))) +
                 (t • convexHull ℝ (B : Set (Fin (m + 2) → ℝ))))).toReal =
          ∑ i : Fin (m + 3),
            (((m + 2).choose i.val : ℝ) * coeff i) * t ^ i.val * (1 - t) ^ (m + 2 - i.val)) ∧
      (∀ i : ℕ, 1 ≤ i → (hi1 : i + 1 < m + 3) →
        (coeff ⟨i, by omega⟩) ^ 2 ≥ coeff ⟨i - 1, by omega⟩ * coeff ⟨i + 1, hi1⟩) := by
  classical
  let d := m + 2
  obtain ⟨N, S, s, hs_cone, h0_mem, hrefA, hrefB⟩ :=
    exists_simple_refinement u hu c hbound z₀ hz₀ A B hA hB hQ_eq
  let K : Set (Fin d → ℝ) := convexHull ℝ (A : Set (Fin d → ℝ))
  let L : Set (Fin d → ℝ) := convexHull ℝ (B : Set (Fin d → ℝ))
  let P_s : Set (Fin d → ℝ) := S.polytope s
  -- Support vectors of `K` and `L` at `S.u`.
  let hK : Fin N → ℝ := fun i => A.sup' hA (fun a => vdot (S.u i) a)
  let hL : Fin N → ℝ := fun i => B.sup' hB (fun b => vdot (S.u i) b)
  -- At every vertex `v ∈ S.V`, `vertOf S.u v _ hK ∈ A` and `vertOf S.u v _ hL ∈ B`.
  have hvertK : ∀ v (hv : v ∈ S.V), vertOf S.u v (S.V_card v hv) hK ∈ K := by
    intro v hv
    obtain ⟨a, ha, hmax⟩ := hrefA v hv
    have heq : vertOf S.u v (S.V_card v hv) hK = a := by
      refine (vertOf_unique S.u v (S.V_card v hv) (S.V_indep v hv) hK a fun i hi => ?_).symm
      apply le_antisymm
      · exact Finset.le_sup' (fun a' => vdot (S.u i) a') ha
      · exact Finset.sup'_le hA _ fun a' ha' => hmax i hi a' ha'
    rw [heq]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr ha)
  have hvertL : ∀ v (hv : v ∈ S.V), vertOf S.u v (S.V_card v hv) hL ∈ L := by
    intro v hv
    obtain ⟨b, hb, hmax⟩ := hrefB v hv
    have heq : vertOf S.u v (S.V_card v hv) hL = b := by
      refine (vertOf_unique S.u v (S.V_card v hv) (S.V_indep v hv) hL b fun i hi => ?_).symm
      apply le_antisymm
      · exact Finset.le_sup' (fun b' => vdot (S.u i) b') hb
      · exact Finset.sup'_le hB _ fun b' hb' => hmax i hi b' hb'
    rw [heq]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hb)
  have hK_le : ∀ z ∈ K, ∀ i : Fin N, vdot (S.u i) z ≤ hK i := fun z hz i => by
    have hconv : Convex ℝ {x : Fin d → ℝ | vdot (S.u i) x ≤ hK i} := by
      intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ hsum
      simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
      calc t₁ * vdot (S.u i) x₁ + t₂ * vdot (S.u i) x₂
          ≤ t₁ * hK i + t₂ * hK i :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ ht₁) (mul_le_mul_of_nonneg_left hx₂ ht₂)
        _ = (t₁ + t₂) * hK i := by ring
        _ = hK i := by rw [hsum, one_mul]
    exact convexHull_min (fun a ha => Finset.le_sup' (fun a' => vdot (S.u i) a')
      (Finset.mem_coe.mp ha)) hconv hz
  have hL_le : ∀ z ∈ L, ∀ i : Fin N, vdot (S.u i) z ≤ hL i := fun z hz i => by
    have hconv : Convex ℝ {x : Fin d → ℝ | vdot (S.u i) x ≤ hL i} := by
      intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ hsum
      simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
      calc t₁ * vdot (S.u i) x₁ + t₂ * vdot (S.u i) x₂
          ≤ t₁ * hL i + t₂ * hL i :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ ht₁) (mul_le_mul_of_nonneg_left hx₂ ht₂)
        _ = (t₁ + t₂) * hL i := by ring
        _ = hL i := by rw [hsum, one_mul]
    exact convexHull_min (fun b hb => Finset.le_sup' (fun b' => vdot (S.u i) b')
      (Finset.mem_coe.mp hb)) hconv hz
  have hcone_K : ∀ {ε : ℝ}, 0 < ε → S.InCone (hK + ε • s) := by
    intro ε hε v hv j hj
    rw [vertOf_add, vertOf_smul, vdot_add_right, vdot_smul_right]
    have h1 : vdot (S.u j) (vertOf S.u v (S.V_card v hv) hK) ≤ hK j :=
      hK_le _ (hvertK v hv) j
    have h2 : vdot (S.u j) (vertOf S.u v (S.V_card v hv) s) < s j := hs_cone v hv j hj
    change vdot (S.u j) (vertOf S.u v (S.V_card v hv) hK) +
        ε * vdot (S.u j) (vertOf S.u v (S.V_card v hv) s) < hK j + ε * s j
    nlinarith
  have hcone_L : ∀ {ε : ℝ}, 0 < ε → S.InCone (hL + ε • s) := by
    intro ε hε v hv j hj
    rw [vertOf_add, vertOf_smul, vdot_add_right, vdot_smul_right]
    have h1 : vdot (S.u j) (vertOf S.u v (S.V_card v hv) hL) ≤ hL j :=
      hL_le _ (hvertL v hv) j
    have h2 : vdot (S.u j) (vertOf S.u v (S.V_card v hv) s) < s j := hs_cone v hv j hj
    change vdot (S.u j) (vertOf S.u v (S.V_card v hv) hL) +
        ε * vdot (S.u j) (vertOf S.u v (S.V_card v hv) s) < hL j + ε * s j
    nlinarith
  have hpoly_K : ∀ {ε : ℝ}, 0 < ε → S.polytope (hK + ε • s) = K + ε • P_s := by
    intro ε hε
    apply Set.Subset.antisymm
    · rw [S.polytope_eq_convexHull (hcone_K hε)]
      refine convexHull_min ?_ ((convex_convexHull ℝ _).add ((S.polytope_convex s).smul ε))
      rintro z ⟨v, hv, rfl⟩
      rw [vertOf_add, vertOf_smul]
      exact Set.add_mem_add (hvertK v hv)
        (Set.smul_mem_smul_set (S.vert_mem_polytope hs_cone hv))
    · rintro z ⟨x, hx, y', ⟨y, hy, rfl⟩, rfl⟩ i
      rw [vdot_add_right, vdot_smul_right]
      change vdot (S.u i) x + ε * vdot (S.u i) y ≤ hK i + ε * s i
      linarith [hK_le x hx i, mul_le_mul_of_nonneg_left (hy i) hε.le]
  have hpoly_L : ∀ {ε : ℝ}, 0 < ε → S.polytope (hL + ε • s) = L + ε • P_s := by
    intro ε hε
    apply Set.Subset.antisymm
    · rw [S.polytope_eq_convexHull (hcone_L hε)]
      refine convexHull_min ?_ ((convex_convexHull ℝ _).add ((S.polytope_convex s).smul ε))
      rintro z ⟨v, hv, rfl⟩
      rw [vertOf_add, vertOf_smul]
      exact Set.add_mem_add (hvertL v hv)
        (Set.smul_mem_smul_set (S.vert_mem_polytope hs_cone hv))
    · rintro z ⟨x, hx, y', ⟨y, hy, rfl⟩, rfl⟩ i
      rw [vdot_add_right, vdot_smul_right]
      change vdot (S.u i) x + ε * vdot (S.u i) y ≤ hL i + ε * s i
      linarith [hL_le x hx i, mul_le_mul_of_nonneg_left (hy i) hε.le]
  -- Define the limit coefficients.
  let coeff : Fin (m + 3) → ℝ := fun i => (S.mixedVol).toFun (SimpleSpec.mixVec i.val hK hL)
  refine ⟨coeff, ?_, ?_⟩
  · -- Polynomial volume identity for every `t ∈ (0, 1)`.
    intro t ht0 ht1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    let K_t : Set (Fin d → ℝ) := (1 - t) • K + t • L
    let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have heps_pos : ∀ k : ℕ, 0 < eps k := fun k => by positivity
    have heps_tend : Tendsto eps atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    let seq (k : ℕ) : Set (Fin d → ℝ) := K_t + eps k • P_s
    have hseq_eq : ∀ k : ℕ,
        S.polytope ((1 - t) • (hK + eps k • s) + t • (hL + eps k • s)) = seq k := by
      intro k
      have hε := heps_pos k
      rw [S.polytope_add (S.inCone_smul h1t (hcone_K hε)) (S.inCone_smul ht0 (hcone_L hε)),
        S.polytope_smul h1t, S.polytope_smul ht0, hpoly_K hε, hpoly_L hε]
      ext z
      constructor
      · rintro ⟨_, ⟨_, ⟨x₁, hx₁, _, ⟨p₁, hp₁, rfl⟩, rfl⟩, rfl⟩,
          _, ⟨_, ⟨x₂, hx₂, _, ⟨p₂, hp₂, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨(1 - t) • x₁ + t • x₂,
          Set.add_mem_add (Set.smul_mem_smul_set hx₁) (Set.smul_mem_smul_set hx₂),
          eps k • ((1 - t) • p₁ + t • p₂),
          Set.smul_mem_smul_set (S.polytope_convex s hp₁ hp₂ h1t.le ht0.le (by ring)), ?_⟩
        ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · rintro ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨(1 - t) • (x₁ + eps k • p),
          Set.smul_mem_smul_set (Set.add_mem_add hx₁ (Set.smul_mem_smul_set hp)),
          t • (x₂ + eps k • p),
          Set.smul_mem_smul_set (Set.add_mem_add hx₂ (Set.smul_mem_smul_set hp)), ?_⟩
        ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    -- `seq k` is antitone, compact, and intersects to `K_t`.
    have hK_cpt : IsCompact K := A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hL_cpt : IsCompact L := B.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hKt_cpt : IsCompact K_t := (hK_cpt.smul (1 - t)).add (hL_cpt.smul t)
    have hPs_cpt : IsCompact P_s := S.polytope_isCompact s
    have hseq_cpt : ∀ k, IsCompact (seq k) := fun k => hKt_cpt.add (hPs_cpt.smul (eps k))
    have hseq_anti : Antitone seq := by
      intro k₁ k₂ hle
      have heps_le : eps k₂ ≤ eps k₁ :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
      rintro z ⟨x, hx, _, ⟨p, hp, rfl⟩, rfl⟩
      have hratio_le : eps k₂ / eps k₁ ≤ 1 := (div_le_one (heps_pos k₁)).mpr heps_le
      have hratio_nn : 0 ≤ eps k₂ / eps k₁ := div_nonneg (heps_pos k₂).le (heps_pos k₁).le
      have hp' : (eps k₂ / eps k₁) • p ∈ P_s := by
        have := S.polytope_convex s h0_mem hp (sub_nonneg.mpr hratio_le) hratio_nn (by ring)
        simpa using this
      refine ⟨x, hx, eps k₁ • ((eps k₂ / eps k₁) • p), Set.smul_mem_smul_set hp', ?_⟩
      rw [smul_smul, mul_div_cancel₀ _ (heps_pos k₁).ne']
    have hseq_inter : (⋂ k : ℕ, seq k) = K_t := by
      apply Set.Subset.antisymm
      · intro z hz
        rw [Set.mem_iInter] at hz
        -- `P_s` is bounded, so `dist(z, K_t) → 0`.
        obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.mp hPs_cpt.isBounded)
        have hpick : ∀ k, ∃ x ∈ K_t, ‖z - x‖ ≤ eps k * R := fun k => by
          obtain ⟨x, hx, _, ⟨p, hp, rfl⟩, heq⟩ := hz k
          refine ⟨x, hx, ?_⟩
          have hsub : z - x = eps k • p := by
            rw [← heq]; ext r; simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left]
          rw [hsub, norm_smul, Real.norm_of_nonneg (heps_pos k).le]
          exact mul_le_mul_of_nonneg_left (hR p hp) (heps_pos k).le
        let xseq : ℕ → (Fin d → ℝ) := fun k => Classical.choose (hpick k)
        have hxseq_mem : ∀ k, xseq k ∈ K_t := fun k => (Classical.choose_spec (hpick k)).1
        have hxseq_dist : ∀ k, ‖z - xseq k‖ ≤ eps k * R :=
          fun k => (Classical.choose_spec (hpick k)).2
        have hxseq_tend : Tendsto xseq atTop (𝓝 z) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
            (by simpa using heps_tend.mul_const R)
          rw [norm_sub_rev]
          exact hxseq_dist k
        exact hKt_cpt.isClosed.mem_of_tendsto hxseq_tend (Eventually.of_forall hxseq_mem)
      · intro z hz
        rw [Set.mem_iInter]
        intro k
        refine ⟨z, hz, eps k • 0, Set.smul_mem_smul_set h0_mem, by simp⟩
    have hvol_tend_enn : Tendsto (fun k => volume (seq k)) atTop (𝓝 (volume K_t)) := by
      rw [← hseq_inter]
      exact tendsto_measure_iInter_atTop
        (fun k => (hseq_cpt k).measurableSet.nullMeasurableSet) hseq_anti
        ⟨0, (hseq_cpt 0).measure_lt_top.ne⟩
    have hvol_tend : Tendsto (fun k => (volume (seq k)).toReal) atTop (𝓝 (volume K_t).toReal) :=
      (ENNReal.continuousAt_toReal hKt_cpt.measure_lt_top.ne).tendsto.comp hvol_tend_enn
    -- Also the RHS polynomial tends to the limit polynomial via `S.mixedVol_tendsto`.
    have hrhs_tend : Tendsto
        (fun k : ℕ => ∑ i : Fin (m + 3),
          (((m + 2).choose i.val : ℝ) *
            (S.mixedVol).toFun (SimpleSpec.mixVec i.val (hK + eps k • s) (hL + eps k • s))) *
          t ^ i.val * (1 - t) ^ (m + 2 - i.val))
        atTop
        (𝓝 (∑ i : Fin (m + 3),
          (((m + 2).choose i.val : ℝ) * coeff i) * t ^ i.val * (1 - t) ^ (m + 2 - i.val))) := by
      refine tendsto_finset_sum_ks _ _ _ fun i _ => ?_
      have hmv := (S.mixedVol_tendsto hK hL s i.val).comp heps_tend
      exact (((tendsto_const_nhds.mul hmv).mul tendsto_const_nhds).mul tendsto_const_nhds)
    have hvol_eq_rhs : ∀ k : ℕ,
        (volume (seq k)).toReal = ∑ i : Fin (m + 3),
          (((m + 2).choose i.val : ℝ) *
            (S.mixedVol).toFun (SimpleSpec.mixVec i.val (hK + eps k • s) (hL + eps k • s))) *
          t ^ i.val * (1 - t) ^ (m + 2 - i.val) := fun k => by
      rw [← hseq_eq k]
      exact S.vol_convexComb_eq_sum (hcone_K (heps_pos k)) (hcone_L (heps_pos k)) ht0 ht1
    exact tendsto_nhds_unique (hvol_tend.congr hvol_eq_rhs) hrhs_tend
  · -- Log-concavity of `coeff` by passing `ε = 1/(k+1) → 0` in `S.mixedVol_logConcave`.
    intro i hi1 hi2
    let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have heps_pos : ∀ k : ℕ, 0 < eps k := fun k => by positivity
    have heps_tend : Tendsto eps atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hle_k : ∀ k : ℕ,
        (S.mixedVol).toFun (SimpleSpec.mixVec (i - 1) (hK + eps k • s) (hL + eps k • s)) *
        (S.mixedVol).toFun (SimpleSpec.mixVec (i + 1) (hK + eps k • s) (hL + eps k • s)) ≤
        ((S.mixedVol).toFun (SimpleSpec.mixVec i (hK + eps k • s) (hL + eps k • s))) ^ 2 := fun k =>
      S.mixedVol_logConcave (hcone_K (heps_pos k)) (hcone_L (heps_pos k)) hi1 (by omega)
    have ht_lhs := ((S.mixedVol_tendsto hK hL s (i - 1)).comp heps_tend).mul
      ((S.mixedVol_tendsto hK hL s (i + 1)).comp heps_tend)
    have ht_rhs := ((S.mixedVol_tendsto hK hL s i).comp heps_tend).pow 2
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hle_k)

/-! ## Section 3: Order-Polytope Slices and Kahn-Saks Positive-Distance Log-Concavity -/

/-- Lift a vector `z : Fin d → ℝ` (indexed via `eQ : Fin d ≃ {v : P // v ≠ y}`) to `P → ℝ`
by setting the `y`-coordinate to `z r_x + t`. -/
def liftSlice {P : Type*} [DecidableEq P] {d : ℕ}
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y})
    (z : Fin d → ℝ) (t : ℝ) (v : P) : ℝ :=
  if hv : v = y then z (eQ.symm ⟨x, hxy⟩) + t else z (eQ.symm ⟨v, hv⟩)

/-- The order-polytope slice `K_t` at `z_y - z_x = t`, projected away from `y`. -/
def sliceSet {P : Type*} [PartialOrder P] [DecidableEq P] {d : ℕ}
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y}) (t : ℝ) : Set (Fin d → ℝ) :=
  {z | (∀ v : P, 0 ≤ liftSlice hxy eQ z t v ∧ liftSlice hxy eQ z t v ≤ 1) ∧
       (∀ u v : P, u < v → liftSlice hxy eQ z t u ≤ liftSlice hxy eQ z t v) ∧
       liftSlice hxy eQ z t x ≤ liftSlice hxy eQ z t y}

lemma liftSlice_convexComb {P : Type*} [DecidableEq P] {d : ℕ}
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y})
    (z₀ z₁ : Fin d → ℝ) (t : ℝ) (v : P) :
    liftSlice hxy eQ ((1 - t) • z₀ + t • z₁) t v =
      (1 - t) * liftSlice hxy eQ z₀ 0 v + t * liftSlice hxy eQ z₁ 1 v := by
  dsimp only [liftSlice]
  split_ifs
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Threshold decomposition: `K_0 = convexHull A`, `K_1 = convexHull B`, and
`K_t = (1 - t) • K_0 + t • K_1` for all `t ∈ [0, 1]`. -/
lemma sliceSet_threshold_decomp {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] {d : ℕ}
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y})
    (f₀ : LinExt P) (hf₀ : rank f₀ x < rank f₀ y) :
    ∃ (A B : Finset (Fin d → ℝ)), A.Nonempty ∧ B.Nonempty ∧
      sliceSet hxy eQ 0 = convexHull ℝ (A : Set (Fin d → ℝ)) ∧
      sliceSet hxy eQ 1 = convexHull ℝ (B : Set (Fin d → ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        sliceSet hxy eQ t =
          (1 - t) • convexHull ℝ (A : Set (Fin d → ℝ)) +
          t • convexHull ℝ (B : Set (Fin d → ℝ))) := by
  classical
  -- Finite set of all `{0, 1}`-vectors in `Fin d → ℝ`.
  let boolToVec (g : Fin d → Bool) : Fin d → ℝ := fun r => if g r then 1 else 0
  let All01 : Finset (Fin d → ℝ) := Finset.univ.image boolToVec
  let A : Finset (Fin d → ℝ) := All01.filter fun z => z ∈ sliceSet hxy eQ 0
  let B : Finset (Fin d → ℝ) := All01.filter fun z => z ∈ sliceSet hxy eQ 1
  have hA_ne : A.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, by ext r; simp [boolToVec]⟩
    · refine ⟨fun v => ?_, fun u v _ => ?_, ?_⟩ <;>
        (dsimp only [liftSlice]; split_ifs <;> simp)
  have hB_ne : B.Nonempty := by
    let g : Fin d → Bool := fun r => decide (rank f₀ x < rank f₀ (eQ r).1)
    let zB : Fin d → ℝ := boolToVec g
    have hliftB : ∀ v : P, liftSlice hxy eQ zB 1 v = if rank f₀ x < rank f₀ v then 1 else 0 := by
      intro v
      dsimp only [liftSlice, zB, boolToVec, g]
      by_cases hv : v = y
      · simp only [hv, ↓reduceDIte, Equiv.apply_symm_apply, Nat.lt_irrefl, decide_false,
          Bool.false_eq_true, ↓reduceIte, hf₀, zero_add]
      · simp only [hv, ↓reduceDIte, Equiv.apply_symm_apply, decide_eq_true_eq]
    refine ⟨zB, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩, ?_⟩⟩
    refine ⟨fun v => ?_, fun u v huv => ?_, ?_⟩
    · rw [hliftB v]; split_ifs <;> norm_num
    · rw [hliftB u, hliftB v]
      have hlt := rank_strictMono f₀ huv
      split_ifs <;> norm_num; omega
    · rw [hliftB x, hliftB y]
      simp only [Nat.lt_irrefl, ↓reduceIte, hf₀, zero_le_one]
  have hslice_conv : ∀ t : ℝ, Convex ℝ (sliceSet hxy eQ t) := by
    intro t z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum
    have hlin : ∀ v : P, liftSlice hxy eQ (a₁ • z₁ + a₂ • z₂) t v =
        a₁ * liftSlice hxy eQ z₁ t v + a₂ * liftSlice hxy eQ z₂ t v := fun v => by
      dsimp only [liftSlice]
      split_ifs
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a₁ * z₁ (eQ.symm ⟨x, hxy⟩) + a₂ * z₂ (eQ.symm ⟨x, hxy⟩) + t
            = a₁ * z₁ (eQ.symm ⟨x, hxy⟩) + a₂ * z₂ (eQ.symm ⟨x, hxy⟩) + (a₁ + a₂) * t := by
              rw [hsum, one_mul]
          _ = a₁ * (z₁ (eQ.symm ⟨x, hxy⟩) + t) + a₂ * (z₂ (eQ.symm ⟨x, hxy⟩) + t) := by ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun v => ?_, fun u v huv => ?_, ?_⟩
    · rw [hlin v]
      constructor <;> nlinarith [(hz₁.1 v).1, (hz₁.1 v).2, (hz₂.1 v).1, (hz₂.1 v).2]
    · rw [hlin u, hlin v]
      nlinarith [hz₁.2.1 u v huv, hz₂.2.1 u v huv]
    · rw [hlin x, hlin y]
      nlinarith [hz₁.2.2, hz₂.2.2]
  -- Core thresholding lemma: any `z ∈ sliceSet t` (`t ∈ [0, 1]`) has a threshold decomposition
  -- into `A` (total weight `1 - t`) and `B` (total weight `t`).
  have hdecomp : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ z ∈ sliceSet hxy eQ t,
      ∃ (wA : Fin d → ℝ) (wB : Fin d → ℝ),
        ((1 - t = 0 ∧ wA = 0) ∨ (0 < 1 - t ∧ wA ∈ convexHull ℝ (A : Set (Fin d → ℝ)))) ∧
        ((t = 0 ∧ wB = 0) ∨ (0 < t ∧ wB ∈ convexHull ℝ (B : Set (Fin d → ℝ)))) ∧
        z = (1 - t) • wA + t • wB := by
    intro t ht0 ht1 z hz
    -- Collect breakpoints `{0, 1} ∪ {lift z t v | v : P}` and order them strictly via `orderEmbOfFin`.
    let vals : Finset ℝ :=
      insert (0 : ℝ) (insert (1 : ℝ) (Finset.univ.image (fun v : P => liftSlice hxy eQ z t v)))
    let K := vals.card
    have h0_mem : (0 : ℝ) ∈ vals := Finset.mem_insert_self 0 _
    have h1_mem : (1 : ℝ) ∈ vals := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hK_ge2 : 2 ≤ K := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ vals := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact h0_mem
        · exact h1_mem
      have hcard2 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
      have := Finset.card_le_card hsub
      omega
    let s : Fin K ↪o ℝ := vals.orderEmbOfFin rfl
    have hs_mem : ∀ i : Fin K, s i ∈ vals := fun i => vals.orderEmbOfFin_mem rfl i
    have hs_bounds : ∀ a ∈ vals, 0 ≤ a ∧ a ≤ 1 := by
      intro a ha
      simp only [vals, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha
      rcases ha with rfl | rfl | ⟨v, rfl⟩
      · exact ⟨le_refl 0, zero_le_one⟩
      · exact ⟨zero_le_one, le_refl 1⟩
      · exact hz.1 v
    have hs_surj : ∀ a ∈ vals, ∃ i : Fin K, s i = a := by
      intro a ha
      have hrange : Set.range s = (vals : Set ℝ) := vals.range_orderEmbOfFin rfl
      have : a ∈ Set.range s := by rw [hrange]; exact Finset.mem_coe.mpr ha
      exact this
    have hs0 : s ⟨0, by omega⟩ = 0 := by
      obtain ⟨i0, hi0⟩ := hs_surj 0 h0_mem
      have hle : s ⟨0, by omega⟩ ≤ s i0 := s.monotone (Nat.zero_le i0.val)
      have hge : 0 ≤ s ⟨0, by omega⟩ := (hs_bounds _ (hs_mem _)).1
      linarith
    have hsLast : s ⟨K - 1, by omega⟩ = 1 := by
      obtain ⟨i1, hi1⟩ := hs_surj 1 h1_mem
      have hge : s i1 ≤ s ⟨K - 1, by omega⟩ := s.monotone (by show i1.val ≤ K - 1; omega)
      have hle : s ⟨K - 1, by omega⟩ ≤ 1 := (hs_bounds _ (hs_mem _)).2
      linarith
    -- For each interval `j : Fin (K - 1)` between `s j` and `s (j + 1)`, define weight `w j`
    -- and threshold indicator `χ j ∈ A ∪ B`.
    let w (j : Fin (K - 1)) : ℝ := s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩
    have hw_pos : ∀ j : Fin (K - 1), 0 < w j := fun j =>
      sub_pos.mpr (s.strictMono (show (⟨j.val, by omega⟩ : Fin K) < ⟨j.val + 1, by omega⟩ by
        simp [Fin.lt_def]))
    let θ (j : Fin (K - 1)) : ℝ := (s ⟨j.val, by omega⟩ + s ⟨j.val + 1, by omega⟩) / 2
    have hθ_gt : ∀ j : Fin (K - 1), s ⟨j.val, by omega⟩ < θ j := fun j => by
      dsimp only [θ]; linarith [hw_pos j]
    have hθ_lt : ∀ j : Fin (K - 1), θ j < s ⟨j.val + 1, by omega⟩ := fun j => by
      dsimp only [θ]; linarith [hw_pos j]
    -- Key equivalence: for any breakpoint `s r`, `θ j < s r ↔ j.val + 1 ≤ r.val`.
    have hθ_iff : ∀ (j : Fin (K - 1)) (r : Fin K), θ j < s r ↔ j.val + 1 ≤ r.val := by
      intro j r
      constructor
      · intro hlt
        by_contra hle
        push Not at hle
        have hsr_le : s r ≤ s ⟨j.val, by omega⟩ := s.monotone (by show r.val ≤ j.val; omega)
        linarith [hθ_gt j]
      · intro hge
        have hsr_ge : s ⟨j.val + 1, by omega⟩ ≤ s r := s.monotone (by show j.val + 1 ≤ r.val; exact hge)
        linarith [hθ_lt j]
    -- Telescoping identity: `∑_{j : Fin (K - 1), j + 1 ≤ r} w j = s r`.
    have htele : ∀ r : Fin K,
        ∑ j : Fin (K - 1), (if j.val + 1 ≤ r.val then w j else 0) = s r := by
      intro r
      have hgen : ∀ k : ℕ, (hk : k < K) →
          ∑ j : Fin (K - 1), (if j.val + 1 ≤ k then w j else 0) = s ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hfalse : ∀ j : Fin (K - 1), ¬ (j.val + 1 ≤ 0) := fun j => by omega
          simp only [hfalse, ↓reduceIte, Finset.sum_const_zero]
          exact hs0.symm
        | succ m ih =>
          intro hk
          let j₀ : Fin (K - 1) := ⟨m, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have hrest : ∑ j ∈ Finset.univ.erase j₀, (if j.val + 1 ≤ m + 1 then w j else 0) =
              ∑ j : Fin (K - 1), (if j.val + 1 ≤ m then w j else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have h0j : (if j₀.val + 1 ≤ m then w j₀ else 0) = 0 := by simp [j₀]
            rw [h0j, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j.val ≠ m := fun heq => Finset.ne_of_mem_erase hj (Fin.ext heq)
            have hiff : j.val + 1 ≤ m + 1 ↔ j.val + 1 ≤ m := by omega
            simp [hiff]
          rw [hrest, ih (by omega)]
          simp only [j₀, le_refl, ↓reduceIte, w]
          ring
      exact hgen r.val r.isLt
    -- Define the `{0, 1}`-vector `χ j : Fin d → ℝ` for each interval `j`.
    let χg (j : Fin (K - 1)) : Fin d → Bool :=
      fun r => decide (θ j < liftSlice hxy eQ z t (eQ r).1)
    let χ (j : Fin (K - 1)) : Fin d → ℝ := boolToVec (χg j)
    have hχ_all01 : ∀ j, χ j ∈ All01 := fun j =>
      Finset.mem_image.mpr ⟨χg j, Finset.mem_univ _, rfl⟩
    -- Partition intervals into `J_B = {j | lift x < θ j < lift y}` and `J_A = J_Bᶜ`.
    obtain ⟨rx, hrx⟩ := hs_surj (liftSlice hxy eQ z t x)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)))
    obtain ⟨ry, hry⟩ := hs_surj (liftSlice hxy eQ z t y)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)))
    have hrxy_le : rx.val ≤ ry.val := by
      by_contra hgt
      push Not at hgt
      have hlt : s ry < s rx := s.strictMono (by show ry < rx; exact hgt)
      linarith [hz.2.2, hrx, hry]
    let JB : Finset (Fin (K - 1)) := Finset.univ.filter fun j => rx.val ≤ j.val ∧ j.val + 1 ≤ ry.val
    let JA : Finset (Fin (K - 1)) := Finset.univ.filter fun j => ¬ (rx.val ≤ j.val ∧ j.val + 1 ≤ ry.val)
    have hJB_w : ∑ j ∈ JB, w j = t := by
      have h1 := htele ry
      have h2 := htele rx
      have hdiff : ∑ j : Fin (K - 1), (if j.val + 1 ≤ ry.val then w j else 0) -
          ∑ j : Fin (K - 1), (if j.val + 1 ≤ rx.val then w j else 0) =
          ∑ j ∈ JB, w j := by
        rw [← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1' : j.val + 1 ≤ ry.val <;> by_cases h2' : j.val + 1 ≤ rx.val
        · have hnot : ¬ (rx.val ≤ j.val) := by omega
          simp only [h1', h2', hnot, false_and, ↓reduceIte, sub_self]
        · have hyes : rx.val ≤ j.val := by omega
          simp only [h1', h2', hyes, and_self, ↓reduceIte, sub_zero]
        · omega
        · simp only [h1', h2', and_false, ↓reduceIte, sub_self]
      have hlyx : liftSlice hxy eQ z t y - liftSlice hxy eQ z t x = t := by
        dsimp only [liftSlice]
        simp [hxy]
      linarith [h1, h2, hdiff, hrx, hry, hlyx]
    have htot_w : ∑ j : Fin (K - 1), w j = 1 := by
      have h1 := htele ⟨K - 1, by omega⟩
      rw [hsLast] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : j.val + 1 ≤ K - 1 := by omega
      simp [this]
    have hJA_w : ∑ j ∈ JA, w j = 1 - t := by
      have hdisj : Disjoint JB JA := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : JB ∪ JA = Finset.univ := by
        ext j; simp only [JB, JA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact Classical.em _
      have := Finset.sum_union hdisj (f := w)
      rw [hunion, htot_w, hJB_w] at this
      linarith
    -- Check `j ∈ JB → χ j ∈ B` and `j ∈ JA → χ j ∈ A`.
    have hχ_B : ∀ j ∈ JB, χ j ∈ B := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hlift : ∀ v : P, liftSlice hxy eQ (χ j) 1 v =
          if θ j < liftSlice hxy eQ z t v then 1 else 0 := by
        intro v
        change (if hv : v = y then χ j (eQ.symm ⟨x, hxy⟩) + 1 else χ j (eQ.symm ⟨v, hv⟩)) = _
        dsimp only [χ, boolToVec, χg]
        by_cases hv : v = y
        · rw [hv]
          simp only [↓reduceDIte, Equiv.apply_symm_apply]
          have hx_not : ¬ (θ j < liftSlice hxy eQ z t x) := by
            rw [← hrx, hθ_iff]; omega
          have hy_yes : θ j < liftSlice hxy eQ z t y := by
            rw [← hry, hθ_iff]; omega
          simp only [hx_not, hy_yes, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        · simp only [hv, ↓reduceDIte, Equiv.apply_symm_apply, decide_eq_true_eq]
      refine Finset.mem_filter.mpr ⟨hχ_all01 j, fun v => ?_, fun u v huv => ?_, ?_⟩
      · rw [hlift v]; split_ifs <;> norm_num
      · rw [hlift u, hlift v]
        have hle := hz.2.1 u v huv
        split_ifs <;> norm_num; linarith
      · rw [hlift x, hlift y]
        split_ifs <;> norm_num; linarith [hz.2.2]
    have hχ_A : ∀ j ∈ JA, χ j ∈ A := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hlift : ∀ v : P, liftSlice hxy eQ (χ j) 0 v =
          if θ j < liftSlice hxy eQ z t v then 1 else 0 := by
        intro v
        change (if hv : v = y then χ j (eQ.symm ⟨x, hxy⟩) + 0 else χ j (eQ.symm ⟨v, hv⟩)) = _
        dsimp only [χ, boolToVec, χg]
        by_cases hv : v = y
        · rw [hv]
          simp only [↓reduceDIte, Equiv.apply_symm_apply, add_zero]
          have heq_iff : (θ j < liftSlice hxy eQ z t x) ↔ (θ j < liftSlice hxy eQ z t y) := by
            rw [← hrx, ← hry, hθ_iff, hθ_iff]; omega
          by_cases h1 : θ j < liftSlice hxy eQ z t x
          · have h2 := heq_iff.mp h1
            simp only [h1, h2, decide_true, ↓reduceIte]
          · have h2 : ¬ (θ j < liftSlice hxy eQ z t y) := fun h => h1 (heq_iff.mpr h)
            simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [hv, ↓reduceDIte, Equiv.apply_symm_apply, decide_eq_true_eq]
      refine Finset.mem_filter.mpr ⟨hχ_all01 j, fun v => ?_, fun u v huv => ?_, ?_⟩
      · rw [hlift v]; split_ifs <;> norm_num
      · rw [hlift u, hlift v]
        have hle := hz.2.1 u v huv
        split_ifs <;> norm_num; linarith
      · rw [hlift x, hlift y]
        split_ifs <;> norm_num; linarith [hz.2.2]
    -- Show `z = ∑ j, w j • χ j`.
    have hz_sum : z = ∑ j : Fin (K - 1), w j • χ j := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      let v : P := (eQ r).1
      have hv_ne : v ≠ y := (eQ r).2
      have hzv : liftSlice hxy eQ z t v = z r := by
        dsimp only [liftSlice]
        simp only [hv_ne, ↓reduceDIte, v, Subtype.coe_eta, Equiv.symm_apply_apply]
      obtain ⟨rv, hrv⟩ := hs_surj (liftSlice hxy eQ z t v)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)))
      rw [← hzv, ← hrv, ← htele rv]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hχr : χ j r = if j.val + 1 ≤ rv.val then 1 else 0 := by
        dsimp only [χ, boolToVec, χg]
        change (if decide (θ j < liftSlice hxy eQ z t v) then (1 : ℝ) else 0) = _
        by_cases h1 : j.val + 1 ≤ rv.val
        · have h2 : θ j < liftSlice hxy eQ z t v := by rw [← hrv, hθ_iff]; exact h1
          simp only [h1, h2, decide_true, ↓reduceIte]
        · have h2 : ¬ (θ j < liftSlice hxy eQ z t v) := by rw [← hrv, hθ_iff]; exact h1
          simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hχr]
      split_ifs <;> ring
    -- Split `∑ j, w j • χ j = (∑ j ∈ JA, w j • χ j) + (∑ j ∈ JB, w j • χ j)`.
    have hsplit : z = (∑ j ∈ JA, w j • χ j) + (∑ j ∈ JB, w j • χ j) := by
      have hdisj : Disjoint JA JB := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hunion : JA ∪ JB = Finset.univ := by
        ext j; simp only [JA, JB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact (Classical.em _).symm
      rw [hz_sum, ← hunion, Finset.sum_union hdisj]
    let wA : Fin d → ℝ := if 1 - t = 0 then 0 else (1 - t)⁻¹ • ∑ j ∈ JA, w j • χ j
    let wB : Fin d → ℝ := if t = 0 then 0 else t⁻¹ • ∑ j ∈ JB, w j • χ j
    refine ⟨wA, wB, ?_, ?_, ?_⟩
    · by_cases h1t : 1 - t = 0
      · left; exact ⟨h1t, by simp [wA, h1t]⟩
      · right
        have h1t_pos : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.mpr ht1) (Ne.symm h1t)
        refine ⟨h1t_pos, ?_⟩
        simp only [wA, h1t, ↓reduceIte]
        rw [Finset.smul_sum]
        have hcomb : ∑ j ∈ JA, (1 - t)⁻¹ • (w j • χ j) =
            JA.centerMass (fun j => (1 - t)⁻¹ * w j) χ := by
          rw [Finset.centerMass]
          have hsum1 : ∑ j ∈ JA, (1 - t)⁻¹ * w j = 1 := by
            rw [← Finset.mul_sum, hJA_w, inv_mul_cancel₀ h1t]
          rw [hsum1, inv_one, one_smul]
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
        rw [hcomb]
        refine (convex_convexHull ℝ _).centerMass_mem
          (fun j _ => mul_nonneg (inv_nonneg.mpr h1t_pos.le) (hw_pos j).le) ?_ ?_
        · rw [← Finset.mul_sum, hJA_w, inv_mul_cancel₀ h1t]; exact zero_lt_one
        · intro j hj; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (hχ_A j hj))
    · by_cases ht : t = 0
      · left; exact ⟨ht, by simp [wB, ht]⟩
      · right
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        refine ⟨ht_pos, ?_⟩
        simp only [wB, ht, ↓reduceIte]
        rw [Finset.smul_sum]
        have hcomb : ∑ j ∈ JB, t⁻¹ • (w j • χ j) =
            JB.centerMass (fun j => t⁻¹ * w j) χ := by
          rw [Finset.centerMass]
          have hsum1 : ∑ j ∈ JB, t⁻¹ * w j = 1 := by
            rw [← Finset.mul_sum, hJB_w, inv_mul_cancel₀ ht]
          rw [hsum1, inv_one, one_smul]
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
        rw [hcomb]
        refine (convex_convexHull ℝ _).centerMass_mem
          (fun j _ => mul_nonneg (inv_nonneg.mpr ht_pos.le) (hw_pos j).le) ?_ ?_
        · rw [← Finset.mul_sum, hJB_w, inv_mul_cancel₀ ht]; exact zero_lt_one
        · intro j hj; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (hχ_B j hj))
    · rw [hsplit]
      congr 1
      · by_cases h1t : 1 - t = 0
        · simp only [wA, h1t, ↓reduceIte, zero_smul]
          have hJA_emp : JA = ∅ := by
            by_contra hne
            obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
            have hle : w j ≤ ∑ k ∈ JA, w k :=
              Finset.single_le_sum (fun k _ => (hw_pos k).le) hj
            linarith [hw_pos j, hJA_w]
          simp [hJA_emp]
        · simp only [wA, h1t, ↓reduceIte, smul_smul, mul_inv_cancel₀ h1t, one_smul]
      · by_cases ht : t = 0
        · simp only [wB, ht, ↓reduceIte, zero_smul]
          have hJB_emp : JB = ∅ := by
            by_contra hne
            obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
            have hle : w j ≤ ∑ k ∈ JB, w k :=
              Finset.single_le_sum (fun k _ => (hw_pos k).le) hj
            linarith [hw_pos j, hJB_w]
          simp [hJB_emp]
        · simp only [wB, ht, ↓reduceIte, smul_smul, mul_inv_cancel₀ ht, one_smul]
  -- Deduce `sliceSet 0 = convexHull A`, `sliceSet 1 = convexHull B`, and Minkowski sum for `t ∈ [0, 1]`.
  have hK0 : sliceSet hxy eQ 0 = convexHull ℝ (A : Set (Fin d → ℝ)) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨wA, wB, hwA, hwB, hz_eq⟩ := hdecomp (le_refl 0) zero_le_one z hz
      rcases hwA with ⟨h0, _⟩ | ⟨_, hwA_mem⟩
      · norm_num at h0
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hz_eq
        rwa [hz_eq]
    · exact convexHull_min (fun a ha => (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2)
        (hslice_conv 0)
  have hK1 : sliceSet hxy eQ 1 = convexHull ℝ (B : Set (Fin d → ℝ)) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨wA, wB, hwA, hwB, hz_eq⟩ := hdecomp zero_le_one (le_refl 1) z hz
      rcases hwB with ⟨h0, _⟩ | ⟨_, hwB_mem⟩
      · norm_num at h0
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hz_eq
        rwa [hz_eq]
    · exact convexHull_min (fun b hb => (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2)
        (hslice_conv 1)
  refine ⟨A, B, hA_ne, hB_ne, hK0, hK1, fun t ht0 ht1 => ?_⟩
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨wA, wB, hwA, hwB, hz_eq⟩ := hdecomp ht0 ht1 z hz
    obtain ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨b₀, hb₀⟩ := hB_ne
    let pA : Fin d → ℝ := if 1 - t = 0 then a₀ else wA
    let pB : Fin d → ℝ := if t = 0 then b₀ else wB
    have hpA : pA ∈ convexHull ℝ (A : Set (Fin d → ℝ)) := by
      dsimp only [pA]; split_ifs with h
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr ha₀)
      · rcases hwA with ⟨h0, _⟩ | ⟨_, hm⟩
        · exact (h h0).elim
        · exact hm
    have hpB : pB ∈ convexHull ℝ (B : Set (Fin d → ℝ)) := by
      dsimp only [pB]; split_ifs with h
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hb₀)
      · rcases hwB with ⟨h0, _⟩ | ⟨_, hm⟩
        · exact (h h0).elim
        · exact hm
    refine ⟨(1 - t) • pA, Set.smul_mem_smul_set hpA, t • pB, Set.smul_mem_smul_set hpB, ?_⟩
    rw [hz_eq]
    congr 1
    · dsimp only [pA]; split_ifs with h <;> simp [h]
    · dsimp only [pB]; split_ifs with h <;> simp [h]
  · rintro z ⟨_, ⟨z₀, hz₀, rfl⟩, _, ⟨z₁, hz₁, rfl⟩, rfl⟩
    rw [← hK0] at hz₀
    rw [← hK1] at hz₁
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    refine ⟨fun v => ?_, fun u v huv => ?_, ?_⟩
    · rw [liftSlice_convexComb]
      constructor <;> nlinarith [(hz₀.1 v).1, (hz₀.1 v).2, (hz₁.1 v).1, (hz₁.1 v).2]
    · rw [liftSlice_convexComb, liftSlice_convexComb]
      nlinarith [hz₀.2.1 u v huv, hz₁.2.1 u v huv]
    · rw [liftSlice_convexComb, liftSlice_convexComb]
      nlinarith [hz₀.2.2, hz₁.2.2]

/-- Explicit unit-normal H-representation of `sliceSet (1/2)` with a strict interior point
constructed from a linear extension `f₀` with `rank f₀ x < rank f₀ y`. -/
lemma sliceSet_half_HPolytope {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] {m : ℕ}
    {x y : P} (hxy : x ≠ y) (eQ : Fin (m + 2) ≃ {v : P // v ≠ y})
    (f₀ : LinExt P) (hf₀ : rank f₀ x < rank f₀ y) :
    ∃ (M : ℕ) (u : Fin M → (Fin (m + 2) → ℝ)) (c : Fin M → ℝ) (z₀ : Fin (m + 2) → ℝ),
      (∀ i, vdot (u i) (u i) = 1) ∧
      (∃ R : ℝ, ∀ z : Fin (m + 2) → ℝ, (∀ i, vdot (u i) z ≤ c i) → ∀ r, |z r| ≤ R) ∧
      (∀ i, vdot (u i) z₀ < c i) ∧
      {z : Fin (m + 2) → ℝ | ∀ i, vdot (u i) z ≤ c i} = sliceSet hxy eQ (1 / 2) := by
  classical
  let d := m + 2
  let rx : Fin d := eQ.symm ⟨x, hxy⟩
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let diffUnit (r₁ r₂ : Fin d) : Fin d → ℝ :=
    (1 / s2) • (Pi.single r₁ 1 - Pi.single r₂ 1)
  have hdiffUnit_dot : ∀ (r₁ r₂ : Fin d) (z : Fin d → ℝ),
      vdot (diffUnit r₁ r₂) z = (z r₁ - z r₂) / s2 := by
    intro r₁ r₂ z
    dsimp only [diffUnit]
    rw [vdot_smul_left, vdot_sub_left]
    have h1 : vdot (Pi.single r₁ (1 : ℝ) : Fin d → ℝ) z = z r₁ := by
      dsimp only [vdot]
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : vdot (Pi.single r₂ (1 : ℝ) : Fin d → ℝ) z = z r₂ := by
      dsimp only [vdot]
      rw [Finset.sum_eq_single r₂]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]; ring
  have hdiffUnit_norm : ∀ {r₁ r₂ : Fin d}, r₁ ≠ r₂ →
      vdot (diffUnit r₁ r₂) (diffUnit r₁ r₂) = 1 := by
    intro r₁ r₂ hne
    rw [hdiffUnit_dot]
    simp only [diffUnit, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
    field_simp [hs2_pos.ne']
    linarith [hs2_sq]
  -- Collect all unit-normal constraints in a `Finset`.
  let C_low : Finset ((Fin d → ℝ) × ℝ) :=
    Finset.univ.image fun r : Fin d => (-(Pi.single r (1 : ℝ) : Fin d → ℝ), (0 : ℝ))
  let C_high : Finset ((Fin d → ℝ) × ℝ) :=
    Finset.univ.image fun r : Fin d => ((Pi.single r (1 : ℝ) : Fin d → ℝ), (1 : ℝ))
  let C_yhigh : Finset ((Fin d → ℝ) × ℝ) := {((Pi.single rx (1 : ℝ) : Fin d → ℝ), (1 / 2 : ℝ))}
  let C_ord : Finset ((Fin d → ℝ) × ℝ) :=
    ((Finset.univ : Finset (Fin d × Fin d)).filter fun p => (eQ p.1).1 < (eQ p.2).1).image
      fun p => (diffUnit p.1 p.2, (0 : ℝ))
  let C_lty : Finset ((Fin d → ℝ) × ℝ) :=
    ((Finset.univ : Finset (Fin d)).filter fun r => (eQ r).1 < y ∧ r ≠ rx).image
      fun r => (diffUnit r rx, 1 / (2 * s2))
  let C_gty : Finset ((Fin d → ℝ) × ℝ) :=
    ((Finset.univ : Finset (Fin d)).filter fun r => y < (eQ r).1).image
      fun r => (diffUnit rx r, -(1 / (2 * s2)))
  let Cons : Finset ((Fin d → ℝ) × ℝ) :=
    C_low ∪ C_high ∪ C_yhigh ∪ C_ord ∪ C_lty ∪ C_gty
  let M := Cons.card
  let eC : Fin M ≃ Cons := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let u : Fin M → (Fin d → ℝ) := fun i => (eC i).1.1
  let c : Fin M → ℝ := fun i => (eC i).1.2
  have hsingle_dot : ∀ (r : Fin d) (z : Fin d → ℝ),
      vdot (Pi.single r (1 : ℝ) : Fin d → ℝ) z = z r := fun r z => by
    dsimp only [vdot]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hu_unit : ∀ i : Fin M, vdot (u i) (u i) = 1 := by
    intro i
    have hmem := (eC i).2
    change vdot (eC i).1.1 (eC i).1.1 = 1
    simp only [Cons, Finset.mem_union] at hmem
    rcases hmem with (((((h | h) | h) | h) | h) | h)
    · obtain ⟨r, _, heq⟩ := Finset.mem_image.mp h
      rw [← heq]; dsimp only
      rw [vdot_neg_left, vdot_neg_right, neg_neg, hsingle_dot, Pi.single_eq_same]
    · obtain ⟨r, _, heq⟩ := Finset.mem_image.mp h
      rw [← heq]; dsimp only
      rw [hsingle_dot, Pi.single_eq_same]
    · rw [Finset.mem_singleton.mp h]; dsimp only
      rw [hsingle_dot, Pi.single_eq_same]
    · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h
      have hlt : (eQ p.1).1 < (eQ p.2).1 := (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := fun hEq => ne_of_lt hlt (by rw [hEq])
      rw [← heq]; exact hdiffUnit_norm hne
    · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h
      have hne : r ≠ rx := (Finset.mem_filter.mp hr).2.2
      rw [← heq]; exact hdiffUnit_norm hne
    · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h
      have hgt : y < (eQ r).1 := (Finset.mem_filter.mp hr).2
      have hne : rx ≠ r := fun hEq => by
        have hx_eq : (eQ r).1 = x := by rw [← hEq]; simp [rx]
        have hlt_xy : rank f₀ y < rank f₀ x := by
          rw [← hx_eq]; exact rank_strictMono f₀ hgt
        omega
      rw [← heq]; exact hdiffUnit_norm hne
  -- Equivalence `{z | ∀ i, vdot (u i) z ≤ c i} = sliceSet hxy eQ (1 / 2)`.
  have hset_eq : {z : Fin d → ℝ | ∀ i, vdot (u i) z ≤ c i} = sliceSet hxy eQ (1 / 2) := by
    ext z
    simp only [Set.mem_ofPred_eq, sliceSet]
    have hall_iff : (∀ i : Fin M, vdot (u i) z ≤ c i) ↔
        ∀ p ∈ Cons, vdot p.1 z ≤ p.2 := by
      constructor
      · intro h p hp; exact h (eC.symm ⟨p, hp⟩) |> fun h1 => by simpa [u, c] using h1
      · intro h i; exact h (eC i).1 (eC i).2
    rw [hall_iff]
    constructor
    · intro h
      have hlow : ∀ r : Fin d, 0 ≤ z r := fun r => by
        have h1 := h (-Pi.single r 1, 0) (by
          simp only [Cons, Finset.mem_union]; left; left; left; left; left
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        rw [vdot_neg_left, hsingle_dot] at h1; linarith
      have hhigh : ∀ r : Fin d, z r ≤ 1 := fun r => by
        have h1 := h (Pi.single r 1, 1) (by
          simp only [Cons, Finset.mem_union]; left; left; left; left; right
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        rw [hsingle_dot] at h1; exact h1
      have hyhigh : z rx ≤ 1 / 2 := by
        have h1 := h (Pi.single rx 1, 1 / 2) (by
          simp only [Cons, Finset.mem_union]; left; left; left; right
          exact Finset.mem_singleton_self _)
        rw [hsingle_dot] at h1; exact h1
      refine ⟨fun v => ?_, fun a b hab => ?_, ?_⟩
      · dsimp only [liftSlice]
        split_ifs with hv
        · constructor <;> linarith [hlow rx, hyhigh]
        · exact ⟨hlow _, hhigh _⟩
      · dsimp only [liftSlice]
        by_cases ha : a = y <;> by_cases hb : b = y <;> simp only [ha, hb, ↓reduceDIte]
        · subst ha hb; exact absurd hab (lt_irrefl _)
        · -- `a = y < b` (`b ≠ y`)
          subst ha
          let rb : Fin d := eQ.symm ⟨b, hb⟩
          have hmem : (diffUnit rx rb, -(1 / (2 * s2))) ∈ Cons := by
            simp only [Cons, Finset.mem_union]; right
            exact Finset.mem_image.mpr ⟨rb, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [rb] using hab⟩, rfl⟩
          have h1 := h _ hmem
          rw [hdiffUnit_dot] at h1
          have hmul : z rx - z rb ≤ -(1 / 2) := by
            have := mul_le_mul_of_nonneg_right h1 hs2_pos.le
            rw [div_mul_cancel₀ _ hs2_pos.ne'] at this
            have hrhs : -(1 / (2 * s2)) * s2 = -(1 / 2) := by field_simp [hs2_pos.ne']
            linarith
          change z rx + 1 / 2 ≤ z rb
          linarith
        · -- `a < b = y` (`a ≠ y`)
          subst hb
          let ra : Fin d := eQ.symm ⟨a, ha⟩
          by_cases hra : ra = rx
          · change z ra ≤ z rx + 1 / 2; rw [hra]; linarith
          · have hmem : (diffUnit ra rx, 1 / (2 * s2)) ∈ Cons := by
              simp only [Cons, Finset.mem_union]; left; right
              exact Finset.mem_image.mpr ⟨ra, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa [ra] using hab, hra⟩, rfl⟩
            have h1 := h _ hmem
            rw [hdiffUnit_dot] at h1
            have hmul : z ra - z rx ≤ 1 / 2 := by
              have := mul_le_mul_of_nonneg_right h1 hs2_pos.le
              rw [div_mul_cancel₀ _ hs2_pos.ne'] at this
              have hrhs : 1 / (2 * s2) * s2 = 1 / 2 := by field_simp [hs2_pos.ne']
              linarith
            change z ra ≤ z rx + 1 / 2
            linarith
        · -- `a < b`, both `≠ y`
          let ra : Fin d := eQ.symm ⟨a, ha⟩
          let rb : Fin d := eQ.symm ⟨b, hb⟩
          have hmem : (diffUnit ra rb, 0) ∈ Cons := by
            simp only [Cons, Finset.mem_union]; left; left; right
            exact Finset.mem_image.mpr ⟨(ra, rb), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [ra, rb] using hab⟩, rfl⟩
          have h1 := h _ hmem
          rw [hdiffUnit_dot] at h1
          have hmul : z ra - z rb ≤ 0 := by
            have := mul_le_mul_of_nonneg_right h1 hs2_pos.le
            rw [div_mul_cancel₀ _ hs2_pos.ne', zero_mul] at this
            exact this
          change z ra ≤ z rb
          linarith
      · dsimp only [liftSlice]; simp only [hxy, ↓reduceDIte]; norm_num
    · rintro ⟨hbnd, hord, _⟩ p hp
      simp only [Cons, Finset.mem_union] at hp
      rcases hp with (((((h | h) | h) | h) | h) | h)
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
        dsimp only
        rw [vdot_neg_left, hsingle_dot]
        have h1 := (hbnd (eQ r).1).1
        dsimp only [liftSlice] at h1
        simp only [(eQ r).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
        linarith
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
        dsimp only
        rw [hsingle_dot]
        have h1 := (hbnd (eQ r).1).2
        dsimp only [liftSlice] at h1
        simp only [(eQ r).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
        exact h1
      · rw [Finset.mem_singleton.mp h]; dsimp only
        rw [hsingle_dot]
        have h1 := (hbnd y).2
        dsimp only [liftSlice] at h1
        simp only [↓reduceDIte] at h1
        linarith
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        dsimp only
        rw [hdiffUnit_dot]
        have hlt := (Finset.mem_filter.mp hq).2
        have h1 := hord _ _ hlt
        dsimp only [liftSlice] at h1
        simp only [(eQ q.1).2, (eQ q.2).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs2_pos.le
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
        dsimp only
        rw [hdiffUnit_dot]
        have hlt := (Finset.mem_filter.mp hr).2.1
        have h1 := hord _ _ hlt
        dsimp only [liftSlice] at h1
        simp only [(eQ r).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
        have hle : z r - z rx ≤ 1 / 2 := by linarith
        have hdiv := div_le_div_of_nonneg_right hle hs2_pos.le
        have hrhs : (1 / 2 : ℝ) / s2 = 1 / (2 * s2) := by ring
        linarith
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
        dsimp only
        rw [hdiffUnit_dot]
        have hgt := (Finset.mem_filter.mp hr).2
        have h1 := hord _ _ hgt
        dsimp only [liftSlice] at h1
        simp only [(eQ r).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
        have hle : z rx - z r ≤ -(1 / 2) := by linarith
        have := div_le_div_of_nonneg_right hle hs2_pos.le
        have hrhs : -(1 / 2 : ℝ) / s2 = -(1 / (2 * s2)) := by field_simp [hs2_pos.ne']
        linarith
  -- Construct the strict interior point `z₀` from `f₀`.
  let n := Fintype.card P
  let a := rank f₀ x
  let b := rank f₀ y
  have ha_pos : 1 ≤ a := rank_pos f₀ x
  have hab : a < b := hf₀
  have hb_le : b ≤ n := rank_le_card f₀ y
  let valA : ℝ := (a : ℝ) / (4 * ((a : ℝ) + 1))
  let val (k : ℕ) : ℝ :=
    if k ≤ a then (k : ℝ) / (4 * ((a : ℝ) + 1))
    else if k ≤ b then valA + (((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (1 / 2)
    else (valA + 1 / 2) + (((k : ℝ) - (b : ℝ)) / ((n : ℝ) - (b : ℝ) + 1)) * (1 - (valA + 1 / 2))
  have hvalA_pos : 0 < valA := by
    dsimp only [valA]; positivity
  have hvalA_lt : valA < 1 / 4 := by
    dsimp only [valA]
    have hden : (0 : ℝ) < 4 * ((a : ℝ) + 1) := by positivity
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hval_b : val b = valA + 1 / 2 := by
    have h1 : ¬ (b ≤ a) := by omega
    have hba : (b : ℝ) - (a : ℝ) ≠ 0 := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
    simp only [val, h1, le_refl, ↓reduceIte, div_self hba, one_mul]
  have hval_a : val a = valA := by
    simp only [val, le_refl, ↓reduceIte, valA]
  have hval_pos : ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < val k := by
    intro k hk1 hkn
    dsimp only [val]
    split_ifs with h1 h2
    · have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      positivity
    · have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
        have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
        linarith
      have hka : (0 : ℝ) < (k : ℝ) - (a : ℝ) := by
        have : (a : ℝ) < (k : ℝ) := by exact_mod_cast (show a < k by omega)
        linarith
      have : 0 < (((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (1 / 2) := by positivity
      linarith
    · have hnb : (0 : ℝ) < (n : ℝ) - (b : ℝ) + 1 := by
        have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb_le
        linarith
      have hkb : (0 : ℝ) < (k : ℝ) - (b : ℝ) := by
        have : (b : ℝ) < (k : ℝ) := by exact_mod_cast (show b < k by omega)
        linarith
      have hrem : 0 < 1 - (valA + 1 / 2) := by linarith
      have : 0 < (((k : ℝ) - (b : ℝ)) / ((n : ℝ) - (b : ℝ) + 1)) * (1 - (valA + 1 / 2)) := by
        positivity
      linarith
  have hval_lt1 : ∀ k : ℕ, 1 ≤ k → k ≤ n → val k < 1 := by
    intro k hk1 hkn
    dsimp only [val]
    split_ifs with h1 h2
    · have hka : (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
      have hden : (0 : ℝ) < 4 * ((a : ℝ) + 1) := by positivity
      have hle : (k : ℝ) / (4 * ((a : ℝ) + 1)) ≤ valA := div_le_div_of_nonneg_right hka hden.le
      linarith
    · have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
        have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
        linarith
      have hkb : (k : ℝ) - (a : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
        linarith
      have hfrac : ((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) ≤ 1 := (div_le_one hba).mpr hkb
      linarith
    · have hnb : (0 : ℝ) < (n : ℝ) - (b : ℝ) + 1 := by
        have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb_le
        linarith
      have hkn' : (k : ℝ) - (b : ℝ) < (n : ℝ) - (b : ℝ) + 1 := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        linarith
      have hfrac : ((k : ℝ) - (b : ℝ)) / ((n : ℝ) - (b : ℝ) + 1) < 1 := (div_lt_one hnb).mpr hkn'
      have hrem : 0 < 1 - (valA + 1 / 2) := by linarith
      nlinarith
  have hval_strict : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ < k₂ → k₂ ≤ n → val k₁ < val k₂ := by
    intro k₁ k₂ hk1 hlt hkn
    have hstep : ∀ k : ℕ, 1 ≤ k → k < n → val k < val (k + 1) := by
      intro k hk1' hkn'
      dsimp only [val]
      by_cases h1 : k + 1 ≤ a
      · have h1' : k ≤ a := by omega
        simp only [h1, h1', ↓reduceIte]
        have hden : (0 : ℝ) < 4 * ((a : ℝ) + 1) := by positivity
        exact div_lt_div_of_pos_right (by push_cast; linarith) hden
      · by_cases h2 : k ≤ a
        · have hka : k = a := by omega
          have h2b : k + 1 ≤ b := by omega
          simp only [h2, h1, h2b, ↓reduceIte]
          have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
            have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
            linarith
          have hka_eq : (k : ℝ) / (4 * ((a : ℝ) + 1)) = valA := by rw [hka]
          have hnum : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - (a : ℝ) := by
            rw [hka]; push_cast; linarith
          rw [hka_eq]
          have : 0 < ((((k + 1 : ℕ) : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (1 / 2) := by
            positivity
          linarith
        · by_cases h3 : k + 1 ≤ b
          · have h3' : k ≤ b := by omega
            simp only [h2, h1, h3, h3', ↓reduceIte]
            have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
              have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
              linarith
            have : ((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) <
                (((k + 1 : ℕ) : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) :=
              div_lt_div_of_pos_right (by push_cast; linarith) hba
            linarith
          · by_cases h4 : k ≤ b
            · have hkb : k = b := by omega
              simp only [h2, h1, h4, h3, ↓reduceIte]
              have hba : (b : ℝ) - (a : ℝ) ≠ 0 := by
                have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
                linarith
              have hnb : (0 : ℝ) < (n : ℝ) - (b : ℝ) + 1 := by
                have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb_le
                linarith
              have hrem : 0 < 1 - (valA + 1 / 2) := by linarith
              rw [hkb, div_self hba, one_mul]
              have hnum : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) - (b : ℝ) := by push_cast; linarith
              have : 0 < ((((b + 1 : ℕ) : ℝ) - (b : ℝ)) / ((n : ℝ) - (b : ℝ) + 1)) *
                  (1 - (valA + 1 / 2)) := by positivity
              linarith
            · simp only [h2, h1, h4, h3, ↓reduceIte]
              have hnb : (0 : ℝ) < (n : ℝ) - (b : ℝ) + 1 := by
                have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb_le
                linarith
              have hrem : 0 < 1 - (valA + 1 / 2) := by linarith
              have : ((k : ℝ) - (b : ℝ)) / ((n : ℝ) - (b : ℝ) + 1) <
                  (((k + 1 : ℕ) : ℝ) - (b : ℝ)) / ((n : ℝ) - (b : ℝ) + 1) :=
                div_lt_div_of_pos_right (by push_cast; linarith) hnb
              nlinarith
    -- Iterate `hstep` from `k₁` to `k₂`.
    have hdiff : ∀ t : ℕ, k₁ + t + 1 ≤ n → val k₁ < val (k₁ + t + 1) := by
      intro t
      induction t with
      | zero => intro hle; exact hstep k₁ hk1 (by omega)
      | succ t ih =>
        intro hle
        exact lt_trans (ih (by omega)) (hstep (k₁ + t + 1) (by omega) (by omega))
    have hrew : k₂ = k₁ + (k₂ - k₁ - 1) + 1 := by omega
    rw [hrew]
    exact hdiff (k₂ - k₁ - 1) (by omega)
  let z₀ : Fin d → ℝ := fun r => val (rank f₀ (eQ r).1)
  have hz₀_rx : z₀ rx = valA := by
    dsimp only [z₀, rx]; simp [a, hval_a]
  have hz₀_strict : ∀ i : Fin M, vdot (u i) z₀ < c i := by
    intro i
    have hmem := (eC i).2
    change vdot (eC i).1.1 z₀ < (eC i).1.2
    simp only [Cons, Finset.mem_union] at hmem
    rcases hmem with (((((h | h) | h) | h) | h) | h)
    · obtain ⟨r, _, heq⟩ := Finset.mem_image.mp h
      rw [← heq]; dsimp only
      rw [vdot_neg_left, hsingle_dot]
      linarith [hval_pos (rank f₀ (eQ r).1) (rank_pos f₀ _) (rank_le_card f₀ _)]
    · obtain ⟨r, _, heq⟩ := Finset.mem_image.mp h
      rw [← heq]; dsimp only
      rw [hsingle_dot]
      exact hval_lt1 (rank f₀ (eQ r).1) (rank_pos f₀ _) (rank_le_card f₀ _)
    · rw [Finset.mem_singleton.mp h]; dsimp only
      rw [hsingle_dot, hz₀_rx]
      linarith
    · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h
      rw [← heq]; dsimp only
      rw [hdiffUnit_dot]
      have hlt := rank_strictMono f₀ (Finset.mem_filter.mp hq).2
      have hvlt := hval_strict _ _ (rank_pos f₀ _) hlt (rank_le_card f₀ _)
      exact div_neg_of_neg_of_pos (by linarith) hs2_pos
    · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h
      rw [← heq]; dsimp only
      rw [hdiffUnit_dot, hz₀_rx]
      have hlt := rank_strictMono f₀ (Finset.mem_filter.mp hr).2.1
      have hvlt := hval_strict _ _ (rank_pos f₀ _) hlt (rank_le_card f₀ _)
      rw [hval_b] at hvlt
      have hsub : z₀ r - valA < 1 / 2 := by linarith
      have hdiv := div_lt_div_of_pos_right hsub hs2_pos
      have hrhs : (1 / 2 : ℝ) / s2 = 1 / (2 * s2) := by ring
      linarith
    · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h
      rw [← heq]; dsimp only
      rw [hdiffUnit_dot, hz₀_rx]
      have hgt := rank_strictMono f₀ (Finset.mem_filter.mp hr).2
      have hvlt := hval_strict _ _ (rank_pos f₀ _) hgt (rank_le_card f₀ _)
      rw [hval_b] at hvlt
      have hsub : valA - z₀ r < -(1 / 2) := by linarith
      have := div_lt_div_of_pos_right hsub hs2_pos
      have hrhs : -(1 / 2 : ℝ) / s2 = -(1 / (2 * s2)) := by field_simp [hs2_pos.ne']
      linarith
  refine ⟨M, u, c, z₀, hu_unit, ⟨1, fun z hz r => ?_⟩, hz₀_strict, hset_eq⟩
  have hz_mem : z ∈ sliceSet hxy eQ (1 / 2) := by rw [← hset_eq]; exact hz
  have h1 := hz_mem.1 (eQ r).1
  dsimp only [liftSlice] at h1
  simp only [(eQ r).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
  rw [abs_le]; constructor <;> linarith

/-- The open cell of `sliceSet t` corresponding to a linear extension `f` with `rank f x < rank f y`. -/
def cellSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] {d : ℕ}
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y})
    (f : LinExt P) (t : ℝ) : Set (Fin d → ℝ) :=
  {z | (∀ v : P, 0 < liftSlice hxy eQ z t v ∧ liftSlice hxy eQ z t v < 1) ∧
       (∀ u v : P, rank f u < rank f v → liftSlice hxy eQ z t u < liftSlice hxy eQ z t v)}

lemma measurableSet_cellSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] {d : ℕ}
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y})
    (f : LinExt P) (t : ℝ) : MeasurableSet (cellSet hxy eQ f t) := by
  have hcont : ∀ v : P, Continuous (fun z : Fin d → ℝ => liftSlice hxy eQ z t v) := fun v => by
    dsimp only [liftSlice]
    split_ifs
    · exact (continuous_apply _).add continuous_const
    · exact continuous_apply _
  have heq : cellSet hxy eQ f t =
      (⋂ v : P, {z | 0 < liftSlice hxy eQ z t v} ∩ {z | liftSlice hxy eQ z t v < 1}) ∩
      (⋂ u : P, ⋂ v : P, if rank f u < rank f v
        then {z | liftSlice hxy eQ z t u < liftSlice hxy eQ z t v} else Set.univ) := by
    ext z
    simp only [cellSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u v => ?_⟩
      split_ifs with h
      · exact h2 u v h
      · trivial
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u v huv => ?_⟩
      have := h2 u v
      simpa [huv] using this
  rw [heq]
  refine (MeasurableSet.iInter fun v =>
    (isOpen_lt continuous_const (hcont v)).measurableSet.inter
    (isOpen_lt (hcont v) continuous_const).measurableSet).inter ?_
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  split_ifs
  · exact (isOpen_lt (hcont u) (hcont v)).measurableSet
  · exact MeasurableSet.univ

/-- Volume of a single cell `cellSet f t`: equals `t^{j-1} (1 - t)^{n - j} / ((j - 1)! (n - j)!)`
where `j = rank f y - rank f x`. -/
lemma volume_cellSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] {d : ℕ}
    (hd : d + 1 = Fintype.card P)
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y})
    (f : LinExt P) (hf : rank f x < rank f y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    volume (cellSet hxy eQ f t) =
      ENNReal.ofReal (t ^ (rank f y - rank f x - 1) * (1 - t) ^ (Fintype.card P - (rank f y - rank f x)) /
        ((Nat.factorial (rank f y - rank f x - 1) : ℝ) *
         (Nat.factorial (Fintype.card P - (rank f y - rank f x)) : ℝ))) := by
  classical
  let n := Fintype.card P
  let a := (f.1 x).val
  let b := (f.1 y).val
  have ha_lt_b : a < b := by
    have := (rank_lt_rank_iff f x y).mp hf
    exact Fin.lt_def.mp this
  have hb_lt_n : b < n := (f.1 y).isLt
  let j := b - a
  have hj_eq : j = rank f y - rank f x := by unfold rank; dsimp only [j, a, b]; omega
  rw [← hj_eq]
  let d₁ := j - 1
  let d₂ := n - j
  have hd_sum : d₁ + d₂ = d := by omega
  -- Explicit bijection `e_split : Fin d₁ ⊕ Fin d₂ ≃ Fin d` separating interior `(a, b)` and exterior `[0, a] ∪ (b, n)`.
  let toIdx : Fin d₁ ⊕ Fin d₂ → Fin n
    | Sum.inl k => ⟨a + 1 + k.val, by omega⟩
    | Sum.inr r => if hr : r.val ≤ a then ⟨r.val, by omega⟩ else ⟨r.val + j, by omega⟩
  have htoIdx_ne_b : ∀ s : Fin d₁ ⊕ Fin d₂, (toIdx s).val ≠ b := by
    rintro (k | r)
    · dsimp only [toIdx]; omega
    · dsimp only [toIdx]; split_ifs <;> (dsimp only; omega)
  have htoIdx_inj : Function.Injective toIdx := by
    rintro (k₁ | r₁) (k₂ | r₂) heq
    · have := congr_arg Fin.val heq; dsimp only [toIdx] at this
      exact congr_arg Sum.inl (Fin.ext (by omega))
    · have := congr_arg Fin.val heq; dsimp only [toIdx] at this
      split_ifs at this <;> (dsimp only at this; omega)
    · have := congr_arg Fin.val heq; dsimp only [toIdx] at this
      split_ifs at this <;> (dsimp only at this; omega)
    · have := congr_arg Fin.val heq; dsimp only [toIdx] at this
      split_ifs at this <;> (dsimp only at this; exact congr_arg Sum.inr (Fin.ext (by omega)))
  let toQ : Fin d₁ ⊕ Fin d₂ → {v : P // v ≠ y} := fun s =>
    ⟨f.1.symm (toIdx s), fun heq => htoIdx_ne_b s (by
      have := congr_arg f.1 heq
      simp only [Equiv.apply_symm_apply] at this
      exact congr_arg Fin.val this)⟩
  have htoQ_inj : Function.Injective toQ := fun s₁ s₂ heq =>
    htoIdx_inj (f.1.symm.injective (congr_arg Subtype.val heq))
  let toFin : Fin d₁ ⊕ Fin d₂ → Fin d := fun s => eQ.symm (toQ s)
  have htoFin_inj : Function.Injective toFin := eQ.symm.injective.comp htoQ_inj
  have hcard_eq : Fintype.card (Fin d₁ ⊕ Fin d₂) = Fintype.card (Fin d) := by
    simp [hd_sum]
  let e_split : Fin d₁ ⊕ Fin d₂ ≃ Fin d :=
    Equiv.ofBijective toFin ⟨htoFin_inj, (Fintype.bijective_iff_injective_and_card toFin).mpr
      ⟨htoFin_inj, hcard_eq⟩ |>.2⟩
  -- Key position facts: `e_split (Sum.inr ⟨a, _⟩) = eQ.symm ⟨x, hxy⟩`.
  let ra : Fin d₂ := ⟨a, by omega⟩
  have hra_eq : e_split (Sum.inr ra) = eQ.symm ⟨x, hxy⟩ := by
    change eQ.symm (toQ (Sum.inr ra)) = eQ.symm ⟨x, hxy⟩
    congr 1; apply Subtype.ext
    change f.1.symm (toIdx (Sum.inr ra)) = x
    have hidx : toIdx (Sum.inr ra) = f.1 x := by
      ext; simp [toIdx, ra, a]
    rw [hidx, Equiv.symm_apply_apply]
  -- Pull back `cellSet` through `(piCongrLeft e_split) ∘ (sumPiEquivProdPi).symm`.
  let Φ₁ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm
  let Φ₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e_split
  let Φ := Φ₁.trans Φ₂
  have hΦ_pres : MeasurePreserving Φ (volume.prod volume) volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) e_split).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ))
  have hvol1 : volume (cellSet hxy eQ f t) = (volume.prod volume) (Φ ⁻¹' cellSet hxy eQ f t) :=
    (hΦ_pres.measure_preimage_equiv (cellSet hxy eQ f t)).symm
  rw [hvol1]
  -- Translate `w : Fin d₂ → ℝ` by `shift r = if r.val ≤ a then 0 else t` (so `w' r = w r - shift r`),
  -- and shear `u : Fin d₁ → ℝ` by `fun _ => w a` (so `u' k = u k - w a`).
  let shift : Fin d₂ → ℝ := fun r => if r.val ≤ a then 0 else t
  let S_prod : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :=
    openSimplex d₁ t ×ˢ openSimplex d₂ (1 - t)
  let ψ : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) → (Fin d₁ → ℝ) × (Fin d₂ → ℝ) :=
    fun p => (p.1 - (fun _ => p.2 ra), p.2 - shift)
  have hpre_eq : Φ ⁻¹' cellSet hxy eQ f t = ψ ⁻¹' S_prod := by
    ext ⟨u, w⟩
    -- Helper: value of `Φ (u, w)` at `e_split s`, and `liftSlice (Φ (u, w)) t` at `f.1.symm k`!
    have hΦ_app : ∀ s : Fin d₁ ⊕ Fin d₂, Φ (u, w) (e_split s) = Φ₁ (u, w) s := fun s => by
      change Equiv.piCongrLeft (fun _ : Fin d => ℝ) e_split (Φ₁ (u, w)) (e_split s) = Φ₁ (u, w) s
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin d => ℝ) e_split (Φ₁ (u, w)) s
    have hval_inl : ∀ k : Fin d₁,
        liftSlice hxy eQ (Φ (u, w)) t (f.1.symm ⟨a + 1 + k.val, by omega⟩) = u k := by
      intro k
      have hne : f.1.symm ⟨a + 1 + k.val, by omega⟩ ≠ y := (toQ (Sum.inl k)).2
      dsimp only [liftSlice]
      simp only [hne, ↓reduceDIte]
      have heq_idx : eQ.symm ⟨f.1.symm ⟨a + 1 + k.val, by omega⟩, hne⟩ = e_split (Sum.inl k) := rfl
      rw [heq_idx, hΦ_app]
      rfl
    have hval_inr : ∀ r : Fin d₂,
        liftSlice hxy eQ (Φ (u, w)) t (f.1.symm (toIdx (Sum.inr r))) = w r := by
      intro r
      have hne : f.1.symm (toIdx (Sum.inr r)) ≠ y := (toQ (Sum.inr r)).2
      dsimp only [liftSlice]
      simp only [hne, ↓reduceDIte]
      have heq_idx : eQ.symm ⟨f.1.symm (toIdx (Sum.inr r)), hne⟩ = e_split (Sum.inr r) := rfl
      rw [heq_idx, hΦ_app]
      rfl
    have hval_x : liftSlice hxy eQ (Φ (u, w)) t x = w ra := by
      dsimp only [liftSlice]
      simp only [hxy, ↓reduceDIte]
      rw [← hra_eq, hΦ_app]
      rfl
    have hval_y : liftSlice hxy eQ (Φ (u, w)) t y = w ra + t := by
      dsimp only [liftSlice]
      simp only [↓reduceDIte]
      rw [← hra_eq, hΦ_app]
      rfl
    -- Also write `liftSlice` at any `f.1.symm p` (`p : Fin n`) cleanly:
    have hval_any : ∀ p : Fin n,
        liftSlice hxy eQ (Φ (u, w)) t (f.1.symm p) =
          if hp1 : p.val ≤ a then w ⟨p.val, by omega⟩
          else if hp2 : p.val < b then u ⟨p.val - a - 1, by omega⟩
          else if hp3 : p.val = b then w ra + t
          else w ⟨p.val - j, by omega⟩ := by
      intro p
      by_cases hp1 : p.val ≤ a
      · simp only [hp1, ↓reduceDIte]
        have hidx : toIdx (Sum.inr ⟨p.val, by omega⟩) = p := by ext; simp [toIdx, hp1]
        conv_lhs => rw [← hidx]
        exact hval_inr ⟨p.val, by omega⟩
      · simp only [hp1, ↓reduceDIte]
        by_cases hp2 : p.val < b
        · simp only [hp2, ↓reduceDIte]
          have hrew : p = ⟨a + 1 + (p.val - a - 1), by omega⟩ := by ext; dsimp; omega
          conv_lhs => rw [hrew]
          exact hval_inl ⟨p.val - a - 1, by omega⟩
        · simp only [hp2, ↓reduceDIte]
          by_cases hp3 : p.val = b
          · simp only [hp3, ↓reduceDIte]
            have hp_eq : p = f.1 y := Fin.ext hp3
            rw [hp_eq, Equiv.symm_apply_apply]
            exact hval_y
          · simp only [hp3, ↓reduceDIte]
            have hnot : ¬ (p.val - j ≤ a) := by omega
            have hidx : toIdx (Sum.inr ⟨p.val - j, by omega⟩) = p := by
              ext; simp only [toIdx, hnot, ↓reduceDIte]; omega
            conv_lhs => rw [← hidx]
            exact hval_inr ⟨p.val - j, by omega⟩
    simp only [Set.mem_preimage, cellSet, S_prod, Set.mem_prod, openSimplex, Set.mem_ofPred_eq,
      ψ, Pi.sub_apply]
    constructor
    · rintro ⟨hbnd, hord⟩
      refine ⟨⟨fun k => ?_, fun k₁ k₂ hk => ?_⟩, ⟨fun r => ?_, fun r₁ r₂ hr => ?_⟩⟩
      · have h1 := hord x (f.1.symm ⟨a + 1 + k.val, by omega⟩) (by
          unfold rank; simp only [Equiv.apply_symm_apply]; omega)
        have h2 := hord (f.1.symm ⟨a + 1 + k.val, by omega⟩) y (by
          unfold rank; simp only [Equiv.apply_symm_apply]; omega)
        rw [hval_x, hval_inl k] at h1
        rw [hval_y, hval_inl k] at h2
        constructor <;> linarith
      · have h1 := hord (f.1.symm ⟨a + 1 + k₁.val, by omega⟩) (f.1.symm ⟨a + 1 + k₂.val, by omega⟩)
          (by unfold rank; simp only [Equiv.apply_symm_apply]; have := Fin.lt_def.mp hk; omega)
        rw [hval_inl k₁, hval_inl k₂] at h1
        change u k₁ - w ra < u k₂ - w ra
        linarith
      · dsimp only [shift]
        split_ifs with hr
        · have hb1 := hbnd (f.1.symm (toIdx (Sum.inr r)))
          rw [hval_inr r] at hb1
          have hle_y : w r + t < 1 := by
            by_cases hreq : r.val = a
            · have hr_eq : r = ra := Fin.ext hreq
              rw [hr_eq]; linarith [(hbnd y).2, hval_y]
            · have hlt := hord (f.1.symm (toIdx (Sum.inr r))) y (by
                unfold rank; simp only [Equiv.apply_symm_apply, toIdx, hr, ↓reduceDIte]; omega)
              rw [hval_inr r, hval_y] at hlt
              have hrx_lt : w r < w ra := by
                have hlt2 := hord (f.1.symm (toIdx (Sum.inr r))) x (by
                  unfold rank; simp only [Equiv.apply_symm_apply, toIdx, hr, ↓reduceDIte]; omega)
                rw [hval_inr r, hval_x] at hlt2; exact hlt2
              linarith [(hbnd y).2, hval_y]
          constructor <;> linarith [hb1.1]
        · have hb1 := hbnd (f.1.symm (toIdx (Sum.inr r)))
          rw [hval_inr r] at hb1
          have hgt_y := hord y (f.1.symm (toIdx (Sum.inr r))) (by
            unfold rank; simp only [Equiv.apply_symm_apply, toIdx, hr, ↓reduceDIte]; omega)
          rw [hval_y, hval_inr r] at hgt_y
          have hra_pos : 0 < w ra := by
            have := (hbnd x).1; rwa [hval_x] at this
          constructor <;> linarith [hb1.2]
      · change w r₁ - shift r₁ < w r₂ - shift r₂
        dsimp only [shift]
        have hlt_val : r₁.val < r₂.val := Fin.lt_def.mp hr
        by_cases h1 : r₁.val ≤ a <;> by_cases h2 : r₂.val ≤ a <;> simp only [h1, h2, ↓reduceIte]
        · have hord' := hord (f.1.symm (toIdx (Sum.inr r₁))) (f.1.symm (toIdx (Sum.inr r₂))) (by
            unfold rank; simp only [Equiv.apply_symm_apply, toIdx, h1, h2, ↓reduceDIte]; omega)
          rw [hval_inr r₁, hval_inr r₂] at hord'; linarith
        · have hord_y := hord y (f.1.symm (toIdx (Sum.inr r₂))) (by
            unfold rank; simp only [Equiv.apply_symm_apply, toIdx, h2, ↓reduceDIte]; omega)
          rw [hval_y, hval_inr r₂] at hord_y
          by_cases h1a : r₁.val = a
          · have : r₁ = ra := Fin.ext h1a
            rw [this]; linarith
          · have hord_x := hord (f.1.symm (toIdx (Sum.inr r₁))) x (by
              unfold rank; simp only [Equiv.apply_symm_apply, toIdx, h1, ↓reduceDIte]; omega)
            rw [hval_inr r₁, hval_x] at hord_x; linarith
        · omega
        · have hord' := hord (f.1.symm (toIdx (Sum.inr r₁))) (f.1.symm (toIdx (Sum.inr r₂))) (by
            unfold rank; simp only [Equiv.apply_symm_apply, toIdx, h1, h2, ↓reduceDIte]; omega)
          rw [hval_inr r₁, hval_inr r₂] at hord'; linarith
    · rintro ⟨⟨hu_bnd, hu_mono⟩, ⟨hw_bnd, hw_mono⟩⟩
      have hw_ra_bnd : 0 < w ra ∧ w ra < 1 - t := by
        have := hw_bnd ra; simp only [shift, ra, le_refl, ↓reduceIte, sub_zero] at this; exact this
      -- Show `p ↦ liftSlice (Φ (u, w)) t (f.1.symm p)` is strictly increasing in `(0, 1)`.
      have hstrict : StrictMono (fun p : Fin n => liftSlice hxy eQ (Φ (u, w)) t (f.1.symm p)) := by
        intro p₁ p₂ hp
        have hp_lt : p₁.val < p₂.val := Fin.lt_def.mp hp
        dsimp only
        rw [hval_any p₁, hval_any p₂]
        have hw_lt : ∀ {r₁ r₂ : Fin d₂}, r₁.val < r₂.val → w r₁ - shift r₁ < w r₂ - shift r₂ :=
          fun hlt => hw_mono (Fin.lt_def.mpr hlt)
        split_ifs with h1a h2a h2b h2e h1b h2a' h2b' h2e' h1e h2a'' h2b'' h2e''
        · have h := hw_lt (r₁ := ⟨p₁.val, by omega⟩) (r₂ := ⟨p₂.val, by omega⟩) hp_lt
          simp only [shift, h1a, h2a, ↓reduceIte, sub_zero] at h; exact h
        · have h1 : w ⟨p₁.val, by omega⟩ ≤ w ra := by
            by_cases heq : p₁.val = a
            · exact le_of_eq (congr_arg w (Fin.ext heq))
            · have h := hw_lt (r₁ := ⟨p₁.val, by omega⟩) (r₂ := ra) (by show p₁.val < a; omega)
              simp only [shift, h1a, ra, le_refl, ↓reduceIte, sub_zero] at h; exact h.le
          have h2 := (hu_bnd ⟨p₂.val - a - 1, by omega⟩).1
          linarith
        · have h1 : w ⟨p₁.val, by omega⟩ ≤ w ra := by
            by_cases heq : p₁.val = a
            · exact le_of_eq (congr_arg w (Fin.ext heq))
            · have h := hw_lt (r₁ := ⟨p₁.val, by omega⟩) (r₂ := ra) (by show p₁.val < a; omega)
              simp only [shift, h1a, ra, le_refl, ↓reduceIte, sub_zero] at h; exact h.le
          linarith
        · have hnot : ¬ (p₂.val - j ≤ a) := by omega
          have h := hw_lt (r₁ := ⟨p₁.val, by omega⟩) (r₂ := ⟨p₂.val - j, by omega⟩)
            (by show p₁.val < p₂.val - j; omega)
          simp only [shift, h1a, hnot, ↓reduceIte, sub_zero] at h; linarith
        · omega
        · have h := hu_mono (show (⟨p₁.val - a - 1, by omega⟩ : Fin d₁) < ⟨p₂.val - a - 1, by omega⟩
            by simp only [Fin.lt_def]; omega)
          simp only [Pi.sub_apply] at h; linarith
        · linarith [(hu_bnd ⟨p₁.val - a - 1, by omega⟩).2]
        · have hnot : ¬ (p₂.val - j ≤ a) := by omega
          have h := hw_lt (r₁ := ra) (r₂ := ⟨p₂.val - j, by omega⟩) (by show a < p₂.val - j; omega)
          simp only [shift, ra, le_refl, hnot, ↓reduceIte, sub_zero] at h
          linarith [(hu_bnd ⟨p₁.val - a - 1, by omega⟩).2]
        · omega
        · omega
        · omega
        · have hnot : ¬ (p₂.val - j ≤ a) := by omega
          have h := hw_lt (r₁ := ra) (r₂ := ⟨p₂.val - j, by omega⟩) (by show a < p₂.val - j; omega)
          simp only [shift, ra, le_refl, hnot, ↓reduceIte, sub_zero] at h; linarith
        · omega
        · omega
        · omega
        · have hnot1 : ¬ (p₁.val - j ≤ a) := by omega
          have hnot2 : ¬ (p₂.val - j ≤ a) := by omega
          have h := hw_lt (r₁ := ⟨p₁.val - j, by omega⟩) (r₂ := ⟨p₂.val - j, by omega⟩)
            (by show p₁.val - j < p₂.val - j; omega)
          simp only [shift, hnot1, hnot2, ↓reduceIte] at h; linarith
      refine ⟨fun v => ?_, fun v₁ v₂ hv => ?_⟩
      · have hv_eq : v = f.1.symm (f.1 v) := (Equiv.symm_apply_apply f.1 v).symm
        rw [hv_eq, hval_any (f.1 v)]
        split_ifs with h1 h2 h3
        · have hb := hw_bnd ⟨(f.1 v).val, by omega⟩
          simp only [shift, h1, ↓reduceIte, sub_zero] at hb
          constructor <;> linarith
        · have hb := hu_bnd ⟨(f.1 v).val - a - 1, by omega⟩
          constructor <;> linarith
        · constructor <;> linarith
        · have hnot : ¬ ((f.1 v).val - j ≤ a) := by omega
          have hb := hw_bnd ⟨(f.1 v).val - j, by omega⟩
          simp only [shift, hnot, ↓reduceIte] at hb
          constructor <;> linarith
      · have hv_lt : f.1 v₁ < f.1 v₂ := (rank_lt_rank_iff f v₁ v₂).mp hv
        have := hstrict hv_lt
        simpa using this
  rw [hpre_eq]
  -- Compute `(volume.prod volume) (ψ ⁻¹' S_prod)` by Fubini + translation invariance (`measure_preimage_add`).
  have hS_meas : MeasurableSet S_prod :=
    (measurableSet_openSimplex d₁ t).prod (measurableSet_openSimplex d₂ (1 - t))
  have hψ_meas : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.mpr fun k => ?_
      exact ((measurable_pi_apply k).comp measurable_fst).sub
        ((measurable_pi_apply ra).comp measurable_snd)
    · refine measurable_pi_iff.mpr fun r => ?_
      exact ((measurable_pi_apply r).comp measurable_snd).sub measurable_const
  rw [Measure.prod_apply_symm (hS_meas.preimage hψ_meas)]
  have hfiber : ∀ w : Fin d₂ → ℝ,
      volume ((fun u : Fin d₁ → ℝ => (u, w)) ⁻¹' (ψ ⁻¹' S_prod)) =
        if w - shift ∈ openSimplex d₂ (1 - t) then volume (openSimplex d₁ t) else 0 := by
    intro w
    by_cases hw : w - shift ∈ openSimplex d₂ (1 - t)
    · simp only [hw, ↓reduceIte]
      have hset : (fun u : Fin d₁ → ℝ => (u, w)) ⁻¹' (ψ ⁻¹' S_prod) =
          (fun u : Fin d₁ → ℝ => u + (fun _ => -w ra)) ⁻¹' openSimplex d₁ t := by
        ext u
        simp only [Set.mem_preimage, ψ, S_prod, Set.mem_prod, hw, and_true]
        have heq : u - (fun _ => w ra) = u + (fun _ => -w ra) := by
          ext k; simp [sub_eq_add_neg]
        rw [heq]
      rw [hset, measure_preimage_add_right]
    · simp only [hw, ↓reduceIte]
      have hemp : (fun u : Fin d₁ → ℝ => (u, w)) ⁻¹' (ψ ⁻¹' S_prod) = ∅ := by
        ext u; simp [ψ, S_prod, hw]
      rw [hemp, measure_empty]
  simp_rw [hfiber]
  have hmeas_pre : MeasurableSet {w : Fin d₂ → ℝ | w - shift ∈ openSimplex d₂ (1 - t)} :=
    (measurableSet_openSimplex d₂ (1 - t)).preimage (measurable_id.sub measurable_const)
  have hind : (fun w : Fin d₂ → ℝ =>
      if w - shift ∈ openSimplex d₂ (1 - t) then volume (openSimplex d₁ t) else 0) =
      Set.indicator {w : Fin d₂ → ℝ | w - shift ∈ openSimplex d₂ (1 - t)}
        (fun _ => volume (openSimplex d₁ t)) := by
    ext w; simp [Set.indicator]
  rw [hind, lintegral_indicator hmeas_pre, setLIntegral_const]
  have htrans : volume {w : Fin d₂ → ℝ | w - shift ∈ openSimplex d₂ (1 - t)} =
      volume (openSimplex d₂ (1 - t)) := by
    have heq : {w : Fin d₂ → ℝ | w - shift ∈ openSimplex d₂ (1 - t)} =
        (fun w : Fin d₂ → ℝ => w + (-shift)) ⁻¹' openSimplex d₂ (1 - t) := by
      ext w; simp [sub_eq_add_neg]
    rw [heq, measure_preimage_add_right]
  have hvol_simp1 := volume_openSimplex d₁ ht0
  have hvol_simp2 := volume_openSimplex d₂ (sub_pos.mpr ht1)
  rw [htrans, hvol_simp1, hvol_simp2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Sum of cell volumes equals `volume (sliceSet t)`. -/
lemma volume_sliceSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] {d : ℕ}
    (hd : d + 1 = Fintype.card P)
    {x y : P} (hxy : x ≠ y) (eQ : Fin d ≃ {v : P // v ≠ y})
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (volume (sliceSet hxy eQ t)).toReal =
      ∑ i : Fin (Fintype.card P),
        (((Fintype.card P - 1).choose i.val : ℝ) *
          (if i.val < Fintype.card P - 1 then
            (((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (i.val + 1)).card : ℝ) /
              (Nat.factorial (Fintype.card P - 1) : ℝ))
           else 0)) *
        t ^ i.val * (1 - t) ^ (Fintype.card P - 1 - i.val) := by
  classical
  let n := Fintype.card P
  let Good : Finset (LinExt P) := Finset.univ.filter fun f => rank f x < rank f y
  -- 1. Pairwise disjointness of `cellSet f t`.
  have hdisj : Set.PairwiseDisjoint (Good : Set (LinExt P)) (fun f => cellSet hxy eQ f t) := by
    intro f₁ _ f₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    -- If `z ∈ cellSet f₁ t ∩ cellSet f₂ t`, then `f₂.1 ∘ f₁.1.symm` is `StrictMono`, hence `id`.
    have hmono : StrictMono (f₂.1 ∘ f₁.1.symm) := by
      intro k₁ k₂ hk
      have hlt1 : rank f₁ (f₁.1.symm k₁) < rank f₁ (f₁.1.symm k₂) := by
        rw [rank_lt_rank_iff]; simpa using hk
      have hz_lt : liftSlice hxy eQ z t (f₁.1.symm k₁) < liftSlice hxy eQ z t (f₁.1.symm k₂) :=
        hz₁.2 _ _ hlt1
      by_contra hnot
      push Not at hnot
      rcases lt_or_eq_of_le hnot with hgt | heq
      · have hlt2 : rank f₂ (f₁.1.symm k₂) < rank f₂ (f₁.1.symm k₁) :=
          (rank_lt_rank_iff f₂ _ _).mpr hgt
        linarith [hz₂.2 _ _ hlt2]
      · exact hk.ne (f₁.1.symm.injective (f₂.1.injective heq)).symm
    have hid := strictMono_fin_id hmono
    apply Subtype.ext; ext v
    have hEq := hid (f₁.1 v)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hEq
    exact congr_arg Fin.val hEq.symm
  -- 2. Every cell is inside `sliceSet t`.
  have hsub : (⋃ f ∈ Good, cellSet hxy eQ f t) ⊆ sliceSet hxy eQ t := by
    intro z hz
    obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp hz
    have hfx : rank f x < rank f y := (Finset.mem_filter.mp hf).2
    exact ⟨fun v => ⟨(hzf.1 v).1.le, (hzf.1 v).2.le⟩,
      fun u v huv => (hzf.2 u v (rank_strictMono f huv)).le,
      (hzf.2 x y hfx).le⟩
  -- 3. The complement inside `sliceSet t` is covered by finitely many proper hyperplanes (measure 0).
  let badSet : Set (Fin d → ℝ) :=
    (⋃ v : P, {z | liftSlice hxy eQ z t v = 0} ∪ {z | liftSlice hxy eQ z t v = 1}) ∪
    (⋃ p ∈ (Finset.univ : Finset (P × P)).filter
      (fun p => p.1 ≠ p.2 ∧ ¬ (p.1 = x ∧ p.2 = y) ∧ ¬ (p.1 = y ∧ p.2 = x)),
      {z | liftSlice hxy eQ z t p.1 = liftSlice hxy eQ z t p.2})
  have hbad_null : volume badSet = 0 := by
    have hsingle_dot : ∀ (r : Fin d) (z : Fin d → ℝ),
        vdot (Pi.single r (1 : ℝ) : Fin d → ℝ) z = z r := fun r z => by
      dsimp only [vdot]
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdiff_dot : ∀ (r₁ r₂ : Fin d) (z : Fin d → ℝ),
        vdot (Pi.single r₁ (1 : ℝ) - Pi.single r₂ (1 : ℝ) : Fin d → ℝ) z = z r₁ - z r₂ :=
      fun r₁ r₂ z => by rw [vdot_sub_left, hsingle_dot, hsingle_dot]
    have h1 : volume (⋃ v : P, {z | liftSlice hxy eQ z t v = 0} ∪ {z | liftSlice hxy eQ z t v = 1}) = 0 := by
      refine measure_iUnion_null fun v => measure_union_null ?_ ?_
      · dsimp only [liftSlice]
        split_ifs with hv
        · have heq : {z : Fin d → ℝ | z (eQ.symm ⟨x, hxy⟩) + t = 0} =
              {z | vdot (Pi.single (eQ.symm ⟨x, hxy⟩) 1) z = -t} := by
            ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsingle_dot]; constructor <;> intro h <;> linarith
          rw [heq]
          exact volume_hyperplane_eq_zero (fun h0 => by simpa using congr_fun h0 (eQ.symm ⟨x, hxy⟩)) (-t)
        · have heq : {z : Fin d → ℝ | z (eQ.symm ⟨v, hv⟩) = 0} =
              {z | vdot (Pi.single (eQ.symm ⟨v, hv⟩) 1) z = 0} := by
            ext z; simp [hsingle_dot]
          rw [heq]
          exact volume_hyperplane_eq_zero (fun h0 => by simpa using congr_fun h0 (eQ.symm ⟨v, hv⟩)) 0
      · dsimp only [liftSlice]
        split_ifs with hv
        · have heq : {z : Fin d → ℝ | z (eQ.symm ⟨x, hxy⟩) + t = 1} =
              {z | vdot (Pi.single (eQ.symm ⟨x, hxy⟩) 1) z = 1 - t} := by
            ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsingle_dot]; constructor <;> intro h <;> linarith
          rw [heq]
          exact volume_hyperplane_eq_zero (fun h0 => by simpa using congr_fun h0 (eQ.symm ⟨x, hxy⟩)) (1 - t)
        · have heq : {z : Fin d → ℝ | z (eQ.symm ⟨v, hv⟩) = 1} =
              {z | vdot (Pi.single (eQ.symm ⟨v, hv⟩) 1) z = 1} := by
            ext z; simp [hsingle_dot]
          rw [heq]
          exact volume_hyperplane_eq_zero (fun h0 => by simpa using congr_fun h0 (eQ.symm ⟨v, hv⟩)) 1
    have h2 : volume (⋃ p ∈ (Finset.univ : Finset (P × P)).filter
        (fun p => p.1 ≠ p.2 ∧ ¬ (p.1 = x ∧ p.2 = y) ∧ ¬ (p.1 = y ∧ p.2 = x)),
        {z | liftSlice hxy eQ z t p.1 = liftSlice hxy eQ z t p.2}) = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun p hp => ?_
      obtain ⟨hne, hnot1, hnot2⟩ := (Finset.mem_filter.mp hp).2
      dsimp only [liftSlice]
      by_cases h1y : p.1 = y <;> by_cases h2y : p.2 = y <;> simp only [h1y, h2y, ↓reduceDIte]
      · exact (hne (h1y.trans h2y.symm)).elim
      · have hv_ne_x : p.2 ≠ x := fun hx => hnot2 ⟨h1y, hx⟩
        let r1 : Fin d := eQ.symm ⟨x, hxy⟩
        let r2 : Fin d := eQ.symm ⟨p.2, h2y⟩
        have hr_ne : r1 ≠ r2 := fun heq => hv_ne_x (congr_arg Subtype.val (eQ.symm.injective heq)).symm
        have heq : {z : Fin d → ℝ | z r1 + t = z r2} =
            {z | vdot (Pi.single r1 1 - Pi.single r2 1) z = -t} := by
          ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff_dot]; constructor <;> intro h <;> linarith
        rw [heq]
        exact volume_hyperplane_eq_zero (fun h0 => by
          have := congr_fun h0 r1
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hr_ne] at this) (-t)
      · have hu_ne_x : p.1 ≠ x := fun hx => hnot1 ⟨hx, h2y⟩
        let r1 : Fin d := eQ.symm ⟨p.1, h1y⟩
        let r2 : Fin d := eQ.symm ⟨x, hxy⟩
        have hr_ne : r1 ≠ r2 := fun heq => hu_ne_x (congr_arg Subtype.val (eQ.symm.injective heq))
        have heq : {z : Fin d → ℝ | z r1 = z r2 + t} =
            {z | vdot (Pi.single r1 1 - Pi.single r2 1) z = t} := by
          ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff_dot]; constructor <;> intro h <;> linarith
        rw [heq]
        exact volume_hyperplane_eq_zero (fun h0 => by
          have := congr_fun h0 r1
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hr_ne] at this) t
      · let r1 : Fin d := eQ.symm ⟨p.1, h1y⟩
        let r2 : Fin d := eQ.symm ⟨p.2, h2y⟩
        have hr_ne : r1 ≠ r2 := fun heq => hne (congr_arg Subtype.val (eQ.symm.injective heq))
        have heq : {z : Fin d → ℝ | z r1 = z r2} =
            {z | vdot (Pi.single r1 1 - Pi.single r2 1) z = 0} := by
          ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff_dot]; constructor <;> intro h <;> linarith
        rw [heq]
        exact volume_hyperplane_eq_zero (fun h0 => by
          have := congr_fun h0 r1
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hr_ne] at this) 0
    exact measure_union_null h1 h2
  have hcover : sliceSet hxy eQ t ⊆ (⋃ f ∈ Good, cellSet hxy eQ f t) ∪ badSet := by
    intro z hz
    by_cases hbad : z ∈ badSet
    · exact Or.inr hbad
    · left
      have hstrict01 : ∀ v : P, 0 < liftSlice hxy eQ z t v ∧ liftSlice hxy eQ z t v < 1 := by
        intro v
        have hne0 : liftSlice hxy eQ z t v ≠ 0 := fun h0 => hbad <|
          Or.inl (Set.mem_iUnion.mpr ⟨v, Or.inl h0⟩)
        have hne1 : liftSlice hxy eQ z t v ≠ 1 := fun h1 => hbad <|
          Or.inl (Set.mem_iUnion.mpr ⟨v, Or.inr h1⟩)
        exact ⟨lt_of_le_of_ne (hz.1 v).1 hne0.symm, lt_of_le_of_ne (hz.1 v).2 hne1⟩
      have hinj : Function.Injective (liftSlice hxy eQ z t) := by
        intro u v huv
        by_contra hne
        by_cases h1 : u = x ∧ v = y
        · rcases h1 with ⟨rfl, rfl⟩
          dsimp only [liftSlice] at huv
          simp only [hxy, ↓reduceDIte] at huv; linarith
        · by_cases h2 : u = y ∧ v = x
          · rcases h2 with ⟨rfl, rfl⟩
            dsimp only [liftSlice] at huv
            simp only [hxy, ↓reduceDIte] at huv; linarith
          · exact hbad (Or.inr (Set.mem_biUnion
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), hne, h1, h2⟩) huv))
      let eP : Fin n ≃ P := (Fintype.equivFin P).symm
      let σ : Equiv.Perm (Fin n) := Tuple.sort (liftSlice hxy eQ z t ∘ eP)
      have hsort_strict : StrictMono ((liftSlice hxy eQ z t ∘ eP) ∘ σ) := by
        intro k₁ k₂ hk
        exact lt_of_le_of_ne (Tuple.monotone_sort _ hk.le) fun heq =>
          hk.ne (σ.injective (eP.injective (hinj heq)))
      let feq : P ≃ Fin n := eP.symm.trans σ.symm
      have hfeq_lt : ∀ u v : P, feq u < feq v ↔ liftSlice hxy eQ z t u < liftSlice hxy eQ z t v := by
        intro u v
        have hu : liftSlice hxy eQ z t u = ((liftSlice hxy eQ z t ∘ eP) ∘ σ) (feq u) := by
          simp [feq]
        have hv : liftSlice hxy eQ z t v = ((liftSlice hxy eQ z t ∘ eP) ∘ σ) (feq v) := by
          simp [feq]
        rw [hu, hv]
        exact hsort_strict.lt_iff_lt.symm
      let f : LinExt P := ⟨feq, fun u v huv => (hfeq_lt u v).mpr
        (lt_of_le_of_ne (hz.2.1 u v huv) fun heq => ne_of_lt huv (hinj heq))⟩
      have hf_good : f ∈ Good := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ f, (rank_lt_rank_iff f x y).mpr ((hfeq_lt x y).mpr ?_)⟩
        dsimp only [liftSlice]; simp only [hxy, ↓reduceDIte]; linarith
      refine Set.mem_iUnion₂.mpr ⟨f, hf_good, hstrict01, fun u v huv =>
        (hfeq_lt u v).mp ((rank_lt_rank_iff f u v).mp huv)⟩
  have hvol_eq : volume (sliceSet hxy eQ t) = ∑ f ∈ Good, volume (cellSet hxy eQ f t) := by
    have h1 : volume (sliceSet hxy eQ t) = volume (⋃ f ∈ Good, cellSet hxy eQ f t) := by
      apply le_antisymm
      · calc volume (sliceSet hxy eQ t)
            ≤ volume ((⋃ f ∈ Good, cellSet hxy eQ f t) ∪ badSet) := measure_mono hcover
          _ ≤ volume (⋃ f ∈ Good, cellSet hxy eQ f t) + volume badSet := measure_union_le _ _
          _ = volume (⋃ f ∈ Good, cellSet hxy eQ f t) := by rw [hbad_null, add_zero]
      · exact measure_mono hsub
    rw [h1, measure_biUnion_finset hdisj (fun f _ => measurableSet_cellSet hxy eQ f t)]
  -- Convert `ENNReal` sum to `ℝ` and group by `i = rank f y - rank f x - 1`.
  rw [hvol_eq]
  have hterm : ∀ f ∈ Good, volume (cellSet hxy eQ f t) =
      ENNReal.ofReal (t ^ (rank f y - rank f x - 1) * (1 - t) ^ (n - (rank f y - rank f x)) /
        ((Nat.factorial (rank f y - rank f x - 1) : ℝ) *
         (Nat.factorial (n - (rank f y - rank f x)) : ℝ))) := fun f hf =>
    volume_cellSet hd hxy eQ f (Finset.mem_filter.mp hf).2 ht0 ht1
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun f _ => by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    positivity)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun f _ => by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    positivity)]
  -- Group `Good` by `i = rank f y - rank f x - 1` (`0 ≤ i < n - 1`).
  have hgroup : ∑ f ∈ Good,
        t ^ (rank f y - rank f x - 1) * (1 - t) ^ (n - (rank f y - rank f x)) /
          ((Nat.factorial (rank f y - rank f x - 1) : ℝ) *
           (Nat.factorial (n - (rank f y - rank f x)) : ℝ)) =
      ∑ i : Fin n,
        ∑ f ∈ Good.filter (fun f => rank f y - rank f x - 1 = i.val),
          t ^ i.val * (1 - t) ^ (n - 1 - i.val) /
            ((Nat.factorial i.val : ℝ) * (Nat.factorial (n - 1 - i.val) : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : LinExt P => (⟨rank f y - rank f x - 1, by
        have hle := rank_le_card f y
        have hpos := rank_pos f x
        omega⟩ : Fin n)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr (by ext f; simp [Fin.ext_iff]) fun f hf => ?_
    have hfg := (Finset.mem_filter.mp hf).1
    have hfx : rank f x < rank f y := (Finset.mem_filter.mp hfg).2
    have hfi : rank f y - rank f x - 1 = i.val := (Finset.mem_filter.mp hf).2
    have hsub_eq : n - (rank f y - rank f x) = n - 1 - i.val := by omega
    rw [hfi, hsub_eq]
  rw [hgroup]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hi : i.val < Fintype.card P - 1
  · simp only [hi, ↓reduceIte]
    have hfilt_eq : Good.filter (fun f => rank f y - rank f x - 1 = i.val) =
        Finset.univ.filter (fun f : LinExt P => rank f y = rank f x + (i.val + 1)) := by
      ext f; simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> omega
    rw [hfilt_eq]
    have hchoose : ((n - 1).choose i.val : ℝ) * ((Nat.factorial i.val : ℝ) *
        (Nat.factorial (n - 1 - i.val) : ℝ)) = (Nat.factorial (n - 1) : ℝ) := by
      have hnat : (n - 1).choose i.val * ((Nat.factorial i.val) * (Nat.factorial (n - 1 - i.val))) =
          Nat.factorial (n - 1) := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hi)
      exact_mod_cast hnat
    have hfac_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac1_ne : (Nat.factorial i.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2_ne : (Nat.factorial (n - 1 - i.val) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_eq : ((n - 1).choose i.val : ℝ) / (Nat.factorial (n - 1) : ℝ) =
        1 / ((Nat.factorial i.val : ℝ) * (Nat.factorial (n - 1 - i.val) : ℝ)) := by
      rw [div_eq_div_iff hfac_ne (mul_ne_zero hfac1_ne hfac2_ne), one_mul, hchoose]
    calc ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (i.val + 1)).card : ℝ) *
          (t ^ i.val * (1 - t) ^ (n - 1 - i.val) /
            ((Nat.factorial i.val : ℝ) * (Nat.factorial (n - 1 - i.val) : ℝ)))
        = ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (i.val + 1)).card : ℝ) *
          (1 / ((Nat.factorial i.val : ℝ) * (Nat.factorial (n - 1 - i.val) : ℝ))) *
          t ^ i.val * (1 - t) ^ (n - 1 - i.val) := by ring
      _ = ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (i.val + 1)).card : ℝ) *
          (((n - 1).choose i.val : ℝ) / (Nat.factorial (n - 1) : ℝ)) *
          t ^ i.val * (1 - t) ^ (n - 1 - i.val) := by rw [← hch_eq]
      _ = (((n - 1).choose i.val : ℝ) *
          (((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (i.val + 1)).card : ℝ) /
            (Nat.factorial (n - 1) : ℝ))) *
          t ^ i.val * (1 - t) ^ (n - 1 - i.val) := by ring
  · simp only [hi, ↓reduceIte, mul_zero, zero_mul]
    have hemp : Good.filter (fun f => rank f y - rank f x - 1 = i.val) = ∅ := by
      ext f
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro _
      have h1 := rank_pos f x
      have h2 := rank_le_card f y
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- **Kahn-Saks positive-distance log-concavity**:
for any finite poset `P`, distinct elements `x ≠ y`, and `j ≥ 2`,
`b_j^2 ≥ b_{j-1} * b_{j+1}` where `b_k = Pr(rank f y = rank f x + k)`. -/
theorem lem_kahn_saks_logconcave {P : Type*} [Fintype P] [PartialOrder P]
    {x y : P} (hxy : x ≠ y) {j : ℕ} (hj : 2 ≤ j) :
    (prob P (fun f : LinExt P => rank f y = rank f x + j)) ^ 2 ≥
      prob P (fun f : LinExt P => rank f y = rank f x + (j - 1)) *
        prob P (fun f : LinExt P => rank f y = rank f x + (j + 1)) := by
  classical
  let n := Fintype.card P
  -- Helper: relate `prob` to `card / linExtCard`.
  have hprob_eq : ∀ k : ℕ,
      prob P (fun f : LinExt P => rank f y = rank f x + k) =
        ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + k).card : ℝ) /
          (linExtCard P : ℝ) := fun k => by
    unfold prob expect
    congr 1
    convert Finset.sum_boole (s := Finset.univ) (p := fun f : LinExt P => rank f y = rank f x + k)
  -- Trivial cases: `j + 1 ≥ n` (then `b_{j+1} = 0`), or no extension has `rank f x < rank f y`.
  by_cases hbig : n ≤ j + 1
  · have hzero : prob P (fun f : LinExt P => rank f y = rank f x + (j + 1)) = 0 := by
      rw [hprob_eq]
      have hemp : Finset.univ.filter (fun f : LinExt P => rank f y = rank f x + (j + 1)) = ∅ := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have := rank_pos f x; have := rank_le_card f y; omega
      simp [hemp]
    rw [hzero, mul_zero]
    exact sq_nonneg _
  push Not at hbig
  -- Now `j + 1 < n`, so `n ≥ 4` (hence `n ≥ 3`).
  by_cases hex : ∃ f₀ : LinExt P, rank f₀ x < rank f₀ y
  · obtain ⟨f₀, hf₀⟩ := hex
    let m := n - 3
    have hn_eq : n = m + 3 := by omega
    have hcardQ : Fintype.card {v : P // v ≠ y} = m + 2 := by
      have := card_subtype_ne y; omega
    let eQ : Fin (m + 2) ≃ {v : P // v ≠ y} := (Fintype.equivFinOfCardEq hcardQ).symm
    obtain ⟨A, B, hA, hB, hK0, hK1, hKt⟩ := sliceSet_threshold_decomp hxy eQ f₀ hf₀
    obtain ⟨M, u, c, z₀, hu_unit, hbound, hz₀, hH_eq⟩ := sliceSet_half_HPolytope hxy eQ f₀ hf₀
    have hQ_eq : {z : Fin (m + 2) → ℝ | ∀ i, vdot (u i) z ≤ c i} =
        ((1 / 2 : ℝ) • convexHull ℝ (A : Set (Fin (m + 2) → ℝ))) +
        ((1 / 2 : ℝ) • convexHull ℝ (B : Set (Fin (m + 2) → ℝ))) := by
      rw [hH_eq, hKt (1 / 2) (by norm_num) (by norm_num)]
      norm_num
    obtain ⟨coeff, hvol_poly, hlogc⟩ :=
      minkowski_logConcave_of_midpoint_HPolytope u hu_unit c hbound z₀ hz₀ A B hA hB hQ_eq
    -- Identify `coeff i` with `diffCount (i + 1) / (n - 1)!` by equating polynomials on `u = t/(1-t) > 0`.
    let bcoeff : Fin (m + 3) → ℝ := fun i =>
      if i.val < m + 2 then
        ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (i.val + 1)).card : ℝ) /
          (Nat.factorial (m + 2) : ℝ)
      else 0
    have hcoeff_eq : ∀ i : Fin (m + 3), coeff i = bcoeff i := by
      have hpoly_u : ∀ s : ℝ, 0 < s →
          ∑ i : Fin (m + 3), (((m + 2).choose i.val : ℝ) * coeff i) * s ^ i.val =
          ∑ i : Fin (m + 3), (((m + 2).choose i.val : ℝ) * bcoeff i) * s ^ i.val := by
        intro s hs
        let t : ℝ := s / (1 + s)
        have h1s : 0 < 1 + s := by linarith
        have ht0 : 0 < t := div_pos hs h1s
        have ht1 : t < 1 := (div_lt_one h1s).mpr (by linarith)
        have h1t : 0 < 1 - t := sub_pos.mpr ht1
        have hts : t / (1 - t) = s := by
          dsimp only [t]; field_simp [h1s.ne']; ring
        have h1 := hvol_poly t ht0 ht1
        rw [← hKt t ht0.le ht1.le] at h1
        have h2 := volume_sliceSet (by omega : m + 2 + 1 = Fintype.card P) hxy eQ ht0 ht1
        have heq_t : ∑ i : Fin (m + 3),
              (((m + 2).choose i.val : ℝ) * coeff i) * t ^ i.val * (1 - t) ^ (m + 2 - i.val) =
            ∑ i : Fin (m + 3),
              (((m + 2).choose i.val : ℝ) * bcoeff i) * t ^ i.val * (1 - t) ^ (m + 2 - i.val) := by
          rw [← h1, h2]
          refine Fintype.sum_equiv (finCongr hn_eq) _ _ fun i => ?_
          have hm2 : Fintype.card P - 1 = m + 2 := by omega
          simp only [bcoeff, finCongr_apply, Fin.val_cast, hm2]
        -- Divide both sides by `(1 - t) ^ (m + 2) > 0`.
        have hdiv : ∀ c_fn : Fin (m + 3) → ℝ,
            (∑ i : Fin (m + 3), (((m + 2).choose i.val : ℝ) * c_fn i) * t ^ i.val *
              (1 - t) ^ (m + 2 - i.val)) / (1 - t) ^ (m + 2) =
            ∑ i : Fin (m + 3), (((m + 2).choose i.val : ℝ) * c_fn i) * s ^ i.val := fun c_fn => by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle : i.val ≤ m + 2 := Nat.lt_succ_iff.mp i.isLt
          have hpow : (1 - t) ^ (m + 2) = (1 - t) ^ i.val * (1 - t) ^ (m + 2 - i.val) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          have hb : (1 - t) ^ (m + 2 - i.val) ≠ 0 := pow_ne_zero _ h1t.ne'
          rw [hpow, mul_div_mul_right _ _ hb, mul_div_assoc, ← div_pow, hts]
        rw [← hdiv coeff, ← hdiv bcoeff, heq_t]
      intro i
      have hci := poly_coeff_eq_of_eq_on_pos hpoly_u i
      have hch_pos : (0 : ℝ) < ((m + 2).choose i.val : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt))
      exact mul_left_cancel₀ hch_pos.ne' hci
    -- Specialize `hlogc` at `i = j - 1`.
    have hi_ge1 : 1 ≤ j - 1 := by omega
    have hi_lt : (j - 1) + 1 < m + 3 := by omega
    have hlc := hlogc (j - 1) hi_ge1 hi_lt
    rw [hcoeff_eq ⟨j - 1, by omega⟩, hcoeff_eq ⟨j - 1 - 1, by omega⟩,
      hcoeff_eq ⟨(j - 1) + 1, hi_lt⟩] at hlc
    have hlt1 : j - 1 < m + 2 := by omega
    have hlt0 : j - 1 - 1 < m + 2 := by omega
    have hlt2 : (j - 1) + 1 < m + 2 := by omega
    simp only [bcoeff, hlt1, hlt0, hlt2, ↓reduceIte] at hlc
    have hsub1 : j - 1 + 1 = j := by omega
    have hsub0 : j - 1 - 1 + 1 = j - 1 := by omega
    rw [hsub1, hsub0] at hlc
    rw [hprob_eq j, hprob_eq (j - 1), hprob_eq (j + 1)]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have he_pos : (0 : ℝ) < (linExtCard P : ℝ) := linExtCard_pos_real P
    set F : ℝ := (Nat.factorial (m + 2) : ℝ)
    set E : ℝ := (linExtCard P : ℝ)
    set c0 : ℝ := ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (j - 1)).card : ℝ)
    set c1 : ℝ := ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + j).card : ℝ)
    set c2 : ℝ := ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + (j + 1)).card : ℝ)
    have hscale : (F / E) ^ 2 > 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlc hscale.le
    calc c0 / E * (c2 / E)
        = (F / E) ^ 2 * (c0 / F * (c2 / F)) := by field_simp [hfac_pos.ne', he_pos.ne']
      _ ≤ (F / E) ^ 2 * (c1 / F) ^ 2 := hmul
      _ = (c1 / E) ^ 2 := by field_simp [hfac_pos.ne', he_pos.ne']
  · push Not at hex
    have hzero : ∀ k : ℕ, 1 ≤ k →
        prob P (fun f : LinExt P => rank f y = rank f x + k) = 0 := fun k hk => by
      rw [hprob_eq]
      have hemp : Finset.univ.filter (fun f : LinExt P => rank f y = rank f x + k) = ∅ := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have := hex f; omega
      simp [hemp]
    rw [hzero (j + 1) (by omega), mul_zero]
    exact sq_nonneg _

/-! ## Section 4: Adjacent-Swap Walk and Support Connectivity (No Internal Zeros) -/

/-- **Kahn-Saks support connectivity (no internal zeros)**:
if `1 ≤ j₁ < j₂ < j₃` and both `b_{j₁} > 0` and `b_{j₃} > 0`, then `b_{j₂} > 0`. -/
theorem lem_kahn_saks_no_internal_zeros {P : Type*} [Fintype P] [PartialOrder P]
    {x y : P} {j₁ j₂ j₃ : ℕ} (hj1 : 1 ≤ j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hb1 : 0 < prob P (fun f : LinExt P => rank f y = rank f x + j₁))
    (hb3 : 0 < prob P (fun f : LinExt P => rank f y = rank f x + j₃)) :
    0 < prob P (fun f : LinExt P => rank f y = rank f x + j₂) := by
  classical
  -- Helper: positive probability iff there exists a linear extension witnessing the event.
  have hprob_pos_iff : ∀ E : LinExt P → Prop,
      0 < prob P E ↔ ∃ f : LinExt P, E f := fun E => by
    unfold prob expect
    rw [div_pos_iff_of_pos_right (linExtCard_pos_real P)]
    rw [Finset.sum_boole]
    simp only [Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
  obtain ⟨f₁, hf₁⟩ := (hprob_pos_iff _).mp hb1
  obtain ⟨f₂, hf₂⟩ := (hprob_pos_iff _).mp hb3
  rw [hprob_pos_iff]
  let n := Fintype.card P
  -- Inversion count between two linear extensions.
  let invCount (f g : LinExt P) : ℕ :=
    ((Finset.univ : Finset (P × P)).filter fun p => f.1 p.1 < f.1 p.2 ∧ g.1 p.2 < g.1 p.1).card
  -- Strong induction on `invCount f f₂`: if `rank f x < rank f y` and `rank f y - rank f x ≤ j₂`,
  -- then some linear extension has `rank g y = rank g x + j₂`.
  suffices hwalk : ∀ N : ℕ, ∀ f : LinExt P,
      invCount f f₂ ≤ N → rank f x < rank f y → rank f y - rank f x ≤ j₂ →
      ∃ g : LinExt P, rank g y = rank g x + j₂ by
    exact hwalk (invCount f₁ f₂) f₁ le_rfl (by omega) (by omega)
  intro N
  induction N with
  | zero =>
    intro f hinv _ hle
    have hinv0 : invCount f f₂ = 0 := Nat.eq_zero_of_le_zero hinv
    -- `invCount f f₂ = 0` implies `f = f₂`, contradicting `rank f y - rank f x ≤ j₂ < j₃`.
    have heq : f = f₂ := by
      have hmono : StrictMono (f₂.1 ∘ f.1.symm) := by
        intro k₁ k₂ hk
        by_contra hnot
        push Not at hnot
        rcases lt_or_eq_of_le hnot with hgt | hEq
        · have hmem : (f.1.symm k₁, f.1.symm k₂) ∈
              (Finset.univ : Finset (P × P)).filter fun p => f.1 p.1 < f.1 p.2 ∧ f₂.1 p.2 < f₂.1 p.1 := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simpa using hk, hgt⟩
          have hpos : 0 < invCount f f₂ := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        · exact hk.ne (f.1.symm.injective (f₂.1.injective hEq)).symm
      have hid := strictMono_fin_id hmono
      apply Subtype.ext; ext v
      have hEq := hid (f.1 v)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at hEq
      exact congr_arg Fin.val hEq.symm
    subst heq; omega
  | succ N ih =>
    intro f hinv hfx hle
    by_cases hdone : rank f y - rank f x = j₂
    · exact ⟨f, by omega⟩
    have hlt_j2 : rank f y - rank f x < j₂ := lt_of_le_of_ne hle hdone
    -- Since `rank f y - rank f x < j₂ < j₃ = rank f₂ y - rank f₂ x`, we have `f ≠ f₂`.
    have hne : f ≠ f₂ := fun heq => by subst heq; omega
    -- Find an adjacent inverted pair `(v, u)` in `f`: position `m - 1` and `m` with `f₂ u < f₂ v`.
    have hex_adj : ∃ m : Fin n, ∃ hm : 0 < m.val,
        f₂.1 (f.1.symm m) < f₂.1 (f.1.symm ⟨m.val - 1, by omega⟩) := by
      by_contra hall
      push Not at hall
      -- Then `k ↦ f₂ (f⁻¹ k)` is `StrictMono`, forcing `f = f₂`.
      have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
          f₂.1 (f.1.symm ⟨k, by omega⟩) < f₂.1 (f.1.symm ⟨k + 1, hk⟩) := by
        intro k hk
        have hge := hall ⟨k + 1, hk⟩ (Nat.succ_pos k)
        have hne_val : f₂.1 (f.1.symm ⟨k, by omega⟩) ≠ f₂.1 (f.1.symm ⟨k + 1, hk⟩) := fun heq => by
          have := f.1.symm.injective (f₂.1.injective heq)
          have := congr_arg Fin.val this; dsimp at this; omega
        exact lt_of_le_of_ne hge hne_val
      have hmono : StrictMono (f₂.1 ∘ f.1.symm) := by
        intro k₁ k₂ hk
        have hlt : k₁.val < k₂.val := Fin.lt_def.mp hk
        have hgen : ∀ t : ℕ, (ht : k₁.val + t + 1 < n) →
            f₂.1 (f.1.symm k₁) < f₂.1 (f.1.symm ⟨k₁.val + t + 1, ht⟩) := by
          intro t
          induction t with
          | zero => intro ht; exact hstep k₁.val ht
          | succ t iht => intro ht; exact lt_trans (iht (by omega)) (hstep (k₁.val + t + 1) ht)
        have hrew : k₂ = ⟨k₁.val + (k₂.val - k₁.val - 1) + 1, by omega⟩ := by ext; dsimp; omega
        rw [hrew]
        exact hgen (k₂.val - k₁.val - 1) (by omega)
      have hid := strictMono_fin_id hmono
      apply hne; apply Subtype.ext; ext v
      have hEq := hid (f.1 v)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at hEq
      exact congr_arg Fin.val hEq.symm
    obtain ⟨m, hm_pos, hm_inv⟩ := hex_adj
    let mprev : Fin n := ⟨m.val - 1, by omega⟩
    let v : P := f.1.symm mprev
    let u : P := f.1.symm m
    have huv_ne : v ≠ u := fun heq => by
      have hEq := congr_arg Fin.val (f.1.symm.injective heq)
      change m.val - 1 = m.val at hEq; omega
    have hfv : f.1 v = mprev := Equiv.apply_symm_apply f.1 mprev
    have hfu : f.1 u = m := Equiv.apply_symm_apply f.1 m
    -- Swap `mprev` and `m` to get `f'`.
    let sw : Equiv.Perm (Fin n) := Equiv.swap mprev m
    let f'_eq : P ≃ Fin n := f.1.trans sw
    have hf'_lin : IsLinExt f'_eq := by
      intro a b hab
      have hfab : f.1 a < f.1 b := f.2 hab
      have hf2ab : f₂.1 a < f₂.1 b := f₂.2 hab
      change sw (f.1 a) < sw (f.1 b)
      by_cases ha1 : f.1 a = mprev
      · by_cases hb2 : f.1 b = m
        · -- Impossible: then `a = v` and `b = u`, contradicting `f₂ u < f₂ v`.
          have ha_eq : a = v := f.1.injective (ha1.trans hfv.symm)
          have hb_eq : b = u := f.1.injective (hb2.trans hfu.symm)
          rw [ha_eq, hb_eq] at hf2ab
          exact absurd hf2ab (not_lt.mpr hm_inv.le)
        · have hb1 : f.1 b ≠ mprev := ne_of_gt (ha1 ▸ hfab)
          rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          rw [Fin.lt_def] at hfab ⊢
          rw [ha1] at hfab
          have hne_val : (f.1 b).val ≠ m.val := fun h => hb2 (Fin.ext h)
          change m.val - 1 < (f.1 b).val at hfab; omega
      · by_cases ha2 : f.1 a = m
        · have hb1 : f.1 b ≠ mprev := fun h => by
            rw [Fin.lt_def, ha2, h] at hfab; change m.val < m.val - 1 at hfab; omega
          have hb2 : f.1 b ≠ m := ne_of_gt (ha2 ▸ hfab)
          rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          rw [Fin.lt_def] at hfab ⊢
          rw [ha2] at hfab; change m.val - 1 < (f.1 b).val; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
          by_cases hb1 : f.1 b = mprev
          · rw [hb1, Equiv.swap_apply_left]
            rw [Fin.lt_def] at hfab ⊢
            rw [hb1] at hfab; change (f.1 a).val < m.val - 1 at hfab; omega
          · by_cases hb2 : f.1 b = m
            · rw [hb2, Equiv.swap_apply_right]
              rw [Fin.lt_def] at hfab ⊢
              have hne_val : (f.1 a).val ≠ m.val - 1 := fun h => ha1 (Fin.ext h)
              rw [hb2] at hfab; change (f.1 a).val < m.val - 1; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
              exact hfab
    let f' : LinExt P := ⟨f'_eq, hf'_lin⟩
    -- Check `rank f' x < rank f' y`.
    have hf'_xy : rank f' x < rank f' y := by
      rw [rank_lt_rank_iff]
      change sw (f.1 x) < sw (f.1 y)
      have hxy_f : f.1 x < f.1 y := (rank_lt_rank_iff f x y).mp hfx
      have hxy_f2 : f₂.1 x < f₂.1 y := (rank_lt_rank_iff f₂ x y).mp (by omega)
      by_cases hx1 : f.1 x = mprev
      · by_cases hy2 : f.1 y = m
        · have hx_eq : x = v := f.1.injective (hx1.trans hfv.symm)
          have hy_eq : y = u := f.1.injective (hy2.trans hfu.symm)
          rw [hx_eq, hy_eq] at hxy_f2
          exact absurd hxy_f2 (not_lt.mpr hm_inv.le)
        · have hy1 : f.1 y ≠ mprev := ne_of_gt (hx1 ▸ hxy_f)
          rw [hx1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
          rw [Fin.lt_def] at hxy_f ⊢
          rw [hx1] at hxy_f
          have hne_val : (f.1 y).val ≠ m.val := fun h => hy2 (Fin.ext h)
          change m.val - 1 < (f.1 y).val at hxy_f; omega
      · by_cases hx2 : f.1 x = m
        · have hy1 : f.1 y ≠ mprev := fun h => by
            rw [Fin.lt_def, hx2, h] at hxy_f; change m.val < m.val - 1 at hxy_f; omega
          have hy2 : f.1 y ≠ m := ne_of_gt (hx2 ▸ hxy_f)
          rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
          rw [Fin.lt_def] at hxy_f ⊢
          rw [hx2] at hxy_f; change m.val - 1 < (f.1 y).val; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          by_cases hy1 : f.1 y = mprev
          · rw [hy1, Equiv.swap_apply_left]
            rw [Fin.lt_def] at hxy_f ⊢; rw [hy1] at hxy_f; change (f.1 x).val < m.val - 1 at hxy_f; omega
          · by_cases hy2 : f.1 y = m
            · rw [hy2, Equiv.swap_apply_right]
              rw [Fin.lt_def] at hxy_f ⊢
              have hne_val : (f.1 x).val ≠ m.val - 1 := fun h => hx1 (Fin.ext h)
              rw [hy2] at hxy_f; change (f.1 x).val < m.val - 1; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hxy_f
    -- Check `rank f' y - rank f' x ≤ rank f y - rank f x + 1 ≤ j₂`.
    have hf'_diff : rank f' y - rank f' x ≤ j₂ := by
      have hrx_step : (rank f' x : ℤ) ≥ (rank f x : ℤ) - 1 := by
        unfold rank; change ((sw (f.1 x)).val + 1 : ℤ) ≥ ((f.1 x).val + 1 : ℤ) - 1
        by_cases h1 : f.1 x = mprev
        · rw [h1, Equiv.swap_apply_left]; dsimp only [mprev]; omega
        · by_cases h2 : f.1 x = m
          · rw [h2, Equiv.swap_apply_right]; dsimp only [mprev]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
      have hry_step : (rank f' y : ℤ) ≤ (rank f y : ℤ) + 1 := by
        unfold rank; change ((sw (f.1 y)).val + 1 : ℤ) ≤ ((f.1 y).val + 1 : ℤ) + 1
        by_cases h1 : f.1 y = mprev
        · rw [h1, Equiv.swap_apply_left]; dsimp only [mprev]; omega
        · by_cases h2 : f.1 y = m
          · rw [h2, Equiv.swap_apply_right]; dsimp only [mprev]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
      -- Both `rank x` cannot drop by 1 AND `rank y` rise by 1 simultaneously (would need `x = u, y = v`, impossible since `f x < f y`).
      have hnot_both : ¬ (f.1 x = m ∧ f.1 y = mprev) := by
        rintro ⟨hx, hy⟩
        have hlt := (rank_lt_rank_iff f x y).mp hfx
        rw [Fin.lt_def, hx, hy] at hlt; dsimp only [mprev] at hlt; omega
      by_cases hx2 : f.1 x = m
      · have hy1 : f.1 y ≠ mprev := fun hy => hnot_both ⟨hx2, hy⟩
        have hry_le : rank f' y ≤ rank f y := by
          unfold rank; change (sw (f.1 y)).val + 1 ≤ (f.1 y).val + 1
          by_cases hy2 : f.1 y = m
          · rw [hy2, Equiv.swap_apply_right]; dsimp only [mprev]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
        omega
      · have hrx_ge : rank f x ≤ rank f' x := by
          unfold rank; change (f.1 x).val + 1 ≤ (sw (f.1 x)).val + 1
          by_cases hx1 : f.1 x = mprev
          · rw [hx1, Equiv.swap_apply_left]; dsimp only [mprev]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        omega
    -- Check `invCount f' f₂ < invCount f f₂`, so `invCount f' f₂ ≤ N`.
    have hinv_lt : invCount f' f₂ < invCount f f₂ := by
      let S := (Finset.univ : Finset (P × P)).filter fun p => f.1 p.1 < f.1 p.2 ∧ f₂.1 p.2 < f₂.1 p.1
      let S' := (Finset.univ : Finset (P × P)).filter fun p => f'.1 p.1 < f'.1 p.2 ∧ f₂.1 p.2 < f₂.1 p.1
      have hssub : S' ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(v, u), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, hm_inv⟩
            rw [hfv, hfu, Fin.lt_def]; change m.val - 1 < m.val; omega
          · rw [Finset.mem_filter]; rintro ⟨_, hlt, _⟩
            change sw (f.1 v) < sw (f.1 u) at hlt
            rw [hfv, hfu, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def] at hlt
            change m.val < m.val - 1 at hlt; omega
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ p, ?_, hp.2.2⟩
          have hlt' : sw (f.1 p.1) < sw (f.1 p.2) := hp.2.1
          by_contra hnot
          push Not at hnot
          have hne_p : f.1 p.1 ≠ f.1 p.2 := fun heq => by rw [heq] at hlt'; exact lt_irrefl _ hlt'
          have hgt : f.1 p.2 < f.1 p.1 := lt_of_le_of_ne hnot hne_p.symm
          -- The only pair swapped by `sw` is `{mprev, m}`; if `f p.2 = mprev, f p.1 = m`,
          -- then `p.2 = v, p.1 = u`, contradicting `f₂ p.2 < f₂ p.1` and `hm_inv : f₂ u < f₂ v`.
          by_cases h1 : f.1 p.2 = mprev ∧ f.1 p.1 = m
          · have hp2 : p.2 = v := f.1.injective (h1.1.trans hfv.symm)
            have hp1 : p.1 = u := f.1.injective (h1.2.trans hfu.symm)
            rw [hp1, hp2] at hp
            exact lt_asymm hm_inv hp.2.2
          · -- Otherwise `f p.2 < f p.1` implies `sw (f p.2) < sw (f p.1)`.
            have hsw_gt : sw (f.1 p.2) < sw (f.1 p.1) := by
              by_cases ha1 : f.1 p.2 = mprev
              · have hb2 : f.1 p.1 ≠ m := fun hb => h1 ⟨ha1, hb⟩
                have hb1 : f.1 p.1 ≠ mprev := ne_of_gt (ha1 ▸ hgt)
                rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2, Fin.lt_def]
                rw [Fin.lt_def, ha1] at hgt
                have hne_val : (f.1 p.1).val ≠ m.val := fun h => hb2 (Fin.ext h)
                dsimp only [mprev] at hgt; omega
              · by_cases ha2 : f.1 p.2 = m
                · have hb1 : f.1 p.1 ≠ mprev := fun h => by
                    rw [Fin.lt_def, ha2, h] at hgt; dsimp only [mprev] at hgt; omega
                  have hb2 : f.1 p.1 ≠ m := ne_of_gt (ha2 ▸ hgt)
                  rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2, Fin.lt_def]
                  rw [Fin.lt_def, ha2] at hgt; dsimp only [mprev]; omega
                · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
                  by_cases hb1 : f.1 p.1 = mprev
                  · rw [hb1, Equiv.swap_apply_left, Fin.lt_def]
                    rw [Fin.lt_def, hb1] at hgt; dsimp only [mprev] at hgt; omega
                  · by_cases hb2 : f.1 p.1 = m
                    · rw [hb2, Equiv.swap_apply_right, Fin.lt_def]
                      rw [Fin.lt_def, hb2] at hgt
                      have hne_val : (f.1 p.2).val ≠ mprev.val := fun h => ha1 (Fin.ext h)
                      dsimp only [mprev] at hne_val ⊢; omega
                    · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]; exact hgt
            exact lt_asymm hlt' hsw_gt
      exact Finset.card_lt_card hssub
    exact ih f' (by omega) hf'_xy hf'_diff

end KahnSaks
end PosetNeighbors0311
