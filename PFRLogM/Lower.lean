module

public import PFRLogM.Penalties
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
The model set is a cyclic interval of length a equal to the integer square root of m.
Encoding two digits from a coset intersection in base a gives an injection into
the subgroup after translation. The argument works for every subgroup of ZMod m.
-/

open scoped Pointwise
namespace PFRLogM

variable {m : ℕ}

def interval (m a : ℕ) : Finset (ZMod m) :=
  (Finset.range a).image Nat.cast

theorem interval_card {a : ℕ} (ha : a ≤ m) : (interval m a).card = a := by
  unfold interval
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have he := congrArg ZMod.val hij
  rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans_le ha),
    ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans_le ha)] at he

/-- Two base-a digits fit in one residue. Their translated combination lies in the subgroup. -/
theorem interval_coset [NeZero m] {a : ℕ} (ha : a * a ≤ m) (H : AddSubgroup (ZMod m)) :
    maxCosetInter (interval m a) H ^ 2 ≤ (Dist.subgroupFinset H).card := by
  classical
  obtain ⟨t, ht⟩ := exists_maxCosetInter (interval m a) H
  let S := (interval m a).filter (fun x => x - t ∈ H)
  rw [← ht]
  change S.card ^ 2 ≤ _
  rw [sq, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => (p.1 - t) + a • (p.2 - t))
  · intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact Dist.mem_subgroupFinset.mpr (H.add_mem (Finset.mem_filter.mp hx).2
      (H.nsmul_mem (Finset.mem_filter.mp hy).2 a))
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
  have mem : ∀ x ∈ S, ∃ i < a, (i : ZMod m) = x := by
    intro x hx
    simpa only [interval, Finset.mem_image, Finset.mem_range] using (Finset.mem_filter.mp hx).1
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hz,hw⟩ := Finset.mem_product.mp hq
  obtain ⟨i,hi,rfl⟩ := mem x hx
  obtain ⟨j,hj,rfl⟩ := mem y hy
  obtain ⟨k,hk,rfl⟩ := mem z hz
  obtain ⟨l,hl,rfl⟩ := mem w hw
  dsimp only at he
  simp only [smul_sub, sub_add_sub_comm, sub_left_inj, nsmul_eq_mul] at he
  have hcast : ((i + a * j : ℕ) : ZMod m) = ((k + a * l : ℕ) : ZMod m) := by
    push_cast
    exact he
  have hlt : ∀ u v : ℕ, u < a → v < a → u + a * v < m := by
    intro u v hu hv
    have := Nat.mul_le_mul_left a hv
    rw [Nat.mul_succ] at this
    omega
  have h := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (hlt i j hi hj), ZMod.val_natCast_of_lt (hlt k l hk hl)] at h
  have hmod := congrArg (· % a) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at hmod
  subst k
  have hjl := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (Nat.add_left_cancel h)
  rw [hjl]

theorem interval_small {a : ℕ} (ha : 1 ≤ a) :
    (interval m a + interval m a).card < 2 * a ∧
    (interval m a - interval m a).card < 2 * a := by
  have aux (f : ℕ → ZMod m) : ((Finset.range (2*a-1)).image f).card < 2*a := by
    apply Finset.card_image_le.trans_lt
    rw [Finset.card_range]
    omega
  constructor
  · apply lt_of_le_of_lt _ (aux Nat.cast)
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_add, interval, Finset.mem_image, Finset.mem_range] at hz ⊢
    obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩ := hz
    exact ⟨i+j, by omega, Nat.cast_add i j⟩
  · apply lt_of_le_of_lt _ (aux (fun i => (i : ZMod m) - ((a-1 : ℕ) : ZMod m)))
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_sub, interval, Finset.mem_image, Finset.mem_range] at hz ⊢
    obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩ := hz
    refine ⟨i+(a-1)-j, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : j ≤ i+(a-1)), Nat.cast_add]
    abel

theorem universal_lower_bound (m : ℕ) (hm : 2 ≤ m) (B : ℝ)
    (hB : ValidDiagBound.{0} m B ∨ ValidSumBound.{0} m B) :
    Real.logb 2 (Nat.sqrt m) ≤ B := by
  let : NeZero m := ⟨by omega⟩
  let a := Nat.sqrt m
  have ha : 1 ≤ a := Nat.sqrt_pos.mpr (by omega)
  have haa : a * a ≤ m := Nat.sqrt_le m
  let A := interval m a
  have hAcard : A.card = a := interval_card ((Nat.le_mul_of_pos_right a ha).trans haa)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hadd, hsub⟩ : (A+A).card < 2*a ∧ (A-A).card < 2*a := interval_small ha
  have hlog2_lt : ∀ {n : ℕ}, 0 < n → n < 2 * a →
      Real.logb 2 (n : ℝ) - Real.logb 2 (a : ℝ) < 1 := by
    intro n hn hlt
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    rw [← logb2_div hn'.ne' ha'.ne']
    have hlt' : (n : ℝ) / a < 2 := (div_lt_iff₀ ha').mpr (by exact_mod_cast hlt)
    exact (logb2_lt_logb2 (div_pos hn' ha') hlt').trans_eq (Real.logb_self_eq_one (by norm_num))
  have hd_diff : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA) < 1 := by
    rw [ruzsaDist_self_eq, H_uniform A hA, hAcard]
    have hdiff_ne : (A - A).Nonempty := by
      obtain ⟨a, ha⟩ := hA; exact ⟨0, by simpa using Finset.sub_mem_sub ha ha⟩
    have hsupp : ∀ z : ZMod m, 0 < ((Dist.uniform A hA).sub (Dist.uniform A hA)).p z → z ∈ A - A := by
      intro z hz
      rw [Dist.sub_eq_conv_neg, Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : ZMod m, (Dist.uniform A hA).p x * (Dist.uniform A hA).neg.p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.neg_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso; apply hnot
          have heq : z = x - (-(z - x)) := by abel
          rw [heq]; exact Finset.sub_mem_sub hx hzx
        · ring
        · ring
        · ring
      linarith
    have hle := H_le_log_supp ((Dist.uniform A hA).sub (Dist.uniform A hA)) hdiff_ne hsupp
    linarith [hlog2_lt (Finset.card_pos.mpr hdiff_ne) hsub]
  have hd_sum : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA).neg < 1 := by
    rw [ruzsaDist_self_neg_eq, H_uniform A hA, hAcard]
    have hsum_ne : (A + A).Nonempty := by
      obtain ⟨a, ha⟩ := hA; exact ⟨a + a, Finset.add_mem_add ha ha⟩
    have hsupp : ∀ z : ZMod m, 0 < ((Dist.uniform A hA).conv (Dist.uniform A hA)).p z → z ∈ A + A := by
      intro z hz
      rw [Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : ZMod m, (Dist.uniform A hA).p x * (Dist.uniform A hA).p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso; apply hnot
          have heq : z = x + (z - x) := by abel
          rw [heq]; exact Finset.add_mem_add hx hzx
        · ring
        · ring
        · ring
      linarith
    have hle := H_le_log_supp ((Dist.uniform A hA).conv (Dist.uniform A hA)) hsum_ne hsupp
    linarith [hlog2_lt (Finset.card_pos.mpr hsum_ne) hadd]
  have htau (H : AddSubgroup (ZMod m)) : Real.logb 2 (a : ℝ) ≤
      2 * tauA A hA (Dist.uniformSubgroup H) := by
    rw [tauA_uniformSubgroup A hA H, hAcard]
    have hp : (0 : ℝ) < maxCosetInter A H := Nat.cast_pos.mpr (one_le_maxCosetInter hA H)
    apply logb2_le_logb2 (Nat.cast_pos.mpr ha)
    rw [le_div_iff₀ (pow_pos hp 2)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg a)
    exact_mod_cast interval_coset haa H
  have htor : HasTorsion m (ZMod m) := fun x => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rcases hB with hB | hB
  · obtain ⟨H, hH⟩ := hB.2 (ZMod m) htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
    rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
    exact (htau H).trans (hH.trans (mul_le_of_le_one_right hB.1 hd_diff.le))
  · obtain ⟨H, hH⟩ := hB.2 (ZMod m) htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
    rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
    exact (htau H).trans (hH.trans (mul_le_of_le_one_right hB.1 hd_sum.le))

end PFRLogM
