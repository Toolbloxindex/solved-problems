import PFRTorsion.Entropy
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace PFRTorsion

open scoped BigOperators

/-! ### Additive Group Operations on Discrete Distributions -/

namespace Dist

variable {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']

/-- Translate a distribution by `g : G`: law of `X + g`. -/
noncomputable def translate (X : Dist G) (g : G) : Dist G := X.map (· + g)

/-- Negation of a distribution: law of `-X`. -/
noncomputable def neg (X : Dist G) : Dist G := X.map (- ·)

/-- Independent sum (convolution) of two distributions: law of `X + Y`. -/
noncomputable def conv (X Y : Dist G) : Dist G := (X.prod Y).map (fun p => p.1 + p.2)

/-- Independent difference of two distributions: law of `X - Y`. -/
noncomputable def sub (X Y : Dist G) : Dist G := (X.prod Y).map (fun p => p.1 - p.2)

/-- Independent sum of an indexed family of distributions: law of `∑ i, X i`. -/
noncomputable def sumPi {κ : Type*} [Fintype κ] [DecidableEq κ] (X : κ → Dist G) : Dist G :=
  (Dist.pi X).map (fun f => ∑ i : κ, f i)

/-- Finset of elements of an additive subgroup `H`. -/
noncomputable def subgroupFinset (H : AddSubgroup G) : Finset G :=
  open Classical in Finset.univ.filter (· ∈ H)

theorem mem_subgroupFinset {H : AddSubgroup G} {x : G} : x ∈ subgroupFinset H ↔ x ∈ H := by
  classical
  simp [subgroupFinset]

theorem subgroupFinset_nonempty (H : AddSubgroup G) : (subgroupFinset H).Nonempty :=
  ⟨0, mem_subgroupFinset.mpr H.zero_mem⟩

theorem subgroupFinset_card (H : AddSubgroup G) [Fintype H] :
    (subgroupFinset H).card = Fintype.card H := by
  classical
  simpa [subgroupFinset] using (Fintype.card_subtype (· ∈ H)).symm

/-- Uniform distribution on a finite additive subgroup `H ≤ G`. -/
noncomputable def uniformSubgroup (H : AddSubgroup G) : Dist G :=
  Dist.uniform (subgroupFinset H) (subgroupFinset_nonempty H)

theorem uniformSubgroup_p (H : AddSubgroup G) (x : G) :
    (uniformSubgroup H).p x =
      (open Classical in if x ∈ H then (1 : ℝ) / ((subgroupFinset H).card : ℝ) else 0) := by
  classical
  simp [uniformSubgroup, uniform_p, mem_subgroupFinset]

theorem translate_p (X : Dist G) (g x : G) : (X.translate g).p x = X.p (x - g) := by
  simpa [translate, Equiv.addRight_symm_apply, sub_eq_add_neg] using map_p_equiv X (Equiv.addRight g) x

theorem neg_p (X : Dist G) (x : G) : X.neg.p x = X.p (-x) :=
  map_p_equiv X (Equiv.neg G) x

theorem translate_zero (X : Dist G) : X.translate 0 = X := by
  ext x; simp [translate_p]

theorem translate_translate (X : Dist G) (g₁ g₂ : G) :
    (X.translate g₁).translate g₂ = X.translate (g₁ + g₂) := by
  ext x; simp [translate_p, sub_sub, add_comm]

theorem neg_neg (X : Dist G) : X.neg.neg = X := by
  ext x; simp [neg_p]

theorem neg_translate (X : Dist G) (g : G) : (X.translate g).neg = X.neg.translate (-g) := by
  ext x; simp [neg_p, translate_p, sub_eq_add_neg, add_comm]

theorem conv_p (X Y : Dist G) (z : G) : (X.conv Y).p z = ∑ x : G, X.p x * Y.p (z - x) := by
  classical
  simp only [conv, map_p, prod_p, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (z - x)]
  · simp
  · intro y _ hy
    have hne : x + y ≠ z := fun h => hy (eq_sub_of_add_eq' h)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (z - x)) hmem

theorem conv_comm (X Y : Dist G) : X.conv Y = Y.conv X := by
  ext z
  rw [conv_p, conv_p]
  refine (Equiv.sum_comp (Equiv.subLeft z) (fun x => X.p x * Y.p (z - x))).symm.trans ?_
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [mul_comm]

theorem conv_assoc (X Y Z : Dist G) : (X.conv Y).conv Z = X.conv (Y.conv Z) := by
  ext w
  simp only [conv_p, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  let e : G ≃ G := Equiv.addLeft x
  have he : ∀ y : G, X.p x * (Y.p y * Z.p (w - x - y)) =
      X.p x * Y.p (e y - x) * Z.p (w - e y) := fun y => by
    simp [e, sub_sub, mul_assoc]
  simp_rw [he]
  exact (Equiv.sum_comp e (fun u => X.p x * Y.p (u - x) * Z.p (w - u))).symm

theorem conv_dirac (X : Dist G) (g : G) : X.conv (dirac g) = X.translate g := by
  classical
  ext z
  rw [conv_p, translate_p, Finset.sum_eq_single (z - g)]
  · simp [dirac_p]
  · intro x _ hx
    have hne : z - x ≠ g := by
      intro h
      apply hx
      exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp h).symm)
    simp [dirac_p, hne]
  · intro h; exact absurd (Finset.mem_univ (z - g)) h

theorem conv_translate_left (X Y : Dist G) (g : G) :
    (X.translate g).conv Y = (X.conv Y).translate g := by
  rw [← conv_dirac, conv_assoc, conv_comm (dirac g) Y, ← conv_assoc, conv_dirac]

theorem conv_translate_right (X Y : Dist G) (g : G) :
    X.conv (Y.translate g) = (X.conv Y).translate g := by
  rw [conv_comm, conv_translate_left, conv_comm]

theorem sub_eq_conv_neg (X Y : Dist G) : X.sub Y = X.conv Y.neg := by
  unfold sub conv neg
  calc (X.prod Y).map (fun p => p.1 - p.2)
      = ((X.prod Y).map (fun p => (id p.1, -p.2))).map (fun q => q.1 + q.2) := by
        rw [map_comp]; congr 1; funext ⟨a, b⟩; simp [sub_eq_add_neg]
    _ = ((X.map id).prod (Y.map (- ·))).map (fun q => q.1 + q.2) := by rw [prod_map]
    _ = (X.prod (Y.map (- ·))).map (fun q => q.1 + q.2) := by rw [map_id]

theorem conv_neg (X Y : Dist G) : (X.conv Y).neg = X.neg.conv Y.neg := by
  unfold conv neg
  calc ((X.prod Y).map (fun p => p.1 + p.2)).map (- ·)
      = ((X.prod Y).map (fun p => (-p.1, -p.2))).map (fun q => q.1 + q.2) := by
        rw [map_comp, map_comp]; congr 1; funext ⟨a, b⟩; dsimp; abel
    _ = ((X.map (- ·)).prod (Y.map (- ·))).map (fun q => q.1 + q.2) := by rw [prod_map]

theorem sub_comm_neg (X Y : Dist G) : (X.sub Y).neg = Y.sub X := by
  rw [sub_eq_conv_neg, conv_neg, neg_neg, conv_comm, ← sub_eq_conv_neg]

theorem conv_map_hom (φ : G →+ G') (X Y : Dist G) :
    (X.conv Y).map φ = (X.map φ).conv (Y.map φ) := by
  unfold conv
  rw [map_comp, ← prod_map, map_comp]
  congr 1
  funext ⟨a, b⟩
  exact map_add φ a b

theorem sub_map_hom (φ : G →+ G') (X Y : Dist G) :
    (X.sub Y).map φ = (X.map φ).sub (Y.map φ) := by
  unfold sub
  rw [map_comp, ← prod_map, map_comp]
  congr 1
  funext ⟨a, b⟩
  exact map_sub φ a b

theorem translate_map_hom (φ : G →+ G') (X : Dist G) (g : G) :
    (X.translate g).map φ = (X.map φ).translate (φ g) := by
  unfold translate
  rw [map_comp, map_comp]
  congr 1
  funext x
  exact map_add φ x g

theorem neg_map_hom (φ : G →+ G') (X : Dist G) :
    X.neg.map φ = (X.map φ).neg := by
  unfold neg
  rw [map_comp, map_comp]
  congr 1
  funext x
  exact map_neg φ x

theorem conv_mix_right {ι : Type*} [Fintype ι] (X : Dist G) (w : Dist ι) (P : ι → Dist G) :
    X.conv (Dist.mix w P) = Dist.mix w (fun i => X.conv (P i)) := by
  ext z
  simp only [conv_p, mix_p, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun x _ => by ring)

theorem uniformSubgroup_neg (H : AddSubgroup G) :
    (uniformSubgroup H).neg = uniformSubgroup H := by
  classical
  ext x
  simp [neg_p, uniformSubgroup_p]

theorem uniformSubgroup_translate_mem (H : AddSubgroup G) {h : G} (hh : h ∈ H) :
    (uniformSubgroup H).translate h = uniformSubgroup H := by
  classical
  ext x
  simp only [translate_p, uniformSubgroup_p]
  have hiff : x - h ∈ H ↔ x ∈ H :=
    ⟨fun hx => by simpa using H.add_mem hx hh, fun hx => H.sub_mem hx hh⟩
  simp [hiff]

/-- The image of a uniform subgroup law under a group homomorphism is uniform on the image subgroup. -/
theorem uniformSubgroup_map_hom (φ : G →+ G') (H : AddSubgroup G) :
    (uniformSubgroup H).map φ = uniformSubgroup (H.map φ) := by
  classical
  let K : AddSubgroup G := H ⊓ φ.ker
  have hfib_card : ∀ y ∈ H.map φ,
      (Finset.univ.filter (fun x : G => x ∈ H ∧ φ x = y)).card = (subgroupFinset K).card := by
    intro y hy
    rcases AddSubgroup.mem_map.mp hy with ⟨x₀, hx₀H, rfl⟩
    refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxH, hφx⟩
      rw [mem_subgroupFinset]
      exact ⟨H.sub_mem hxH hx₀H, by change φ (x - x₀) = 0; rw [map_sub, hφx, sub_self]⟩
    · intro x₁ _ x₂ _ h
      exact sub_left_injective h
    · intro k hk
      rw [mem_subgroupFinset] at hk
      refine ⟨k + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.add_mem hk.1 hx₀H, ?_⟩,
        add_sub_cancel_right k x₀⟩
      rw [map_add, AddMonoidHom.mem_ker.mp hk.2, zero_add]
  have htot : (subgroupFinset H).card = (subgroupFinset (H.map φ)).card * (subgroupFinset K).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := subgroupFinset H) (t := subgroupFinset (H.map φ)) (f := φ)
      (fun x hx => mem_subgroupFinset.mpr (AddSubgroup.mem_map.mpr ⟨x, mem_subgroupFinset.mp hx, rfl⟩))
    rw [h1]
    have h2 : ∀ y ∈ subgroupFinset (H.map φ),
        (Finset.filter (fun x => φ x = y) (subgroupFinset H)).card = (subgroupFinset K).card := by
      intro y hy
      have hfilt : Finset.filter (fun x => φ x = y) (subgroupFinset H) =
          Finset.univ.filter (fun x : G => x ∈ H ∧ φ x = y) := by
        ext x; simp [subgroupFinset]
      rw [hfilt]
      exact hfib_card y (mem_subgroupFinset.mp hy)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hKpos : (0 : ℝ) < ((subgroupFinset K).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (subgroupFinset_nonempty K))
  have hHpos : (0 : ℝ) < ((subgroupFinset H).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (subgroupFinset_nonempty H))
  ext y
  rw [map_p, uniformSubgroup_p]
  by_cases hy : y ∈ H.map φ
  · rw [if_pos hy]
    have hsum : ∑ x ∈ Finset.univ.filter (fun x => φ x = y), (uniformSubgroup H).p x =
        ((Finset.univ.filter (fun x : G => x ∈ H ∧ φ x = y)).card : ℝ) *
          ((1 : ℝ) / ((subgroupFinset H).card : ℝ)) := by
      simp_rw [uniformSubgroup_p]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun x => φ x = y)).filter (· ∈ H) =
          Finset.univ.filter (fun x : G => x ∈ H ∧ φ x = y) := by
        ext x; simp [and_comm]
      rw [hfilt]
    rw [hsum, hfib_card y hy]
    have htotR : ((subgroupFinset H).card : ℝ) =
        ((subgroupFinset (H.map φ)).card : ℝ) * ((subgroupFinset K).card : ℝ) := by
      exact_mod_cast htot
    rw [htotR]
    field_simp [hKpos.ne']
  · rw [if_neg hy]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [uniformSubgroup_p]
    have hxnotH : x ∉ H := fun hxH =>
      hy (AddSubgroup.mem_map.mpr ⟨x, hxH, (Finset.mem_filter.mp hx).2⟩)
    simp [hxnotH]

theorem sumPi_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e : κ₂ ≃ κ₁) (X : κ₁ → Dist G) :
    Dist.sumPi (fun i => X (e i)) = Dist.sumPi X := by
  unfold sumPi
  rw [← pi_map_equiv e X, map_comp]
  congr 1
  funext f
  exact Equiv.sum_comp e f

theorem sumPi_split {κ : Type*} [Fintype κ] [DecidableEq κ] (P : κ → Prop) [DecidablePred P]
    (X : κ → Dist G) :
    Dist.sumPi X =
      (Dist.sumPi (fun i : {i : κ // P i} => X i.1)).conv
        (Dist.sumPi (fun i : {i : κ // ¬ P i} => X i.1)) := by
  unfold sumPi conv
  rw [← prod_map, ← pi_map_split P X, map_comp, map_comp]
  congr 1
  funext f
  exact (Fintype.sum_subtype_add_sum_subtype P f).symm

theorem sumPi_single_conv {κ : Type*} [Fintype κ] [DecidableEq κ] (X : κ → Dist G) (i₀ : κ) :
    Dist.sumPi X = (X i₀).conv (Dist.sumPi (fun i : {i : κ // i ≠ i₀} => X i.1)) := by
  rw [sumPi_split (fun i => i = i₀) X]
  congr 1
  let e : Unit ≃ {i : κ // i = i₀} :=
    { toFun := fun _ => ⟨i₀, rfl⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, hi⟩ => Subtype.ext hi.symm }
  rw [← @sumPi_equiv _ _ _ _ _ (Subtype.fintype (fun i => i = i₀)) _ _ _ e]
  unfold sumPi
  let eqv : (Unit → G) ≃ G :=
    { toFun := fun f => f ()
      invFun := fun g _ => g
      left_inv := fun f => by funext u; cases u; rfl
      right_inv := fun _ => rfl }
  have hsum : (fun f : Unit → G => ∑ i : Unit, f i) = eqv := by
    funext f; simp [eqv]
  rw [hsum]
  ext g
  rw [map_p_equiv, pi_p]
  simp [eqv, e]

theorem sumPi_map_hom {κ : Type*} [Fintype κ] [DecidableEq κ] (φ : G →+ G') (X : κ → Dist G) :
    (Dist.sumPi X).map φ = Dist.sumPi (fun i => (X i).map φ) := by
  classical
  unfold sumPi
  rw [map_comp]
  have hpi : (Dist.pi X).map (fun f i => φ (f i)) = Dist.pi (fun i => (X i).map φ) := by
    ext g
    simp only [map_p, pi_p, Finset.sum_filter]
    let hfun : ∀ i : κ, G → ℝ := fun i x => if φ x = g i then (X i).p x else 0
    have hprod : ∀ f : κ → G, (if (fun i => φ (f i)) = g then ∏ i, (X i).p (f i) else 0) =
        ∏ i, hfun i (f i) := by
      intro f
      by_cases hf : (fun i => φ (f i)) = g
      · rw [if_pos hf]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp [hfun, congrFun hf i]
      · rw [if_neg hf]
        have hex : ∃ i, φ (f i) ≠ g i := by
          by_contra hall
          push Not at hall
          exact hf (funext hall)
        rcases hex with ⟨i, hi⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hfun, if_neg hi])
    refine (Finset.sum_congr rfl (fun f _ => by convert hprod f)).trans ?_
    rw [← Fintype.prod_sum hfun]
  rw [← hpi, map_comp]
  congr 1
  funext f
  exact map_sum φ f Finset.univ

theorem sumPi_fin_two (X : Fin 2 → Dist G) :
    Dist.sumPi X = (X 0).conv (X 1) := by
  rw [sumPi_single_conv X 0]
  congr 1
  unfold sumPi
  let eqv : ({i : Fin 2 // i ≠ 0} → G) ≃ G :=
    { toFun := fun f => f ⟨1, by decide⟩
      invFun := fun g _ => g
      left_inv := fun f => by
        funext ⟨i, hi⟩
        fin_cases i
        · exact absurd rfl hi
        · rfl
      right_inv := fun _ => rfl }
  have hsum : (fun f : {i : Fin 2 // i ≠ 0} → G => ∑ i, f i) = eqv := by
    funext f
    rw [Finset.sum_eq_single ⟨1, by decide⟩]
    · rfl
    · intro ⟨i, hi⟩ _ hne
      fin_cases i
      · exact absurd rfl hi
      · exact absurd rfl hne
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  ext g
  rw [map_p_equiv, pi_p]
  rw [Finset.prod_eq_single ⟨1, by decide⟩]
  · rfl
  · intro ⟨i, hi⟩ _ hne
    fin_cases i
    · exact absurd rfl hi
    · exact absurd rfl hne
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sumPi_fin_one (X : Fin 1 → Dist G) : Dist.sumPi X = X 0 := by
  unfold sumPi
  let eqv : (Fin 1 → G) ≃ G :=
    { toFun := fun f => f 0
      invFun := fun g _ => g
      left_inv := fun f => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  have hsum : (fun f : Fin 1 → G => ∑ i : Fin 1, f i) = eqv := by
    funext f; simp [eqv]
  rw [hsum]
  ext g
  rw [map_p_equiv, pi_p]
  simp [eqv]

theorem sumPi_fin_succ {n : ℕ} (X : Fin (n + 1) → Dist G) :
    Dist.sumPi X = (X 0).conv (Dist.sumPi (fun i : Fin n => X i.succ)) := by
  rw [sumPi_single_conv X 0]
  congr 1
  let e : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun j => j.1.pred j.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.succ_pred j hj) }
  exact (sumPi_equiv e (fun j : {i : Fin (n + 1) // i ≠ 0} => X j.1)).symm

end Dist

/-! ### Entropy of Group Operations, Ruzsa Distance, and Multidistance -/

variable {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']

theorem H_translate (X : Dist G) (g : G) : H (X.translate g) = H X :=
  H_map_equiv X (Equiv.addRight g)

theorem H_neg (X : Dist G) : H X.neg = H X :=
  H_map_equiv X (Equiv.neg G)

theorem H_sub_comm (X Y : Dist G) : H (X.sub Y) = H (Y.sub X) := by
  rw [← H_neg (X.sub Y), Dist.sub_comm_neg]

theorem H_uniformSubgroup (Hsub : AddSubgroup G) :
    H (Dist.uniformSubgroup Hsub) = Real.logb 2 ((Dist.subgroupFinset Hsub).card : ℝ) :=
  H_uniform (Dist.subgroupFinset Hsub) (Dist.subgroupFinset_nonempty Hsub)

theorem H_le_H_conv_left (X Y : Dist G) : H X ≤ H (X.conv Y) := by
  let μ : Dist (G × G) := (X.prod Y).map (fun p => (p.1 + p.2, p.2))
  have h1 := H_cond_le μ
  have hfst : μ.fst = X.conv Y := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have hsnd : μ.snd = Y := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    change (X.prod Y).map Prod.snd = Y
    rw [Dist.map_snd_eq_snd, Dist.prod_snd]
  have hμ : H μ = H X + H Y := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun q => (q.1 - q.2, q.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨c, b⟩ => by simp }
    have := H_map_equiv (X.prod Y) e
    simpa [μ, e, H_prod] using this
  rw [H_cond_eq_sub, hμ, hsnd, hfst] at h1
  linarith

theorem H_le_H_conv_right (X Y : Dist G) : H Y ≤ H (X.conv Y) := by
  rw [Dist.conv_comm]
  exact H_le_H_conv_left Y X

theorem H_le_H_sub_left (X Y : Dist G) : H X ≤ H (X.sub Y) := by
  rw [Dist.sub_eq_conv_neg]
  exact H_le_H_conv_left X Y.neg

theorem H_le_H_sub_right (X Y : Dist G) : H Y ≤ H (X.sub Y) := by
  rw [H_sub_comm]
  exact H_le_H_sub_left Y X

theorem H_conv_uniformSubgroup (Z : Dist G) (K : AddSubgroup G) [Fintype (G ⧸ K)] :
    H (Z.conv (Dist.uniformSubgroup K)) =
      H (Z.map (QuotientAddGroup.mk' K)) + Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) := by
  classical
  let q := QuotientAddGroup.mk' K
  have hKpos : (0 : ℝ) < ((Dist.subgroupFinset K).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty K))
  have hp : ∀ g : G, (Z.conv (Dist.uniformSubgroup K)).p g =
      (Z.map q).p (q g) / ((Dist.subgroupFinset K).card : ℝ) := by
    intro g
    rw [Dist.conv_p, Dist.map_p, Finset.sum_div]
    simp_rw [Dist.uniformSubgroup_p]
    have hrew : ∀ x : G, Z.p x * (if g - x ∈ K then 1 / ((Dist.subgroupFinset K).card : ℝ) else 0) =
        if q x = q g then Z.p x / ((Dist.subgroupFinset K).card : ℝ) else 0 := by
      intro x
      have hiff : g - x ∈ K ↔ q x = q g := by
        change g - x ∈ K ↔ (x : G ⧸ K) = (g : G ⧸ K)
        rw [QuotientAddGroup.eq, show -x + g = g - x from by abel]
      by_cases hx : g - x ∈ K
      · rw [if_pos hx, if_pos (hiff.mp hx)]; ring
      · rw [if_neg hx, if_neg (fun h => hx (hiff.mpr h))]; ring
    simp_rw [hrew]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  have hfib : ∀ c : G ⧸ K, (Finset.univ.filter (fun g : G => q g = c)).card =
      (Dist.subgroupFinset K).card := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H g₀ =>
      refine Finset.card_bij (fun g _ => g - g₀) ?_ ?_ ?_
      · intro g hg
        rw [Dist.mem_subgroupFinset]
        have hq : q g = q g₀ := (Finset.mem_filter.mp hg).2
        change (g : G ⧸ K) = (g₀ : G ⧸ K) at hq
        rw [QuotientAddGroup.eq] at hq
        have hneg := K.neg_mem hq
        simpa [sub_eq_add_neg, add_comm] using hneg
      · intro g₁ _ g₂ _ h; exact sub_left_injective h
      · intro k hk
        rw [Dist.mem_subgroupFinset] at hk
        refine ⟨k + g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right k g₀⟩
        change ((k + g₀ : G) : G ⧸ K) = (g₀ : G ⧸ K)
        rw [QuotientAddGroup.eq]
        simpa using K.neg_mem hk
  unfold H
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := q)
    (fun _ _ => Finset.mem_univ _)]
  have hinner : ∀ c : G ⧸ K,
      ∑ g ∈ Finset.univ.filter (fun g : G => q g = c),
        (Z.conv (Dist.uniformSubgroup K)).p g * Real.logb 2 ((Z.conv (Dist.uniformSubgroup K)).p g) =
      (Z.map q).p c * Real.logb 2 ((Z.map q).p c) -
        (Z.map q).p c * Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) := by
    intro c
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => q g = c),
        (Z.conv (Dist.uniformSubgroup K)).p g * Real.logb 2 ((Z.conv (Dist.uniformSubgroup K)).p g) =
        ((Z.map q).p c / ((Dist.subgroupFinset K).card : ℝ)) *
          Real.logb 2 ((Z.map q).p c / ((Dist.subgroupFinset K).card : ℝ)) := by
      intro g hg
      rw [hp g, (Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib c]
    by_cases hc : 0 < (Z.map q).p c
    · rw [logb2_div hc.ne' hKpos.ne']
      field_simp [hKpos.ne']
    · have hc0 : (Z.map q).p c = 0 := le_antisymm (not_lt.mp hc) ((Z.map q).nonneg c)
      simp [hc0]
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, (Z.map q).sum_eq_one, one_mul]
  ring

/-- Entropic Ruzsa distance `d[X; Y] = H(X - Y) - (1/2) H(X) - (1/2) H(Y)`. -/
noncomputable def ruzsaDist (X Y : Dist G) : ℝ :=
  H (X.sub Y) - (1 / 2) * H X - (1 / 2) * H Y

/-- Multidistance `D[X_0, ..., X_{p-1}] = H(∑ X_r) - (1/p) ∑ H(X_r)`. -/
noncomputable def multiDist {p : ℕ} (X : Fin p → Dist G) : ℝ :=
  H (Dist.sumPi X) - (1 / (p : ℝ)) * ∑ r : Fin p, H (X r)

theorem ruzsaDist_nonneg (X Y : Dist G) : 0 ≤ ruzsaDist X Y := by
  unfold ruzsaDist
  linarith [H_le_H_sub_left X Y, H_le_H_sub_right X Y]

theorem ruzsaDist_comm (X Y : Dist G) : ruzsaDist X Y = ruzsaDist Y X := by
  unfold ruzsaDist
  rw [H_sub_comm]
  ring

theorem ruzsaDist_neg (X Y : Dist G) : ruzsaDist X.neg Y.neg = ruzsaDist X Y := by
  unfold ruzsaDist
  have hsub : X.neg.sub Y.neg = (X.sub Y).neg := by
    rw [Dist.sub_eq_conv_neg, Dist.sub_eq_conv_neg, Dist.conv_neg]
  rw [hsub, H_neg, H_neg, H_neg]

theorem ruzsaDist_translate_left (X Y : Dist G) (g : G) :
    ruzsaDist (X.translate g) Y = ruzsaDist X Y := by
  unfold ruzsaDist
  rw [Dist.sub_eq_conv_neg, Dist.conv_translate_left, ← Dist.sub_eq_conv_neg, H_translate,
    H_translate]

theorem ruzsaDist_translate_right (X Y : Dist G) (g : G) :
    ruzsaDist X (Y.translate g) = ruzsaDist X Y := by
  rw [ruzsaDist_comm, ruzsaDist_translate_left, ruzsaDist_comm]

theorem ruzsaDist_self_eq (X : Dist G) : ruzsaDist X X = H (X.sub X) - H X := by
  unfold ruzsaDist; ring

theorem ruzsaDist_self_neg_eq (X : Dist G) : ruzsaDist X X.neg = H (X.conv X) - H X := by
  unfold ruzsaDist
  rw [Dist.sub_eq_conv_neg, Dist.neg_neg, H_neg]
  ring

theorem ruzsaDist_neg_self_eq (X : Dist G) : ruzsaDist X.neg X = H (X.conv X) - H X := by
  rw [ruzsaDist_comm, ruzsaDist_self_neg_eq]

theorem multiDist_nonneg {p : ℕ} (hp : 1 ≤ p) (X : Fin p → Dist G) : 0 ≤ multiDist X := by
  unfold multiDist
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hle : ∑ r : Fin p, H (X r) ≤ ∑ _r : Fin p, H (Dist.sumPi X) := by
    refine Finset.sum_le_sum (fun r _ => ?_)
    rw [Dist.sumPi_single_conv X r]
    exact H_le_H_conv_left _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hdiv := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hppos.le)
  have hcancel : (1 / (p : ℝ)) * ((p : ℝ) * H (Dist.sumPi X)) = H (Dist.sumPi X) := by
    field_simp [hppos.ne']
  linarith

theorem multiDist_perm {p : ℕ} (e : Fin p ≃ Fin p) (X : Fin p → Dist G) :
    multiDist (fun r => X (e r)) = multiDist X := by
  unfold multiDist
  rw [Dist.sumPi_equiv e X, Equiv.sum_comp e (fun r => H (X r))]

theorem multiDist_const {p : ℕ} (hp : 1 ≤ p) (X : Dist G) :
    multiDist (fun _ : Fin p => X) = H (Dist.sumPi (fun _ : Fin p => X)) - H X := by
  unfold multiDist
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hpne]

/-! ### Lemma 2.1: Entropic Ruzsa Calculus -/

/-- Fibre conditional distribution `(X | φ(X) = a)`. -/
noncomputable def condFib (X : Dist G) (φ : G →+ G') (a : G') : Dist G :=
  (X.map (fun x => (x, φ x))).condFst a

/-- Lemma 2.1(i): Homomorphism fibring identity. -/
theorem ruzsaDist_fibring_identity (φ : G →+ G') (X Y : Dist G) :
    ruzsaDist X Y =
      ruzsaDist (X.map φ) (Y.map φ) +
        ∑ a : G', ∑ b : G',
          (X.map φ).p a * (Y.map φ).p b * ruzsaDist (condFib X φ a) (condFib Y φ b) +
        I_cmut ((X.prod Y).map (fun p => ((p.1 - p.2, (φ p.1, φ p.2)), φ (p.1 - p.2)))) := by
  let μX : Dist (G × G') := X.map (fun x => (x, φ x))
  let μY : Dist (G × G') := Y.map (fun y => (y, φ y))
  have hX_chain : H X = H (X.map φ) + H_cond μX := by
    have h := H_chain_rule μX
    have hsnd : μX.snd = X.map φ := by rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [H_pair_deterministic, hsnd] at h
    exact h
  have hY_chain : H Y = H (Y.map φ) + H_cond μY := by
    have h := H_chain_rule μY
    have hsnd : μY.snd = Y.map φ := by rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [H_pair_deterministic, hsnd] at h
    exact h
  let ν : Dist ((G × (G' × G')) × G') :=
    (X.prod Y).map (fun p => ((p.1 - p.2, (φ p.1, φ p.2)), φ (p.1 - p.2)))
  have hcmut := I_cmut_eq_sub_H_cond ν
  have hν1 : ν.map (fun q => (q.1.1, q.2)) = (X.sub Y).map (fun z => (z, φ z)) := by
    rw [Dist.map_comp]
    unfold Dist.sub
    rw [Dist.map_comp]
    rfl
  have hsub_chain : H (X.sub Y) = H ((X.map φ).sub (Y.map φ)) + H_cond (ν.map (fun q => (q.1.1, q.2))) := by
    rw [hν1]
    have h := H_chain_rule ((X.sub Y).map (fun z => (z, φ z)))
    have hsnd : ((X.sub Y).map (fun z => (z, φ z))).snd = (X.map φ).sub (Y.map φ) := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]
      exact Dist.sub_map_hom φ X Y
    rw [H_pair_deterministic, hsnd] at h
    exact h
  have hcond_eq : H_cond (ν.map (fun q => (q.1.1, (q.1.2, q.2)))) =
      H_cond ((X.prod Y).map (fun p => (p.1 - p.2, (φ p.1, φ p.2)))) := by
    have hL : ν.map (fun q => (q.1.1, (q.1.2, q.2))) =
        (X.prod Y).map (fun p => (p.1 - p.2, ((φ p.1, φ p.2), φ (p.1 - p.2)))) := by
      rw [Dist.map_comp]; rfl
    rw [hL]
    exact H_cond_eq_of_determine_on_supp
      ⟨Prod.fst, fun _ _ => rfl⟩
      ⟨fun ab => (ab, ab.1 - ab.2), fun p _ => by simp [map_sub]⟩
  have hcond_sub : H_cond ((X.prod Y).map (fun p => (p.1 - p.2, (φ p.1, φ p.2)))) =
      ∑ a : G', ∑ b : G', (X.map φ).p a * (Y.map φ).p b * H ((condFib X φ a).sub (condFib Y φ b)) := by
    unfold H_cond
    rw [Fintype.sum_prod_type]
    have hsnd : ((X.prod Y).map (fun p => (p.1 - p.2, (φ p.1, φ p.2)))).snd =
        (X.map φ).prod (Y.map φ) := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]
      exact Dist.prod_map X Y φ φ
    rw [hsnd]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [Dist.prod_p]
    by_cases ha : 0 < (X.map φ).p a
    · by_cases hb : 0 < (Y.map φ).p b
      · congr 2
        have hjoint : ((X.prod Y).map (fun p => (p.1 - p.2, (φ p.1, φ p.2)))).condFst (a, b) =
            (((X.prod Y).map (fun p => ((p.1, p.2), (φ p.1, φ p.2)))).condFst (a, b)).map
              (fun p => p.1 - p.2) := by
          rw [← Dist.condFst_map_left ((X.prod Y).map (fun p => ((p.1, p.2), (φ p.1, φ p.2))))
            (fun p => p.1 - p.2) (a, b), Dist.map_comp]
          rfl
        rw [hjoint]
        have hprod_cond : ((X.prod Y).map (fun p => ((p.1, p.2), (φ p.1, φ p.2)))).condFst (a, b) =
            (condFib X φ a).prod (condFib Y φ b) := by
          let μXY : Dist ((G × G) × (G' × G')) :=
            (X.prod Y).map (fun p => ((p.1, p.2), (φ p.1, φ p.2)))
          have hμXY_snd : μXY.snd = (X.map φ).prod (Y.map φ) := by
            rw [← Dist.map_snd_eq_snd, Dist.map_comp]
            exact Dist.prod_map X Y φ φ
          have hab : 0 < μXY.snd.p (a, b) := by rw [hμXY_snd, Dist.prod_p]; exact mul_pos ha hb
          have hμX_snd : μX.snd = X.map φ := by rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
          have hμY_snd : μY.snd = Y.map φ := by rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
          have ha' : 0 < μX.snd.p a := by rwa [hμX_snd]
          have hb' : 0 < μY.snd.p b := by rwa [hμY_snd]
          ext ⟨x, y⟩
          rw [Dist.condFst_p_of_pos hab, hμXY_snd, Dist.prod_p, Dist.prod_p]
          unfold condFib
          rw [Dist.condFst_p_of_pos ha', Dist.condFst_p_of_pos hb', hμX_snd, hμY_snd]
          have hμXY_p : μXY.p ((x, y), (a, b)) = μX.p (x, a) * μY.p (y, b) := by
            have heq : μXY = (μX.prod μY).map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
              calc μXY
                  = ((X.prod Y).map (fun p => ((p.1, φ p.1), (p.2, φ p.2)))).map
                      (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
                    rw [Dist.map_comp]; rfl
                _ = (μX.prod μY).map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
                    rw [Dist.prod_map X Y (fun x => (x, φ x)) (fun y => (y, φ y))]
            rw [heq]
            let e : (G × G') × (G × G') ≃ (G × G) × (G' × G') :=
              { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
                invFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
                left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
                right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
            exact (Dist.map_p_equiv (μX.prod μY) e ((x, y), (a, b)))
          rw [hμXY_p]
          field_simp [ha.ne', hb.ne']
        rw [hprod_cond]
        rfl
      · have hb0 : (Y.map φ).p b = 0 := le_antisymm (not_lt.mp hb) ((Y.map φ).nonneg b)
        simp [hb0]
    · have ha0 : (X.map φ).p a = 0 := le_antisymm (not_lt.mp ha) ((X.map φ).nonneg a)
      simp [ha0]
  have hfib_sum : ∑ a : G', ∑ b : G',
        (X.map φ).p a * (Y.map φ).p b * ruzsaDist (condFib X φ a) (condFib Y φ b) =
      H_cond ((X.prod Y).map (fun p => (p.1 - p.2, (φ p.1, φ p.2)))) -
        (1 / 2) * H_cond μX - (1 / 2) * H_cond μY := by
    rw [hcond_sub]
    unfold ruzsaDist H_cond
    have hμX_snd : μX.snd = X.map φ := by rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    have hμY_snd : μY.snd = Y.map φ := by rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hμX_snd, hμY_snd]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      have h1 : ∑ a : G', ∑ b : G', (X.map φ).p a * (Y.map φ).p b * ((1 / 2) * H (condFib X φ a)) =
          (1 / 2) * ∑ a : G', (X.map φ).p a * H (condFib X φ a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hrew : ∀ b : G', (X.map φ).p a * (Y.map φ).p b * ((1 / 2) * H (condFib X φ a)) =
            (Y.map φ).p b * ((1 / 2) * ((X.map φ).p a * H (condFib X φ a))) := fun b => by ring
        simp_rw [hrew, ← Finset.sum_mul, (Y.map φ).sum_eq_one, one_mul]
      exact h1
    · have h2 : ∑ a : G', ∑ b : G', (X.map φ).p a * (Y.map φ).p b * ((1 / 2) * H (condFib Y φ b)) =
          (1 / 2) * ∑ b : G', (Y.map φ).p b * H (condFib Y φ b) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have hrew : ∀ a : G', (X.map φ).p a * (Y.map φ).p b * ((1 / 2) * H (condFib Y φ b)) =
            (X.map φ).p a * ((1 / 2) * ((Y.map φ).p b * H (condFib Y φ b))) := fun a => by ring
        simp_rw [hrew, ← Finset.sum_mul, (X.map φ).sum_eq_one, one_mul]
      exact h2
  unfold ruzsaDist at *
  linarith

theorem ruzsaDist_map_le (φ : G →+ G') (X Y : Dist G) :
    ruzsaDist (X.map φ) (Y.map φ) ≤ ruzsaDist X Y := by
  have hid := ruzsaDist_fibring_identity φ X Y
  have hfib : 0 ≤ ∑ a : G', ∑ b : G',
      (X.map φ).p a * (Y.map φ).p b * ruzsaDist (condFib X φ a) (condFib Y φ b) :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      mul_nonneg (mul_nonneg ((X.map φ).nonneg a) ((Y.map φ).nonneg b)) (ruzsaDist_nonneg _ _)))
  have hcmut := I_cmut_nonneg ((X.prod Y).map (fun p => ((p.1 - p.2, (φ p.1, φ p.2)), φ (p.1 - p.2))))
  linarith

theorem ruzsaDist_fibres_le (φ : G →+ G') (X Y : Dist G) :
    ∑ a : G', ∑ b : G',
      (X.map φ).p a * (Y.map φ).p b * ruzsaDist (condFib X φ a) (condFib Y φ b) ≤ ruzsaDist X Y := by
  have hid := ruzsaDist_fibring_identity φ X Y
  have hbase := ruzsaDist_nonneg (X.map φ) (Y.map φ)
  have hcmut := I_cmut_nonneg ((X.prod Y).map (fun p => ((p.1 - p.2, (φ p.1, φ p.2)), φ (p.1 - p.2))))
  linarith

/-- Lemma 2.1(ii): Ruzsa submodularity for correlated `(U, V)` and independent `Y`. -/
theorem ruzsa_submodularity (μ : Dist (G × G)) (Y : Dist G) :
    H (μ.map (fun p => p.1 - p.2)) + H Y ≤
      H ((μ.prod Y).map (fun p => p.1.1 - p.2)) + H ((μ.prod Y).map (fun p => p.1.2 - p.2)) := by
  let Ω : Dist ((G × G) × G) := μ.prod Y
  have hsub := H_submodularity_map Ω
    (fun p => p.1.1 - p.2)
    (fun p => p.1)
    (fun p => p.1.1 - p.1.2)
  have hABC : H (Ω.map (fun p => ((p.1.1 - p.2, p.1), p.1.1 - p.1.2))) = H μ + H Y := by
    have hdet : H (Ω.map (fun p => ((p.1.1 - p.2, p.1), p.1.1 - p.1.2))) = H (Ω.map id) :=
      H_map_eq_of_determine_on_supp
        ⟨fun q => (q.1.2, q.1.2.1 - q.1.1), fun ⟨⟨u, v⟩, y⟩ _ => by simp⟩
        ⟨fun p => ((p.1.1 - p.2, p.1), p.1.1 - p.1.2), fun _ _ => rfl⟩
    rw [hdet, Dist.map_id, H_prod]
  have hC : Ω.map (fun p => p.1.1 - p.1.2) = μ.map (fun p => p.1 - p.2) := by
    rw [← Dist.prod_fst μ Y, ← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have hBC : H (Ω.map (fun p => (p.1, p.1.1 - p.1.2))) = H μ := by
    have hdet : H (Ω.map (fun p => (p.1, p.1.1 - p.1.2))) = H (Ω.map Prod.fst) :=
      H_map_eq_of_determine_on_supp
        ⟨Prod.fst, fun _ _ => rfl⟩
        ⟨fun uv => (uv, uv.1 - uv.2), fun _ _ => rfl⟩
    rw [hdet, Dist.map_fst_eq_fst, Dist.prod_fst]
  have hAC : H (Ω.map (fun p => (p.1.1 - p.2, p.1.1 - p.1.2))) ≤
      H (Ω.map (fun p => p.1.1 - p.2)) + H (Ω.map (fun p => p.1.2 - p.2)) := by
    have hdet : H (Ω.map (fun p => (p.1.1 - p.2, p.1.1 - p.1.2))) =
        H (Ω.map (fun p => (p.1.1 - p.2, p.1.2 - p.2))) :=
      H_map_eq_of_determine_on_supp
        ⟨fun ab => (ab.1, ab.1 - ab.2), fun ⟨⟨u, v⟩, y⟩ _ => by simp [sub_sub_sub_cancel_left]⟩
        ⟨fun ab => (ab.1, ab.1 - ab.2), fun ⟨⟨u, v⟩, y⟩ _ => by simp [sub_sub_sub_cancel_right]⟩
    rw [hdet]
    have hle := H_le_fst_add_snd (Ω.map (fun p => (p.1.1 - p.2, p.1.2 - p.2)))
    have h1 : (Ω.map (fun p => (p.1.1 - p.2, p.1.2 - p.2))).fst = Ω.map (fun p => p.1.1 - p.2) := by
      rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
    have h2 : (Ω.map (fun p => (p.1.1 - p.2, p.1.2 - p.2))).snd = Ω.map (fun p => p.1.2 - p.2) := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rwa [h1, h2] at hle
  rw [hABC, hC, hBC] at hsub
  linarith

/-- Ruzsa triangle inequality: `d[U; V] ≤ d[U; Y] + d[Y; V]`. -/
theorem ruzsaDist_triangle (U V Y : Dist G) :
    ruzsaDist U V ≤ ruzsaDist U Y + ruzsaDist Y V := by
  have h := ruzsa_submodularity (U.prod V) Y
  have h1 : ((U.prod V).prod Y).map (fun p => p.1.1 - p.2) = U.sub Y := by
    have hproj : ((U.prod V).prod Y).map (fun p => (p.1.1, p.2)) = U.prod Y := by
      calc ((U.prod V).prod Y).map (fun p => (p.1.1, p.2))
          = ((U.prod V).map Prod.fst).prod (Y.map id) := Dist.prod_map (U.prod V) Y Prod.fst id
        _ = U.prod Y := by rw [Dist.map_fst_eq_fst, Dist.prod_fst, Dist.map_id]
    calc ((U.prod V).prod Y).map (fun p => p.1.1 - p.2)
        = (((U.prod V).prod Y).map (fun p => (p.1.1, p.2))).map (fun q => q.1 - q.2) := by
          rw [Dist.map_comp]; rfl
      _ = U.sub Y := by rw [hproj]; rfl
  have h2 : ((U.prod V).prod Y).map (fun p => p.1.2 - p.2) = V.sub Y := by
    have hproj : ((U.prod V).prod Y).map (fun p => (p.1.2, p.2)) = V.prod Y := by
      calc ((U.prod V).prod Y).map (fun p => (p.1.2, p.2))
          = ((U.prod V).map Prod.snd).prod (Y.map id) := Dist.prod_map (U.prod V) Y Prod.snd id
        _ = V.prod Y := by rw [Dist.map_snd_eq_snd, Dist.prod_snd, Dist.map_id]
    calc ((U.prod V).prod Y).map (fun p => p.1.2 - p.2)
        = (((U.prod V).prod Y).map (fun p => (p.1.2, p.2))).map (fun q => q.1 - q.2) := by
          rw [Dist.map_comp]; rfl
      _ = V.sub Y := by rw [hproj]; rfl
  rw [h1, h2] at h
  have hcomm : H (V.sub Y) = H (Y.sub V) := H_sub_comm V Y
  unfold ruzsaDist
  change H (U.sub V) + H Y ≤ H (U.sub Y) + H (V.sub Y) at h
  linarith

theorem ruzsaDist_self_le_two_self_neg (X : Dist G) :
    ruzsaDist X X ≤ 2 * ruzsaDist X X.neg := by
  have h := ruzsaDist_triangle X X X.neg
  rw [ruzsaDist_comm X.neg X] at h
  linarith

/-- Lemma 2.1(iii) (base case): Kaimonovich-Vershik-Madiman inequality for 3 independent variables. -/
theorem kvm_three (X Y Z : Dist G) :
    H ((X.conv Y).conv Z) + H X ≤ H (X.conv Y) + H (X.conv Z) := by
  let Ω : Dist ((G × G) × G) := (X.prod Y).prod Z
  have hsub := H_submodularity_map Ω
    (fun p => p.1.2)
    (fun p => p.2)
    (fun p => p.1.1 + p.1.2 + p.2)
  have hABC : H (Ω.map (fun p => ((p.1.2, p.2), p.1.1 + p.1.2 + p.2))) = H X + H Y + H Z := by
    have hdet : H (Ω.map (fun p => ((p.1.2, p.2), p.1.1 + p.1.2 + p.2))) = H (Ω.map id) :=
      H_map_eq_of_determine_on_supp
        ⟨fun q => ((q.2 - q.1.1 - q.1.2, q.1.1), q.1.2), fun ⟨⟨x, y⟩, z⟩ _ => by
          refine Prod.ext (Prod.ext ?_ rfl) rfl
          dsimp; abel⟩
        ⟨fun p => ((p.1.2, p.2), p.1.1 + p.1.2 + p.2), fun _ _ => rfl⟩
    rw [hdet, Dist.map_id, H_prod, H_prod]
  have hC : Ω.map (fun p => p.1.1 + p.1.2 + p.2) = (X.conv Y).conv Z := by
    calc Ω.map (fun p => p.1.1 + p.1.2 + p.2)
        = (((X.prod Y).prod Z).map (fun p => (p.1.1 + p.1.2, id p.2))).map (fun q => q.1 + q.2) := by
          rw [Dist.map_comp]; rfl
      _ = (((X.prod Y).map (fun p => p.1 + p.2)).prod (Z.map id)).map (fun q => q.1 + q.2) := by
          rw [Dist.prod_map (X.prod Y) Z (fun p => p.1 + p.2) id]
      _ = (X.conv Y).conv Z := by rw [Dist.map_id]; rfl
  have hAC : H (Ω.map (fun p => (p.1.2, p.1.1 + p.1.2 + p.2))) = H Y + H (X.conv Z) := by
    have hdet : H (Ω.map (fun p => (p.1.2, p.1.1 + p.1.2 + p.2))) =
        H (Ω.map (fun p => (p.1.2, p.1.1 + p.2))) :=
      H_map_eq_of_determine_on_supp
        ⟨fun q => (q.1, q.2 - q.1), fun ⟨⟨x, y⟩, z⟩ _ => by
          ext
          · rfl
          · dsimp; abel⟩
        ⟨fun q => (q.1, q.2 + q.1), fun ⟨⟨x, y⟩, z⟩ _ => by
          ext
          · rfl
          · dsimp; abel⟩
    rw [hdet]
    have hmap : Ω.map (fun p => (p.1.2, p.1.1 + p.2)) = Y.prod (X.conv Z) := by
      have hre : Ω.map (fun p => (p.1.2, (p.1.1, p.2))) = Y.prod (X.prod Z) := by
        let e : (G × G) × G ≃ G × (G × G) :=
          { toFun := fun p => (p.1.2, (p.1.1, p.2))
            invFun := fun q => ((q.2.1, q.1), q.2.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        ext ⟨y, ⟨x, z⟩⟩
        change (Ω.map e).p (y, (x, z)) = _
        rw [Dist.map_p_equiv]
        simp [Ω, e, Dist.prod_p]
        ring
      calc Ω.map (fun p => (p.1.2, p.1.1 + p.2))
          = (Ω.map (fun p => (p.1.2, (p.1.1, p.2)))).map (fun q => (id q.1, q.2.1 + q.2.2)) := by
            rw [Dist.map_comp]; rfl
        _ = (Y.prod (X.prod Z)).map (fun q => (id q.1, q.2.1 + q.2.2)) := by rw [hre]
        _ = (Y.map id).prod ((X.prod Z).map (fun r => r.1 + r.2)) :=
            Dist.prod_map Y (X.prod Z) id (fun r => r.1 + r.2)
        _ = Y.prod (X.conv Z) := by rw [Dist.map_id]; rfl
    rw [hmap, H_prod]
  have hBC : H (Ω.map (fun p => (p.2, p.1.1 + p.1.2 + p.2))) = H Z + H (X.conv Y) := by
    have hdet : H (Ω.map (fun p => (p.2, p.1.1 + p.1.2 + p.2))) =
        H (Ω.map (fun p => (p.2, p.1.1 + p.1.2))) :=
      H_map_eq_of_determine_on_supp
        ⟨fun q => (q.1, q.2 - q.1), fun ⟨⟨x, y⟩, z⟩ _ => by simp⟩
        ⟨fun q => (q.1, q.2 + q.1), fun ⟨⟨x, y⟩, z⟩ _ => by simp⟩
    rw [hdet]
    have hmap : Ω.map (fun p => (p.2, p.1.1 + p.1.2)) = Z.prod (X.conv Y) := by
      calc Ω.map (fun p => (p.2, p.1.1 + p.1.2))
          = Ω.swap.map (fun q => (id q.1, q.2.1 + q.2.2)) := by
            rw [← Dist.map_swap_eq_swap, Dist.map_comp]; rfl
        _ = (Z.prod (X.prod Y)).map (fun q => (id q.1, q.2.1 + q.2.2)) := by
            rw [Dist.prod_swap]
        _ = (Z.map id).prod ((X.prod Y).map (fun r => r.1 + r.2)) :=
            Dist.prod_map Z (X.prod Y) id (fun r => r.1 + r.2)
        _ = Z.prod (X.conv Y) := by rw [Dist.map_id]; rfl
    rw [hmap, H_prod]
  rw [hABC, hC, hAC, hBC] at hsub
  linarith

/-- Symmetric bound `d[X; -X] ≤ 2 d[X; X]` (from KVM on `-X, X', X''`). -/
theorem ruzsaDist_self_neg_le_two_self (X : Dist G) :
    ruzsaDist X X.neg ≤ 2 * ruzsaDist X X := by
  have h1 : H (X.conv X) ≤ H ((X.neg.conv X).conv X) := by
    rw [Dist.conv_assoc]
    exact H_le_H_conv_right X.neg (X.conv X)
  have h2 := kvm_three X.neg X X
  have h3 : H (X.neg.conv X) = H (X.sub X) := by
    have : X.neg.conv X = (X.sub X).neg := by
      rw [Dist.sub_eq_conv_neg, Dist.conv_neg, Dist.neg_neg, Dist.conv_comm]
    rw [this, H_neg]
  rw [h3, H_neg] at h2
  rw [ruzsaDist_self_neg_eq, ruzsaDist_self_eq]
  linarith

/-- Lemma 2.1(iii): Kaimonovich-Vershik-Madiman inequality for `n` independent summands. -/
private theorem kvm_sum_fin : ∀ (n : ℕ) (X : Dist G) (Y : Fin n → Dist G),
    H (X.conv (Dist.sumPi Y)) - H X ≤ ∑ j : Fin n, (H (X.conv (Y j)) - H X)
  | 0, X, Y => by
    have h0 : Dist.sumPi Y = Dist.dirac (0 : G) := by
      unfold Dist.sumPi
      have hpi : Dist.pi Y = Dist.dirac (fun i : Fin 0 => Fin.elim0 i) := by
        ext f
        rw [Dist.pi_p, Dist.dirac_p]
        have hf : f = fun i : Fin 0 => Fin.elim0 i := funext (fun i => Fin.elim0 i)
        simp [hf]
      rw [hpi, Dist.map_dirac]
      simp
    rw [h0, Dist.conv_dirac, Dist.translate_zero]
    simp
  | n + 1, X, Y => by
    rw [Dist.sumPi_fin_succ, ← Dist.conv_assoc]
    have hstep := kvm_three X (Y 0) (Dist.sumPi (fun i : Fin n => Y i.succ))
    have hih := kvm_sum_fin n X (fun i : Fin n => Y i.succ)
    rw [Fin.sum_univ_succ]
    linarith

theorem kvm_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Dist G) (Y : κ → Dist G) :
    H (X.conv (Dist.sumPi Y)) - H X ≤ ∑ j : κ, (H (X.conv (Y j)) - H X) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  rw [← Dist.sumPi_equiv e Y]
  have h := kvm_sum_fin (Fintype.card κ) X (fun i => Y (e i))
  rwa [Equiv.sum_comp e (fun j => H (X.conv (Y j)) - H X)] at h

/-- Madiman's multidistance bound via sum doubling: `D[X, ..., X] ≤ (p - 1) d[-X; X]`. -/
theorem madiman_multiDist_le_neg {p : ℕ} (hp : 1 ≤ p) (X : Dist G) :
    multiDist (fun _ : Fin p => X) ≤ ((p : ℝ) - 1) * ruzsaDist X.neg X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [multiDist_const (Nat.succ_le_succ (Nat.zero_le k)), Dist.sumPi_fin_succ]
  have h := kvm_sum X (fun _ : Fin k => X)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [ruzsaDist_neg_self_eq]
  push_cast
  linarith

/-- Madiman's multidistance bound via difference doubling: `D[X, ..., X] ≤ p d[X; X]`. -/
theorem madiman_multiDist_le_self {p : ℕ} (hp : 1 ≤ p) (X : Dist G) :
    multiDist (fun _ : Fin p => X) ≤ (p : ℝ) * ruzsaDist X X := by
  rw [multiDist_const hp]
  have h1 : H (Dist.sumPi (fun _ : Fin p => X)) ≤ H (X.neg.conv (Dist.sumPi (fun _ : Fin p => X))) :=
    H_le_H_conv_right X.neg _
  have h2 := kvm_sum X.neg (fun _ : Fin p => X)
  have h3 : X.neg.conv X = (X.sub X).neg := by
    rw [Dist.sub_eq_conv_neg, Dist.conv_neg, Dist.neg_neg, Dist.conv_comm]
  rw [h3, H_neg, H_neg] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [ruzsaDist_self_eq]
  linarith

/-- Lemma 2.1(iv): Homomorphism contraction for sums (without injectivity). -/
theorem hom_sum_contraction (φ : G →+ G') (A B : Dist G) :
    H ((A.conv B).map φ) - H (A.map φ) ≤ H (A.conv B) - H A := by
  have h1 : H (A.conv B) - H ((A.conv B).map φ) =
      H_cond ((A.prod B).map (fun p => (p.1 + p.2, φ (p.1 + p.2)))) := by
    have hchain := H_chain_rule ((A.conv B).map (fun z => (z, φ z)))
    have hsnd : ((A.conv B).map (fun z => (z, φ z))).snd = (A.conv B).map φ := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    have hmap : (A.conv B).map (fun z => (z, φ z)) =
        (A.prod B).map (fun p => (p.1 + p.2, φ (p.1 + p.2))) := by
      unfold Dist.conv; rw [Dist.map_comp]; rfl
    rw [H_pair_deterministic, hsnd, hmap] at hchain
    linarith
  have h2 : H_cond ((A.prod B).map (fun p => (p.1 + p.2, (φ (p.1 + p.2), p.2)))) ≤
      H_cond ((A.prod B).map (fun p => (p.1 + p.2, φ (p.1 + p.2)))) :=
    H_cond_le_of_factor_on_supp ⟨Prod.fst, fun _ _ => rfl⟩
  have h3 : H_cond ((A.prod B).map (fun p => (p.1 + p.2, (φ (p.1 + p.2), p.2)))) =
      H A - H (A.map φ) := by
    rw [H_cond_eq_sub]
    have hL : H ((A.prod B).map (fun p => (p.1 + p.2, (φ (p.1 + p.2), p.2)))) = H A + H B := by
      have hdet : H ((A.prod B).map (fun p => (p.1 + p.2, (φ (p.1 + p.2), p.2)))) =
          H ((A.prod B).map id) :=
        H_map_eq_of_determine_on_supp
          ⟨fun q => (q.1 - q.2.2, q.2.2), fun ⟨a, b⟩ _ => by simp⟩
          ⟨fun p => (p.1 + p.2, (φ (p.1 + p.2), p.2)), fun _ _ => rfl⟩
      rw [hdet, Dist.map_id, H_prod]
    have hR : H (((A.prod B).map (fun p => (p.1 + p.2, (φ (p.1 + p.2), p.2)))).snd) =
        H (A.map φ) + H B := by
      have hsnd : ((A.prod B).map (fun p => (p.1 + p.2, (φ (p.1 + p.2), p.2)))).snd =
          (A.prod B).map (fun p => (φ (p.1 + p.2), p.2)) := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [hsnd]
      have hdet : H ((A.prod B).map (fun p => (φ (p.1 + p.2), p.2))) =
          H ((A.prod B).map (fun p => (φ p.1, p.2))) :=
        H_map_eq_of_determine_on_supp
          ⟨fun q => (q.1 - φ q.2, q.2), fun ⟨a, b⟩ _ => by simp [map_add]⟩
          ⟨fun q => (q.1 + φ q.2, q.2), fun ⟨a, b⟩ _ => by simp [map_add]⟩
      rw [hdet]
      have hpm : (A.prod B).map (fun p => (φ p.1, p.2)) = (A.map φ).prod B := by
        simpa [Dist.map_id] using Dist.prod_map A B φ id
      rw [hpm, H_prod]
    rw [hL, hR]
    ring
  linarith

/-! ### Lemma 2.1(v): Zero-Distance Equality Case -/

/-- If `d[X; -Y] = 0`, then `X` and `Y` are uniform on cosets of a single subgroup `H ≤ G`. -/
theorem zero_ruzsaDist_eq_uniform_coset {X Y : Dist G} (h : ruzsaDist X Y.neg = 0) :
    ∃ (H : AddSubgroup G) (x₀ y₀ : G),
      X = (Dist.uniformSubgroup H).translate x₀ ∧ Y = (Dist.uniformSubgroup H).translate y₀ := by
  classical
  have hsub : X.sub Y.neg = X.conv Y := by rw [Dist.sub_eq_conv_neg, Dist.neg_neg]
  unfold ruzsaDist at h
  rw [hsub, H_neg] at h
  have hleX := H_le_H_conv_left X Y
  have hleY := H_le_H_conv_right X Y
  have hHX : H (X.conv Y) = H X := by linarith
  have hHY : H (X.conv Y) = H Y := by linarith
  -- Mutual information I(X + Y : Y) = 0, so (X + Y, Y) is a product distribution.
  let μY : Dist (G × G) := (X.prod Y).map (fun p => (p.1 + p.2, p.2))
  have hμY_fst : μY.fst = X.conv Y := by rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have hμY_snd : μY.snd = Y := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    change (X.prod Y).map Prod.snd = Y
    rw [Dist.map_snd_eq_snd, Dist.prod_snd]
  have hμY_H : H μY = H X + H Y := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun q => (q.1 - q.2, q.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨c, b⟩ => by simp }
    simpa [μY, e, H_prod] using H_map_equiv (X.prod Y) e
  have hIY : I_mut μY = 0 := by
    unfold I_mut; rw [hμY_fst, hμY_snd, hμY_H, hHX]; ring
  have hindepY : μY = (X.conv Y).prod Y := by
    have := (I_mut_eq_zero_iff μY).mp hIY
    rwa [hμY_fst, hμY_snd] at this
  have hμY_p : ∀ z y : G, μY.p (z, y) = X.p (z - y) * Y.p y := by
    intro z y
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun q => (q.1 - q.2, q.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨c, b⟩ => by simp }
    exact Dist.map_p_equiv (X.prod Y) e (z, y)
  -- For every y in supp Y, X.p (z - y) = (X.conv Y).p z, so X is invariant under y₁ - y₂!
  have hX_inv_diff : ∀ y₁ y₂ : G, 0 < Y.p y₁ → 0 < Y.p y₂ → ∀ x : G, X.p (x + (y₁ - y₂)) = X.p x := by
    intro y₁ y₂ hy₁ hy₂ x
    have h1 := congrArg (fun d : Dist (G × G) => d.p (x + y₁, y₁)) hindepY
    have h2 := congrArg (fun d : Dist (G × G) => d.p (x + y₁, y₂)) hindepY
    rw [hμY_p, Dist.prod_p, add_sub_cancel_right] at h1
    rw [hμY_p, Dist.prod_p] at h2
    have h1' : X.p x = (X.conv Y).p (x + y₁) := mul_right_cancel₀ hy₁.ne' h1
    have h2' : X.p (x + y₁ - y₂) = (X.conv Y).p (x + y₁) := mul_right_cancel₀ hy₂.ne' h2
    simpa [add_sub_assoc] using h2'.trans h1'.symm
  -- Symmetrically, Y is invariant under x₁ - x₂ for x₁, x₂ in supp X.
  have hY_inv_diff : ∀ x₁ x₂ : G, 0 < X.p x₁ → 0 < X.p x₂ → ∀ y : G, Y.p (y + (x₁ - x₂)) = Y.p y := by
    let μX : Dist (G × G) := (Y.prod X).map (fun p => (p.1 + p.2, p.2))
    have hμX_fst : μX.fst = Y.conv X := by rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
    have hμX_snd : μX.snd = X := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]
      change (Y.prod X).map Prod.snd = X
      rw [Dist.map_snd_eq_snd, Dist.prod_snd]
    have hμX_H : H μX = H Y + H X := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun q => (q.1 - q.2, q.2)
          left_inv := fun ⟨a, b⟩ => by simp
          right_inv := fun ⟨c, b⟩ => by simp }
      simpa [μX, e, H_prod] using H_map_equiv (Y.prod X) e
    have hIX : I_mut μX = 0 := by
      unfold I_mut; rw [hμX_fst, hμX_snd, hμX_H, Dist.conv_comm, hHY]; ring
    have hindepX : μX = (Y.conv X).prod X := by
      have := (I_mut_eq_zero_iff μX).mp hIX
      rwa [hμX_fst, hμX_snd] at this
    have hμX_p : ∀ z x : G, μX.p (z, x) = Y.p (z - x) * X.p x := by
      intro z x
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun q => (q.1 - q.2, q.2)
          left_inv := fun ⟨a, b⟩ => by simp
          right_inv := fun ⟨c, b⟩ => by simp }
      exact Dist.map_p_equiv (Y.prod X) e (z, x)
    intro x₁ x₂ hx₁ hx₂ y
    have h1 := congrArg (fun d : Dist (G × G) => d.p (y + x₁, x₁)) hindepX
    have h2 := congrArg (fun d : Dist (G × G) => d.p (y + x₁, x₂)) hindepX
    rw [hμX_p, Dist.prod_p, add_sub_cancel_right] at h1
    rw [hμX_p, Dist.prod_p] at h2
    have h1' : Y.p y = (Y.conv X).p (y + x₁) := mul_right_cancel₀ hx₁.ne' h1
    have h2' : Y.p (y + x₁ - x₂) = (Y.conv X).p (y + x₁) := mul_right_cancel₀ hx₂.ne' h2
    simpa [add_sub_assoc] using h2'.trans h1'.symm
  -- Stabilizer subgroups of X and Y
  let HX : AddSubgroup G :=
    { carrier := {g : G | ∀ x : G, X.p (x + g) = X.p x}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha x => by simpa [add_assoc] using (ha (x + -a)).symm }
  let HY : AddSubgroup G :=
    { carrier := {g : G | ∀ y : G, Y.p (y + g) = Y.p y}
      zero_mem' := fun y => by simp
      add_mem' := fun {a b} ha hb y => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha y => by simpa [add_assoc] using (ha (y + -a)).symm }
  obtain ⟨x₀, hx₀⟩ := X.exists_pos
  obtain ⟨y₀, hy₀⟩ := Y.exists_pos
  -- Every difference of elements of supp Y lies in HX, and every difference of supp X lies in HY.
  have hsuppY_sub : ∀ y : G, 0 < Y.p y → y - y₀ ∈ HX :=
    fun y hy => hX_inv_diff y y₀ hy hy₀
  have hsuppX_sub : ∀ x : G, 0 < X.p x → x - x₀ ∈ HY :=
    fun x hx => hY_inv_diff x x₀ hx hx₀
  -- Conversely, x₀ + HX ⊆ supp X and y₀ + HY ⊆ supp Y.
  have hHX_sub_suppX : ∀ g ∈ HX, 0 < X.p (x₀ + g) := fun g hg => by rw [hg x₀]; exact hx₀
  have hHY_sub_suppY : ∀ g ∈ HY, 0 < Y.p (y₀ + g) := fun g hg => by rw [hg y₀]; exact hy₀
  -- Cardinality chain: |HX| ≤ |supp X| ≤ |HY| ≤ |supp Y| ≤ |HX|.
  have hcard1 : (Dist.subgroupFinset HX).card ≤ X.supp.card := by
    refine Finset.card_le_card_of_injOn (fun g => x₀ + g) ?_ ?_
    · intro g hg
      rw [Finset.mem_coe, Dist.mem_subgroupFinset] at hg
      exact Finset.mem_coe.mpr (Dist.mem_supp_iff.mpr (hHX_sub_suppX g hg))
    · intro g₁ _ g₂ _ h; exact add_left_cancel h
  have hcard2 : X.supp.card ≤ (Dist.subgroupFinset HY).card := by
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Dist.mem_subgroupFinset]
      exact hsuppX_sub x (Dist.mem_supp_iff.mp (Finset.mem_coe.mp hx))
    · intro x₁ _ x₂ _ h; exact sub_left_injective h
  have hcard3 : (Dist.subgroupFinset HY).card ≤ Y.supp.card := by
    refine Finset.card_le_card_of_injOn (fun g => y₀ + g) ?_ ?_
    · intro g hg
      rw [Finset.mem_coe, Dist.mem_subgroupFinset] at hg
      exact Finset.mem_coe.mpr (Dist.mem_supp_iff.mpr (hHY_sub_suppY g hg))
    · intro g₁ _ g₂ _ h; exact add_left_cancel h
  have hcard4 : Y.supp.card ≤ (Dist.subgroupFinset HX).card := by
    refine Finset.card_le_card_of_injOn (fun y => y - y₀) ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Dist.mem_subgroupFinset]
      exact hsuppY_sub y (Dist.mem_supp_iff.mp (Finset.mem_coe.mp hy))
    · intro y₁ _ y₂ _ h; exact sub_left_injective h
  -- Inclusion HX ≤ HY: g ∈ HX → x₀ + g ∈ supp X → (x₀ + g) - x₀ = g ∈ HY!
  have hHX_le_HY : HX ≤ HY := fun g hg => by
    have := hsuppX_sub (x₀ + g) (hHX_sub_suppX g hg)
    simpa using this
  have hHX_eq_HY : HX = HY := by
    have hsub : Dist.subgroupFinset HX ⊆ Dist.subgroupFinset HY := fun g hg =>
      Dist.mem_subgroupFinset.mpr (hHX_le_HY (Dist.mem_subgroupFinset.mp hg))
    have hfin_eq : Dist.subgroupFinset HX = Dist.subgroupFinset HY :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    ext g
    rw [← Dist.mem_subgroupFinset, ← Dist.mem_subgroupFinset, hfin_eq]
  -- Now X.supp = x₀ + HX and Y.supp = y₀ + HX, and X.p is constant on x₀ + HX, Y.p on y₀ + HX!
  have hX_supp : ∀ x : G, 0 < X.p x ↔ x - x₀ ∈ HX := by
    intro x
    constructor
    · intro hx; rw [hHX_eq_HY]; exact hsuppX_sub x hx
    · intro hx; simpa [add_sub_cancel] using hHX_sub_suppX (x - x₀) hx
  have hY_supp : ∀ y : G, 0 < Y.p y ↔ y - y₀ ∈ HX := by
    intro y
    constructor
    · intro hy; exact hsuppY_sub y hy
    · intro hy; rw [hHX_eq_HY] at hy; simpa [add_sub_cancel] using hHY_sub_suppY (y - y₀) hy
  have hX_const : ∀ x : G, x - x₀ ∈ HX → X.p x = X.p x₀ := fun x hx => by
    simpa [add_sub_cancel] using hx x₀
  have hY_const : ∀ y : G, y - y₀ ∈ HX → Y.p y = Y.p y₀ := fun y hy => by
    rw [hHX_eq_HY] at hy
    simpa [add_sub_cancel] using hy y₀
  -- Compute X.p x₀ = 1 / |HX| and Y.p y₀ = 1 / |HX|
  have hcard_pos : (0 : ℝ) < ((Dist.subgroupFinset HX).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty HX))
  have hX_val : X.p x₀ = 1 / ((Dist.subgroupFinset HX).card : ℝ) := by
    have hsum : ∑ x : G, X.p x = ((Dist.subgroupFinset HX).card : ℝ) * X.p x₀ := by
      have hfilt : ∑ x : G, X.p x = ∑ x ∈ Finset.univ.filter (fun x : G => x - x₀ ∈ HX), X.p x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : x - x₀ ∈ HX
        · rw [if_pos hx]
        · rw [if_neg hx]
          have hnot : ¬ (0 < X.p x) := fun hpos => hx ((hX_supp x).mp hpos)
          exact le_antisymm (not_lt.mp hnot) (X.nonneg x)
      rw [hfilt, Finset.sum_congr rfl (fun x hx => hX_const x (Finset.mem_filter.mp hx).2),
        Finset.sum_const, nsmul_eq_mul]
      congr 2
      refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
      · intro x hx; exact Dist.mem_subgroupFinset.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact sub_left_injective h
      · intro g hg
        refine ⟨x₀ + g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left x₀ g⟩
        simpa using Dist.mem_subgroupFinset.mp hg
    rw [X.sum_eq_one] at hsum
    field_simp [hcard_pos.ne']
    linarith
  have hY_val : Y.p y₀ = 1 / ((Dist.subgroupFinset HX).card : ℝ) := by
    have hsum : ∑ y : G, Y.p y = ((Dist.subgroupFinset HX).card : ℝ) * Y.p y₀ := by
      have hfilt : ∑ y : G, Y.p y = ∑ y ∈ Finset.univ.filter (fun y : G => y - y₀ ∈ HX), Y.p y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hy : y - y₀ ∈ HX
        · rw [if_pos hy]
        · rw [if_neg hy]
          have hnot : ¬ (0 < Y.p y) := fun hpos => hy ((hY_supp y).mp hpos)
          exact le_antisymm (not_lt.mp hnot) (Y.nonneg y)
      rw [hfilt, Finset.sum_congr rfl (fun y hy => hY_const y (Finset.mem_filter.mp hy).2),
        Finset.sum_const, nsmul_eq_mul]
      congr 2
      refine Finset.card_bij (fun y _ => y - y₀) ?_ ?_ ?_
      · intro y hy; exact Dist.mem_subgroupFinset.mpr (Finset.mem_filter.mp hy).2
      · intro y₁ _ y₂ _ h; exact sub_left_injective h
      · intro g hg
        refine ⟨y₀ + g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left y₀ g⟩
        simpa using Dist.mem_subgroupFinset.mp hg
    rw [Y.sum_eq_one] at hsum
    field_simp [hcard_pos.ne']
    linarith
  refine ⟨HX, x₀, y₀, ?_, ?_⟩
  · ext x
    rw [Dist.translate_p, Dist.uniformSubgroup_p]
    by_cases hx : x - x₀ ∈ HX
    · rw [if_pos hx, hX_const x hx, hX_val]
    · rw [if_neg hx]
      have hnot : ¬ (0 < X.p x) := fun hpos => hx ((hX_supp x).mp hpos)
      exact le_antisymm (not_lt.mp hnot) (X.nonneg x)
  · ext y
    rw [Dist.translate_p, Dist.uniformSubgroup_p]
    by_cases hy : y - y₀ ∈ HX
    · rw [if_pos hy, hY_const y hy, hY_val]
    · rw [if_neg hy]
      have hnot : ¬ (0 < Y.p y) := fun hpos => hy ((hY_supp y).mp hpos)
      exact le_antisymm (not_lt.mp hnot) (Y.nonneg y)

/-- Uniqueness of the subgroup for a uniform coset distribution. -/
theorem uniformSubgroup_translate_unique {H₁ H₂ : AddSubgroup G} {x₁ x₂ : G}
    (h : (Dist.uniformSubgroup H₁).translate x₁ = (Dist.uniformSubgroup H₂).translate x₂) :
    H₁ = H₂ := by
  classical
  have hmem : ∀ g : G, g - x₁ ∈ H₁ ↔ g - x₂ ∈ H₂ := by
    intro g
    have hp := congrArg (fun d : Dist G => 0 < d.p g) h
    have h1 : 0 < ((Dist.uniformSubgroup H₁).translate x₁).p g ↔ g - x₁ ∈ H₁ := by
      rw [Dist.translate_p, Dist.uniformSubgroup_p]
      have hc : (0 : ℝ) < ((Dist.subgroupFinset H₁).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty H₁))
      split_ifs with hg
      · exact ⟨fun _ => hg, fun _ => by positivity⟩
      · exact ⟨fun hlt => absurd hlt (lt_irrefl 0), fun hmem => absurd hmem hg⟩
    have h2 : 0 < ((Dist.uniformSubgroup H₂).translate x₂).p g ↔ g - x₂ ∈ H₂ := by
      rw [Dist.translate_p, Dist.uniformSubgroup_p]
      have hc : (0 : ℝ) < ((Dist.subgroupFinset H₂).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty H₂))
      split_ifs with hg
      · exact ⟨fun _ => hg, fun _ => by positivity⟩
      · exact ⟨fun hlt => absurd hlt (lt_irrefl 0), fun hmem => absurd hmem hg⟩
    exact h1.symm.trans (by rw [hp]; exact h2)
  have hx12 : x₁ - x₂ ∈ H₂ := (hmem x₁).mp (by simp)
  have hx21 : x₂ - x₁ ∈ H₁ := (hmem x₂).mpr (by simp)
  ext g
  constructor
  · intro hg
    have h1 : (g + x₁) - x₂ ∈ H₂ := (hmem (g + x₁)).mp (by simpa using hg)
    have h2 : g = ((g + x₁) - x₂) - (x₁ - x₂) := by abel
    rw [h2]
    exact H₂.sub_mem h1 hx12
  · intro hg
    have h1 : (g + x₂) - x₁ ∈ H₁ := (hmem (g + x₂)).mpr (by simpa using hg)
    have h2 : g = ((g + x₂) - x₁) - (x₂ - x₁) := by abel
    rw [h2]
    exact H₁.sub_mem h1 hx21

/-- Lemma 2.1(v): If `D[X_0, ..., X_{p-1}] = 0` (`p ≥ 2`), all `X_r` are uniform on cosets of a
single subgroup `H ≤ G`. -/
theorem zero_multiDist_eq_uniform_coset {p : ℕ} (hp : 2 ≤ p) {X : Fin p → Dist G}
    (h : multiDist X = 0) :
    ∃ H : AddSubgroup G, ∀ r : Fin p, ∃ x₀ : G, X r = (Dist.uniformSubgroup H).translate x₀ := by
  classical
  have hpair : ∀ j r : Fin p, j ≠ r → ruzsaDist (X j) (X r).neg = 0 := by
    intro j r hjr
    -- First show H(X j + X r) ≤ H(sumPi X)
    have hle_jr : H ((X j).conv (X r)) ≤ H (Dist.sumPi X) := by
      rw [Dist.sumPi_split (fun i : Fin p => i = j ∨ i = r) X]
      have hconv : Dist.sumPi (fun i : {i : Fin p // i = j ∨ i = r} => X i.1) =
          (X j).conv (X r) := by
        let e : Fin 2 ≃ {i : Fin p // i = j ∨ i = r} :=
          { toFun := fun k => if k = 0 then ⟨j, Or.inl rfl⟩ else ⟨r, Or.inr rfl⟩
            invFun := fun i => if i.1 = j then 0 else 1
            left_inv := fun k => by fin_cases k <;> simp [hjr.symm]
            right_inv := fun ⟨i, hi⟩ => by
              rcases hi with rfl | rfl
              · simp
              · simp [hjr.symm] }
        rw [← Dist.sumPi_equiv e, Dist.sumPi_fin_two]
        simp [e]
      rw [hconv]
      exact H_le_H_conv_left _ _
    -- Actually, even simpler: for every s, H(X s) ≤ H(sumPi X), and average equals H(sumPi X),
    -- so EVERY H(X s) = H(sumPi X)!!
    have hH_eq : ∀ s : Fin p, H (X s) = H (Dist.sumPi X) := by
      have hle_all : ∀ s : Fin p, H (X s) ≤ H (Dist.sumPi X) := fun s => by
        rw [Dist.sumPi_single_conv X s]; exact H_le_H_conv_left _ _
      have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold multiDist at h
      have hsum_eq : ∑ s : Fin p, (H (Dist.sumPi X) - H (X s)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hmul : (p : ℝ) * H (Dist.sumPi X) = ∑ s : Fin p, H (X s) := by
          have : (1 / (p : ℝ)) * ∑ s : Fin p, H (X s) = H (Dist.sumPi X) := by linarith
          field_simp [hppos.ne'] at this ⊢
          linarith
        linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun s _ => sub_nonneg.mpr (hle_all s))).mp hsum_eq
      intro s
      linarith [hall s (Finset.mem_univ s)]
    have hconv_eq : H ((X j).conv (X r)) = H (Dist.sumPi X) :=
      le_antisymm hle_jr (by rw [← hH_eq j]; exact H_le_H_conv_left _ _)
    unfold ruzsaDist
    rw [Dist.sub_eq_conv_neg, Dist.neg_neg, H_neg, hconv_eq, hH_eq j, hH_eq r]
    ring
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro heq; exact absurd (congrArg Fin.val heq) (by simp [i0, i1])
  obtain ⟨H, x₀, _, hX0, _⟩ := zero_ruzsaDist_eq_uniform_coset (hpair i0 i1 h01)
  refine ⟨H, fun r => ?_⟩
  by_cases hr : r = i0
  · subst hr; exact ⟨x₀, hX0⟩
  · obtain ⟨H', x0', xr', hX0', hXr'⟩ := zero_ruzsaDist_eq_uniform_coset (hpair i0 r (Ne.symm hr))
    have hHeq : H = H' := uniformSubgroup_translate_unique (hX0.symm.trans hX0')
    subst hHeq
    exact ⟨xr', hXr'⟩

/-! ### Lemma 2.2: Entropic Balog-Szemeredi-Gowers -/

/-- Lemma 2.2: Entropic Balog-Szemeredi-Gowers inequality in any finite abelian group. -/
theorem entropic_bsg (μ : Dist (G × G)) :
    let μZ : Dist ((G × G) × G) := μ.map (fun p => (p, p.1 + p.2))
    ∑ z : G, μZ.snd.p z * ruzsaDist (μZ.condFst z).fst (μZ.condFst z).snd ≤
      I_mut μ + I_mut (μ.map (fun p => (p.1, p.1 + p.2))) +
        I_mut (μ.map (fun p => (p.2, p.1 + p.2))) := by
  intro μZ
  let Ω : Dist (((G × G) × (G × G)) × G) := μZ.condIndepCopy
  -- On supp Ω, both copies (a₁, b₁) and (a₂, b₂) satisfy a₁ + b₁ = z = a₂ + b₂,
  -- so a₁ - b₂ = a₂ - b₁!
  have hsupp_eq : ∀ q : ((G × G) × (G × G)) × G, 0 < Ω.p q →
      q.1.1.1 + q.1.1.2 = q.2 ∧ q.1.2.1 + q.1.2.2 = q.2 := by
    intro ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, z⟩ hq
    have hmul : 0 < μZ.snd.p z * (μZ.condFst z).p (a₁, b₁) * (μZ.condFst z).p (a₂, b₂) := hq
    have hz : 0 < μZ.snd.p z := by
      by_contra hle
      have hz0 : μZ.snd.p z = 0 := le_antisymm (not_lt.mp hle) (μZ.snd.nonneg z)
      simp [hz0] at hmul
    have h1 : 0 < (μZ.condFst z).p (a₁, b₁) := by
      by_contra hle
      have h0 : (μZ.condFst z).p (a₁, b₁) = 0 := le_antisymm (not_lt.mp hle) ((μZ.condFst z).nonneg _)
      simp [h0] at hmul
    have h2 : 0 < (μZ.condFst z).p (a₂, b₂) := by
      by_contra hle
      have h0 : (μZ.condFst z).p (a₂, b₂) = 0 := le_antisymm (not_lt.mp hle) ((μZ.condFst z).nonneg _)
      simp [h0] at hmul
    rw [Dist.condFst_p_of_pos hz] at h1 h2
    have hp1 : 0 < μZ.p ((a₁, b₁), z) := (div_pos_iff_of_pos_right hz).mp h1
    have hp2 : 0 < μZ.p ((a₂, b₂), z) := (div_pos_iff_of_pos_right hz).mp h2
    have hcheck : ∀ ab : G × G, 0 < μZ.p (ab, z) → ab.1 + ab.2 = z := by
      intro ab hab
      by_contra hne
      have h0 : μZ.p (ab, z) = 0 :=
        Dist.map_p_injective_eq_zero μ (fun p h => hne ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2))
      linarith
    exact ⟨hcheck (a₁, b₁) hp1, hcheck (a₂, b₂) hp2⟩
  -- Apply submodularity to U = (A₁, B₂), V = (A₂, B₁), W = A₁ - B₂ (= A₂ - B₁ on supp Ω).
  have hsub := H_submodularity_map Ω
    (fun q => (q.1.1.1, q.1.2.2))
    (fun q => (q.1.2.1, q.1.1.2))
    (fun q => q.1.1.1 - q.1.2.2)
  have hUVW : H (Ω.map (fun q => (((q.1.1.1, q.1.2.2), (q.1.2.1, q.1.1.2)), q.1.1.1 - q.1.2.2))) =
      2 * H μ - H μZ.snd := by
    have hdet : H (Ω.map (fun q => (((q.1.1.1, q.1.2.2), (q.1.2.1, q.1.1.2)), q.1.1.1 - q.1.2.2))) =
        H (Ω.map id) :=
      H_map_eq_of_determine_on_supp
        ⟨fun r => (((r.1.1.1, r.1.2.2), (r.1.2.1, r.1.1.2)), r.1.1.1 + r.1.2.2), fun q hq => by
          simp [(hsupp_eq q hq).1]⟩
        ⟨fun q => (((q.1.1.1, q.1.2.2), (q.1.2.1, q.1.1.2)), q.1.1.1 - q.1.2.2), fun _ _ => rfl⟩
    have hμZ_H : H μZ = H μ := H_pair_deterministic μ (fun p => p.1 + p.2)
    rw [hdet, Dist.map_id, H_condIndepCopy, hμZ_H]
  have hUW : H (Ω.map (fun q => ((q.1.1.1, q.1.2.2), q.1.1.1 - q.1.2.2))) ≤ H μ.fst + H μ.snd := by
    have hdet : H (Ω.map (fun q => ((q.1.1.1, q.1.2.2), q.1.1.1 - q.1.2.2))) =
        H (Ω.map (fun q => (q.1.1.1, q.1.2.2))) :=
      H_map_eq_of_determine_on_supp
        ⟨Prod.fst, fun _ _ => rfl⟩
        ⟨fun p => (p, p.1 - p.2), fun _ _ => rfl⟩
    rw [hdet]
    have hle := H_le_fst_add_snd (Ω.map (fun q => (q.1.1.1, q.1.2.2)))
    have h1 : (Ω.map (fun q => (q.1.1.1, q.1.2.2))).fst = μ.fst := by
      calc (Ω.map (fun q => (q.1.1.1, q.1.2.2))).fst
          = (Ω.map (fun q => (q.1.1, q.2))).map (fun p => p.1.1) := by
            rw [← Dist.map_fst_eq_fst, Dist.map_comp, Dist.map_comp]; rfl
        _ = μZ.map (fun p => p.1.1) := by rw [Dist.condIndepCopy_map_fst]
        _ = μ.fst := by rw [Dist.map_comp, ← Dist.map_fst_eq_fst]; rfl
    have h2 : (Ω.map (fun q => (q.1.1.1, q.1.2.2))).snd = μ.snd := by
      calc (Ω.map (fun q => (q.1.1.1, q.1.2.2))).snd
          = (Ω.map (fun q => (q.1.2, q.2))).map (fun p => p.1.2) := by
            rw [← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp]; rfl
        _ = μZ.map (fun p => p.1.2) := by rw [Dist.condIndepCopy_map_snd]
        _ = μ.snd := by rw [Dist.map_comp, ← Dist.map_snd_eq_snd]; rfl
    rwa [h1, h2] at hle
  have hVW : H (Ω.map (fun q => ((q.1.2.1, q.1.1.2), q.1.1.1 - q.1.2.2))) ≤ H μ.fst + H μ.snd := by
    have hdet : H (Ω.map (fun q => ((q.1.2.1, q.1.1.2), q.1.1.1 - q.1.2.2))) =
        H (Ω.map (fun q => (q.1.2.1, q.1.1.2))) :=
      H_map_eq_of_determine_on_supp
        ⟨Prod.fst, fun _ _ => rfl⟩
        ⟨fun p => (p, p.1 - p.2), fun q hq => by
          rcases hsupp_eq q hq with ⟨hs1, hs2⟩
          have hdiff : q.1.2.1 - q.1.1.2 = q.1.1.1 - q.1.2.2 := by
            have hsum : q.1.1.1 + q.1.1.2 = q.1.2.1 + q.1.2.2 := hs1.trans hs2.symm
            exact sub_eq_of_eq_add (by rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]; simpa [add_comm] using hsum.symm)
          simp [hdiff]⟩
    rw [hdet]
    have hle := H_le_fst_add_snd (Ω.map (fun q => (q.1.2.1, q.1.1.2)))
    have h1 : (Ω.map (fun q => (q.1.2.1, q.1.1.2))).fst = μ.fst := by
      calc (Ω.map (fun q => (q.1.2.1, q.1.1.2))).fst
          = (Ω.map (fun q => (q.1.2, q.2))).map (fun p => p.1.1) := by
            rw [← Dist.map_fst_eq_fst, Dist.map_comp, Dist.map_comp]; rfl
        _ = μZ.map (fun p => p.1.1) := by rw [Dist.condIndepCopy_map_snd]
        _ = μ.fst := by rw [Dist.map_comp, ← Dist.map_fst_eq_fst]; rfl
    have h2 : (Ω.map (fun q => (q.1.2.1, q.1.1.2))).snd = μ.snd := by
      calc (Ω.map (fun q => (q.1.2.1, q.1.1.2))).snd
          = (Ω.map (fun q => (q.1.1, q.2))).map (fun p => p.1.2) := by
            rw [← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp]; rfl
        _ = μZ.map (fun p => p.1.2) := by rw [Dist.condIndepCopy_map_fst]
        _ = μ.snd := by rw [Dist.map_comp, ← Dist.map_snd_eq_snd]; rfl
    rwa [h1, h2] at hle
  -- Bound H(A₁ - B₂ | Z) ≤ H(A₁ - B₂) ≤ 2 I(A : B) + H(Z)
  have hcond_diff : ∑ z : G, μZ.snd.p z * H ((μZ.condFst z).fst.sub (μZ.condFst z).snd) ≤
      H (Ω.map (fun q => q.1.1.1 - q.1.2.2)) := by
    let ν : Dist (G × G) := Ω.map (fun q => (q.1.1.1 - q.1.2.2, q.2))
    have hle := H_cond_le ν
    have hfst : ν.fst = Ω.map (fun q => q.1.1.1 - q.1.2.2) := by
      rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
    have hsnd : ν.snd = μZ.snd := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]
      change Ω.map Prod.snd = μZ.snd
      rw [Dist.map_snd_eq_snd, Dist.condIndepCopy_snd]
    rw [hfst] at hle
    have hcond_eq : H_cond ν = ∑ z : G, μZ.snd.p z * H ((μZ.condFst z).fst.sub (μZ.condFst z).snd) := by
      unfold H_cond
      rw [hsnd]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases hz : 0 < μZ.snd.p z
      · congr 2
        change (Ω.map (fun q => ((fun ab => ab.1.1 - ab.2.2) q.1, q.2))).condFst z = _
        rw [Dist.condFst_map_left Ω (fun ab => ab.1.1 - ab.2.2) z,
          Dist.condIndepCopy_condFst_of_pos μZ hz]
        unfold Dist.sub
        rw [← Dist.map_fst_eq_fst, ← Dist.map_snd_eq_snd, ← Dist.prod_map, Dist.map_comp]
        rfl
      · have hz0 : μZ.snd.p z = 0 := le_antisymm (not_lt.mp hz) (μZ.snd.nonneg z)
        simp [hz0]
    rwa [← hcond_eq]
  -- Compute H(A | Z) = H(B | Z) = H(A, B) - H(Z)
  have hHA_Z : ∑ z : G, μZ.snd.p z * H (μZ.condFst z).fst = H μ - H μZ.snd := by
    have h1 : H_cond (μZ.map (fun p => (p.1.1, p.2))) = ∑ z : G, μZ.snd.p z * H (μZ.condFst z).fst := by
      unfold H_cond
      have hsnd : (μZ.map (fun p => (p.1.1, p.2))).snd = μZ.snd := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μZ
      rw [hsnd]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Dist.condFst_map_left μZ Prod.fst z, Dist.map_fst_eq_fst]
    rw [← h1, H_cond_eq_sub]
    have hsnd : (μZ.map (fun p => (p.1.1, p.2))).snd = μZ.snd := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μZ
    have hdet : H (μZ.map (fun p => (p.1.1, p.2))) = H μ := by
      have hm : μZ.map (fun p => (p.1.1, p.2)) = μ.map (fun p => (p.1, p.1 + p.2)) := by
        rw [Dist.map_comp]; rfl
      rw [hm]
      have := H_map_eq_of_determine_on_supp (X := μ)
        (f := fun p => (p.1, p.1 + p.2)) (g := id)
        ⟨fun q => (q.1, q.2 - q.1), fun ⟨a, b⟩ _ => by simp⟩
        ⟨fun p => (p.1, p.1 + p.2), fun _ _ => rfl⟩
      rwa [Dist.map_id] at this
    rw [hsnd, hdet]
  have hHB_Z : ∑ z : G, μZ.snd.p z * H (μZ.condFst z).snd = H μ - H μZ.snd := by
    have h1 : H_cond (μZ.map (fun p => (p.1.2, p.2))) = ∑ z : G, μZ.snd.p z * H (μZ.condFst z).snd := by
      unfold H_cond
      have hsnd : (μZ.map (fun p => (p.1.2, p.2))).snd = μZ.snd := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μZ
      rw [hsnd]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Dist.condFst_map_left μZ Prod.snd z, Dist.map_snd_eq_snd]
    rw [← h1, H_cond_eq_sub]
    have hsnd : (μZ.map (fun p => (p.1.2, p.2))).snd = μZ.snd := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μZ
    have hdet : H (μZ.map (fun p => (p.1.2, p.2))) = H μ := by
      have hm : μZ.map (fun p => (p.1.2, p.2)) = μ.map (fun p => (p.2, p.1 + p.2)) := by
        rw [Dist.map_comp]; rfl
      rw [hm]
      have := H_map_eq_of_determine_on_supp (X := μ)
        (f := fun p => (p.2, p.1 + p.2)) (g := id)
        ⟨fun q => (q.2 - q.1, q.1), fun ⟨a, b⟩ _ => by simp⟩
        ⟨fun p => (p.2, p.1 + p.2), fun _ _ => rfl⟩
      rwa [Dist.map_id] at this
    rw [hsnd, hdet]
  -- Expand I(A : Z) and I(B : Z)
  have hIAZ : I_mut (μ.map (fun p => (p.1, p.1 + p.2))) = H μ.fst + H μZ.snd - H μ := by
    unfold I_mut
    have h1 : (μ.map (fun p => (p.1, p.1 + p.2))).fst = μ.fst := by
      rw [← Dist.map_fst_eq_fst, Dist.map_comp]
      exact Dist.map_fst_eq_fst μ
    have h2 : (μ.map (fun p => (p.1, p.1 + p.2))).snd = μZ.snd := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, Dist.map_comp]
      rfl
    have h3 : H (μ.map (fun p => (p.1, p.1 + p.2))) = H μ := by
      have := H_map_eq_of_determine_on_supp (X := μ)
        (f := fun p => (p.1, p.1 + p.2)) (g := id)
        ⟨fun q => (q.1, q.2 - q.1), fun ⟨a, b⟩ _ => by simp⟩
        ⟨fun p => (p.1, p.1 + p.2), fun _ _ => rfl⟩
      rwa [Dist.map_id] at this
    rw [h1, h2, h3]
  have hIBZ : I_mut (μ.map (fun p => (p.2, p.1 + p.2))) = H μ.snd + H μZ.snd - H μ := by
    unfold I_mut
    have h1 : (μ.map (fun p => (p.2, p.1 + p.2))).fst = μ.snd := by
      rw [← Dist.map_fst_eq_fst, Dist.map_comp]
      exact Dist.map_snd_eq_snd μ
    have h2 : (μ.map (fun p => (p.2, p.1 + p.2))).snd = μZ.snd := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, Dist.map_comp]
      rfl
    have h3 : H (μ.map (fun p => (p.2, p.1 + p.2))) = H μ := by
      have := H_map_eq_of_determine_on_supp (X := μ)
        (f := fun p => (p.2, p.1 + p.2)) (g := id)
        ⟨fun q => (q.2 - q.1, q.1), fun ⟨a, b⟩ _ => by simp⟩
        ⟨fun p => (p.2, p.1 + p.2), fun _ _ => rfl⟩
      rwa [Dist.map_id] at this
    rw [h1, h2, h3]
  -- Combine all terms
  have hlhs : ∑ z : G, μZ.snd.p z * ruzsaDist (μZ.condFst z).fst (μZ.condFst z).snd =
      ∑ z : G, μZ.snd.p z * H ((μZ.condFst z).fst.sub (μZ.condFst z).snd) -
        (1 / 2) * (∑ z : G, μZ.snd.p z * H (μZ.condFst z).fst) -
        (1 / 2) * (∑ z : G, μZ.snd.p z * H (μZ.condFst z).snd) := by
    unfold ruzsaDist
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl (fun z _ => by ring)
    · refine Finset.sum_congr rfl (fun z _ => by ring)
  rw [hlhs, hHA_Z, hHB_Z, hIAZ, hIBZ]
  unfold I_mut
  linarith

/-! ### Lemma 2.4: Bukh Self-Dilate Entropy Bounds Without Injectivity -/

/-- Number of `1`-bits in the binary expansion of a natural number. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

theorem popcount_zero : popcount 0 = 0 := by simp [popcount]

theorem popcount_one : popcount 1 = 1 := by simp [popcount]

theorem popcount_two_mul (a : ℕ) : popcount (2 * a) = popcount a := by
  cases a with
  | zero => simp [popcount]
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, popcount]
    have hm : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hm, hd, zero_add]

theorem popcount_two_mul_add_one (a : ℕ) : popcount (2 * a + 1) = popcount a + 1 := by
  rw [popcount]
  have hm : (2 * a + 1) % 2 = 1 := by omega
  have hd : (2 * a + 1) / 2 = a := by omega
  rw [hm, hd, add_comm]

theorem one_le_popcount {a : ℕ} (ha : 1 ≤ a) : 1 ≤ popcount a := by
  induction a using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 1 ≤ k := by omega
      have hlt : k < k + k := by omega
      have : k + k = 2 * k := by omega
      rw [this, popcount_two_mul]
      exact ih k hlt hk
    · rw [popcount_two_mul_add_one]
      omega

theorem popcount_le_log_add_one {a : ℕ} (ha : 1 ≤ a) : popcount a ≤ Nat.log 2 a + 1 := by
  induction a using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [popcount_one]
    · have hn2 : 2 ≤ n := by omega
      have hdiv_pos : 1 ≤ n / 2 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by omega) hn2]
      have hih := ih (n / 2) hdiv_lt hdiv_pos
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : n = 2 * k := by omega
        have hd : n / 2 = k := by omega
        have hpc : popcount n = popcount k := by rw [h2k, popcount_two_mul]
        rw [hd] at hih hlog
        omega
      · have hd : n / 2 = k := by omega
        have hpc : popcount n = popcount k + 1 := by rw [hk, popcount_two_mul_add_one]
        rw [hd] at hih hlog
        omega

/-- Explicit Bukh self-dilate constant `f(a)` satisfying `H(X - a X') - H(X) ≤ f(a) d[X; X]`. -/
def bukhF : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | n + 3 =>
    if (n + 3) % 2 = 0 then bukhF ((n + 3) / 2) + 3
    else bukhF (n + 2) + 2

theorem bukhF_one : bukhF 1 = 1 := by simp [bukhF]
theorem bukhF_two : bukhF 2 = 3 := by simp [bukhF]

theorem bukhF_two_mul {a : ℕ} (ha : 2 ≤ a) : bukhF (2 * a) = bukhF a + 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h1 : 2 * (k + 2) = (2 * k + 1) + 3 := by omega
  rw [h1, bukhF]
  have hm : (2 * k + 1 + 3) % 2 = 0 := by omega
  have hd : (2 * k + 1 + 3) / 2 = k + 2 := by omega
  rw [if_pos hm, hd]

theorem bukhF_two_mul_add_one {a : ℕ} (ha : 1 ≤ a) : bukhF (2 * a + 1) = bukhF (2 * a) + 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h1 : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
  rw [h1, bukhF]
  have hm : (2 * k + 3) % 2 ≠ 0 := by omega
  rw [if_neg hm]
  have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [h2]

theorem bukhF_closed_form {a : ℕ} (ha : 2 ≤ a) :
    bukhF a = 3 * Nat.log 2 a + 2 * (popcount a - 1) := by
  induction a using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n = 2
    · subst hn2
      have hp2 : popcount 2 = 1 := by
        rw [show (2 : ℕ) = 2 * 1 from rfl, popcount_two_mul, popcount_one]
      have hl2 : Nat.log 2 2 = 1 := by decide
      rw [bukhF_two, hp2, hl2]
    · by_cases hn3 : n = 3
      · subst hn3
        have hp3 : popcount 3 = 2 := by simpa [popcount_one] using popcount_two_mul_add_one 1
        have hl3 : Nat.log 2 3 = 1 := by decide
        have hb3 : bukhF 3 = 5 := by simpa [bukhF_two] using bukhF_two_mul_add_one (a := 1) le_rfl
        rw [hb3, hp3, hl3]
      · have hn4 : 4 ≤ n := by omega
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h2k : n = 2 * k := by omega
          have hk2 : 2 ≤ k := by omega
          have hklt : k < n := by omega
          have hlog : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
            rw [Nat.log_of_one_lt_of_le (by omega) (by omega)]
            have : 2 * k / 2 = k := by omega
            rw [this]
          rw [h2k, bukhF_two_mul hk2, ih k hklt hk2, hlog, popcount_two_mul]
          omega
        · have hk2 : 2 ≤ k := by omega
          have h2k_lt : 2 * k < n := by omega
          have h2k_ge : 2 ≤ 2 * k := by omega
          have hlog : Nat.log 2 (2 * k + 1) = Nat.log 2 (2 * k) := by
            have h1 : Nat.log 2 (2 * k + 1) = Nat.log 2 ((2 * k + 1) / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by omega) (by omega)
            have h2 : Nat.log 2 (2 * k) = Nat.log 2 ((2 * k) / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by omega) (by omega)
            have hd1 : (2 * k + 1) / 2 = k := by omega
            have hd2 : (2 * k) / 2 = k := by omega
            rw [h1, h2, hd1, hd2]
          have hpc : 1 ≤ popcount k := one_le_popcount (by omega)
          rw [hk, bukhF_two_mul_add_one (by omega), ih (2 * k) h2k_lt h2k_ge, hlog,
            popcount_two_mul, popcount_two_mul_add_one]
          omega

theorem bukhF_le_five_log {a : ℕ} (ha : 2 ≤ a) : bukhF a ≤ 5 * Nat.log 2 a := by
  rw [bukhF_closed_form ha]
  have hpc := popcount_le_log_add_one (a := a) (by omega)
  omega

/-- Lemma 2.4: Bukh self-dilate entropy bound `H(X - a X') - H(X) ≤ f(a) d[X; X]`
without requiring injectivity of multiplication by `a` or `2`. -/
theorem bukh_self_dilate (a : ℕ) (ha : 1 ≤ a) (X : Dist G) :
    H (X.sub (X.map (fun x => a • x))) - H X ≤ (bukhF a : ℝ) * ruzsaDist X X := by
  -- Helper: H(X₁ - X₂ - X₃) - H(X₁) ≤ 2 d[X; X]
  have hsub2 : H ((X.sub X).sub X) - H X ≤ 2 * ruzsaDist X X := by
    have hkvm := kvm_three X X.neg X.neg
    have h1 : X.conv X.neg = X.sub X := (Dist.sub_eq_conv_neg X X).symm
    have h2 : (X.conv X.neg).conv X.neg = (X.sub X).sub X := by
      rw [h1, ← Dist.sub_eq_conv_neg]
    rw [h2, h1] at hkvm
    rw [ruzsaDist_self_eq]
    linarith
  -- Step for a = 2: H(X₁ - 2 X₂) - H(X₁) ≤ 3 d[X; X]
  have htwo : H (X.sub (X.map (fun x => (2 : ℕ) • x))) - H X ≤ 3 * ruzsaDist X X := by
    let μ : Dist (G × G) := (X.prod X).map (fun p => (p.1 - p.2, p.2))
    have hr := ruzsa_submodularity μ X
    have hL : μ.map (fun p => p.1 - p.2) = X.sub (X.map (fun x => (2 : ℕ) • x)) := by
      unfold Dist.sub μ
      calc ((X.prod X).map (fun p => (p.1 - p.2, p.2))).map (fun p => p.1 - p.2)
          = ((X.prod X).map (fun p => (id p.1, (2 : ℕ) • p.2))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_comp, Dist.map_comp]; congr 1; funext ⟨x₁, x₂⟩
            simp [two_smul, sub_sub]
        _ = ((X.map id).prod (X.map (fun x => (2 : ℕ) • x))).map (fun q => q.1 - q.2) := by
            rw [Dist.prod_map]
        _ = (X.prod (X.map (fun x => (2 : ℕ) • x))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_id]
    have hR1 : (μ.prod X).map (fun p => p.1.1 - p.2) = (X.sub X).sub X := by
      have h1 : μ.map Prod.fst = X.sub X := by
        rw [Dist.map_comp]; rfl
      calc (μ.prod X).map (fun p => p.1.1 - p.2)
          = ((μ.prod X).map (fun p => (p.1.1, id p.2))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_comp]; rfl
        _ = ((μ.map Prod.fst).prod (X.map id)).map (fun q => q.1 - q.2) := by
            rw [Dist.prod_map]
        _ = (X.sub X).sub X := by rw [h1, Dist.map_id]; rfl
    have hR2 : (μ.prod X).map (fun p => p.1.2 - p.2) = X.sub X := by
      have h2 : μ.map Prod.snd = X := by
        rw [Dist.map_comp]
        change (X.prod X).map Prod.snd = X
        rw [Dist.map_snd_eq_snd, Dist.prod_snd]
      calc (μ.prod X).map (fun p => p.1.2 - p.2)
          = ((μ.prod X).map (fun p => (p.1.2, id p.2))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_comp]; rfl
        _ = ((μ.map Prod.snd).prod (X.map id)).map (fun q => q.1 - q.2) := by
            rw [Dist.prod_map]
        _ = X.sub X := by rw [h2, Dist.map_id]; rfl
    rw [hL, hR1, hR2] at hr
    rw [ruzsaDist_self_eq] at hsub2 ⊢
    linarith
  -- Step for b → b + 1
  have hstep_succ : ∀ b : ℕ,
      H (X.sub (X.map (fun x => b • x))) - H X ≤ (bukhF b : ℝ) * ruzsaDist X X →
      H (X.sub (X.map (fun x => (b + 1) • x))) - H X ≤ ((bukhF b : ℝ) + 2) * ruzsaDist X X := by
    intro b hb
    let μ : Dist (G × G) := (X.prod X).map (fun p => (p.1 - p.2, b • p.2))
    have hr := ruzsa_submodularity μ X
    have hL : μ.map (fun p => p.1 - p.2) = X.sub (X.map (fun x => (b + 1) • x)) := by
      unfold Dist.sub μ
      calc ((X.prod X).map (fun p => (p.1 - p.2, b • p.2))).map (fun p => p.1 - p.2)
          = ((X.prod X).map (fun p => (id p.1, (b + 1) • p.2))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_comp, Dist.map_comp]; congr 1; funext ⟨x₁, x₂⟩
            simp [add_smul, sub_sub, add_comm]
        _ = ((X.map id).prod (X.map (fun x => (b + 1) • x))).map (fun q => q.1 - q.2) := by
            rw [Dist.prod_map]
        _ = (X.prod (X.map (fun x => (b + 1) • x))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_id]
    have hR1 : (μ.prod X).map (fun p => p.1.1 - p.2) = (X.sub X).sub X := by
      have h1 : μ.map Prod.fst = X.sub X := by rw [Dist.map_comp]; rfl
      calc (μ.prod X).map (fun p => p.1.1 - p.2)
          = ((μ.prod X).map (fun p => (p.1.1, id p.2))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_comp]; rfl
        _ = ((μ.map Prod.fst).prod (X.map id)).map (fun q => q.1 - q.2) := by
            rw [Dist.prod_map]
        _ = (X.sub X).sub X := by rw [h1, Dist.map_id]; rfl
    have hR2 : H ((μ.prod X).map (fun p => p.1.2 - p.2)) = H (X.sub (X.map (fun x => b • x))) := by
      have h2 : μ.map Prod.snd = X.map (fun x => b • x) := by
        calc μ.map Prod.snd = (X.prod X).map (fun p => b • p.2) := by rw [Dist.map_comp]; rfl
          _ = ((X.prod X).map Prod.snd).map (fun x => b • x) := by rw [Dist.map_comp]; rfl
          _ = X.map (fun x => b • x) := by rw [Dist.map_snd_eq_snd, Dist.prod_snd]
      have hm : (μ.prod X).map (fun p => p.1.2 - p.2) = (X.map (fun x => b • x)).sub X := by
        calc (μ.prod X).map (fun p => p.1.2 - p.2)
            = ((μ.prod X).map (fun p => (p.1.2, id p.2))).map (fun q => q.1 - q.2) := by
              rw [Dist.map_comp]; rfl
          _ = ((μ.map Prod.snd).prod (X.map id)).map (fun q => q.1 - q.2) := by
              rw [Dist.prod_map]
          _ = (X.map (fun x => b • x)).sub X := by rw [h2, Dist.map_id]; rfl
      rw [hm, H_sub_comm]
    rw [hL, hR1, hR2] at hr
    linarith
  -- Step for b → 2 * b (using homomorphism contraction for φ(x) = 2 • x)
  have hstep_dbl : ∀ b : ℕ,
      H (X.sub (X.map (fun x => b • x))) - H X ≤ (bukhF b : ℝ) * ruzsaDist X X →
      H (X.sub (X.map (fun x => (2 * b) • x))) - H X ≤ ((bukhF b : ℝ) + 3) * ruzsaDist X X := by
    intro b hb
    let φ2 : G →+ G :=
      { toFun := fun x => (2 : ℕ) • x
        map_zero' := by simp
        map_add' := fun x y => by simp [smul_add] }
    have htri := ruzsaDist_triangle X (X.map (fun x => (2 * b) • x)) (X.map φ2)
    have h2diff : (X.map φ2).sub (X.map (fun x => (2 * b) • x)) =
        (X.sub (X.map (fun x => b • x))).map φ2 := by
      rw [Dist.sub_map_hom φ2, Dist.map_comp]
      congr 2
      funext x
      simp [φ2, mul_smul]
    have hcontr : H ((X.sub (X.map (fun x => b • x))).map φ2) - H (X.map φ2) ≤
        H (X.sub (X.map (fun x => b • x))) - H X := by
      have h := hom_sum_contraction φ2 X (X.map (fun x => b • x)).neg
      rw [← Dist.sub_eq_conv_neg] at h
      exact h
    have hφ2_eq : X.map φ2 = X.map (fun x => (2 : ℕ) • x) := rfl
    unfold ruzsaDist at htri
    rw [h2diff, hφ2_eq] at htri
    rw [hφ2_eq] at hcontr
    linarith
  -- Strong induction on a ≥ 1
  induction a using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hmap1 : X.map (fun x => (1 : ℕ) • x) = X := by
        have hfun : (fun x : G => (1 : ℕ) • x) = id := funext (fun x => one_smul ℕ x)
        rw [hfun, Dist.map_id]
      rw [hmap1, bukhF_one, Nat.cast_one, one_mul, ruzsaDist_self_eq]
    · by_cases hn2 : n = 2
      · subst hn2
        rw [bukhF_two]
        simpa using htwo
      · have hn3 : 3 ≤ n := by omega
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h2k : n = 2 * k := by omega
          have hk2 : 2 ≤ k := by omega
          have hklt : k < n := by omega
          rw [h2k, bukhF_two_mul hk2, Nat.cast_add, Nat.cast_ofNat]
          exact hstep_dbl k (ih k hklt (by omega))
        · have hk1 : 1 ≤ k := by omega
          have h2k_lt : 2 * k < n := by omega
          rw [hk, bukhF_two_mul_add_one hk1, Nat.cast_add, Nat.cast_ofNat]
          exact hstep_succ (2 * k) (ih (2 * k) h2k_lt (by omega))

end PFRTorsion

